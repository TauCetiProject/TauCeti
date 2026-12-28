/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior

/-!
# Contraction of differential forms along a map

Let `p : M → N` be a map of manifolds and `V` a section of the pullback bundle `p^*TN`, that is a
family of tangent vectors `V x ∈ T_{p x} N`. For a form `ω` on `N` of degree `k + 1`, the
contraction of `ω` along `(p, V)` is the form of degree `k` on `M`

`C_(p,V)(ω)_x (v₁, …, v_k) = ω_{p x} (V x, dp_x v₁, …, dp_x v_k)`
(`TauCeti.contractionAlongMap`).

It inserts `V` into the first slot and pulls the remaining slots back along `p`. The section
`V` need not come from a vector field on `N`: for a family of maps `p_t` the velocity `∂_t p_t`
is such a section, and contraction along it is the operation entering the derivative of the
pullbacks `p_t^* ω` (Cartan's formula for a moving map) and the homotopy operator of a homotopy.

Contraction along a map specializes to both operations it is built from.

* For `p = id` it is the interior product `ι_X ω` (`TauCeti.contractionAlongMap_id`).
* For the section `V = Y ∘ p` of a vector field `Y` on `N`, it is the pullback `p^*(ι_Y ω)`
  (`TauCeti.contractionAlongMap_eq_mpullback_interior`), and for the pushforward `V = dp ∘ X` of a
  vector field `X` on `M`, it is `ι_X (p^* ω)` (`TauCeti.contractionAlongMap_mfderiv`). The
  naturality of interior products under pullback, `TauCeti.mpullback_interior`, is the combination
  of the two.

It is natural in the source and in the target. For `p`, `h : L → M` and `q : N → Q`
differentiable, `C_(p ∘ h, V ∘ h) ω = h^*(C_(p,V) ω)` (`TauCeti.mpullback_contractionAlongMap`)
and `C_(p,V)(q^* η) = C_(q ∘ p, dq ∘ V) η` (`TauCeti.contractionAlongMap_mpullback`). It commutes
with restriction to open subsets of the source, with no differentiability hypothesis
(`TauCeti.mpullback_subtypeVal_contractionAlongMap`).

Like the interior product, it is an antiderivation, now along the pullback: for forms of positive
degrees, `C_(p,V)(φ ∧ ψ) = C_(p,V) φ ∧ p^* ψ + (-1)^(deg φ) p^* φ ∧ C_(p,V) ψ`
(`TauCeti.contractionAlongMap_wedgeWith_apply`, for any continuous bilinear pairing of the
coefficients).

For normed coefficients, the contraction of a `C^m` form along a `C^(m+1)` map `p` and a `C^m`
section `V` of `p^*TN` is a `C^m` form (`TauCeti.IsSmoothForm.contractionAlongMap`). In bundle
coordinates it is Mathlib's `ContinuousAlternatingMap.curryLeft` of the coordinates of `ω`,
applied to the coordinates of `V` and precomposed with the coordinates of `dp`.

## Main definitions

* `TauCeti.contractionAlongMap I I' p V`: contraction along `(p, V)`, a linear map from forms of
  degree `k + 1` on `N` to forms of degree `k` on `M`.

## Main results

* `TauCeti.contractionAlongMap_apply`: the defining evaluation formula.
* `TauCeti.contractionAlongMap_id`, `TauCeti.contractionAlongMap_eq_mpullback_interior` and
  `TauCeti.contractionAlongMap_mfderiv`: the interior product and the pullback as special cases.
* `TauCeti.mpullback_contractionAlongMap` and `TauCeti.contractionAlongMap_mpullback`: naturality
  in the source and in the target.
* `TauCeti.contractionAlongMap_wedgeWith_apply`: the antiderivation law for wedges.
* `TauCeti.IsSmoothForm.contractionAlongMap`: regularity.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 14 (interior multiplication and
  pullback) and the proof of Theorem 17.10 (the homotopy operator).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, §4 (the homotopy operator along
  a homotopy).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M E' H' M' E'' H'' M'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  [TopologicalSpace M''] [ChartedSpace H'' M''] {I'' : ModelWithCorners ℝ E'' H''}
  {k : ℕ}

section Algebraic

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]
  [ContinuousConstSMul ℝ F]

/-- **Contraction along a map.** For a map `p : M → M'` and a section `V` of the pullback bundle
`p^*TM'`, a family of tangent vectors `V x ∈ T_{p x} M'`, the contraction `C_(p,V) ω` of a form
`ω` of degree `k + 1` on `M'` is the form of degree `k` on `M` inserting `V` into the first slot of
`ω` and pulling the remaining slots back along `p`:
`C_(p,V)(ω)_x (v₁, …, v_k) = ω_{p x} (V x, dp_x v₁, …, dp_x v_k)`. It is linear in `ω`.

The section `V` need not be the composite of a vector field on `M'` with `p`. No regularity of
`p`, `V` or `ω` is required; where `p` is not differentiable, `dp` is zero. -/
def contractionAlongMap (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (p : M → M') (V : (x : M) → TangentSpace I' (p x)) :
    RoughForm I' M' F (k + 1) →ₗ[ℝ] RoughForm I M F k where
  toFun ω x :=
    (ContinuousAlternatingMap.curryLeftTopological (ω (p x)) (V x)).compContinuousLinearMap
      (mfderiv I I' p x)
  map_add' ω η := by
    ext x v
    simp
  map_smul' c ω := by
    ext x v
    simp

/-- Evaluation of the contraction along a map: the section is inserted into the first slot, and the
remaining tangent vectors are pushed forward along the map. -/
@[simp]
theorem contractionAlongMap_apply (p : M → M') (V : (x : M) → TangentSpace I' (p x))
    (ω : RoughForm I' M' F (k + 1)) (x : M) (v : Fin k → TangentSpace I x) :
    contractionAlongMap I I' p V ω x v =
      ω (p x) (Matrix.vecCons (V x) fun i ↦ mfderiv I I' p x (v i)) := by
  simp only [contractionAlongMap, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeftTopological_apply_apply, Function.comp_def]

/-- At a point `x`, contraction along a map only depends on the value of the form at `p x`. -/
theorem contractionAlongMap_apply_congr {p : M → M'} {V : (x : M) → TangentSpace I' (p x)}
    {ω η : RoughForm I' M' F (k + 1)} {x : M} (h : ω (p x) = η (p x)) :
    contractionAlongMap I I' p V ω x = contractionAlongMap I I' p V η x := by
  ext v
  simp [h]

/-- Contraction along the zero section vanishes. -/
@[simp]
theorem contractionAlongMap_zero_section (p : M → M') (ω : RoughForm I' M' F (k + 1)) :
    contractionAlongMap I I' p (fun _ ↦ 0) ω = 0 := by
  ext x v
  simp only [contractionAlongMap_apply, Pi.zero_apply]
  exact (ω (p x)).map_coord_zero 0 (by simp)

/-- Contraction along a map is additive in the section. -/
@[simp]
theorem contractionAlongMap_add_section (p : M → M') (V W : (x : M) → TangentSpace I' (p x))
    (ω : RoughForm I' M' F (k + 1)) :
    contractionAlongMap I I' p (fun x ↦ V x + W x) ω =
      contractionAlongMap I I' p V ω + contractionAlongMap I I' p W ω := by
  ext x v
  simp only [contractionAlongMap_apply, Pi.add_apply, add_apply]
  exact (ω (p x)).toAlternatingMap.map_vecCons_add _ (V x) (W x)

/-- Contraction along a map respects pointwise scalar multiplication of the section. -/
@[simp]
theorem contractionAlongMap_smul_section (p : M → M') (a : M → ℝ)
    (V : (x : M) → TangentSpace I' (p x)) (ω : RoughForm I' M' F (k + 1)) :
    contractionAlongMap I I' p (fun x ↦ a x • V x) ω =
      fun x ↦ a x • contractionAlongMap I I' p V ω x := by
  ext x v
  simp only [contractionAlongMap_apply, smul_apply]
  exact (ω (p x)).toAlternatingMap.map_vecCons_smul _ (a x) (V x)

/-- **Contraction along the identity is the interior product.** -/
@[simp]
theorem contractionAlongMap_id (X : (x : M) → TangentSpace I x) (ω : RoughForm I M F (k + 1)) :
    contractionAlongMap I I id X ω = ω.interior X := by
  ext x v
  simp only [contractionAlongMap_apply, mfderiv_id, ContinuousLinearMap.id_apply,
    RoughForm.interior_apply]
  -- `id x` and `x` are the same point, so both sides evaluate `ω x` on the same vectors.
  rfl

/-- **Contraction along the section of a vector field.** For a vector field `Y` on `M'`, the
contraction along `p` and the section `Y ∘ p` of `p^*TM'` is the pullback along `p` of the
interior product `ι_Y ω`. No regularity is needed. -/
theorem contractionAlongMap_eq_mpullback_interior (p : M → M')
    (Y : (y : M') → TangentSpace I' y) (ω : RoughForm I' M' F (k + 1)) :
    contractionAlongMap I I' p (fun x ↦ Y (p x)) ω = mpullback I I' p (ω.interior Y) := by
  ext x v
  simp

/-- At a single point, contraction along `(p, V)` is the pullback of the interior product with any
vector field `Y` on `M'` taking the value `V x` at `p x`. -/
theorem contractionAlongMap_apply_eq_mpullback_interior_apply {p : M → M'}
    {V : (x : M) → TangentSpace I' (p x)} {Y : (y : M') → TangentSpace I' y} {x : M}
    (hY : Y (p x) = V x) (ω : RoughForm I' M' F (k + 1)) :
    contractionAlongMap I I' p V ω x = mpullback I I' p (ω.interior Y) x := by
  ext v
  simp [hY]

/-- **Contraction along the pushforward of a vector field.** For a vector field `X` on `M`, the
contraction along `p` and the section `dp ∘ X` of `p^*TM'` is the interior product
`ι_X (p^* ω)`. No regularity is needed. -/
theorem contractionAlongMap_mfderiv (p : M → M') (X : (x : M) → TangentSpace I x)
    (ω : RoughForm I' M' F (k + 1)) :
    contractionAlongMap I I' p (fun x ↦ mfderiv I I' p x (X x)) ω =
      (mpullback I I' p ω).interior X := by
  ext x v
  simp only [contractionAlongMap_apply, RoughForm.interior_apply, mpullback_apply]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

/-- **Naturality of contraction along a map in the source**, at a point. If `h : M'' → M` is
differentiable at `y` and `p` is differentiable at `h y`, then pulling `C_(p,V) ω` back along `h`
gives, at `y`, the contraction along `p ∘ h` and the section `V ∘ h`. -/
theorem mpullback_contractionAlongMap_at {h : M'' → M} {p : M → M'}
    (V : (x : M) → TangentSpace I' (p x)) (ω : RoughForm I' M' F (k + 1)) {y : M''}
    (hh : MDifferentiableAt I'' I h y) (hp : MDifferentiableAt I I' p (h y)) :
    mpullback I'' I h (contractionAlongMap I I' p V ω) y =
      contractionAlongMap I'' I' (p ∘ h) (fun z ↦ V (h z)) ω y := by
  ext v
  simp [mfderiv_comp_apply y hp hh]

/-- **Naturality of contraction along a map in the source.** For differentiable `h : M'' → M` and
`p : M → M'`, `h^*(C_(p,V) ω) = C_(p ∘ h, V ∘ h) ω`. -/
theorem mpullback_contractionAlongMap {h : M'' → M} {p : M → M'}
    (V : (x : M) → TangentSpace I' (p x)) (ω : RoughForm I' M' F (k + 1))
    (hh : MDifferentiable I'' I h) (hp : MDifferentiable I I' p) :
    mpullback I'' I h (contractionAlongMap I I' p V ω) =
      contractionAlongMap I'' I' (p ∘ h) (fun z ↦ V (h z)) ω :=
  funext fun y ↦ mpullback_contractionAlongMap_at V ω (hh y) (hp (h y))

/-- **Contraction along a map commutes with restriction to open subsets of the source.** Pulling
`C_(p,V) ω` back to an open subset `U` of `M` gives the contraction along the restrictions of `p`
and `V` to `U`. No differentiability is needed. -/
theorem mpullback_subtypeVal_contractionAlongMap (U : TopologicalSpace.Opens M) (p : M → M')
    (V : (x : M) → TangentSpace I' (p x)) (ω : RoughForm I' M' F (k + 1)) :
    mpullback I I (Subtype.val : U → M) (contractionAlongMap I I' p V ω) =
      contractionAlongMap I I' (p ∘ Subtype.val) (fun z : U ↦ V z) ω := by
  ext y v
  rw [mpullback_apply, contractionAlongMap_apply, contractionAlongMap_apply]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [Matrix.cons_val_succ, Manifold.mfderiv_subtype_val_apply]
    exact (Manifold.mfderiv_comp_subtype_val_apply (v i)).symm

/-- **Naturality of contraction along a map in the target**, at a point. If `p` is differentiable at
`x` and `q : M' → M''` is differentiable at `p x`, then contracting the pullback `q^* η` along
`(p, V)` gives, at `x`, the contraction of `η` along `q ∘ p` and the section `dq ∘ V`. -/
theorem contractionAlongMap_mpullback_at {p : M → M'} {q : M' → M''}
    (V : (x : M) → TangentSpace I' (p x)) (η : RoughForm I'' M'' F (k + 1)) {x : M}
    (hp : MDifferentiableAt I I' p x) (hq : MDifferentiableAt I' I'' q (p x)) :
    contractionAlongMap I I' p V (mpullback I' I'' q η) x =
      contractionAlongMap I I'' (q ∘ p) (fun z ↦ mfderiv I' I'' q (p z) (V z)) η x := by
  ext v
  simp only [contractionAlongMap_apply, mpullback_apply, Function.comp_apply,
    mfderiv_comp_apply x hq hp]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

/-- **Naturality of contraction along a map in the target.** For differentiable `p : M → M'` and
`q : M' → M''`, `C_(p,V)(q^* η) = C_(q ∘ p, dq ∘ V) η`. -/
theorem contractionAlongMap_mpullback {p : M → M'} {q : M' → M''}
    (V : (x : M) → TangentSpace I' (p x)) (η : RoughForm I'' M'' F (k + 1))
    (hp : MDifferentiable I I' p) (hq : MDifferentiable I' I'' q) :
    contractionAlongMap I I' p V (mpullback I' I'' q η) =
      contractionAlongMap I I'' (q ∘ p) (fun z ↦ mfderiv I' I'' q (p z) (V z)) η :=
  funext fun x ↦ contractionAlongMap_mpullback_at V η (hp x) (hq (p x))

end Algebraic

section Wedge

variable {F₁ F₂ F₃ : Type*} [SeminormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [SeminormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [SeminormedAddCommGroup F₃] [NormedSpace ℝ F₃] {l : ℕ}

/-- **Contraction along a map is an antiderivation along the pullback.** For forms `φ` and `ψ` of
positive degrees `k + 1` and `l + 1` on `M'` and a continuous bilinear pairing `μ` of their
coefficients,
`C_(p,V)(φ ∧_μ ψ) = C_(p,V) φ ∧_μ p^* ψ + (-1)^(k+1) p^* φ ∧_μ C_(p,V) ψ`.

The first term has degree `k + (l + 1)`, while the left side is indexed by `k + 1 + l`; the
displayed `Fin.cast` reindexes it along the arithmetic equality of the two degrees. For `p = id`
this is `TauCeti.RoughForm.interior_wedgeWith_apply`. -/
theorem contractionAlongMap_wedgeWith_apply (p : M → M') (V : (x : M) → TangentSpace I' (p x))
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : RoughForm I' M' F₁ (k + 1))
    (ψ : RoughForm I' M' F₂ (l + 1)) (x : M) (v : Fin (k + 1 + l) → TangentSpace I x) :
    contractionAlongMap (k := k + 1 + l) I I' p V
        (φ.wedgeWith (k := k + 1) (l := l + 1) μ ψ) x v =
      (contractionAlongMap I I' p V φ).wedgeWith μ (mpullback I I' p ψ) x
          (v ∘ Fin.cast (show k + (l + 1) = k + 1 + l by omega)) +
        (-1 : ℝ) ^ (k + 1) •
          (mpullback I I' p φ).wedgeWith μ (contractionAlongMap I I' p V ψ) x v := by
  -- At `x`, contraction along `(p, V)` is the pullback of the interior product with the constant
  -- vector field `V x` of the model space, so the antiderivation law for interior products and the
  -- compatibility of pullback with wedges apply.
  let Y : (y : M') → TangentSpace I' y := fun _ ↦ (V x : E')
  have hφ : contractionAlongMap I I' p V φ x = mpullback I I' p (φ.interior Y) x :=
    contractionAlongMap_apply_eq_mpullback_interior_apply rfl φ
  have hψ : contractionAlongMap I I' p V ψ x = mpullback I I' p (ψ.interior Y) x :=
    contractionAlongMap_apply_eq_mpullback_interior_apply rfl ψ
  have h₁ : (contractionAlongMap I I' p V φ).wedgeWith μ (mpullback I I' p ψ) x =
      mpullback I I' p ((φ.interior Y).wedgeWith μ ψ) x := by
    rw [mpullback_wedgeWith, RoughForm.wedgeWith_apply', RoughForm.wedgeWith_apply', hφ]
  have h₂ : (mpullback I I' p φ).wedgeWith μ (contractionAlongMap I I' p V ψ) x =
      mpullback I I' p (φ.wedgeWith μ (ψ.interior Y)) x := by
    rw [mpullback_wedgeWith, RoughForm.wedgeWith_apply', RoughForm.wedgeWith_apply', hψ]
  rw [contractionAlongMap_apply_eq_mpullback_interior_apply (Y := Y) rfl, h₁, h₂,
    mpullback_apply, mpullback_apply, mpullback_apply]
  exact RoughForm.interior_wedgeWith_apply Y μ φ ψ (p x) _

end Wedge

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For normed coefficients, contraction along a map at a point is Mathlib's continuous currying
operation `ContinuousAlternatingMap.curryLeft` applied to the section, precomposed with the
differential of the map. -/
theorem contractionAlongMap_apply_eq_curryLeft (p : M → M')
    (V : (x : M) → TangentSpace I' (p x)) (ω : RoughForm I' M' F (k + 1)) (x : M) :
    contractionAlongMap I I' p V ω x =
      (ContinuousAlternatingMap.curryLeft (E := E') (ω (p x) : E' [⋀^Fin (k + 1)]→L[ℝ] F)
        (V x : E')).compContinuousLinearMap (mfderiv I I' p x : E →L[ℝ] E') := by
  ext v
  rw [contractionAlongMap_apply]
  -- Tangent spaces are definitionally the model spaces, and Mathlib's `curryLeft` inserts its
  -- argument into the first slot with `Matrix.vecCons`.
  rfl

variable [IsManifold I 1 M] [IsManifold I' 1 M']

/-- Read in the tangent trivializations at `x` and at `p x`, the contraction along `(p, V)` at `y`
is the coordinate expression of `ω` at `p y`, curried at the coordinates of `V y` and precomposed
with the coordinates of `dp_y`. The trivialization at `p x` must be valid at `p y`. -/
theorem inCoordinates_contractionAlongMap (p : M → M') (V : (x : M) → TangentSpace I' (p x))
    (ω : RoughForm I' M' F (k + 1)) (x y : M)
    (hy : p y ∈ (trivializationAt E' (TangentSpace I') (p x)).baseSet) :
    ContinuousAlternatingMap.inCoordinates E F x y x y (contractionAlongMap I I' p V ω y) =
      (ContinuousAlternatingMap.curryLeft
        (ContinuousAlternatingMap.inCoordinates E' F (p x) (p y) (p x) (p y) (ω (p y)))
        (trivializationAt E' (TangentSpace I') (p x) ⟨p y, V y⟩).2).compContinuousLinearMap
          (inTangentCoordinates I I' id p (mfderiv I I' p) x y) := by
  ext v
  simp only [ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization M F (trivializationAt F (Trivial M F) x),
    Bundle.Trivial.eq_trivialization M' F (trivializationAt F (Trivial M' F) (p x)),
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_def,
    ContinuousLinearMap.id_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    inTangentCoordinates, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp,
    contractionAlongMap_apply, id_eq]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [Matrix.cons_val_zero]
    rw [Trivialization.symmL_apply _ hy, Trivialization.symm_apply_apply_mk _ hy]
  | succ i =>
    simp only [Matrix.cons_val_succ]
    rw [Trivialization.symmL_continuousLinearMapAt _ hy]

/-- **Regularity of contraction along a map**, at a point. If `ω` is `C^m` at `p x`, `p` is `C^n`
at `x` with `m + 1 ≤ n`, and the section `V` of `p^*TM'` is `C^m` at `x` as a map into the tangent
bundle, then the contraction `C_(p,V) ω` is `C^m` at `x`. -/
theorem _root_.ContMDiffAt.contractionAlongMap_form {m n : WithTop ℕ∞} {p : M → M'}
    {V : (x : M) → TangentSpace I' (p x)} {ω : RoughForm I' M' F (k + 1)} {x : M}
    (hω : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin (k + 1)]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin (k + 1)]→L[ℝ] F) y (ω y)) (p x))
    (hp : ContMDiffAt I I' n p x) (hmn : m + 1 ≤ n)
    (hV : ContMDiffAt I I'.tangent m (fun y ↦ (⟨p y, V y⟩ : TangentBundle I' M')) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (contractionAlongMap I I' p V ω y))
      x := by
  -- This adapts the proof of `ContMDiffWithinAt.compContinuousLinearMap_bundle`, inserting the
  -- coordinates of `V` into the first slot.
  have hpm : ContMDiffAt I I' m p x :=
    hp.of_le ((le_add_of_nonneg_right zero_le_one).trans hmn)
  -- The coordinates of `ω ∘ p`, of `V` and of `dp` are `C^m` at `x`.
  have hω' := ((contMDiffAt_continuousAlternatingMap_bundle _).mp hω).2.comp x hpm
  have hV' := (contMDiffAt_totalSpace_iff.mp hV).2
  have hd := hp.mfderiv_const hmn
  have hcurry := ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E') (F := F)
    (n := k)).toContinuousLinearMap.contDiff.comp_contMDiffAt hω').clm_apply hV'
  have hpre := ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := E) (F := E') (G := F) (ι := Fin k) m
  apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨contMDiffAt_id,
    ((hpre.comp_contMDiffAt hd).clm_apply hcurry).congr_of_eventuallyEq ?_⟩
  have hmem : p ⁻¹' (trivializationAt E' (TangentSpace I') (p x)).baseSet ∈ 𝓝 x :=
    hp.continuousAt.preimage_mem_nhds
      ((trivializationAt E' (TangentSpace I') (p x)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (p x)))
  filter_upwards [hmem] with y hy
  simpa only [Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    LinearIsometry.coe_toContinuousLinearMap, ContinuousAlternatingMap.curryLeftLI_apply]
    using inCoordinates_contractionAlongMap p V ω x y hy

/-- **Regularity of contraction along a map.** The contraction of a `C^m` form along a `C^(m+1)`
map `p` and a section `V` of `p^*TM'` which is `C^m` as a map into the tangent bundle is a `C^m`
form. -/
theorem IsSmoothForm.contractionAlongMap {m : WithTop ℕ∞} {p : M → M'}
    {V : (x : M) → TangentSpace I' (p x)} {ω : RoughForm I' M' F (k + 1)}
    (hω : IsSmoothForm I' m ω) (hp : ContMDiff I I' (m + 1) p)
    (hV : ContMDiff I I'.tangent m (fun y ↦ (⟨p y, V y⟩ : TangentBundle I' M'))) :
    IsSmoothForm I m (contractionAlongMap I I' p V ω) := by
  rw [isSmoothForm_def] at hω ⊢
  exact fun x ↦ (hω (p x)).contractionAlongMap_form (hp x) le_rfl (hV x)

end Normed

end TauCeti
