/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Contraction
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# The homotopy operator along a family of maps

Let `p : ℝ → M → N` be a family of maps, and write `p_t = p t` and `V_t y = ∂_u p u y |_{u = t}`
for the velocity of the family at time `t`, a section of the pullback bundle `p_t^* TN`
(`Manifold.curveVelocity`). For a form `ω` of degree `k + 1` on `N`, the **homotopy operator
along `p`** (`TauCeti.familyHomotopyOperator`) is the `k`-form on `M`

`K_p ω = ∫₀¹ C_(p_t, V_t) ω dt`,

the time integral of the contractions of `ω` along `p_t` and `V_t`
(`TauCeti.contractionAlongMap`). It integrates Cartan's formula for a moving map,
`∂_t (p_t^* ω) = d (C_(p_t, V_t) ω) + C_(p_t, V_t) (dω)` (`TauCeti.hasDerivAt_mpullback_family`),
over the unit interval: for a family which is `C²` at every point of `[0, 1] × M` and a `C¹`
form `ω` with values in a Banach space,

`p₁^* ω - p₀^* ω = d (K_p ω) + K_p (dω)`

(`TauCeti.mextDeriv_familyHomotopyOperator_add_familyHomotopyOperator_mextDeriv`). No
invertibility of the maps `p_t` is required, and `M` and `N` may have boundary or corners.

The identity is not proved by integrating the derivative. Instead `K_p` is identified with the
homotopy operator `h` of forms on the cylinder `M × [0, 1]` (`TauCeti.homotopyOperator`), applied
to the pullback of `ω` along the cylinder map `P (x, t) = p t x`, with the manifold variable first
and the contraction slot first: `K_p ω = h (P^* ω)`
(`TauCeti.homotopyOperator_mpullback_eq_familyHomotopyOperator`). This rests on a description of
`h (Φ^* ω)` for every map `Φ : M × [0, 1] → N`: it is the time integral of the contractions of `ω`
along the slices `Φ (·, t)` and the sections `dΦ (∂ₜ)`
(`TauCeti.homotopyOperator_mpullback_apply_eq_integral_contractionAlongMap`). Through this
identification, the homotopy formula, its corollary for closed forms, its degree-zero case and the
preservation of `C^r` regularity transfer from `h` to `K_p`.

## Main definitions

* `TauCeti.familyHomotopyOperator I I' p`: the homotopy operator `K_p` along a family of maps.

## Main results

* `TauCeti.homotopyOperator_mpullback_apply_eq_integral_contractionAlongMap`: for a map
  `Φ : M × [0, 1] → N`, `h (Φ^* ω)` is the integral of the contractions along its slices.
* `TauCeti.homotopyOperator_mpullback_eq_familyHomotopyOperator`: `h (P^* ω) = K_p ω`.
* `TauCeti.mextDeriv_familyHomotopyOperator_add_familyHomotopyOperator_mextDeriv`: the homotopy
  formula `d (K_p ω) + K_p (dω) = p₁^* ω - p₀^* ω`.
* `TauCeti.mextDeriv_familyHomotopyOperator`: for a closed form, `d (K_p ω) = p₁^* ω - p₀^* ω`.
* `TauCeti.familyHomotopyOperator_mextDeriv_eq_sub`: in degree zero, `K_p (dθ) = p₁^* θ - p₀^* θ`.
* `TauCeti.IsSmoothForm.familyHomotopyOperator`: `K_p` preserves `C^r` regularity.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2012, the proof of
  Theorem 17.10 (the homotopy operator) and Chapter 22 (the derivative of pullbacks along a
  time-dependent flow, in Moser's argument).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §4 (the homotopy
  operator along a homotopy).
-/

public section

noncomputable section

open Set MeasureTheory
open scoped Manifold

namespace TauCeti

variable {E H M E' H' N F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-! ### The homotopy operator of a pullback to the cylinder -/

/-- **The homotopy operator of a pulled-back form.** Let `Φ : M × [0, 1] → N` be differentiable at
every point `(x, t)` over `x`. Then `h (Φ^* ω)` at `x` is the time integral of the contractions of
`ω` along the slices `Φ (·, t)` and the sections `y ↦ ∂ₜ Φ (y, t)` of their pullback bundles, the
velocities of the curves `t ↦ Φ (y, t)` in the unit tangent vector of `[0, 1]`:
`h (Φ^* ω)_x = ∫₀¹ C_(Φ (·, t), ∂ₜ Φ) ω x dt`. -/
theorem homotopyOperator_mpullback_apply_eq_integral_contractionAlongMap
    {Φ : M × Icc (0 : ℝ) 1 → N} {x : M} (hΦ : ∀ s, MDifferentiableAt (I.prod (𝓡∂ 1)) I' Φ (x, s))
    (ω : RoughForm I' N F (k + 1)) :
    homotopyOperator (mpullback (I.prod (𝓡∂ 1)) I' Φ ω) x =
      intervalIntegral (E := E [⋀^Fin k]→L[ℝ] F) (fun t ↦
        contractionAlongMap I I' (fun y ↦ Φ (y, projIcc 0 1 zero_le_one t))
          (fun y ↦ mfderiv (𝓡∂ 1) I' (fun r ↦ Φ (y, r)) (projIcc 0 1 zero_le_one t) 1) ω x)
        0 1 volume := by
  rw [homotopyOperator_apply]
  refine intervalIntegral.integral_congr (E := E [⋀^Fin k]→L[ℝ] F) fun t _ ↦ ?_
  set s := projIcc (0 : ℝ) 1 zero_le_one t
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  -- The slices `Φ (·, s)` and `Φ (x, ·)` have derivatives `dΦ ∘ inl` and `dΦ ∘ inr`. The tangent
  -- space of the cylinder is the product of tangent spaces only by definition, so `inl_apply` and
  -- `inr_apply` do not fire, and `inl w = (w, 0)`, `inr 1 = (0, 1)` close by `rfl`.
  have hl : ∀ w : E, mfderiv I I' (fun y ↦ Φ (y, s)) x w =
      mfderiv (I.prod (𝓡∂ 1)) I' Φ (x, s) (w, 0) := fun w ↦
    (mfderiv_comp_apply (g := Φ) (f := fun y ↦ (y, s)) x (hΦ s)
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) w).trans
        (by rw [mfderiv_prod_left]; rfl)
  have hr : mfderiv (𝓡∂ 1) I' (fun r ↦ Φ (x, r)) s 1 =
      mfderiv (I.prod (𝓡∂ 1)) I' Φ (x, s) ((0 : E), (1 : TangentSpace (𝓡∂ 1) s)) :=
    (mfderiv_comp_apply (g := Φ) (f := fun r ↦ (x, r)) s (hΦ s)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id) 1).trans
        (by rw [mfderiv_prod_right]; rfl)
  -- The homotopy integrand evaluates `Φ^* ω` on `∂ₜ` followed by the included vectors; the
  -- tangent spaces of the cylinder are the model spaces only by definition, so state this
  -- evaluation explicitly.
  change mpullback (I.prod (𝓡∂ 1)) I' Φ ω (x, s)
    (Matrix.vecCons ((0 : E), (1 : TangentSpace (𝓡∂ 1) s)) fun i ↦ ((v i : E), 0)) =
      contractionAlongMap I I' (fun y ↦ Φ (y, s)) (fun y ↦ mfderiv (𝓡∂ 1) I' (fun r ↦ Φ (y, r)) s 1)
        ω x v
  refine (mpullback_apply _ _ _ _).trans (Eq.trans ?_ (contractionAlongMap_apply (I := I)
    (I' := I') (fun y ↦ Φ (y, s)) (fun y ↦ mfderiv (𝓡∂ 1) I' (fun r ↦ Φ (y, r)) s 1) ω x v).symm)
  congr 1
  ext i
  refine Fin.cases hr.symm (fun j ↦ (hl (v j)).symm) i

/-! ### The homotopy operator along a family of maps -/

/-- The **homotopy operator along a family of maps** `p : ℝ → M → N`: the `k`-form
`K_p ω = ∫₀¹ C_(p_t, V_t) ω dt` on `M` built from a `(k + 1)`-form `ω` on `N`, where
`C_(p_t, V_t)` is the contraction along `p_t = p t` and its velocity
`V_t y = ∂_u p u y |_{u = t}`. For a family which is `C²` at every point of `[0, 1] × M` and a
`C¹` form with values in a Banach space, `d (K_p ω) + K_p (dω) = p₁^* ω - p₀^* ω`
(`TauCeti.mextDeriv_familyHomotopyOperator_add_familyHomotopyOperator_mextDeriv`). -/
def familyHomotopyOperator (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (p : ℝ → M → N) (ω : RoughForm I' N F (k + 1)) : RoughForm I M F k :=
  fun x ↦ intervalIntegral (E := E [⋀^Fin k]→L[ℝ] F) (fun t ↦
    contractionAlongMap I I' (p t) (fun y ↦ Manifold.curveVelocity I' (fun u ↦ p u y) t) ω x)
    0 1 volume

/-- The value of the homotopy operator along a family at a point, as an integral over the time
interval. -/
theorem familyHomotopyOperator_apply (p : ℝ → M → N) (ω : RoughForm I' N F (k + 1)) (x : M) :
    familyHomotopyOperator I I' p ω x = intervalIntegral (E := E [⋀^Fin k]→L[ℝ] F) (fun t ↦
      contractionAlongMap I I' (p t) (fun y ↦ Manifold.curveVelocity I' (fun u ↦ p u y) t) ω x)
      0 1 volume :=
  (rfl)

/-- The homotopy operator along a family of the zero form is zero. -/
@[simp]
theorem familyHomotopyOperator_zero (p : ℝ → M → N) :
    familyHomotopyOperator I I' p (0 : RoughForm I' N F (k + 1)) = 0 := by
  funext x
  rw [familyHomotopyOperator_apply]
  simp only [map_zero, Pi.zero_apply]
  exact intervalIntegral.integral_zero (E := E [⋀^Fin k]→L[ℝ] F)

/-- The homotopy operator along a family commutes with real scalar multiplication of forms. -/
@[simp]
theorem familyHomotopyOperator_smul (p : ℝ → M → N) (c : ℝ) (ω : RoughForm I' N F (k + 1)) :
    familyHomotopyOperator I I' p (c • ω) = c • familyHomotopyOperator I I' p ω := by
  funext x
  rw [familyHomotopyOperator_apply]
  simp only [map_smul, Pi.smul_apply]
  exact intervalIntegral.integral_smul (E := E [⋀^Fin k]→L[ℝ] F) (μ := volume) (a := 0) (b := 1) c _

/-- The cylinder map `(x, t) ↦ p t x` of a family is differentiable over `x` when the family is
jointly differentiable at every `(t, x)` with `t ∈ [0, 1]`. -/
private theorem mdifferentiableAt_cylinder {p : ℝ → M → N} {x : M}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1,
      MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I' (fun q : ℝ × M ↦ p q.1 q.2) (t, x))
    (s : Icc (0 : ℝ) 1) :
    MDifferentiableAt (I.prod (𝓡∂ 1)) I' (fun q : M × Icc (0 : ℝ) 1 ↦ p q.2 q.1) (x, s) :=
  (hp s s.property).comp (x, s) (((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk
    contMDiff_fst).contMDiffAt.mdifferentiableAt one_ne_zero)

/-- The cylinder map `(x, t) ↦ p t x` of a family is `C^n` when the family is jointly `C^n` at every
`(t, x)` with `t ∈ [0, 1]`. -/
private theorem contMDiff_cylinder {n : WithTop ℕ∞} {p : ℝ → M → N}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' n (fun q : ℝ × M ↦ p q.1 q.2) (t, x)) :
    ContMDiff (I.prod (𝓡∂ 1)) I' n (fun q : M × Icc (0 : ℝ) 1 ↦ p q.2 q.1) := fun q ↦
  (hp q.2 q.2.property q.1).comp q
    ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk contMDiff_fst).contMDiffAt

/-- **The homotopy operator along a family is a homotopy operator on the cylinder.** Let
`p : ℝ → M → N` be jointly differentiable at every `(t, x)` with `t ∈ [0, 1]`, and let
`P (x, t) = p t x` be the corresponding map on the cylinder `M × [0, 1]`, manifold variable
first. Then `h (P^* ω)` and `K_p ω` agree at `x`. -/
theorem homotopyOperator_mpullback_apply_eq_familyHomotopyOperator_apply {p : ℝ → M → N} {x : M}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1,
      MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I' (fun q : ℝ × M ↦ p q.1 q.2) (t, x))
    (ω : RoughForm I' N F (k + 1)) :
    homotopyOperator (mpullback (I.prod (𝓡∂ 1)) I' (fun q : M × Icc (0 : ℝ) 1 ↦ p q.2 q.1) ω) x =
      familyHomotopyOperator I I' p ω x := by
  rw [homotopyOperator_mpullback_apply_eq_integral_contractionAlongMap
    (mdifferentiableAt_cylinder hp), familyHomotopyOperator_apply]
  refine intervalIntegral.integral_congr (E := E [⋀^Fin k]→L[ℝ] F) fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [projIcc_of_mem zero_le_one ht]
  -- The time slice of the cylinder map at `x` is the curve `u ↦ p u x` read on `[0, 1]`.
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I' (fun u ↦ p u x) t :=
    (hp t ht).comp t (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hV : mfderiv (𝓡∂ 1) I' (fun r : Icc (0 : ℝ) 1 ↦ p r x) ⟨t, ht⟩ 1 =
      Manifold.curveVelocity I' (fun u ↦ p u x) t := by
    rw [Manifold.curveVelocity_apply]
    -- The unit tangent vector of `[0, 1]` is sent to `1 ∈ ℝ` by the inclusion.
    refine (mfderiv_comp_apply (g := fun u ↦ p u x) (f := Subtype.val) _ hγ
      (contMDiff_subtypeVal_Icc.contMDiffAt.mdifferentiableAt one_ne_zero) 1).trans ?_
    rw [mfderiv_subtypeVal_Icc_one]
    -- Mathlib's unit tangent vector `1 : TangentSpace 𝓘(ℝ) t` is defined to be `(1 : ℝ)`.
    rfl
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  refine (contractionAlongMap_apply (I := I) (I' := I') (fun y ↦ p (⟨t, ht⟩ : Icc (0 : ℝ) 1) y)
    (fun y ↦ mfderiv (𝓡∂ 1) I' (fun r : Icc (0 : ℝ) 1 ↦ p r y) ⟨t, ht⟩ 1) ω x v).trans ?_
  refine Eq.trans ?_ (contractionAlongMap_apply (I := I) (I' := I') (p t)
    (fun y ↦ Manifold.curveVelocity I' (fun u ↦ p u y) t) ω x v).symm
  -- Besides the velocity, the two sides differ only in `p ↑⟨t, ht⟩` against `p t`, which agree by
  -- definition of the coercion `Subtype.val`.
  rw [hV]

/-- **The homotopy operator along a family is a homotopy operator on the cylinder.** Let
`p : ℝ → M → N` be jointly differentiable at every point of `[0, 1] × M`, and let
`P (x, t) = p t x` be the corresponding map on the cylinder `M × [0, 1]`, manifold variable
first. Then `h (P^* ω) = K_p ω`. -/
theorem homotopyOperator_mpullback_eq_familyHomotopyOperator {p : ℝ → M → N}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I' (fun q : ℝ × M ↦ p q.1 q.2) (t, x))
    (ω : RoughForm I' N F (k + 1)) :
    homotopyOperator (mpullback (I.prod (𝓡∂ 1)) I' (fun q : M × Icc (0 : ℝ) 1 ↦ p q.2 q.1) ω) =
      familyHomotopyOperator I I' p ω :=
  funext fun x ↦ homotopyOperator_mpullback_apply_eq_familyHomotopyOperator_apply
    (fun t ht ↦ hp t ht x) ω

/-- A `C²` family is jointly differentiable. -/
private theorem mdifferentiableAt_of_contMDiffAt_two {p : ℝ → M → N}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 2 (fun q : ℝ × M ↦ p q.1 q.2) (t, x)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I' (fun q : ℝ × M ↦ p q.1 q.2) (t, x) :=
  fun t ht x ↦ (hp t ht x).mdifferentiableAt two_ne_zero

/-- The homotopy operator along a family is additive on continuous forms, for a family which is
`C¹` at every point of `[0, 1] × M`. -/
theorem familyHomotopyOperator_add [IsManifold I 1 M] [IsManifold I' 1 N] {p : ℝ → M → N}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (fun q : ℝ × M ↦ p q.1 q.2) (t, x))
    {ω η : RoughForm I' N F (k + 1)} (hω : IsSmoothForm I' 0 ω) (hη : IsSmoothForm I' 0 η) :
    familyHomotopyOperator I I' p (ω + η) =
      familyHomotopyOperator I I' p ω + familyHomotopyOperator I I' p η := by
  have hd := fun t ht x ↦ (hp t ht x).mdifferentiableAt one_ne_zero
  have hP := contMDiff_cylinder hp
  rw [← homotopyOperator_mpullback_eq_familyHomotopyOperator hd,
    ← homotopyOperator_mpullback_eq_familyHomotopyOperator hd,
    ← homotopyOperator_mpullback_eq_familyHomotopyOperator hd, map_add]
  exact homotopyOperator_add (hω.mpullback (by simpa using hP)) (hη.mpullback (by simpa using hP))

/-- **The homotopy operator along a family preserves regularity.** On a `C^(r + 1)` manifold `M`,
for a family `p : ℝ → M → N` which is `C^(r + 1)` at every point of `[0, 1] × M`, the homotopy
operator along `p` sends `C^r` forms to `C^r` forms. -/
theorem IsSmoothForm.familyHomotopyOperator {r : ℕ∞} [IsManifold I 1 M] [IsManifold I (r + 1) M]
    [IsManifold I' 1 N] {p : ℝ → M → N}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' (r + 1) (fun q : ℝ × M ↦ p q.1 q.2) (t, x))
    {ω : RoughForm I' N F (k + 1)} (hω : IsSmoothForm I' r ω) :
    IsSmoothForm I r (TauCeti.familyHomotopyOperator I I' p ω) := by
  rw [← homotopyOperator_mpullback_eq_familyHomotopyOperator
    fun t ht x ↦ (hp t ht x).mdifferentiableAt (by simp)]
  exact (hω.mpullback (contMDiff_cylinder hp)).homotopyOperator

variable [IsManifold I 2 M] [IsManifold I' 2 N] [CompleteSpace F]

/-- **The homotopy formula along a family of maps.** Let `p : ℝ → M → N` be a family of maps
between `C²` manifolds possibly with boundary or corners, jointly `C²` at every point of
`[0, 1] × M`. For a `C¹` form `ω` on `N` with values in a Banach space, the homotopy operator
`K_p ω = ∫₀¹ C_(p_t, V_t) ω dt` along `p` satisfies

`d (K_p ω) + K_p (dω) = p₁^* ω - p₀^* ω`.

This is Cartan's formula for a moving map, `∂_t (p_t^* ω) = d (C_(p_t, V_t) ω) + C_(p_t, V_t) (dω)`,
integrated over `[0, 1]`. -/
theorem mextDeriv_familyHomotopyOperator_add_familyHomotopyOperator_mextDeriv {p : ℝ → M → N}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 2 (fun q : ℝ × M ↦ p q.1 q.2) (t, x))
    {ω : RoughForm I' N F (k + 1)} (hω : IsSmoothForm I' 1 ω) :
    mextDeriv (familyHomotopyOperator I I' p ω) + familyHomotopyOperator I I' p (mextDeriv ω) =
      mpullback I I' (p 1) ω - mpullback I I' (p 0) ω := by
  rw [← homotopyOperator_mpullback_eq_familyHomotopyOperator
      (mdifferentiableAt_of_contMDiffAt_two hp),
    ← homotopyOperator_mpullback_eq_familyHomotopyOperator
      (mdifferentiableAt_of_contMDiffAt_two hp)]
  exact mextDeriv_homotopyOperator_mpullback_add_homotopyOperator_mpullback_mextDeriv
    (contMDiff_cylinder hp) hω

/-- **The homotopy formula along a family for closed forms.** Let `p : ℝ → M → N` be a family of
maps between `C²` manifolds possibly with boundary or corners, jointly `C²` at every point of
`[0, 1] × M`. For a closed `C¹` form `ω` on `N` with values in a Banach space, the difference of
the pullbacks along the ends is exact: `d (K_p ω) = p₁^* ω - p₀^* ω`. -/
theorem mextDeriv_familyHomotopyOperator {p : ℝ → M → N}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 2 (fun q : ℝ × M ↦ p q.1 q.2) (t, x))
    {ω : RoughForm I' N F (k + 1)} (hω : IsSmoothForm I' 1 ω) (hclosed : mextDeriv ω = 0) :
    mextDeriv (familyHomotopyOperator I I' p ω) =
      mpullback I I' (p 1) ω - mpullback I I' (p 0) ω := by
  rw [← mextDeriv_familyHomotopyOperator_add_familyHomotopyOperator_mextDeriv hp hω, hclosed,
    familyHomotopyOperator_zero, add_zero]

/-- **The homotopy formula along a family in degree zero.** Let `p : ℝ → M → N` be a family of
maps between `C²` manifolds possibly with boundary or corners, jointly `C²` at every point of
`[0, 1] × M`. For a `C¹` function `θ` on `N`, viewed as a `0`-form with values in a Banach space,
`K_p (dθ) = p₁^* θ - p₀^* θ`: this is the fundamental theorem of calculus along the curves
`t ↦ p t x`. -/
theorem familyHomotopyOperator_mextDeriv_eq_sub {p : ℝ → M → N}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 2 (fun q : ℝ × M ↦ p q.1 q.2) (t, x))
    {θ : RoughForm I' N F 0} (hθ : IsSmoothForm I' 1 θ) :
    familyHomotopyOperator I I' p (mextDeriv θ) =
      mpullback I I' (p 1) θ - mpullback I I' (p 0) θ := by
  rw [← homotopyOperator_mpullback_eq_familyHomotopyOperator
    (mdifferentiableAt_of_contMDiffAt_two hp)]
  exact homotopyOperator_mpullback_mextDeriv_eq_sub (contMDiff_cylinder hp) hθ

end TauCeti
