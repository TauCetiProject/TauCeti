/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Multilinear.Product
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-!
# Evaluating a multilinear map on the wedge powers of a smooth form

Let `φ` be a smooth `m`-form on a manifold with values in a normed space `V` and `f` a continuous
`k`-linear map `V × ⋯ × V → W`. The form `f(φ ∧ ⋯ ∧ φ)` of degree `m * k`, whose value at a point is
`ContinuousMultilinearMap.multilinearWedgePow` of the value of `φ`, is smooth
(`TauCeti.SmoothForm.multilinearWedgePow`), as it is an iterated wedge along the evaluation pairings
`(V →L[ℝ] W) × V → W` (`TauCeti.SmoothForm.multilinearWedgePow_succ`).

By the Leibniz rule its exterior derivative is a sum of terms in which one factor `φ` is replaced by
`dφ`. We record the consequence used in Chern–Weil theory: at a point `x`, the derivative
`d(f(φ ∧ ⋯ ∧ φ))` vanishes on every family of vectors taken from a set on which `dφ` vanishes
(`TauCeti.SmoothForm.mextDerivₗ_multilinearWedgePow_apply_eq_zero`). For the curvature `φ` of a
principal connection `dφ` vanishes on horizontal vectors by the Bianchi identity. In particular
`f(φ ∧ ⋯ ∧ φ)` is closed when `φ` is.

## Main definitions

* `TauCeti.SmoothForm.multilinearWedgePow f φ`: the smooth form `f(φ ∧ ⋯ ∧ φ)`.

## Main results

* `TauCeti.SmoothForm.multilinearWedgePow_succ`: the recursion in the number of arguments of `f`.
* `TauCeti.SmoothForm.multilinearWedgePow_one`: `f(φ)` is a coefficient map for linear `f`.
* `TauCeti.SmoothForm.multilinearWedgePow_zero_right`: `f(0 ∧ ⋯ ∧ 0) = 0` in positive degree.
* `TauCeti.SmoothForm.wedgePow_eq_multilinearWedgePow`: the wedge powers of a real form are the
  case of the product map.
* `TauCeti.SmoothForm.multilinearWedgePow_pairFinAdd`,
  `TauCeti.SmoothForm.symmetrize_multilinearWedgePow_of_even`: multiplicativity in `f`, and
  independence of the order of the arguments of `f` for forms of even degree.
* `TauCeti.SmoothForm.mextDerivₗ_multilinearWedgePow_apply_eq_zero`: vanishing of the derivative on
  vectors on which `dφ` vanishes.
* `TauCeti.SmoothForm.IsClosed.multilinearWedgePow`: closed forms have closed wedge powers.
* `TauCeti.SmoothForm.multilinearWedgePow_mapCoeff`,
  `TauCeti.SmoothForm.mpullback_multilinearWedgePow`: naturality in the coefficients and pullback.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9 (characteristic forms `f(F ∧ ⋯ ∧ F)` of a curvature form).
-/

public section

noncomputable section

open scoped Manifold ContDiff

universe u w

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {k m : ℕ}

/-- The rough form `f(φ ∧ ⋯ ∧ φ)`. -/
private def roughPow (f : V [×k]→L[ℝ] W) (φ : RoughForm I M V m) : RoughForm I M W (m * k) :=
  fun x ↦ f.multilinearWedgePow (E := E) (φ x)

private theorem roughPow_zero (f : V [×0]→L[ℝ] W) (φ : RoughForm I M V m) :
    roughPow f φ = RoughForm.ofFunction I fun _ ↦ f 0 :=
  funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦
    (f.multilinearWedgePow_zero_apply (E := E) (φ x) v).trans
      (RoughForm.ofFunction_apply (I := I) (fun _ : M ↦ f 0) x v).symm

private theorem roughPow_succ (f : V [×(k + 1)]→L[ℝ] W) (φ : RoughForm I M V m) :
    roughPow f φ = (roughPow (k := k) f.curryRight φ).wedgeWith
      (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) φ :=
  funext fun x ↦ (f.multilinearWedgePow_succ (E := E) (φ x)).trans
    (RoughForm.wedgeWith_apply' (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
      (roughPow (k := k) f.curryRight φ) φ x).symm

private theorem mapCoeff_ulift_roughPow (f : V [×k]→L[ℝ] W) (φ : RoughForm I M V m) :
    RoughForm.mapCoeff (ContinuousLinearEquiv.ulift : ULift.{u} W ≃L[ℝ] W).toContinuousLinearMap
      (roughPow ((ContinuousLinearEquiv.ulift : ULift.{u} W ≃L[ℝ] W).symm.toContinuousLinearMap
        |>.compContinuousMultilinearMap f) φ) = roughPow f φ := by
  funext x
  ext v
  rw [RoughForm.mapCoeff_apply]
  exact congrArg (fun η : E [⋀^Fin (m * k)]→L[ℝ] ULift.{u} W ↦ (η v).down)
    (ContinuousMultilinearMap.multilinearWedgePow_compContinuousMultilinearMap (E := E)
      (ContinuousLinearEquiv.ulift : ULift.{u} W ≃L[ℝ] W).symm.toContinuousLinearMap f (φ x))

variable [IsManifold I 1 M]

/-- Smoothness of `f(φ ∧ ⋯ ∧ φ)` for coefficients `W` in a universe closed under `V →L[ℝ] ·`, so
that the induction may pass from `W` to `V →L[ℝ] W`. -/
private theorem isSmoothForm_roughPow_aux {φ : RoughForm I M V m} (hφ : IsSmoothForm I ∞ φ) :
    ∀ (k : ℕ) {W : Type (max u w)} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V [×k]→L[ℝ] W),
      IsSmoothForm I ∞ (roughPow f φ)
  | 0, _, _, _, f => roughPow_zero f φ ▸ isSmoothForm_ofFunction_iff.2 contMDiff_const
  | k + 1, _, _, _, f => roughPow_succ f φ ▸
      (isSmoothForm_roughPow_aux hφ k f.curryRight).wedgeWith _ hφ

private theorem isSmoothForm_roughPow {φ : RoughForm I M V m} (hφ : IsSmoothForm I ∞ φ)
    (f : V [×k]→L[ℝ] W) : IsSmoothForm I ∞ (roughPow f φ) :=
  mapCoeff_ulift_roughPow f φ ▸ (isSmoothForm_roughPow_aux.{u, w} hφ k _).mapCoeff _

namespace SmoothForm

/-- **The value `f(φ ∧ ⋯ ∧ φ)` of a continuous `k`-linear map on the wedge power of a smooth
form.** For a smooth `V`-valued form `φ` of degree `m` it is a smooth form of degree `m * k`, given
at each point by `ContinuousMultilinearMap.multilinearWedgePow`. -/
def multilinearWedgePow (f : V [×k]→L[ℝ] W) (φ : SmoothForm I M V m) : SmoothForm I M W (m * k) :=
  ⟨roughPow f φ.val, (isSmoothForm_roughPow φ.isSmoothForm f).mem_smoothBundleForms⟩

/-- At a point, `f(φ ∧ ⋯ ∧ φ)` is `f` evaluated on the wedge power of the value of `φ`. -/
@[simp]
theorem multilinearWedgePow_apply (f : V [×k]→L[ℝ] W) (φ : SmoothForm I M V m) (x : M) :
    (multilinearWedgePow f φ).val x = f.multilinearWedgePow (E := E) (φ.val x) := (rfl)

/-- For `k = 0`, the form `f(φ ∧ ⋯ ∧ φ)` is the constant function `f`. -/
theorem multilinearWedgePow_zero (f : V [×0]→L[ℝ] W) (φ : SmoothForm I M V m) :
    (multilinearWedgePow f φ).val = RoughForm.ofFunction I fun _ ↦ f 0 := roughPow_zero f φ.val

/-- `f(φ ∧ ⋯ ∧ φ)` is additive in the multilinear map `f`. -/
@[simp]
theorem add_multilinearWedgePow (f f' : V [×k]→L[ℝ] W) (φ : SmoothForm I M V m) :
    multilinearWedgePow (f + f') φ = multilinearWedgePow f φ + multilinearWedgePow f' φ :=
  Subtype.ext <| funext fun x ↦ f.add_multilinearWedgePow (E := E) f' (φ.val x)

/-- `f(φ ∧ ⋯ ∧ φ)` is homogeneous in the multilinear map `f`. -/
@[simp]
theorem smul_multilinearWedgePow (c : ℝ) (f : V [×k]→L[ℝ] W) (φ : SmoothForm I M V m) :
    multilinearWedgePow (c • f) φ = c • multilinearWedgePow f φ :=
  Subtype.ext <| funext fun x ↦ f.smul_multilinearWedgePow (E := E) c (φ.val x)

/-- **Recursion for `f(φ ∧ ⋯ ∧ φ)`**: it is the wedge of the form obtained from `f` curried in its
last argument with `φ`, along the evaluation pairing. -/
theorem multilinearWedgePow_succ (f : V [×(k + 1)]→L[ℝ] W) (φ : SmoothForm I M V m) :
    multilinearWedgePow f φ = SmoothForm.wedgeWith (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
      (multilinearWedgePow (k := k) f.curryRight φ) φ :=
  Subtype.ext <| (roughPow_succ f φ.val).trans
    (coe_wedgeWith (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
      (multilinearWedgePow (k := k) f.curryRight φ) φ).symm

/-- **Degree one.** If `f` has one argument and is given by a linear map `L`, `f(X) = L X`, then the
form `f(φ)` of degree `m * 1` is the coefficient map `L` applied to `φ`. -/
theorem multilinearWedgePow_one {f : V [×1]→L[ℝ] W} {L : V →L[ℝ] W} (hf : ∀ v, f v = L (v 0))
    (φ : SmoothForm I M V m) :
    multilinearWedgePow f φ = LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M W q)
      (mul_one m).symm (mapCoeff L φ) := by
  refine SmoothBundleForm.ext fun x v ↦ ?_
  rw [multilinearWedgePow_apply, cast_apply, coe_mapCoeff, RoughForm.mapCoeff_apply]
  -- The tangent space of `M` at `x` is the model space `E` only by definition, so the lemma about
  -- forms on `E` is applied as a term.
  exact (f.multilinearWedgePow_one_apply (E := E) (φ.val x) v).trans (hf _)

/-- For `k ≠ 0`, the form `f(φ ∧ ⋯ ∧ φ)` vanishes for `φ = 0`. -/
@[simp]
theorem multilinearWedgePow_zero_right (hk : k ≠ 0) (f : V [×k]→L[ℝ] W) :
    multilinearWedgePow f (0 : SmoothForm I M V m) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [multilinearWedgePow_succ, map_zero]

/-- The wedge power of a smooth real form is the case of the product map
`(a₁, …, a_k) ↦ a₁ ⋯ a_k`. -/
theorem wedgePow_eq_multilinearWedgePow (φ : SmoothForm I M ℝ m) (k : ℕ) :
    φ.wedgePow k = multilinearWedgePow (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ) φ :=
  Subtype.ext <| funext fun x ↦ (φ.wedgePow_apply k x).trans
    (ContinuousAlternatingMap.wedgePow_eq_multilinearWedgePow (E := E) (φ.val x) k)

/-- A coefficient map `L` applied to `φ` moves onto the arguments of `f`. -/
theorem multilinearWedgePow_mapCoeff (f : V [×k]→L[ℝ] W) (L : V' →L[ℝ] V)
    (φ : SmoothForm I M V' m) :
    multilinearWedgePow f (mapCoeff L φ) =
      multilinearWedgePow (f.compContinuousLinearMap fun _ ↦ L) φ :=
  Subtype.ext <| funext fun x ↦ by
    have h : (mapCoeff L φ).val x = L.compContinuousAlternatingMap (φ.val x) := by
      ext v
      rw [coe_mapCoeff, RoughForm.mapCoeff_apply,
        ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
    rw [multilinearWedgePow_apply, multilinearWedgePow_apply, h]
    exact f.multilinearWedgePow_compContinuousAlternatingMap (E := E) L (φ.val x)

/-- A coefficient map `L` applied to `f(φ ∧ ⋯ ∧ φ)` moves onto the values of `f`:
`L(f(φ ∧ ⋯ ∧ φ)) = (L ∘ f)(φ ∧ ⋯ ∧ φ)`. -/
theorem mapCoeff_multilinearWedgePow {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (L : W →L[ℝ] W') (f : V [×k]→L[ℝ] W) (φ : SmoothForm I M V m) :
    mapCoeff L (multilinearWedgePow f φ) =
      multilinearWedgePow (L.compContinuousMultilinearMap f) φ :=
  Subtype.ext <| funext fun x ↦ by
    rw [mapCoeff_val_apply, multilinearWedgePow_apply, multilinearWedgePow_apply]
    exact (ContinuousMultilinearMap.multilinearWedgePow_compContinuousMultilinearMap (E := E) L f
      (φ.val x)).symm

/-- **Multiplicativity of the powers `f(φ ∧ ⋯ ∧ φ)`**: for the pairing `h(x, y) = μ(f(x), g(y))` of
`f` and `g`, the form `h(φ ∧ ⋯ ∧ φ)` is the wedge of `f(φ ∧ ⋯ ∧ φ)` and `g(φ ∧ ⋯ ∧ φ)` paired by
`μ`, with its degree `m * k + m * l` transported to `m * (k + l)`. -/
theorem multilinearWedgePow_pairFinAdd {l : ℕ} {W₁ W₂ W₃ : Type*} [NormedAddCommGroup W₁]
    [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup W₃]
    [NormedSpace ℝ W₃] (μ : W₁ →L[ℝ] W₂ →L[ℝ] W₃) (f : V [×k]→L[ℝ] W₁) (g : V [×l]→L[ℝ] W₂)
    (φ : SmoothForm I M V m) :
    multilinearWedgePow (f.pairFinAdd μ g) φ =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M W₃ q) (Nat.mul_add m k l).symm
        (wedgeWith μ (multilinearWedgePow f φ) (multilinearWedgePow g φ)) :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [cast_apply, coe_wedgeWith, RoughForm.wedgeWith_apply', multilinearWedgePow_apply,
      multilinearWedgePow_apply, multilinearWedgePow_apply]
    -- Transporting the arguments along `Nat.mul_add` and back does nothing.
    exact (ContinuousMultilinearMap.pairedWedge_multilinearWedgePow_apply (E := E) μ f g
      (φ.val x) (v ∘ Fin.cast (Nat.mul_add m k l).symm)).symm

/-- For a form `φ` of even degree, `f(φ ∧ ⋯ ∧ φ)` depends only on the symmetrization of `f`. -/
theorem symmetrize_multilinearWedgePow_of_even (hm : Even m) (f : V [×k]→L[ℝ] W)
    (φ : SmoothForm I M V m) :
    multilinearWedgePow (ContinuousMultilinearMap.symmetrize ℝ (Fin k) V W f) φ =
      multilinearWedgePow f φ :=
  Subtype.ext <| funext fun x ↦ by
    rw [multilinearWedgePow_apply, multilinearWedgePow_apply]
    exact ContinuousMultilinearMap.symmetrize_multilinearWedgePow_of_even (E := E) hm f (φ.val x)

/-- Pullback of forms commutes with `φ ↦ f(φ ∧ ⋯ ∧ φ)`. -/
@[simp]
theorem mpullback_multilinearWedgePow [IsManifold I' 1 M'] (f : V [×k]→L[ℝ] W) (g : M → M')
    (hg : ContMDiff I I' ∞ g) (φ : SmoothForm I' M' V m) :
    mpullback g hg (multilinearWedgePow f φ) = multilinearWedgePow f (mpullback g hg φ) :=
  Subtype.ext <| funext fun x ↦ by
    ext v
    rw [mpullback_apply, multilinearWedgePow_apply, multilinearWedgePow_apply]
    refine (congrArg (· v) (f.compContinuousLinearMap_multilinearWedgePow
      (E := E') (E' := E) (φ.val (g x)) (mfderiv I I' g x))).trans ?_
    congr 2
    ext w
    exact (mpullback_apply g hg φ x w).symm

variable [IsManifold I 2 M]

private theorem mextDerivₗ_multilinearWedgePow_apply_eq_zero_aux {φ : SmoothForm I M V m} {x : M}
    {S : Set (TangentSpace I x)} (hφ : ∀ v : Fin (m + 1) → TangentSpace I x, (∀ i, v i ∈ S) →
      (mextDerivₗ I m φ).val x v = 0) :
    ∀ (k : ℕ) {W : Type (max u w)} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V [×k]→L[ℝ] W)
      {v : Fin (m * k + 1) → TangentSpace I x}, (∀ i, v i ∈ S) →
        (mextDerivₗ I (m * k) (multilinearWedgePow f φ)).val x v = 0
  | 0, _, _, _, f, v, _ => by
    rw [mextDerivₗ_apply, multilinearWedgePow_zero]
    refine (congrArg (· v) (mextDeriv_ofFunction (I := I) (fun _ : M ↦ f 0) x)).trans ?_
    simp [mvfderiv_const]
  | k + 1, _, _, _, f, v, hv => by
    rw [multilinearWedgePow_succ]
    refine (congrArg (fun η : SmoothForm I M _ (m * k + m + 1) ↦ η.val x v)
      (mextDerivₗ_wedgeWith (ContinuousLinearMap.id ℝ (V →L[ℝ] _))
        (multilinearWedgePow (k := k) f.curryRight φ) φ)).trans ?_
    simp only [Submodule.coe_add, Pi.add_apply, _root_.add_apply, Submodule.coe_smul,
      Pi.smul_apply, _root_.smul_apply, cast_apply, wedgeWith_apply]
    -- Each of the two Leibniz terms is a sum of terms with a factor `d(f'(φ ∧ ⋯ ∧ φ))` or `dφ`.
    have h₁ : ∑ σ : Equiv.Perm (Fin (m * k + 1 + m)), Equiv.Perm.sign σ •
        (ContinuousLinearMap.id ℝ (V →L[ℝ] _))
          ((mextDerivₗ I (m * k) (multilinearWedgePow (k := k) f.curryRight φ)).val x
            fun i ↦ (v ∘ Fin.cast (by ring)) (σ (Fin.castAdd m i)))
          (φ.val x fun j ↦ (v ∘ Fin.cast (by ring)) (σ (Fin.natAdd (m * k + 1) j))) = 0 :=
      Finset.sum_eq_zero fun σ _ ↦ by
        rw [mextDerivₗ_multilinearWedgePow_apply_eq_zero_aux hφ k f.curryRight
          (v := fun i ↦ (v ∘ Fin.cast _) (σ (Fin.castAdd m i))) fun i ↦ hv _, map_zero,
          zero_apply, smul_zero]
    have h₂ : ∑ σ : Equiv.Perm (Fin (m * k + (m + 1))), Equiv.Perm.sign σ •
        (ContinuousLinearMap.id ℝ (V →L[ℝ] _))
          ((multilinearWedgePow (k := k) f.curryRight φ).val x
            fun i ↦ (v ∘ Fin.cast (by ring)) (σ (Fin.castAdd (m + 1) i)))
          ((mextDerivₗ I m φ).val x fun j ↦ (v ∘ Fin.cast (by ring)) (σ (Fin.natAdd (m * k) j))) =
        0 :=
      Finset.sum_eq_zero fun σ _ ↦ by
        rw [hφ (fun j ↦ (v ∘ Fin.cast _) (σ (Fin.natAdd (m * k) j))) fun i ↦ hv _, map_zero,
          smul_zero]
    rw [h₁, h₂]
    simp only [smul_zero, add_zero]

/-- **The derivative of `f(φ ∧ ⋯ ∧ φ)` vanishes where `dφ` does.** If, at a point `x`, the
derivative `dφ` vanishes on every family of tangent vectors in a set `S`, then so does
`d(f(φ ∧ ⋯ ∧ φ))`: by the Leibniz rule it is a sum of terms with a factor `dφ`. -/
theorem mextDerivₗ_multilinearWedgePow_apply_eq_zero (f : V [×k]→L[ℝ] W)
    {φ : SmoothForm I M V m} {x : M} {S : Set (TangentSpace I x)}
    (hφ : ∀ v : Fin (m + 1) → TangentSpace I x, (∀ i, v i ∈ S) →
      (mextDerivₗ I m φ).val x v = 0)
    {v : Fin (m * k + 1) → TangentSpace I x} (hv : ∀ i, v i ∈ S) :
    (mextDerivₗ I (m * k) (multilinearWedgePow f φ)).val x v = 0 := by
  have h : multilinearWedgePow f φ = mapCoeff
      (ContinuousLinearEquiv.ulift : ULift.{u} W ≃L[ℝ] W).toContinuousLinearMap
      (multilinearWedgePow ((ContinuousLinearEquiv.ulift : ULift.{u} W ≃L[ℝ] W).symm
        |>.toContinuousLinearMap.compContinuousMultilinearMap f) φ) :=
    Subtype.ext <| (mapCoeff_ulift_roughPow f φ.val).symm.trans (coe_mapCoeff
      (ContinuousLinearEquiv.ulift : ULift.{u} W ≃L[ℝ] W).toContinuousLinearMap
      (multilinearWedgePow ((ContinuousLinearEquiv.ulift : ULift.{u} W ≃L[ℝ] W).symm
        |>.toContinuousLinearMap.compContinuousMultilinearMap f) φ)).symm
  rw [h, mextDerivₗ_mapCoeff, coe_mapCoeff, RoughForm.mapCoeff_apply,
    mextDerivₗ_multilinearWedgePow_apply_eq_zero_aux.{u, w} hφ k _ hv, map_zero]

/-- **Wedge powers of a closed form are closed**: if `dφ = 0`, then `d(f(φ ∧ ⋯ ∧ φ)) = 0`. -/
theorem IsClosed.multilinearWedgePow {φ : SmoothForm I M V m} (hφ : φ.IsClosed)
    (f : V [×k]→L[ℝ] W) : (SmoothForm.multilinearWedgePow f φ).IsClosed := by
  rw [isClosed_iff_mextDerivₗ_eq_zero] at hφ ⊢
  refine SmoothBundleForm.ext fun x v ↦ ?_
  exact mextDerivₗ_multilinearWedgePow_apply_eq_zero f (S := Set.univ)
    (fun v _ ↦ by rw [hφ, ZeroMemClass.coe_zero, Pi.zero_apply, zero_apply]) fun _ ↦ Set.mem_univ _

end SmoothForm

end TauCeti
