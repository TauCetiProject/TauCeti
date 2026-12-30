/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Superform.Basic
public import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
public import TauCeti.LinearAlgebra.Basis.Fin
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# The integral of a superform

Let `E` be a real vector space with a basis `b` of `r` elements, and `x₁, …, x_r` the coordinates
of `b`. A superform of top bidegree `(r, r)` is `f d'x₁ ∧ d''x₁ ∧ ⋯ ∧ d'x_r ∧ d''x_r` for a function
`f`, and its integral is `∫ f dx`. The coefficient `f` is the value of the superform on the
*interleaved basis* `(b₁, 0), (0, b₁), …, (b_r, 0), (0, b_r)` of `E × E`
(`Module.Basis.interleave`), and `dx` is the Haar measure of `b`. This is the normalization of
Chambert-Loir–Ducros and Gubler; the one of Lagerberg, who takes the coefficient of
`d'x₁ ∧ ⋯ ∧ d'x_r ∧ d''x₁ ∧ ⋯ ∧ d''x_r`, differs from it by the sign `(-1) ^ (r (r - 1) / 2)`.

Under a linear change of coordinates `A` the coefficient of a superform is multiplied by `(det A)²`,
and not by `det A` as for a differential form. So no orientation of `E` is needed: the integral
satisfies `∫ f^* α = |det f| ∫ α`, and it depends on the basis only through the absolute value of
the determinant, that is through the Haar measure of the basis.

## Main definitions

* `Module.Basis.superformIntegral`: the integral of a superform of degree `r * 2` on a space with a
  basis of `r` elements.

## Main results

* `Module.Basis.superformIntegral_smul_continuousDet`: the integral of
  `f d'x₁ ∧ d''x₁ ∧ ⋯ ∧ d'x_r ∧ d''x_r` is `∫ f dx`.
* `Module.Basis.superformIntegral_add`, `Module.Basis.superformIntegral_smul`: linearity in the
  superform. The coefficient of a continuous superform with compact support is integrable
  (`Module.Basis.integrable_apply_interleave`).
* `Module.Basis.superformIntegral_superformPullback`: the change of variables along an affine map.
* `Module.Basis.superformIntegral_eq_abs_det_smul`: the dependence on the basis.
* `Module.Basis.superformIntegral_extDerivAlong`: Stokes' theorem, `∫ d'β = 0` and `∫ d''β = 0` for
  a `C¹` superform `β` with compact support.
* `Module.Basis.superformIntegral_pairedWedge_extDerivAlong`: integration by parts for `d'` and
  `d''`, for a `C¹` superform with compact support and one that is `C¹` near this support.

## References

* W. Gubler, *Forms and currents on the analytification of an algebraic variety (after
  Chambert-Loir and Ducros)*, in: Nonarchimedean and Tropical Geometry, Springer, 2016, 2.4.
* A. Lagerberg, *Super currents and tropical geometry*, Math. Z. 270 (2012), Definition 1.6.
* A. Mihatsch, *δ-forms on Lubin–Tate space*, arXiv:2112.10018, §2.
-/

public section

noncomputable section

open ContinuousAlternatingMap MeasureTheory TauCeti

namespace Module.Basis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {r n : ℕ}

/-- The coefficient of the pullback of a superform of top degree along an affine map `f` is the
square of the determinant of `f` times the coefficient of the superform. -/
theorem superformPullback_apply_interleave (b : Basis (Fin r) ℝ E) (h : r * 2 = n)
    (f : E →ᴬ[ℝ] E) (α : E → (E × E) [⋀^Fin n]→L[ℝ] F) (x : E) :
    f.superformPullback α x (b.interleave h) =
      (f.contLinear : E →ₗ[ℝ] E).det ^ 2 • α (f x) (b.interleave h) := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  rw [f.superformPullback_def, compContinuousLinearMap_eq_det_smul (b.interleave h), smul_apply,
    ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap, sq]

variable [MeasurableSpace E] [BorelSpace E]

/-- The integral of a superform of degree `n = r * 2` on a space with a basis `b` of `r` elements:
the integral, for the Haar measure of `b`, of the coefficient of
`d'x₁ ∧ d''x₁ ∧ ⋯ ∧ d'x_r ∧ d''x_r`, where `x₁, …, x_r` are the coordinates of `b`. -/
def superformIntegral (b : Basis (Fin r) ℝ E) (h : r * 2 = n)
    (α : E → (E × E) [⋀^Fin n]→L[ℝ] F) : F :=
  ∫ x, α x (b.interleave h) ∂b.addHaar

variable (b : Basis (Fin r) ℝ E) (h : r * 2 = n)

theorem superformIntegral_def (α : E → (E × E) [⋀^Fin n]→L[ℝ] F) :
    b.superformIntegral h α = ∫ x, α x (b.interleave h) ∂b.addHaar :=
  (rfl)

/-- The coefficient of a continuous superform of top degree with compact support is integrable. -/
theorem integrable_apply_interleave {α : E → (E × E) [⋀^Fin n]→L[ℝ] F} (hα : Continuous α)
    (hc : HasCompactSupport α) : Integrable (fun x ↦ α x (b.interleave h)) b.addHaar :=
  (hα.eval_const _).integrable_of_hasCompactSupport (hc.mono fun x hx h0 ↦ hx (by simp [h0]))

@[simp]
theorem superformIntegral_zero :
    b.superformIntegral h (0 : E → (E × E) [⋀^Fin n]→L[ℝ] F) = 0 := by
  simp [superformIntegral_def]

@[simp]
theorem superformIntegral_smul (c : ℝ) (α : E → (E × E) [⋀^Fin n]→L[ℝ] F) :
    b.superformIntegral h (c • α) = c • b.superformIntegral h α := by
  simp [superformIntegral_def, integral_smul]

/-- The integral is additive on superforms with integrable coefficients, for instance on continuous
superforms with compact support (`Module.Basis.integrable_apply_interleave`). -/
theorem superformIntegral_add {α β : E → (E × E) [⋀^Fin n]→L[ℝ] F}
    (hα : Integrable (fun x ↦ α x (b.interleave h)) b.addHaar)
    (hβ : Integrable (fun x ↦ β x (b.interleave h)) b.addHaar) :
    b.superformIntegral h (α + β) = b.superformIntegral h α + b.superformIntegral h β := by
  simpa [superformIntegral_def] using integral_add hα hβ

/-- **The normalization of the integral.** The determinant form of the interleaved basis is
`d'x₁ ∧ d''x₁ ∧ ⋯ ∧ d'x_r ∧ d''x_r`, and the integral of its product with a function `f` is the
integral of `f`. -/
theorem superformIntegral_smul_continuousDet (f : E → ℝ) :
    b.superformIntegral h (fun x ↦ f x • (b.interleave h).continuousDet) =
      ∫ x, f x ∂b.addHaar := by
  simp [superformIntegral_def, det_self]

/-- **Change of variables for superforms.** The integral of the pullback of a superform along an
affine map `f` is `|det f|` times the integral of the superform. The map need not be invertible: if
`det f = 0`, then both sides vanish. -/
theorem superformIntegral_superformPullback (f : E →ᴬ[ℝ] E) (α : E → (E × E) [⋀^Fin n]→L[ℝ] F) :
    b.superformIntegral h (f.superformPullback α) =
      |(f.contLinear : E →ₗ[ℝ] E).det| • b.superformIntegral h α := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  simp only [superformIntegral_def, superformPullback_apply_interleave]
  rcases eq_or_ne (f.contLinear : E →ₗ[ℝ] E).det 0 with h0 | h0
  · rw [h0]
    simp
  have hbij : Function.Bijective f := by
    have := (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 h0.isUnit)
    exact (f : E →ᵃ[ℝ] E).linear_bijective_iff.1 this
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul b.addHaar MeasurableSet.univ
    (fun x _ ↦ f.hasFDerivAt.hasFDerivWithinAt) hbij.injective.injOn fun x ↦ α x (b.interleave h)
  rw [Set.image_univ_of_surjective hbij.surjective] at hcv
  simp only [Measure.restrict_univ] at hcv
  rw [hcv, integral_smul, integral_smul, smul_smul, ← ContinuousLinearMap.det, ← sq, sq_abs]

/-- The integral of a superform depends on the basis only through its Haar measure: for another
basis `b'` it is multiplied by the absolute value of the determinant of `b'` in the basis `b`. -/
theorem superformIntegral_eq_abs_det_smul (b' : Basis (Fin r) ℝ E)
    (α : E → (E × E) [⋀^Fin n]→L[ℝ] F) :
    b'.superformIntegral h α = |b.det b'| • b.superformIntegral h α := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let e : E ≃ₗ[ℝ] E := b.equiv b' (Equiv.refl _)
  have he : b.map e = b' := by simp [e]
  have hdet : (e : E →ₗ[ℝ] E).det = b.det b' := by simpa only [e] using det_basis b' b
  have hcoeff (φ : (E × E) [⋀^Fin n]→L[ℝ] F) :
      φ (b'.interleave h) = b.det b' ^ 2 • φ (b.interleave h) := by
    -- The interleaved basis of `b'` is the image of that of `b` under `e × e`.
    have key := b.superformPullback_apply_interleave h
      (e.toContinuousLinearEquiv : E →L[ℝ] E).toContinuousAffineMap (fun _ ↦ φ) 0
    rw [← hdet, ← he, interleave_map, coe_map]
    simpa [Function.comp_def, Prod.map] using key
  have hne : b.det b' ≠ 0 := (b.isUnit_det b').ne_zero
  simp only [superformIntegral_def, hcoeff]
  rw [integral_smul, addHaar_eq_smul_of_basis b b', integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_smul, abs_inv, ← sq_abs]
  congr 1
  field_simp

/-- **Stokes' theorem for superforms.** The integral of the exterior derivative along any linear map
`P : E × E → E`, in particular of `d'β` and of `d''β`, vanishes for a `C¹` superform `β` with
compact support. -/
theorem superformIntegral_extDerivAlong {m : ℕ} (h : r * 2 = m + 1) (P : E × E →L[ℝ] E)
    {β : E → (E × E) [⋀^Fin m]→L[ℝ] F} (hβ : ContDiff ℝ 1 β) (hc : HasCompactSupport β) :
    b.superformIntegral h (P.extDerivAlong β) = 0 :=
  P.integral_extDerivAlong_eq_zero hβ hc _

/-- **Integration by parts for superforms.** Let `D` be the exterior derivative along a linear map
`P : E × E → E`, for instance `d'` or `d''`. If `ψ` is a `C¹` superform with compact support and `φ`
is a superform of degree `k` that is `C¹` at every point of the support of `ψ`, then
`∫ φ ∧ Dψ = (-1) ^ (k + 1) ∫ Dφ ∧ ψ`. -/
theorem superformIntegral_pairedWedge_extDerivAlong {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {k l : ℕ}
    (h : r * 2 = k + (l + 1)) (P : E × E →L[ℝ] E)
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F) {φ : E → (E × E) [⋀^Fin k]→L[ℝ] F₁}
    {ψ : E → (E × E) [⋀^Fin l]→L[ℝ] F₂} (hφ : ∀ x ∈ tsupport ψ, ContDiffAt ℝ 1 φ x)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    b.superformIntegral h (fun x ↦ pairedWedge B B.continuous₂ (φ x) (P.extDerivAlong ψ x)) =
      (-1 : ℝ) ^ (k + 1) •
        b.superformIntegral (by omega)
          fun x ↦ pairedWedge B B.continuous₂ (P.extDerivAlong φ x) (ψ x) := by
  simpa [superformIntegral_def] using P.integral_pairedWedge_extDerivAlong (μ := b.addHaar)
    B hφ hψ hc (b.interleave (show r * 2 = k + l + 1 by omega))

end Module.Basis
