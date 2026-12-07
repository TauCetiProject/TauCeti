/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.Complex.Sqrt
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Mul

import Mathlib.Tactic.Linarith

/-!
# Square roots of positive parts of self-adjoint operators

For every self-adjoint `A`, `A.sqrtPosPart` has the full finite-first-moment domain of
`max(t, 0)` against the vector's diagonal spectral measure and nonnegative diagonal forms.
For positive self-adjoint `A`, its adjoint product equals `A`, and it is the unique positive
self-adjoint operator with that adjoint product. Its norm on every original-domain vector
is the original quadratic form. Domain membership, matrix elements and the spectral norm
formula are available independently of positivity of `A`.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*,
  Graduate Texts in Mathematics 265, Springer (2012), §§4.3.2–4.3.3,
  pp. 75–83 (unbounded spectral integrals), and §5.3, pp. 91–98.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TauCeti
open scoped ENNReal

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The full spectral square root of the positive part of a self-adjoint operator. -/
def sqrtPosPart (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : H →ₗ.[ℂ] H :=
  (A.spectralPVM hA).spectralIntegral sqrtSymbol measurable_sqrtSymbol

/-- The positive-part square root is its canonical square-root spectral integral. -/
theorem _root_.IsSelfAdjoint.sqrtPosPart_eq_spectralIntegral {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) :
    A.sqrtPosPart hA =
      (A.spectralPVM hA).spectralIntegral sqrtSymbol measurable_sqrtSymbol := (rfl)

private theorem sqrtPosPart_mem_spectralIntegral_domain {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : (A.sqrtPosPart hA).domain) :
    (x : H) ∈ ((A.spectralPVM hA).spectralIntegral sqrtSymbol measurable_sqrtSymbol).domain := by
  rw [← hA.sqrtPosPart_eq_spectralIntegral]
  exact x.property

private theorem sqrtPosPart_apply_eq_spectralIntegral_apply {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : (A.sqrtPosPart hA).domain) :
    A.sqrtPosPart hA x = (A.spectralPVM hA).spectralIntegral sqrtSymbol measurable_sqrtSymbol
      ⟨x, sqrtPosPart_mem_spectralIntegral_domain hA x⟩ :=
  LinearPMap.congr_fun hA.sqrtPosPart_eq_spectralIntegral x.property
    (sqrtPosPart_mem_spectralIntegral_domain hA x)

/-- The positive-part square root is self-adjoint for every self-adjoint operator. -/
theorem _root_.IsSelfAdjoint.isSelfAdjoint_sqrtPosPart {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (A.sqrtPosPart hA) := by
  rw [hA.sqrtPosPart_eq_spectralIntegral]
  simpa only [← sqrtSymbol_apply] using
    (A.spectralPVM hA).isSelfAdjoint_spectralIntegral_ofReal measurable_sqrt_max

/-- Matrix elements are the square-root symbol's polarized spectral integral. -/
theorem _root_.IsSelfAdjoint.inner_sqrtPosPart_apply {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : (A.sqrtPosPart hA).domain) (y : H) :
    inner ℂ y (A.sqrtPosPart hA x) =
      ∫ᵛ t, sqrtSymbol t ∂[ContinuousLinearMap.mul ℝ ℂ;
        (A.spectralPVM hA).polarizedComplexMeasure y x] := by
  rw [sqrtPosPart_apply_eq_spectralIntegral_apply hA x]
  exact (A.spectralPVM hA).inner_spectralIntegral_apply measurable_sqrtSymbol
    ⟨x, sqrtPosPart_mem_spectralIntegral_domain hA x⟩ y

/-- Nonnegative diagonal forms do not require positivity of the original operator. -/
theorem _root_.IsSelfAdjoint.re_inner_sqrtPosPart_apply_nonneg {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : (A.sqrtPosPart hA).domain) :
    0 ≤ (inner ℂ (A.sqrtPosPart hA x) (x : H)).re := by
  rw [hA.isSelfAdjoint_sqrtPosPart.isFormalAdjoint x x,
    sqrtPosPart_apply_eq_spectralIntegral_apply hA x]
  have hx : (x : H) ∈ ((A.spectralPVM hA).spectralIntegral
      (fun t ↦ (Real.sqrt (max t 0) : ℂ))
      (Complex.continuous_ofReal.measurable.comp measurable_sqrt_max)).domain := by
    simpa only [← sqrtSymbol_apply] using sqrtPosPart_mem_spectralIntegral_domain hA x
  have he := (A.spectralPVM hA).spectralIntegral_congr_ae
    (Complex.continuous_ofReal.measurable.comp measurable_sqrt_max) measurable_sqrtSymbol
    (Eventually.of_forall fun t ↦ (sqrtSymbol_apply t).symm)
  have hv := LinearPMap.congr_fun he hx (sqrtPosPart_mem_spectralIntegral_domain hA x)
  rw [← hv]
  exact (A.spectralPVM hA).re_inner_spectralIntegral_ofReal_nonneg measurable_sqrt_max ⟨x, hx⟩
    (Eventually.of_forall fun t ↦ Real.sqrt_nonneg _)

/-- The full adjoint product equals the original positive self-adjoint operator. -/
@[simp]
theorem _root_.IsSelfAdjoint.adjointComp_sqrtPosPart {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re) :
    (A.sqrtPosPart hA).adjointComp = A := by
  let P := A.spectralPVM hA
  have hsq := P.adjointComp_spectralIntegral_ofReal measurable_sqrt_max
  have hae : (fun t : ℝ ↦ ((Real.sqrt (max t 0) ^ 2 : ℝ) : ℂ)) =ᶠ[P.ae]
      (fun t : ℝ ↦ (t : ℂ)) := by
    filter_upwards [(hA.spectralPVM_ae_le_iff 0).2 (by simpa only [zero_mul] using hpos)] with t ht
    rw [Real.sq_sqrt (le_max_right t 0), max_eq_left ht]
  rw [hA.sqrtPosPart_eq_spectralIntegral]
  simpa only [← sqrtSymbol_apply] using
    hsq.trans ((P.spectralIntegral_congr_ae _ _ hae).trans
    hA.spectralIntegral_ofReal_spectralPVM)

/-- Domain membership is finiteness of the first moment of the positive part `max(t, 0)`
against the original vector's diagonal measure, without original second-moment admission. -/
theorem _root_.IsSelfAdjoint.mem_sqrtPosPart_domain_iff {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : H) :
    x ∈ (A.sqrtPosPart hA).domain ↔
      (∫⁻ t, ENNReal.ofReal (max t 0) ∂(A.spectralPVM hA).diag x) < ∞ := by
  rw [hA.sqrtPosPart_eq_spectralIntegral, ProjValMeasure.mem_spectralIntegral_domain_iff]
  simp only [enorm_sqrtSymbol_sq]

/-- The original second-moment domain is contained in the positive-part first-moment domain,
without assuming positivity of the original self-adjoint operator. -/
theorem _root_.IsSelfAdjoint.domain_le_sqrtPosPart_domain {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) : A.domain ≤ (A.sqrtPosPart hA).domain := by
  let P := A.spectralPVM hA
  have hd := P.spectralIntegral_domain_le_of_ae_norm_sq_le
    Complex.continuous_ofReal.measurable measurable_sqrtSymbol (a := 1) (b := 1)
    (Eventually.of_forall fun t ↦ by
      rw [norm_sqrtSymbol_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht]
        exact le_trans (sq_nonneg t) (by linarith)
      · rw [max_eq_left ht]
        nlinarith [sq_nonneg (t - 1 / 2)])
  rw [hA.sqrtPosPart_eq_spectralIntegral]
  intro x hx
  apply hd
  rwa [hA.spectralIntegral_ofReal_spectralPVM]

/-- The squared root norm is the finite real value of the first moment of `max(t, 0)`
against the original vector's diagonal measure. -/
theorem _root_.IsSelfAdjoint.norm_sq_sqrtPosPart_apply {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : (A.sqrtPosPart hA).domain) :
    ‖A.sqrtPosPart hA x‖ ^ 2 =
      (∫⁻ t, ENNReal.ofReal (max t 0) ∂(A.spectralPVM hA).diag x).toReal := by
  rw [sqrtPosPart_apply_eq_spectralIntegral_apply hA x]
  have hi : Integrable (fun t : ℝ ↦ max t 0) ((A.spectralPVM hA).diag x) := by
    simpa only [norm_sqrtSymbol_sq] using
      ((A.spectralPVM hA).mem_spectralIntegral_domain_iff_integrable_norm_sq
        measurable_sqrtSymbol (x : H)).1 (sqrtPosPart_mem_spectralIntegral_domain hA x)
  have hI := ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun t ↦ le_max_right t 0)
  rw [← hI, ENNReal.toReal_ofReal (integral_nonneg fun t ↦ le_max_right t 0),
    (A.spectralPVM hA).norm_sq_spectralIntegral_apply]
  simp only [norm_sqrtSymbol_sq]

/-- On each original-domain vector, the positive root's squared norm is the original form. -/
theorem _root_.IsSelfAdjoint.norm_sq_sqrtPosPart_apply_eq_re_inner {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re) (x : A.domain) :
    ‖A.sqrtPosPart hA ⟨x, hA.domain_le_sqrtPosPart_domain x.property⟩‖ ^ 2 =
      (inner ℂ (A x) (x : H)).re := by
  have hx : (x : H) ∈ (A.sqrtPosPart hA).adjointComp.domain := by
    rw [hA.adjointComp_sqrtPosPart hpos]
    exact x.property
  have hv := LinearPMap.congr_fun (hA.adjointComp_sqrtPosPart hpos) hx x.property
  have hi := LinearPMap.inner_adjointComp hA.isSelfAdjoint_sqrtPosPart.dense_domain
    ⟨x, hx⟩ (hA.domain_le_sqrtPosPart_domain x.property)
  calc
    _ = (inner ℂ (A.sqrtPosPart hA ⟨x, hA.domain_le_sqrtPosPart_domain x.property⟩)
        (A.sqrtPosPart hA ⟨x, hA.domain_le_sqrtPosPart_domain x.property⟩)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = (inner ℂ ((A.sqrtPosPart hA).adjointComp ⟨x, hx⟩) (x : H)).re :=
      (congrArg Complex.re hi).symm
    _ = (inner ℂ (A x) (x : H)).re := by rw [hv]

private theorem spectralPVM_eq_map_sq_of_adjointComp_eq {A Q : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hQ : IsSelfAdjoint Q) (hsq : Q.adjointComp = A) :
    (Q.spectralPVM hQ).map (fun t : ℝ ↦ t ^ 2) (measurable_id.pow_const 2) =
      A.spectralPVM hA := by
  let P := Q.spectralPVM hQ
  let F := P.map (fun t : ℝ ↦ t ^ 2) (measurable_id.pow_const 2)
  apply hA.eq_spectralPVM_of_spectralIntegral_ofReal_eq F
  calc
    _ = P.spectralIntegral ((fun t : ℝ ↦ (t : ℂ)) ∘ (fun t : ℝ ↦ t ^ 2))
        (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const 2)) :=
      P.spectralIntegral_map (fun t : ℝ ↦ t ^ 2) (measurable_id.pow_const 2)
        (f := fun t : ℝ ↦ (t : ℂ)) Complex.continuous_ofReal.measurable
    _ = P.spectralIntegral (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ))
        (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const 2)) := by
      exact P.spectralIntegral_congr_ae _ _ (Eventually.of_forall fun _ ↦ rfl)
    _ = (P.spectralIntegral (fun t : ℝ ↦ (t : ℂ))
        Complex.continuous_ofReal.measurable).adjointComp :=
      (P.adjointComp_spectralIntegral_ofReal measurable_id).symm
    _ = Q.adjointComp := congrArg LinearPMap.adjointComp hQ.spectralIntegral_ofReal_spectralPVM
    _ = A := hsq

/-- Every positive self-adjoint operator with the same full adjoint product equals the root. -/
theorem _root_.IsSelfAdjoint.sqrtPosPart_eq_of_adjointComp_eq {A Q : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hQ : IsSelfAdjoint Q)
    (hposQ : ∀ x : Q.domain, 0 ≤ (inner ℂ (Q x) (x : H)).re)
    (hsq : Q.adjointComp = A) : A.sqrtPosPart hA = Q := by
  let P := Q.spectralPVM hQ
  have hF := spectralPVM_eq_map_sq_of_adjointComp_eq hA hQ hsq
  have hae : sqrtSymbol ∘ (fun t : ℝ ↦ t ^ 2) =ᶠ[P.ae]
      (fun t : ℝ ↦ (t : ℂ)) := by
    filter_upwards [(hQ.spectralPVM_ae_le_iff 0).2 (by simpa only [zero_mul] using hposQ)] with t ht
    simp only [Function.comp_apply, sqrtSymbol_apply]
    rw [max_eq_left (sq_nonneg t), Real.sqrt_sq_eq_abs, abs_of_nonneg ht]
  rw [hA.sqrtPosPart_eq_spectralIntegral, ← hF]
  calc
    _ = P.spectralIntegral (sqrtSymbol ∘ (fun t : ℝ ↦ t ^ 2))
        (measurable_sqrtSymbol.comp (measurable_id.pow_const 2)) :=
      P.spectralIntegral_map _ _ _
    _ = P.spectralIntegral (fun t : ℝ ↦ (t : ℂ)) Complex.continuous_ofReal.measurable :=
      P.spectralIntegral_congr_ae _ _ hae
    _ = Q := hQ.spectralIntegral_ofReal_spectralPVM

/-- A positive self-adjoint operator has a unique positive self-adjoint root with the original
full adjoint product, including equality of domains. -/
theorem _root_.IsSelfAdjoint.existsUnique_positiveSqrt {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re) :
    ∃! Q : H →ₗ.[ℂ] H, IsSelfAdjoint Q ∧
      (∀ x : Q.domain, 0 ≤ (inner ℂ (Q x) (x : H)).re) ∧ Q.adjointComp = A := by
  refine ⟨A.sqrtPosPart hA,
    ⟨hA.isSelfAdjoint_sqrtPosPart, hA.re_inner_sqrtPosPart_apply_nonneg,
      hA.adjointComp_sqrtPosPart hpos⟩, fun Q hQ ↦ ?_⟩
  exact (hA.sqrtPosPart_eq_of_adjointComp_eq hQ.1 hQ.2.1 hQ.2.2).symm

end LinearPMap
