/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Mul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.NormNum

/-!
# Positive self-adjoint square roots

The root has the full finite-first-moment domain and nonnegative diagonal forms.
For positive self-adjoint `A`, its adjoint product equals `A`, and it is the unique
positive self-adjoint operator with that adjoint product. Domain membership,
matrix elements and the norm are available independently of positivity of `A`.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*,
  Graduate Texts in Mathematics 265, Springer (2012), §§4.3.2–4.3.3,
  pp. 75–83 (unbounded spectral integrals), and §5.3, pp. 91–98
  (functional calculus and applications).
-/

public section

noncomputable section

open MeasureTheory
open Filter Topology TauCeti
open scoped ENNReal

namespace TauCeti

/-- The nonnegative square-root symbol, extended by zero on the negative half-line. -/
def squareRootSymbol (t : ℝ) : ℂ := (Real.sqrt (max t 0) : ℂ)

private theorem measurable_sqrt_max : Measurable (fun t : ℝ ↦ Real.sqrt (max t 0)) :=
  (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).measurable

/-- The square-root symbol is measurable. -/
theorem measurable_squareRootSymbol : Measurable squareRootSymbol :=
  Complex.continuous_ofReal.measurable.comp measurable_sqrt_max

/-- The square-root symbol's value at a real argument. -/
@[simp]
theorem squareRootSymbol_apply (t : ℝ) :
    squareRootSymbol t = (Real.sqrt (max t 0) : ℂ) := (rfl)

private theorem norm_squareRootSymbol_sq (t : ℝ) : ‖squareRootSymbol t‖ ^ 2 = max t 0 := by
  rw [squareRootSymbol, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_max_right t 0)]

end TauCeti

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The full spectral square-root operator, with zero extension on the negative half-line. -/
def positiveSqrt (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : H →ₗ.[ℂ] H :=
  (A.spectralPVM hA).spectralIntegral squareRootSymbol measurable_squareRootSymbol

/-- The positive-root construction is its canonical square-root spectral integral. -/
theorem _root_.IsSelfAdjoint.positiveSqrt_eq_spectralIntegral {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) :
    A.positiveSqrt hA =
      (A.spectralPVM hA).spectralIntegral squareRootSymbol measurable_squareRootSymbol := (rfl)

/-- The square-root spectral multiplier is self-adjoint for every self-adjoint `A`. -/
theorem _root_.IsSelfAdjoint.isSelfAdjoint_positiveSqrt {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (A.positiveSqrt hA) := by
  rw [hA.positiveSqrt_eq_spectralIntegral]
  -- The symbol is the complex inclusion of the named measurable real function.
  exact (A.spectralPVM hA).isSelfAdjoint_spectralIntegral_ofReal measurable_sqrt_max

/-- Matrix elements of the root are the square-root symbol's polarized spectral integral. -/
theorem _root_.IsSelfAdjoint.inner_positiveSqrt_apply {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : (A.positiveSqrt hA).domain) (y : H) :
    inner ℂ y (A.positiveSqrt hA x) =
      ∫ᵛ t, squareRootSymbol t ∂[ContinuousLinearMap.mul ℝ ℂ;
        (A.spectralPVM hA).polarizedComplexMeasure y x] := by
  -- Transport only the domain proof; the underlying Hilbert-space vector is unchanged.
  have hx : (x : H) ∈ ((A.spectralPVM hA).spectralIntegral squareRootSymbol
      measurable_squareRootSymbol).domain := by
    rw [← hA.positiveSqrt_eq_spectralIntegral]
    exact x.property
  rw [LinearPMap.congr_fun hA.positiveSqrt_eq_spectralIntegral x.property hx]
  exact (A.spectralPVM hA).inner_spectralIntegral_apply measurable_squareRootSymbol ⟨x, hx⟩ y

/-- The root has nonnegative diagonal forms without a positivity assumption on `A`. -/
theorem _root_.IsSelfAdjoint.re_inner_positiveSqrt_apply_nonneg {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : (A.positiveSqrt hA).domain) :
    0 ≤ (inner ℂ (A.positiveSqrt hA x) (x : H)).re := by
  rw [hA.isSelfAdjoint_positiveSqrt.isFormalAdjoint x x]
  -- Transport only the domain proof; the underlying Hilbert-space vector is unchanged.
  have hx : (x : H) ∈ ((A.spectralPVM hA).spectralIntegral squareRootSymbol
      measurable_squareRootSymbol).domain := by
    rw [← hA.positiveSqrt_eq_spectralIntegral]
    exact x.property
  rw [LinearPMap.congr_fun hA.positiveSqrt_eq_spectralIntegral x.property hx]
  -- squareRootSymbol_apply identifies the real-valued symbol without changing vectors.
  exact (A.spectralPVM hA).re_inner_spectralIntegral_ofReal_nonneg measurable_sqrt_max ⟨x, hx⟩
    (Eventually.of_forall fun t ↦ Real.sqrt_nonneg _)

/-- The full adjoint product of the root equals the original positive self-adjoint operator. -/
@[simp]
theorem _root_.IsSelfAdjoint.adjointComp_positiveSqrt {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re) :
    (A.positiveSqrt hA).adjointComp = A := by
  let P := A.spectralPVM hA
  have hae : star squareRootSymbol * squareRootSymbol =ᶠ[P.ae]
      (fun t : ℝ ↦ (t : ℂ)) := by
    filter_upwards [(hA.spectralPVM_ae_le_iff 0).2 (by simpa only [zero_mul] using hpos)] with t ht
    simp only [Pi.mul_apply, Pi.star_apply, squareRootSymbol_apply,
      Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (le_max_right t 0), max_eq_left ht]
  rw [hA.positiveSqrt_eq_spectralIntegral, P.adjointComp_spectralIntegral]
  exact (P.spectralIntegral_congr_ae _ _ hae).trans hA.spectralIntegral_ofReal_spectralPVM

/-- Root-domain membership is finiteness of the extended first moment, without requiring
membership in the original operator's second-moment domain. -/
theorem _root_.IsSelfAdjoint.mem_positiveSqrt_domain_iff {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : H) :
    x ∈ (A.positiveSqrt hA).domain ↔
      (∫⁻ t, ENNReal.ofReal (max t 0) ∂(A.spectralPVM hA).diag x) < ∞ := by
  rw [hA.positiveSqrt_eq_spectralIntegral]
  rw [ProjValMeasure.mem_spectralIntegral_domain_iff]
  have he (t : ℝ) : ‖squareRootSymbol t‖ₑ ^ 2 = ENNReal.ofReal (max t 0) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_squareRootSymbol_sq]
  simp only [he]

/-- The original second-moment domain is contained in the square-root first-moment
domain, without assuming positivity of the original self-adjoint operator. -/
theorem _root_.IsSelfAdjoint.domain_le_positiveSqrt_domain {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) : A.domain ≤ (A.positiveSqrt hA).domain := by
  intro x hx
  have hc : x ∈ ((A.spectralPVM hA).spectralIntegral (fun t : ℝ ↦ (t : ℂ))
      Complex.continuous_ofReal.measurable).domain := by
    rwa [hA.spectralIntegral_ofReal_spectralPVM]
  have hi : Integrable (fun t : ℝ ↦ t ^ 2) ((A.spectralPVM hA).diag x) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      ((A.spectralPVM hA).mem_spectralIntegral_domain_iff_integrable_norm_sq
        Complex.continuous_ofReal.measurable x).1 hc
  have hg : MemLp (fun t : ℝ ↦ t) 2 ((A.spectralPVM hA).diag x) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hi
  have ht : Integrable (fun t : ℝ ↦ t) ((A.spectralPVM hA).diag x) :=
    memLp_one_iff_integrable.1 (hg.mono_exponent (by norm_num))
  have hm : Integrable (fun t : ℝ ↦ max t 0) ((A.spectralPVM hA).diag x) := by
    change Integrable ((fun t : ℝ ↦ t) ⊔ fun _ ↦ (0 : ℝ)) _
    exact ht.sup (integrable_const (0 : ℝ))
  rw [hA.positiveSqrt_eq_spectralIntegral]
  apply ((A.spectralPVM hA).mem_spectralIntegral_domain_iff_integrable_norm_sq
    measurable_squareRootSymbol x).2
  simpa only [norm_squareRootSymbol_sq] using hm

/-- The squared norm of the root's value is the finite real value of the extended first moment. -/
theorem _root_.IsSelfAdjoint.norm_sq_positiveSqrt_apply {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : (A.positiveSqrt hA).domain) :
    ‖A.positiveSqrt hA x‖ ^ 2 =
      (∫⁻ t, ENNReal.ofReal (max t 0) ∂(A.spectralPVM hA).diag x).toReal := by
  -- Transport only the domain proof; the underlying Hilbert-space vector is unchanged.
  have hx : (x : H) ∈ ((A.spectralPVM hA).spectralIntegral squareRootSymbol
      measurable_squareRootSymbol).domain := by
    rw [← hA.positiveSqrt_eq_spectralIntegral]
    exact x.property
  rw [LinearPMap.congr_fun hA.positiveSqrt_eq_spectralIntegral x.property hx]
  have hi : Integrable (fun t : ℝ ↦ max t 0) ((A.spectralPVM hA).diag x) := by
    simpa only [norm_squareRootSymbol_sq] using
      ((A.spectralPVM hA).mem_spectralIntegral_domain_iff_integrable_norm_sq
        measurable_squareRootSymbol (x : H)).1 hx
  have hI := ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun t ↦ le_max_right t 0)
  rw [← hI, ENNReal.toReal_ofReal (integral_nonneg fun t ↦ le_max_right t 0),
    (A.spectralPVM hA).norm_sq_spectralIntegral_apply]
  simp only [norm_squareRootSymbol_sq]

/-- Every positive self-adjoint operator with the same full adjoint product equals the root. -/
theorem _root_.IsSelfAdjoint.positiveSqrt_eq_of_adjointComp_eq {A Q : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hQ : IsSelfAdjoint Q)
    (hposQ : ∀ x : Q.domain, 0 ≤ (inner ℂ (Q x) (x : H)).re)
    (hsq : Q.adjointComp = A) : A.positiveSqrt hA = Q := by
  let P := Q.spectralPVM hQ
  let F := P.map (fun t : ℝ ↦ t ^ 2) (measurable_id.pow_const 2)
  have hcoord : F.spectralIntegral (fun t : ℝ ↦ (t : ℂ))
      Complex.continuous_ofReal.measurable = A := by
    calc
      _ = P.spectralIntegral ((fun t : ℝ ↦ (t : ℂ)) ∘ (fun t : ℝ ↦ t ^ 2))
          (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const 2)) :=
        P.spectralIntegral_map _ _ _
      _ = P.spectralIntegral ((fun t : ℝ ↦ (t : ℂ)) * (fun t : ℝ ↦ (t : ℂ)))
          (Complex.continuous_ofReal.measurable.mul Complex.continuous_ofReal.measurable) := by
        congr 1
        funext t
        simp only [Function.comp_apply, Pi.mul_apply, pow_two, Complex.ofReal_mul]
      _ = (P.spectralIntegral (fun t : ℝ ↦ (t : ℂ))
          Complex.continuous_ofReal.measurable).adjointComp :=
        (by
          have hstar : star (fun t : ℝ ↦ (t : ℂ)) = (fun t : ℝ ↦ (t : ℂ)) := by
            funext t
            simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
          simpa only [hstar] using
            (P.adjointComp_spectralIntegral Complex.continuous_ofReal.measurable).symm)
      _ = Q.adjointComp := congrArg LinearPMap.adjointComp hQ.spectralIntegral_ofReal_spectralPVM
      _ = A := hsq
  have hF := hA.eq_spectralPVM_of_spectralIntegral_ofReal_eq F hcoord
  have hae : squareRootSymbol ∘ (fun t : ℝ ↦ t ^ 2) =ᶠ[P.ae]
      (fun t : ℝ ↦ (t : ℂ)) := by
    filter_upwards [(hQ.spectralPVM_ae_le_iff 0).2 (by simpa only [zero_mul] using hposQ)] with t ht
    simp only [Function.comp_apply, squareRootSymbol_apply]
    rw [max_eq_left (sq_nonneg t), Real.sqrt_sq_eq_abs, abs_of_nonneg ht]
  rw [hA.positiveSqrt_eq_spectralIntegral]
  rw [← hF]
  calc
    _ = P.spectralIntegral (squareRootSymbol ∘ (fun t : ℝ ↦ t ^ 2))
        (measurable_squareRootSymbol.comp (measurable_id.pow_const 2)) :=
      P.spectralIntegral_map _ _ _
    _ = P.spectralIntegral (fun t : ℝ ↦ (t : ℂ)) Complex.continuous_ofReal.measurable :=
      P.spectralIntegral_congr_ae _ _ hae
    _ = Q := hQ.spectralIntegral_ofReal_spectralPVM

/-- A positive self-adjoint operator has a unique positive self-adjoint root whose
full adjoint product equals the original partial map, including its domain. -/
theorem _root_.IsSelfAdjoint.existsUnique_positiveSqrt {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re) :
    ∃! Q : H →ₗ.[ℂ] H, IsSelfAdjoint Q ∧
      (∀ x : Q.domain, 0 ≤ (inner ℂ (Q x) (x : H)).re) ∧ Q.adjointComp = A := by
  refine ⟨A.positiveSqrt hA,
    ⟨hA.isSelfAdjoint_positiveSqrt, hA.re_inner_positiveSqrt_apply_nonneg,
      hA.adjointComp_positiveSqrt hpos⟩, fun Q hQ ↦ ?_⟩
  exact (hA.positiveSqrt_eq_of_adjointComp_eq hQ.1 hQ.2.1 hQ.2.2).symm


end LinearPMap
