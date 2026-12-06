/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.CoordinateUniqueness
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
# Positive self-adjoint square roots

The construction uses the spectral multiplier `t ↦ sqrt (max t 0)` on its full
finite-first-moment domain. Nonnegativity of a real spectral multiplier is proved
on its actual domain by its diagonal scalar integral.
-/

public section

noncomputable section

open MeasureTheory
open Filter Topology TauCeti
open scoped ENNReal

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A nonnegative real spectral multiplier has nonnegative diagonal forms on its
full domain. The second moment proves scalar integrability before evaluating the form. -/
theorem re_inner_spectralIntegral_ofReal_nonneg (P : ProjValMeasure X H)
    {f : X → ℝ} (hf : Measurable f)
    (x : (P.spectralIntegral (fun t ↦ (f t : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf)).domain)
    (hpos : ∀ᵐ t ∂P.diag x, 0 ≤ f t) :
    0 ≤ (inner ℂ (x : H) (P.spectralIntegral (fun t ↦ (f t : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf) x)).re := by
  have hs : Integrable (fun t ↦ f t ^ 2) (P.diag x) := by
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (P.mem_spectralIntegral_domain_iff_integrable_norm_sq
        (Complex.continuous_ofReal.measurable.comp hf) (x : H)).1 x.property
  have hi : Integrable f (P.diag x) :=
    ((integrable_const (1 : ℝ)).add hs).mono' hf.aestronglyMeasurable
      (hpos.mono fun t ht ↦ by
        simp only [Real.norm_eq_abs, abs_of_nonneg ht, Pi.add_apply]
        nlinarith [sq_nonneg (f t - 1 / 2)])
  have hc : (∫ t, (f t : ℂ) ∂P.diag x) = ((∫ t, f t ∂P.diag x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hi
  rw [P.inner_spectralIntegral_apply, P.integral_polarizedComplexMeasure_self, hc,
    Complex.ofReal_re]
  exact integral_nonneg_of_ae hpos

end TauCeti.ProjValMeasure

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def squareRootSymbol (t : ℝ) : ℂ := (Real.sqrt (max t 0) : ℂ)

private theorem squareRootSymbol_measurable : Measurable squareRootSymbol :=
  Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).measurable

private theorem norm_squareRootSymbol_sq (t : ℝ) : ‖squareRootSymbol t‖ ^ 2 = max t 0 := by
  rw [squareRootSymbol, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_max_right t 0)]

/-- The full spectral square-root operator, with zero extension on the negative half-line. -/
def positiveSqrt (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : H →ₗ.[ℂ] H :=
  (A.spectralPVM hA).spectralIntegral (fun t : ℝ ↦ (Real.sqrt (max t 0) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).measurable)

private theorem spectralPVM_nonnegative_ae {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re) :
    ∀ᶠ t in (A.spectralPVM hA).ae, 0 ≤ t := by
  have hz : (A.spectralPVM hA).proj (Set.Iio 0) measurableSet_Iio = 0 :=
    (hA.spectralPVM_proj_Iio_eq_zero_iff 0).2 (by simpa only [zero_mul] using hpos)
  filter_upwards [(A.spectralPVM hA).proj_eq_zero_iff_compl_mem_ae _
    measurableSet_Iio |>.1 hz] with t ht
  exact not_lt.1 ht

/-- The constructed root is positive self-adjoint and its full natural square equals the
original positive self-adjoint operator. Self-adjointness identifies `adjointComp` with
the natural square, including input and image domain membership. -/
theorem _root_.IsSelfAdjoint.positiveSqrt_spec {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re) :
    IsSelfAdjoint (A.positiveSqrt hA) ∧
      (∀ x : (A.positiveSqrt hA).domain,
        0 ≤ (inner ℂ (x : H) (A.positiveSqrt hA x)).re) ∧
      (A.positiveSqrt hA).adjointComp = A := by
  let P := A.spectralPVM hA
  have hq : Measurable (fun t : ℝ ↦ Real.sqrt (max t 0)) :=
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).measurable
  refine ⟨P.isSelfAdjoint_spectralIntegral_ofReal hq,
    fun x ↦ P.re_inner_spectralIntegral_ofReal_nonneg hq x
      (Eventually.of_forall fun t ↦ Real.sqrt_nonneg _), ?_⟩
  have hae : squareRootSymbol * squareRootSymbol =ᶠ[P.ae] (fun t : ℝ ↦ (t : ℂ)) := by
    filter_upwards [spectralPVM_nonnegative_ae hA hpos] with t ht
    change (Real.sqrt (max t 0) : ℂ) * (Real.sqrt (max t 0) : ℂ) = (t : ℂ)
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (le_max_right t 0), max_eq_left ht]
  calc
    _ = P.spectralIntegral (squareRootSymbol * squareRootSymbol)
        (squareRootSymbol_measurable.mul squareRootSymbol_measurable) :=
      P.adjointComp_spectralIntegral_ofReal hq
    _ = P.spectralIntegral (fun t : ℝ ↦ (t : ℂ)) Complex.continuous_ofReal.measurable :=
      P.spectralIntegral_congr_ae _ _ hae
    _ = A := hA.spectralIntegral_ofReal_spectralPVM

/-- Root-domain membership is finiteness of the extended first moment, without requiring
membership in the original operator's second-moment domain. -/
theorem _root_.IsSelfAdjoint.mem_positiveSqrt_domain_iff {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : H) :
    x ∈ (A.positiveSqrt hA).domain ↔
      (∫⁻ t, ENNReal.ofReal (max t 0) ∂(A.spectralPVM hA).diag x) < ∞ := by
  change x ∈ ((A.spectralPVM hA).spectralIntegral squareRootSymbol
    squareRootSymbol_measurable).domain ↔ _
  rw [ProjValMeasure.mem_spectralIntegral_domain_iff]
  have he (t : ℝ) : ‖squareRootSymbol t‖ₑ ^ 2 = ENNReal.ofReal (max t 0) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_squareRootSymbol_sq]
  simp only [he]

/-- The root's norm is the finite real value of the original extended first moment.
Integrability is established from domain membership before converting the moment. -/
theorem _root_.IsSelfAdjoint.norm_sq_positiveSqrt_apply {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : (A.positiveSqrt hA).domain) :
    ‖A.positiveSqrt hA x‖ ^ 2 =
      (∫⁻ t, ENNReal.ofReal (max t 0) ∂(A.spectralPVM hA).diag x).toReal := by
  let P := A.spectralPVM hA
  have hi : Integrable (fun t : ℝ ↦ max t 0) (P.diag x) := by
    simpa only [norm_squareRootSymbol_sq] using
      (P.mem_spectralIntegral_domain_iff_integrable_norm_sq
        squareRootSymbol_measurable (x : H)).1 x.property
  have hI := ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun t ↦ le_max_right t 0)
  rw [← hI, ENNReal.toReal_ofReal (integral_nonneg fun t ↦ le_max_right t 0)]
  have hx : (x : H) ∈ (P.spectralIntegral squareRootSymbol squareRootSymbol_measurable).domain :=
    x.property
  change ‖P.spectralIntegral squareRootSymbol squareRootSymbol_measurable
    ⟨(x : H), hx⟩‖ ^ 2 = _
  rw [P.norm_sq_spectralIntegral_apply]
  simp only [norm_squareRootSymbol_sq]

/-- Every positive self-adjoint operator with the same full natural square equals the
constructed root. The proof uses the squaring pushforward of the competitor's own PVM. -/
theorem _root_.IsSelfAdjoint.positiveSqrt_eq_of_square {A Q : H →ₗ.[ℂ] H}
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
        (P.adjointComp_spectralIntegral_ofReal measurable_id).symm
      _ = Q.adjointComp := congrArg LinearPMap.adjointComp hQ.spectralIntegral_ofReal_spectralPVM
      _ = A := hsq
  have hF := hA.eq_spectralPVM_of_coordinate F hcoord
  have hae : squareRootSymbol ∘ (fun t : ℝ ↦ t ^ 2) =ᶠ[P.ae]
      (fun t : ℝ ↦ (t : ℂ)) := by
    filter_upwards [spectralPVM_nonnegative_ae hQ hposQ] with t ht
    change (Real.sqrt (max (t ^ 2) 0) : ℂ) = (t : ℂ)
    rw [max_eq_left (sq_nonneg t), Real.sqrt_sq_eq_abs, abs_of_nonneg ht]
  change (A.spectralPVM hA).spectralIntegral squareRootSymbol squareRootSymbol_measurable = Q
  rw [← hF]
  calc
    _ = P.spectralIntegral (squareRootSymbol ∘ (fun t : ℝ ↦ t ^ 2))
        (squareRootSymbol_measurable.comp (measurable_id.pow_const 2)) :=
      P.spectralIntegral_map _ _ _
    _ = P.spectralIntegral (fun t : ℝ ↦ (t : ℂ)) Complex.continuous_ofReal.measurable :=
      P.spectralIntegral_congr_ae _ _ hae
    _ = Q := hQ.spectralIntegral_ofReal_spectralPVM

/-- A positive self-adjoint operator has a unique positive self-adjoint root whose
natural square agrees on the entire original domain. -/
theorem _root_.IsSelfAdjoint.existsUnique_positive_squareRoot {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re) :
    ∃! Q : H →ₗ.[ℂ] H, IsSelfAdjoint Q ∧
      (∀ x : Q.domain, 0 ≤ (inner ℂ (Q x) (x : H)).re) ∧ Q.adjointComp = A := by
  obtain ⟨hQ, hposQ, hsq⟩ := hA.positiveSqrt_spec hpos
  refine ⟨A.positiveSqrt hA, ⟨hQ, ?_, hsq⟩, fun Q hQ ↦ ?_⟩
  · intro x
    rw [hQ.isFormalAdjoint x x]
    exact hposQ x
  · exact (hA.positiveSqrt_eq_of_square hQ.1 hQ.2.1 hQ.2.2).symm

end LinearPMap
