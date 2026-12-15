/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.I
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.VonMisesFisher.Basic
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.Probability.Distributions.VonMisesFisher.Moments

/-!
# Maximum entropy of the von Mises--Fisher law

Let `σ` be the uniform probability on the unit sphere of a real inner product space `E` of
dimension `d ≥ 2`. The mean resultant length `A_d(κ) = I_{d/2}(κ) / I_{d/2 - 1}(κ)` is the
length of the mean of the von Mises--Fisher law of concentration `κ`. Among the probability laws
`P` on the sphere with mean `A_d(κ) • m`, the von Mises--Fisher law of mean direction `m` and
concentration `κ ≥ 0` has the least relative entropy with respect to `σ`, and it is the only law
with this value.

The von Mises--Fisher law is the Gibbs measure `σ.tilted (-f)` of the nonnegative potential
`f x = κ (1 - ⟪m, x⟫)`. The energy `∫ f dP` depends only on the mean of `P`, so the
change-of-reference identity `TauCeti.klDiv_tilted_neg_add_ofReal_neg_log` gives the
Pythagorean identity `klDiv P σ = klDiv P vMF + klDiv vMF σ`. Gibbs' inequality and its equality
case `klDiv_eq_zero_iff` then give the result.

## Main definitions

* `TauCeti.Probability.vmfMeanResultantLength d κ`: the ratio `I_{d/2}(κ) / I_{d/2 - 1}(κ)`.

## Main statements

* `TauCeti.Probability.integral_coe_vonMisesFisherMeasure_eq_vmfMeanResultantLength_smul`: for
  `κ ≥ 0`, the mean of the von Mises--Fisher law is `A_d(κ) • m`.
* `TauCeti.Probability.vonMisesFisherMeasure_eq_tilted`: the von Mises--Fisher law is the tilt of
  `σ` by `-κ (1 - ⟪m, x⟫)`.
* `TauCeti.Probability.klDiv_uniformSphereMeasure_eq_klDiv_vonMisesFisherMeasure_add`: the
  Pythagorean identity `klDiv P σ = klDiv P vMF + klDiv vMF σ` for `P` with the mean of `vMF`.
* `TauCeti.Probability.klDiv_vonMisesFisherMeasure_le`: the maximum entropy property, with its
  equality case.

## References

* A. Banerjee, I. S. Dhillon, J. Ghosh and S. Sra, *Clustering on the unit hypersphere
  using von Mises–Fisher distributions*, J. Mach. Learn. Res. 6 (2005), 1345–1382, §2.1, §2.2 and
  Appendix A.1, https://www.jmlr.org/papers/volume6/banerjee05a/banerjee05a.pdf.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Metric Real Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The mean resultant length `A_d(κ) = I_{d/2}(κ) / I_{d/2 - 1}(κ)` of the von Mises--Fisher
law on the sphere of a `d`-dimensional space. -/
def vmfMeanResultantLength (d : ℕ) (κ : ℝ) : ℝ :=
  besselI ((d : ℝ) / 2) κ / besselI ((d : ℝ) / 2 - 1) κ

/-- The defining formula of the mean resultant length. -/
theorem vmfMeanResultantLength_def (d : ℕ) (κ : ℝ) :
    vmfMeanResultantLength d κ = besselI ((d : ℝ) / 2) κ / besselI ((d : ℝ) / 2 - 1) κ :=
  (rfl)

/-- The mean resultant length is zero at zero concentration, in every dimension. -/
@[simp]
theorem vmfMeanResultantLength_zero (d : ℕ) : vmfMeanResultantLength d 0 = 0 := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [vmfMeanResultantLength_def, besselI_zero]
  · have hd2 : (d : ℝ) / 2 ≠ 0 := by positivity
    simp [vmfMeanResultantLength_def, besselI_zero, hd2]

/-- For `κ ≥ 0` in dimension `d ≥ 2`, the mean of the von Mises--Fisher law of direction `m` and
concentration `κ` is `A_d(κ) • m`. -/
theorem integral_coe_vonMisesFisherMeasure_eq_vmfMeanResultantLength_smul
    (hd : 2 ≤ Module.finrank ℝ E) (m : sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ x : sphere (0 : E) 1, (x : E) ∂vonMisesFisherMeasure m κ =
      vmfMeanResultantLength (Module.finrank ℝ E) κ • (m : E) := by
  rcases hκ.eq_or_lt with rfl | hκ
  · rw [integral_coe_vonMisesFisherMeasure_zero, vmfMeanResultantLength_zero, zero_smul]
  · exact integral_coe_vonMisesFisherMeasure hd m hκ

/-- For `κ ≥ 0`, the von Mises--Fisher law of direction `m` and concentration `κ` is the tilt of
the uniform sphere law by `-κ (1 - ⟪m, x⟫)`. -/
theorem vonMisesFisherMeasure_eq_tilted (m : sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    vonMisesFisherMeasure m κ =
      (uniformSphereMeasure E).tilted fun x ↦ -(κ * (1 - ⟪(m : E), (x : E)⟫)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  have hf := integrable_exp_inner_uniformSphereMeasure (κ • (m : E))
  have := isProbabilityMeasure_tilted hf
  rw [vonMisesFisherMeasure_of_nonneg m hκ, vonMisesFisherNaturalMeasure_def,
    ← tilted_const ((uniformSphereMeasure E).tilted fun x ↦ ⟪κ • (m : E), (x : E)⟫) (-κ),
    tilted_tilted hf]
  congr 1
  funext x
  simp only [Pi.add_apply, real_inner_smul_left]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `κ ≥ 0` and a point `x` of the unit sphere, `κ (1 - ⟪m, x⟫)` is nonnegative. -/
theorem mul_one_sub_inner_nonneg (m x : sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ κ * (1 - ⟪(m : E), (x : E)⟫) :=
  mul_nonneg hκ (sub_nonneg.2 (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere m)
    (norm_eq_of_mem_sphere x)))

/-- The energy `∫ κ (1 - ⟪m, x⟫) dQ` of a probability law `Q` on the unit sphere, with the
integrand cut at zero, is `κ (1 - ⟪m, ∫ x dQ⟫)` cut at zero. -/
theorem lintegral_ofReal_mul_one_sub_inner (Q : Measure (sphere (0 : E) 1))
    [IsProbabilityMeasure Q] (m : sphere (0 : E) 1) (κ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (κ * (1 - ⟪(m : E), (x : E)⟫)) ∂Q =
      ENNReal.ofReal (κ * (1 - ⟪(m : E), ∫ x, (x : E) ∂Q⟫)) := by
  have hc : Continuous fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫ := by fun_prop
  have hi : Integrable (fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫) Q :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hx : Integrable (fun x : sphere (0 : E) 1 ↦ (x : E)) Q :=
    continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rcases le_or_gt 0 κ with hκ | hκ
  · have hfi : Integrable (fun x : sphere (0 : E) 1 ↦ κ * (1 - ⟪(m : E), (x : E)⟫)) Q :=
      ((integrable_const 1).sub hi).const_mul κ
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall fun x ↦ by
        simpa only [Pi.zero_apply] using mul_one_sub_inner_nonneg m x hκ),
      integral_const_mul, integral_sub (integrable_const 1) hi, integral_inner hx]
    simp
  · have hle : ⟪(m : E), ∫ x, (x : E) ∂Q⟫ ≤ 1 := by
      rw [← integral_inner hx]
      refine (integral_mono hi (integrable_const 1) fun x ↦ ?_).trans_eq (by simp)
      exact real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere m) (norm_eq_of_mem_sphere x)
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_iff.2 (Or.inr ⟨hκ.le, sub_nonneg.2 hle⟩))]
    refine (lintegral_congr fun x ↦ ENNReal.ofReal_of_nonpos ?_).trans lintegral_zero
    exact mul_nonpos_iff.2 (Or.inr ⟨hκ.le, sub_nonneg.2 (real_inner_le_one_of_norm_eq_one
      (norm_eq_of_mem_sphere m) (norm_eq_of_mem_sphere x))⟩)

/-- The von Mises--Fisher law with natural parameter `η` has finite relative entropy with respect
to the uniform sphere law. -/
theorem klDiv_vonMisesFisherNaturalMeasure_ne_top (η : E) :
    klDiv (vonMisesFisherNaturalMeasure η) (uniformSphereMeasure E) ≠ ∞ := by
  have hc : Continuous fun x : sphere (0 : E) 1 ↦ ⟪η, (x : E)⟫ := by fun_prop
  rw [vonMisesFisherNaturalMeasure_def]
  exact klDiv_tilted_left_ne_top
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- **Pythagorean identity.** Let `κ ≥ 0` and let `P` be a probability law on the unit sphere
with the same mean as the von Mises--Fisher law `vMF` of direction `m` and concentration `κ`. Then
`klDiv P σ = klDiv P vMF + klDiv vMF σ`, where `σ` is the uniform sphere law. -/
theorem klDiv_uniformSphereMeasure_eq_klDiv_vonMisesFisherMeasure_add (m : sphere (0 : E) 1)
    {κ : ℝ} (hκ : 0 ≤ κ) (P : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (hP : ∫ x, (x : E) ∂P = ∫ x, (x : E) ∂vonMisesFisherMeasure m κ) :
    klDiv P (uniformSphereMeasure E) =
      klDiv P (vonMisesFisherMeasure m κ) +
        klDiv (vonMisesFisherMeasure m κ) (uniformSphereMeasure E) := by
  have : Nontrivial E := ⟨⟨m, 0, ne_zero_of_mem_sphere one_ne_zero m⟩⟩
  have := isProbabilityMeasure_vonMisesFisherMeasure m hκ
  have hf : AEMeasurable (fun x : sphere (0 : E) 1 ↦ κ * (1 - ⟪(m : E), (x : E)⟫))
      (uniformSphereMeasure E) := by fun_prop
  have hf0 : 0 ≤ᵐ[uniformSphereMeasure E]
      fun x : sphere (0 : E) 1 ↦ κ * (1 - ⟪(m : E), (x : E)⟫) :=
    Filter.Eventually.of_forall fun x ↦ by
      simpa only [Pi.zero_apply] using mul_one_sub_inner_nonneg m x hκ
  have hPσ := klDiv_tilted_neg_add_ofReal_neg_log (μ := P) hf hf0
  have hVσ := klDiv_tilted_neg_add_ofReal_neg_log (μ := vonMisesFisherMeasure m κ) hf hf0
  rw [← vonMisesFisherMeasure_eq_tilted m hκ, lintegral_ofReal_mul_one_sub_inner _ m κ,
    hP] at hPσ
  rw [← vonMisesFisherMeasure_eq_tilted m hκ, klDiv_self, zero_add,
    lintegral_ofReal_mul_one_sub_inner _ m κ] at hVσ
  rw [hVσ, ← add_assoc, add_comm (klDiv P _), add_assoc] at hPσ
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 hPσ).symm

/-- **Maximum entropy, inequality.** Let `κ ≥ 0` and let `P` be a probability law on the unit
sphere with the same mean as the von Mises--Fisher law of direction `m` and concentration `κ`.
Then this law has relative entropy with respect to the uniform sphere law at most that of `P`. -/
theorem klDiv_vonMisesFisherMeasure_le_klDiv (m : sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (P : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (hP : ∫ x, (x : E) ∂P = ∫ x, (x : E) ∂vonMisesFisherMeasure m κ) :
    klDiv (vonMisesFisherMeasure m κ) (uniformSphereMeasure E) ≤
      klDiv P (uniformSphereMeasure E) := by
  rw [klDiv_uniformSphereMeasure_eq_klDiv_vonMisesFisherMeasure_add m hκ P hP]
  exact le_add_self

/-- **Maximum entropy, equality case.** Let `κ ≥ 0` and let `P` be a probability law on the unit
sphere with the same mean as the von Mises--Fisher law of direction `m` and concentration `κ`.
Then `P` has the same relative entropy with respect to the uniform sphere law as this law if and
only if `P` is this law. -/
theorem klDiv_eq_klDiv_vonMisesFisherMeasure_iff (m : sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (P : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (hP : ∫ x, (x : E) ∂P = ∫ x, (x : E) ∂vonMisesFisherMeasure m κ) :
    klDiv P (uniformSphereMeasure E) =
        klDiv (vonMisesFisherMeasure m κ) (uniformSphereMeasure E) ↔
      P = vonMisesFisherMeasure m κ := by
  have hne : klDiv (vonMisesFisherMeasure m κ) (uniformSphereMeasure E) ≠ ∞ := by
    rw [vonMisesFisherMeasure_of_nonneg m hκ]
    exact klDiv_vonMisesFisherNaturalMeasure_ne_top _
  rw [klDiv_uniformSphereMeasure_eq_klDiv_vonMisesFisherMeasure_add m hκ P hP,
    ← klDiv_eq_zero_iff]
  conv_lhs => rhs; rw [← zero_add (klDiv (vonMisesFisherMeasure m κ) _)]
  exact ENNReal.add_left_inj hne

/-- **Maximum entropy of the von Mises--Fisher law.** Let `κ ≥ 0` and let `P` be a probability
law on the unit sphere of a space of dimension `d ≥ 2` with mean `A_d(κ) • m`. Then the von
Mises--Fisher law of direction `m` and concentration `κ` has relative entropy with respect to the
uniform sphere law at most that of `P`, with equality if and only if `P` is this law. -/
theorem klDiv_vonMisesFisherMeasure_le (hd : 2 ≤ Module.finrank ℝ E) (m : sphere (0 : E) 1)
    {κ : ℝ} (hκ : 0 ≤ κ) (P : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (hP : ∫ x, (x : E) ∂P = vmfMeanResultantLength (Module.finrank ℝ E) κ • (m : E)) :
    klDiv (vonMisesFisherMeasure m κ) (uniformSphereMeasure E) ≤
        klDiv P (uniformSphereMeasure E) ∧
      (klDiv P (uniformSphereMeasure E) =
          klDiv (vonMisesFisherMeasure m κ) (uniformSphereMeasure E) ↔
        P = vonMisesFisherMeasure m κ) := by
  rw [← integral_coe_vonMisesFisherMeasure_eq_vmfMeanResultantLength_smul hd m hκ] at hP
  exact ⟨klDiv_vonMisesFisherMeasure_le_klDiv m hκ P hP,
    klDiv_eq_klDiv_vonMisesFisherMeasure_iff m hκ P hP⟩

/-- At zero concentration, a centred probability law on the sphere has zero relative entropy with
respect to the uniform law only if it is the uniform law. -/
example (hd : 2 ≤ Module.finrank ℝ E) (m : sphere (0 : E) 1) (P : Measure (sphere (0 : E) 1))
    [IsProbabilityMeasure P] (hP : ∫ x, (x : E) ∂P = 0) :
    klDiv P (uniformSphereMeasure E) = 0 ↔ P = uniformSphereMeasure E := by
  have h := (klDiv_vonMisesFisherMeasure_le hd m le_rfl P (by simp [hP])).2
  simpa [klDiv_self] using h

end TauCeti.Probability
