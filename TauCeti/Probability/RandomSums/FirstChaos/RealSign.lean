/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.RandomSums.FirstChaos.Independent
public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Probability.RandomSums.OptimalComparison.Lower
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Probability.HasLawExists

/-!
# Replacing circular coordinates by real signs in complex coefficient spaces

Independent real signs, regarded as complex scalars, act on every complex Banach space `E`.
Let `Z` be a rotation-invariant complex random variable with finite `p`-th moment,
`1 ≤ p < ∞`. Replacing independent copies of `Z` by independent real signs, while keeping all
vector coefficients, gives a complex-linear injection of completed coefficient spaces. Its norm
is at most `K` for every complex Banach space exactly when `π / 2 ≤ K E ‖Z‖`. The condition does
not depend on `p`, and necessity can be tested on any one infinite family.

For circular standard Gaussian coordinates `E ‖Z‖ = √π / 2`, so the least uniform bound is `√π`.

By `ProbabilityTheory.iIndepFun.hasSum_chaosTerm_map_iff`, these maps also preserve and reflect
the unconditional expansions of all elements of the completed spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1 and 6.3, pp. 12–14 and 26–28.
-/

public section

open MeasureTheory ProbabilityTheory
open TauCeti (firstChaos chaosTerm)
open TauCeti.Probability (properComplexGaussianScalar rademacherMeasure)
open scoped ENNReal NNReal Real

universe u v w₁ w₂

private theorem inv_le_two_div_pi_mul_iff {K m : ℝ} (hK : 0 < K) :
    K⁻¹ ≤ 2 / π * m ↔ π / 2 ≤ K * m := by
  rw [inv_le_iff_one_le_mul₀ hK, show 2 / π * m * K = K * m / (π / 2) by field_simp,
    one_le_div (by positivity)]

namespace ProbabilityTheory.iIndepFun

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ι → Lp ℂ p P} {b : ι → Lp ℂ p Q}
  {ν : Measure ℂ} {K : ℝ≥0}

/-- Replacing independent coordinates of a rotation-invariant complex law `ν` by independent
real signs, with every coefficient in a complex Banach space kept, is an injection of the
completed coefficient spaces. Its norm is at most `K` whenever `π / 2 ≤ K E ‖Z‖`, where `Z` has
law `ν`. -/
theorem exists_injective_symmetric_to_rademacher
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (hi : iIndepFun (fun i ↦ ⇑(a i)) P) (hj : iIndepFun (fun i ↦ ⇑(b i)) Q)
    (hν : TauCeti.SymmetricLaw ℂ id ν) (ha : ∀ i, HasLaw (a i) ν P)
    (hb : ∀ i, HasLaw (b i) (rademacherMeasure.map Complex.ofReal) Q)
    (hp : p ≠ ∞) (hK : π / 2 ≤ K * ∫ z, ‖z‖ ∂ν) :
    ∃ T : firstChaos a E →L[ℂ] firstChaos b E,
      Function.Injective T ∧ ‖T‖₊ ≤ K ∧
        ∀ i x, T (chaosTerm a i x) = chaosTerm b i x := by
  have hK₀ : K ≠ 0 := by
    rintro rfl
    simp only [NNReal.coe_zero, zero_mul] at hK
    linarith [Real.pi_pos]
  obtain ⟨T, hTK, hT⟩ : ∃ T : firstChaos a E →L[ℂ] firstChaos b E,
      ‖T‖₊ ≤ K ∧ ∀ i x, T (chaosTerm a i x) = chaosTerm b i x := by
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
    · exact ⟨0, ContinuousLinearMap.opNNNorm_le_bound _ _ fun x ↦ by simp, isEmptyElim⟩
    have := (ha i).isProbabilityMeasure_iff.1 hi.isProbabilityMeasure
    refine hi.exists_firstChaos_map_of_lawNorm_le hj ha hb fun n x ↦ ?_
    have h := (ν.forall_mul_lawNorm_rademacherMeasure_le_iff hν Fact.out hp
      (((ha i).identDistrib HasLaw.id).memLp_snd (Lp.memLp (a i))) K⁻¹).2
      (by rwa [NNReal.coe_inv, inv_le_two_div_pi_mul_iff (by positivity)]) E n x
    rwa [Measure.lawNorm_map_ofReal, ← ENNReal.inv_mul_le_iff (by simpa using hK₀) (by simp),
      ← ENNReal.coe_inv hK₀]
  refine ⟨T, hi.injective_of_map_chaosTerm hj (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    (S := fun _ ↦ LinearMap.id) (fun _ ↦ Function.injective_id) hT, hTK, hT⟩
  · have := hν.isNegInvariant
    exact (ha i).integral_eq.trans
      (integral_eq_zero_of_odd (Filter.Eventually.of_forall fun _ ↦ rfl))
  · rw [(hb i).integral_eq, integral_map (by fun_prop) (by fun_prop), integral_complex_ofReal,
      TauCeti.Probability.integral_id_rademacherMeasure, Complex.ofReal_zero]
  · apply norm_ne_zero_iff.1
    have h₁ : eLpNorm (b i) p Q = 1 := by
      rw [((hb i).identDistrib HasLaw.id).eLpNorm_eq,
        eLpNorm_map_measure (by fun_prop) (by fun_prop), Function.id_comp,
        ← Measure.isUnitLaw_rademacherMeasure.eLpNorm_id (one_pos.trans_le (Fact.out : 1 ≤ p)).ne']
      exact eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (.of_forall fun x ↦ by simp)
    simp [Lp.norm_def, h₁]

/-- **Sharp norm for real signs in place of circular coordinates.** Take an infinite independent
family of rotation-invariant complex law `ν` and an independent family of real signs with the
same index set. The injections keeping every vector coefficient have norm at most `K` for all
complex Banach spaces exactly when `π / 2 ≤ K E ‖Z‖`, where `Z` has law `ν`. The condition is
the same for each finite exponent `p ≥ 1`. -/
theorem forall_exists_injective_symmetric_to_rademacher_iff [Infinite ι]
    (hi : iIndepFun (fun i ↦ ⇑(a i)) P) (hj : iIndepFun (fun i ↦ ⇑(b i)) Q)
    (hν : TauCeti.SymmetricLaw ℂ id ν) (ha : ∀ i, HasLaw (a i) ν P)
    (hb : ∀ i, HasLaw (b i) (rademacherMeasure.map Complex.ofReal) Q) (hp : p ≠ ∞) :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
      ∃ T : firstChaos a E →L[ℂ] firstChaos b E,
        Function.Injective T ∧ ‖T‖₊ ≤ K ∧
          ∀ i x, T (chaosTerm a i x) = chaosTerm b i x) ↔
      π / 2 ≤ K * ∫ z, ‖z‖ ∂ν := by
  refine ⟨fun h ↦ ?_, fun hK E _ _ _ ↦
    hi.exists_injective_symmetric_to_rademacher hj hν ha hb hp hK⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have := (ha i).isProbabilityMeasure_iff.1 hi.isProbabilityMeasure
  -- Every `c` with `c K ≤ 1` is an admissible lower multiplier for the finite random norms.
  have hc (c : ℝ≥0) (hcK : c * K ≤ 1) : (c : ℝ) ≤ 2 / π * ∫ z, ‖z‖ ∂ν := by
    refine (ν.forall_mul_lawNorm_rademacherMeasure_le_iff hν Fact.out hp
      (((ha i).identDistrib HasLaw.id).memLp_snd (Lp.memLp (a i))) c).1 fun E _ _ n x ↦ ?_
    obtain ⟨T, -, hT⟩ := h (UniformSpace.Completion E)
    have hle := (hi.exists_firstChaos_map_iff_lawNorm_le hj ha hb).1 ⟨T, hT⟩ n
      (fun j ↦ UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (x j))
    rw [LinearIsometry.lawNorm_comp, LinearIsometry.lawNorm_comp,
      Measure.lawNorm_map_ofReal] at hle
    calc (c : ℝ≥0∞) * rademacherMeasure.lawNorm p x
        ≤ c * (K * ν.lawNorm p x) := by gcongr
      _ = ↑(c * K) * ν.lawNorm p x := by rw [ENNReal.coe_mul, mul_assoc]
      _ ≤ ν.lawNorm p x := mul_le_of_le_one_left' (by exact_mod_cast hcK)
  rcases eq_or_ne K 0 with rfl | hK₀
  · have h₁ := hc (Real.toNNReal (2 / π * ∫ z, ‖z‖ ∂ν) + 1) (by simp)
    rw [NNReal.coe_add, NNReal.coe_one] at h₁
    linarith [Real.le_coe_toNNReal (2 / π * ∫ z, ‖z‖ ∂ν)]
  · have h₁ := hc K⁻¹ (inv_mul_cancel₀ hK₀).le
    rwa [NNReal.coe_inv, inv_le_two_div_pi_mul_iff (by positivity)] at h₁

end ProbabilityTheory.iIndepFun

namespace TauCeti

/-- Independent scalar `Lᵖ` classes of one law on a countably infinite index set, with index
type and probability space in prescribed universes. -/
private theorem exists_iIndepFun_Lp {p : ℝ≥0∞} (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hν : MemLp id p ν) :
    ∃ (Ω : Type w₁) (_ : MeasurableSpace Ω) (P : Measure Ω) (a : ULift.{v} ℕ → Lp ℂ p P),
      iIndepFun (fun i ↦ ⇑(a i)) P ∧ ∀ i, HasLaw (a i) ν P := by
  obtain ⟨Ω, _, P, X, -, hX, hi, -⟩ := exists_iid (ULift.{w₁} ℕ) ν
  let e : ULift.{v} ℕ ≃ ULift.{w₁} ℕ := Equiv.ulift.trans Equiv.ulift.symm
  have hm (i : ULift.{v} ℕ) : MemLp (X (e i)) p P := (hX _).memLp hν
  exact ⟨Ω, _, P, fun i ↦ (hm i).toLp,
    (hi.precomp e.injective).congr fun i ↦ (hm i).coeFn_toLp.symm,
    fun i ↦ (hX _).congr (hm i).coeFn_toLp⟩

/-- **Circular Gaussians and real signs.** Fix a finite exponent `p ≥ 1`. Replacing independent
circular standard Gaussian coordinates by independent real signs, while keeping every vector
coefficient, is a complex-linear injection of norm at most `K` between the completed coefficient
spaces, uniformly over all complex Banach spaces, index sets and realizations, exactly when
`√π ≤ K`. -/
theorem forall_exists_injective_properComplexGaussianScalar_to_rademacher_iff
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (K : ℝ≥0) :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (ι : Type v) (Ω₁ : Type w₁) (Ω₂ : Type w₂) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
      (P : Measure Ω₁) (Q : Measure Ω₂) (g : ι → Lp ℂ p P) (r : ι → Lp ℂ p Q),
      iIndepFun (fun i ↦ ⇑(g i)) P → iIndepFun (fun i ↦ ⇑(r i)) Q →
      (∀ i, HasLaw (g i) properComplexGaussianScalar P) →
      (∀ i, HasLaw (r i) (rademacherMeasure.map Complex.ofReal) Q) →
      ∃ T : firstChaos g E →L[ℂ] firstChaos r E,
        Function.Injective T ∧ ‖T‖₊ ≤ K ∧ ∀ i x, T (chaosTerm g i x) = chaosTerm r i x) ↔
      √π ≤ K := by
  have hg := Measure.isStandardGaussianLaw_properComplexGaussianScalar
  have hiff : π / 2 ≤ K * ∫ z, ‖z‖ ∂properComplexGaussianScalar ↔ √π ≤ K := by
    rw [Probability.integral_norm_properComplexGaussianScalar, ← mul_div_assoc,
      div_le_div_iff_of_pos_right two_pos]
    nth_rw 1 [← Real.mul_self_sqrt Real.pi_pos.le]
    exact mul_le_mul_iff_left₀ (Real.sqrt_pos.2 Real.pi_pos)
  rw [← hiff]
  constructor
  · intro h
    have : IsProbabilityMeasure (rademacherMeasure.map Complex.ofReal) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    have hr : MemLp id p (rademacherMeasure.map Complex.ofReal) :=
      (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2
        (Measure.isUnitLaw_rademacherMeasure.memLp_id p).ofReal
    obtain ⟨Ω₁, _, P, a, hi, ha⟩ :=
      exists_iIndepFun_Lp.{v, w₁} properComplexGaussianScalar (hg.memLp_id hp)
    obtain ⟨Ω₂, _, Q, b, hj, hb⟩ := exists_iIndepFun_Lp.{v, w₂} _ hr
    exact (hi.forall_exists_injective_symmetric_to_rademacher_iff hj hg.symmetricLaw
      ha hb hp).1 fun E _ _ _ ↦ h E _ _ _ P Q a b hi hj ha hb
  · intro hK E _ _ _ ι Ω₁ Ω₂ _ _ P Q a b hi hj ha hb
    exact hi.exists_injective_symmetric_to_rademacher hj hg.symmetricLaw ha hb hp hK

end TauCeti
