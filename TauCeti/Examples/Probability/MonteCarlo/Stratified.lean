/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MonteCarlo.Stratified
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum
import TauCeti.Probability.Distributions.Uniform.Affine

/-!
# Stratified sampling of the uniform law on two halves of the unit interval

The uniform law on `(0, 1]` is cut at `1/2` and the observable is the identity. Each stratum has
weight `1/2` and conditional variance `1/48`.

* One point in each half, which is both proportional and Neyman allocation, gives variance `1/96`,
  against `1/24` for the mean of two independent points of the whole law
  (`TauCeti.Examples.integral_variance_stratifiedEstimator_halves`).
* All `N > 0` points in the upper half give variance `1/(192 N)`, a quarter of Neyman's bound
  `1/(48 N)`: the bound needs every stratum of nonzero weight and variance to be sampled
  (`TauCeti.Examples.variance_stratifiedEstimator_missing_half`).

The variance formulas need independent points. With the whole interval as the only stratum and two
points, both equal to `U`, the variance is `1/12`; with the points `U` and `1 - U` it is `0`. For
two independent points it is `1/24`
(`TauCeti.Examples.variance_stratifiedEstimator_same_point`,
`TauCeti.Examples.variance_stratifiedEstimator_reflected_point`).

A last example computes the mean `3/2` and the variance `5/4` on a space of four points.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open TauCeti.Probability

namespace TauCeti.Examples

/-- The two halves of the unit interval: `false` up to `1/2`, `true` above. -/
noncomputable def half (x : ℝ) : Bool := decide (1 / 2 < x)

/-- The left endpoint of a half. -/
noncomputable def halfLeft (h : Bool) : ℝ := if h then 1 / 2 else 0

theorem measurableSet_half (h : Bool) : MeasurableSet (half ⁻¹' {h}) := by
  cases h
  · simpa [half, preimage, Iic] using measurableSet_Iic (a := (1 / 2 : ℝ))
  · simpa [half, preimage, Ioi] using measurableSet_Ioi (a := (1 / 2 : ℝ))

private theorem inter_half (h : Bool) :
    Ioc 0 1 ∩ half ⁻¹' {h} = Ioc (halfLeft h) (halfLeft h + 1 / 2) := by
  ext x
  cases h <;> simp only [half, halfLeft, mem_inter_iff, mem_Ioc, mem_preimage, mem_singleton_iff,
    decide_eq_false_iff_not, decide_eq_true_eq, not_lt, ite_true, Bool.false_eq_true, ite_false] <;>
    constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> try refine ⟨?_, ?_⟩
  all_goals linarith [h.1, h.2]

private theorem uniformMeasure_eq_cond (a b : ℝ) : uniformMeasure a b = volume[|Ioc a b] := by
  rw [uniformMeasure_eq_smul, ProbabilityTheory.cond, Real.volume_Ioc]

/-- The uniform law conditioned on a half is the uniform law on that half. -/
theorem uniformMeasure_cond_half (h : Bool) :
    (uniformMeasure 0 1)[|half ⁻¹' {h}] = uniformMeasure (halfLeft h) (halfLeft h + 1 / 2) := by
  rw [uniformMeasure_eq_cond, uniformMeasure_eq_cond,
    cond_cond_eq_cond_inter' measurableSet_Ioc
    (measurableSet_half h) measure_Ioc_lt_top.ne, inter_half]

theorem stratumWeight_half (h : Bool) : (uniformMeasure 0 1).stratumWeight half h = 1 / 2 := by
  rw [stratumWeight_def, uniformMeasure_eq_cond, measureReal_def, cond_apply measurableSet_Ioc,
    inter_half]
  norm_num

theorem variance_cond_half (h : Bool) :
    Var[id; (uniformMeasure 0 1)[|half ⁻¹' {h}]] = 1 / 48 := by
  rw [uniformMeasure_cond_half, variance_id_uniformMeasure (by linarith)]
  ring

theorem memLp_id_uniformMeasure_zero_one : MemLp id 2 (uniformMeasure 0 1) := by
  have := isProbabilityMeasure_uniformMeasure (zero_lt_one' ℝ)
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [ae_mem_Ioc_uniformMeasure] with x hx
  simpa [abs_of_pos hx.1] using hx.2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Bool × ℕ → Ω → ℝ}

/-- One point in each half has the correct mean `1/2` and variance `1/96`, a quarter of the
variance `1/24` of the mean of two independent uniform points. -/
theorem integral_variance_stratifiedEstimator_halves
    (hX : ∀ k : Bool × ℕ, k.2 < 1 → HasLaw (X k) (uniformMeasure 0 1)[|half ⁻¹' {k.1}] P)
    (hindep : {k : Bool × ℕ | k.2 < 1}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    ∫ ω, (uniformMeasure 0 1).stratifiedEstimator half id (fun _ ↦ 1) X ω ∂P = 1 / 2 ∧
      Var[(uniformMeasure 0 1).stratifiedEstimator half id (fun _ ↦ 1) X; P] = 1 / 96 ∧
      Var[id; uniformMeasure 0 1] / 2 = 1 / 24 := by
  have := isProbabilityMeasure_uniformMeasure (zero_lt_one' ℝ)
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_stratifiedEstimator measurableSet_half
      (memLp_id_uniformMeasure_zero_one.integrable one_le_two) (by simp) hX]
    simp [integral_id_uniformMeasure]
  · rw [variance_stratifiedEstimator_of_proportional (N := 2) (by simp [stratumWeight_half])
      memLp_id_uniformMeasure_zero_one hX hindep]
    simp only [stratumWeight_half, variance_cond_half, Fintype.sum_bool]
    norm_num
  · rw [variance_id_uniformMeasure zero_le_one]
    norm_num

/-- One point in each half attains Neyman's bound. -/
theorem variance_stratifiedEstimator_halves_eq_neyman
    (hX : ∀ k : Bool × ℕ, k.2 < 1 → HasLaw (X k) (uniformMeasure 0 1)[|half ⁻¹' {k.1}] P)
    (hindep : {k : Bool × ℕ | k.2 < 1}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    Var[(uniformMeasure 0 1).stratifiedEstimator half id (fun _ ↦ 1) X; P] =
      (∑ h, (uniformMeasure 0 1).stratumWeight half h *
        √Var[id; (uniformMeasure 0 1)[|half ⁻¹' {h}]]) ^ 2 / (∑ _h : Bool, 1 : ℕ) := by
  refine (variance_stratifiedEstimator_eq_sq_sum_iff (by simp) memLp_id_uniformMeasure_zero_one
    hX hindep).2 fun h ↦ ?_
  simp only [stratumWeight_half, variance_cond_half, Fintype.sum_bool]
  push_cast
  ring

/-- With all `N` points in the upper half the variance is `1/(192 N)`, and Neyman's bound would be
`1/(48 N)`, which is larger if `0 < N`. -/
theorem variance_stratifiedEstimator_missing_half (N : ℕ)
    (hX : ∀ k : Bool × ℕ, k.2 < (if k.1 then N else 0) →
      HasLaw (X k) (uniformMeasure 0 1)[|half ⁻¹' {k.1}] P)
    (hindep : {k : Bool × ℕ | k.2 < if k.1 then N else 0}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    Var[(uniformMeasure 0 1).stratifiedEstimator half id (fun h ↦ if h then N else 0) X; P] =
        1 / (192 * N) ∧
      (∑ h, (uniformMeasure 0 1).stratumWeight half h *
        √Var[id; (uniformMeasure 0 1)[|half ⁻¹' {h}]]) ^ 2 / N = 1 / (48 * N) := by
  constructor
  · rw [variance_stratifiedEstimator memLp_id_uniformMeasure_zero_one hX hindep]
    simp only [stratumWeight_half, variance_cond_half, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, Nat.cast_zero, div_zero, add_zero]
    rw [one_div (192 * (N : ℝ)), mul_inv]
    ring
  · simp only [stratumWeight_half, variance_cond_half, Fintype.sum_bool]
    rw [← add_mul, mul_pow, Real.sq_sqrt (by norm_num), one_div (48 * (N : ℝ)), mul_inv]
    ring

/-- An observable that is constant on each stratum is estimated without error, whether or not the
points are independent. -/
theorem variance_stratifiedEstimator_of_factorsThrough {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] {Q : Measure α} {s : α → ι} {n : ι → ℕ} {Y : ι × ℕ → Ω → α} {g : ι → ℝ}
    (hf : AEMeasurable (fun x ↦ g (s x)) Q)
    (hY : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (Y k) Q[|s ⁻¹' {k.1}] P) :
    Var[Q.stratifiedEstimator s (fun x ↦ g (s x)) n Y; P] = 0 := by
  have hc (h : ι) : ∀ᵐ x ∂Q[|s ⁻¹' {h}], g (s x) = g h := by
    refine Measure.ae_smul_measure ?_ _
    have hm : NullMeasurableSet {x | ¬g (s x) = g h} Q :=
      hf.nullMeasurableSet_preimage (measurableSet_singleton (g h)).compl
    rw [ae_iff, Measure.restrict_apply₀ (hm.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    refine measure_mono_null (fun x hx ↦ hx.1 ?_) measure_empty
    rw [mem_singleton_iff.1 (mem_preimage.1 hx.2)]
  have hYc (k : ι × ℕ) (hk : k.2 < n k.1) : ∀ᵐ ω ∂P, g (s (Y k ω)) = g k.1 :=
    ae_of_ae_map (hY k hk).aemeasurable ((hY k hk).map_eq ▸ hc k.1)
  by_cases hn : ∀ h, n h = 0
  · have h0 : Q.stratifiedEstimator s (fun x ↦ g (s x)) n Y = 0 := by
      ext ω
      simp [stratifiedEstimator_eq_sum_range, hn]
    rw [h0, variance_zero]
  obtain ⟨h, hh⟩ := not_forall.1 hn
  have hk := hY (h, 0) (Nat.pos_of_ne_zero hh)
  have hconst : Q.stratifiedEstimator s (fun x ↦ g (s x)) n Y =ᵐ[P]
      fun _ ↦ ∑ h, Q.stratumWeight s h * ((n h : ℝ)⁻¹ * ∑ _j ∈ Finset.range (n h), g h) := by
    filter_upwards [ae_all_iff.2 fun h ↦ (Finset.range (n h)).eventually_all.2 fun j hj ↦
      hYc (h, j) (Finset.mem_range.1 hj)] with ω hω
    rw [stratifiedEstimator_eq_sum_range]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [Finset.sum_congr rfl (hω h)]
  rw [variance_congr hconst]
  by_cases h0 : Q (s ⁻¹' {h}) = 0 ∨ Q (s ⁻¹' {h}) = ⊤
  · have hP : P = 0 := by
      rw [← Measure.map_eq_zero_iff hk.aemeasurable, hk.map_eq]
      rcases h0 with h0 | h0
      · exact cond_eq_zero_of_meas_eq_zero h0
      · simp [ProbabilityTheory.cond, h0]
    simp [hP]
  · have := cond_isProbabilityMeasure_of_finite (not_or.1 h0).1 (not_or.1 h0).2
    have := hk.isProbabilityMeasure_iff.2 this
    simp [variance_eq_integral aemeasurable_const]

/-! ### Dependent points

The whole interval is the only stratum and receives two points of the uniform law. -/

private theorem uniformMeasure_cond_const (h : Unit) :
    (uniformMeasure 0 1)[|(fun _ : ℝ ↦ ()) ⁻¹' {h}] = uniformMeasure 0 1 := by
  have := isProbabilityMeasure_uniformMeasure (zero_lt_one' ℝ)
  simp

private theorem stratumWeight_const (h : Unit) :
    (uniformMeasure 0 1).stratumWeight (fun _ ↦ ()) h = 1 := by
  have := isProbabilityMeasure_uniformMeasure (zero_lt_one' ℝ)
  simp [stratumWeight_def]

/-- **The variance formula needs independent points**: if the two points in the interval are the
same uniform `U`, each has the law of the stratum, but the variance is `1/12`, while the formula
gives `1/24`. Proportional allocation then also loses against plain sampling, whose variance is
`1/24`. -/
theorem variance_stratifiedEstimator_same_point {U : Ω → ℝ}
    (hU : HasLaw U (uniformMeasure 0 1) P) :
    (∀ k : Unit × ℕ, HasLaw U (uniformMeasure 0 1)[|(fun _ : ℝ ↦ ()) ⁻¹' {k.1}] P) ∧
      Var[(uniformMeasure 0 1).stratifiedEstimator (fun _ ↦ ()) id (fun _ ↦ 2) fun _ ↦ U; P] =
        1 / 12 ∧
      ∑ h, (uniformMeasure 0 1).stratumWeight (fun _ ↦ ()) h ^ 2 *
        Var[id; (uniformMeasure 0 1)[|(fun _ : ℝ ↦ ()) ⁻¹' {h}]] / (2 : ℕ) = 1 / 24 := by
  have h1 : (uniformMeasure 0 1).stratifiedEstimator (fun _ ↦ ()) id (fun _ ↦ 2) (fun _ ↦ U) =
      U := by
    ext ω
    simp [stratifiedEstimator_eq_sum_range, stratumWeight_const]
  refine ⟨fun k ↦ by rwa [uniformMeasure_cond_const], ?_, ?_⟩
  · rw [h1, hU.variance_uniformMeasure zero_le_one]
    norm_num
  · simp only [uniformMeasure_cond_const, stratumWeight_const,
      variance_id_uniformMeasure zero_le_one, Finset.univ_unique, Finset.sum_singleton]
    norm_num

/-- **Neyman's lower bound needs independent points**: if the two points in the interval are a
uniform `U` and its reflection `1 - U`, each has the law of the stratum, but the estimate is
constant, so its variance `0` is below the bound `1/24`. -/
theorem variance_stratifiedEstimator_reflected_point {U : Ω → ℝ}
    (hU : HasLaw U (uniformMeasure 0 1) P) :
    (∀ k : Unit × ℕ, HasLaw (fun ω ↦ if k.2 = 0 then U ω else 1 - U ω)
        (uniformMeasure 0 1)[|(fun _ : ℝ ↦ ()) ⁻¹' {k.1}] P) ∧
      Var[(uniformMeasure 0 1).stratifiedEstimator (fun _ ↦ ()) id (fun _ ↦ 2)
        fun k ω ↦ if k.2 = 0 then U ω else 1 - U ω; P] = 0 ∧
      (∑ h, (uniformMeasure 0 1).stratumWeight (fun _ ↦ ()) h *
        √Var[id; (uniformMeasure 0 1)[|(fun _ : ℝ ↦ ()) ⁻¹' {h}]]) ^ 2 / 2 = 1 / 24 := by
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · rw [uniformMeasure_cond_const]
    by_cases hk : k.2 = 0
    · simpa [hk] using hU
    · have h1 : HasLaw (fun x : ℝ ↦ 1 + -1 * x) (uniformMeasure 0 1) (uniformMeasure 0 1) :=
        ⟨by fun_prop, by rw [uniformMeasure_map_affine_neg 0 1 1 (by norm_num)]; norm_num⟩
      simpa [hk, Function.comp_def, sub_eq_add_neg] using h1.comp hU
  · have h1 : (uniformMeasure 0 1).stratifiedEstimator (fun _ ↦ ()) id (fun _ ↦ 2)
        (fun k ω ↦ if k.2 = 0 then U ω else 1 - U ω) = fun _ ↦ 1 / 2 := by
      ext ω
      simp [stratifiedEstimator_eq_sum_range, stratumWeight_const, Finset.sum_range_succ]
    have := hU.isProbabilityMeasure_iff.2 (isProbabilityMeasure_uniformMeasure (zero_lt_one' ℝ))
    rw [h1]
    simp [variance_eq_integral aemeasurable_const]
  · simp only [uniformMeasure_cond_const, stratumWeight_const,
      variance_id_uniformMeasure zero_le_one, Finset.univ_unique, Finset.sum_singleton, one_mul]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num

/-! ### A space of four points -/

/-- The probability masses `1/6, 1/3, 1/4, 1/4` of the four points. -/
noncomputable def fourMass : Fin 4 → ℝ := ![1 / 6, 1 / 3, 1 / 4, 1 / 4]

private theorem fourMass_nonneg (i : Fin 4) : 0 ≤ fourMass i := by
  fin_cases i <;> norm_num [fourMass]

private theorem sum_ofReal_fourMass : ∑ i, ENNReal.ofReal (fourMass i) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ fourMass_nonneg i]
  norm_num [fourMass, Fin.sum_univ_four]

/-- The law on four points with masses `1/6, 1/3, 1/4, 1/4`. -/
noncomputable def fourLaw : Measure (Fin 4) :=
  (PMF.ofFintype (fun i ↦ ENNReal.ofReal (fourMass i)) sum_ofReal_fourMass).toMeasure

/-- The four masses define a probability measure. -/
instance : IsProbabilityMeasure fourLaw := PMF.toMeasure.isProbabilityMeasure _

/-- The observable `2, -1, 5, 1` on the four points. -/
def fourObs : Fin 4 → ℝ := ![2, -1, 5, 1]

/-- The strata `{0, 1}` and `{2, 3}`. -/
def fourStratum : Fin 4 → Fin 2 := ![0, 0, 1, 1]

private theorem fourLaw_real (i : Fin 4) : fourLaw.real {i} = fourMass i := by
  rw [fourLaw, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (fourMass_nonneg i)]

private theorem integral_cond_fourStratum (g : Fin 4 → ℝ) (h : Fin 2) :
    ∫ x, g x ∂fourLaw[|fourStratum ⁻¹' {h}] =
      (fourLaw.stratumWeight fourStratum h)⁻¹ *
        ∑ i, fourMass i * (fourStratum ⁻¹' {h}).indicator g i := by
  rw [ProbabilityTheory.cond, integral_smul_measure,
    ← integral_indicator (MeasurableSet.of_discrete),
    integral_fintype .of_finite, ENNReal.toReal_inv, stratumWeight_def, measureReal_def]
  simp only [fourLaw_real, smul_eq_mul]

private theorem stratumWeight_four (h : Fin 2) : fourLaw.stratumWeight fourStratum h = 1 / 2 := by
  have h1 : fourLaw.stratumWeight fourStratum h =
      ∑ i, fourMass i * (fourStratum ⁻¹' {h}).indicator (fun _ ↦ 1) i := by
    rw [stratumWeight_def, ← integral_indicator_one MeasurableSet.of_discrete,
      integral_fintype .of_finite]
    simp only [fourLaw_real, smul_eq_mul]
    rfl
  rw [h1]
  fin_cases h <;> norm_num [Fin.sum_univ_four, fourMass, fourStratum, indicator]

private theorem variance_cond_fourStratum (h : Fin 2) :
    Var[fourObs; fourLaw[|fourStratum ⁻¹' {h}]] = ![2, 4] h := by
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable, integral_cond_fourStratum,
    integral_cond_fourStratum, stratumWeight_four]
  fin_cases h <;> norm_num [Fin.sum_univ_four, fourMass, fourStratum, fourObs, indicator]

/-- Two points in the first stratum and one in the second estimate the mean `3/2` with
variance `5/4`. -/
theorem integral_variance_stratifiedEstimator_four {Y : Fin 2 × ℕ → Ω → Fin 4}
    (hY : ∀ k : Fin 2 × ℕ, k.2 < ![2, 1] k.1 → HasLaw (Y k) fourLaw[|fourStratum ⁻¹' {k.1}] P)
    (hindep : {k : Fin 2 × ℕ | k.2 < ![2, 1] k.1}.Pairwise fun k l ↦ Y k ⟂ᵢ[P] Y l) :
    ∫ ω, fourLaw.stratifiedEstimator fourStratum fourObs ![2, 1] Y ω ∂P = 3 / 2 ∧
      Var[fourLaw.stratifiedEstimator fourStratum fourObs ![2, 1] Y; P] = 5 / 4 := by
  constructor
  · rw [integral_stratifiedEstimator (fun _ ↦ .of_discrete) .of_finite
      (fun h _ ↦ by fin_cases h <;> simp) hY, integral_fintype .of_finite]
    simp only [fourLaw_real, smul_eq_mul]
    norm_num [Fin.sum_univ_four, fourMass, fourObs]
  · rw [variance_stratifiedEstimator .of_discrete hY hindep]
    simp only [stratumWeight_four, variance_cond_fourStratum, Fin.sum_univ_two]
    norm_num

end TauCeti.Examples
