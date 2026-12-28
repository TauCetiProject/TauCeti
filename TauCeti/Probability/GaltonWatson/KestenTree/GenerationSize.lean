/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Immigration
public import TauCeti.Probability.GaltonWatson.KestenTree.Basic
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.SizeBias
import TauCeti.Probability.Moments.Variance.SecondMoment

/-!
# The generation sizes of Kesten's tree

Let `ν` be an offspring law with mean `m ∈ (0, ∞)` and extended variance `σ² ∈ [0, ∞]`, and let
`Z n` be the number of vertices at depth `n` of Kesten's tree. One of these vertices is on the
spine. The others are the children of the `Z (n - 1) - 1` vertices off the spine at the previous
depth, and those of the previous spine vertex which are not on the spine. The number of children of
the spine vertex is size-biased, so `n ↦ Z n - 1` is a Bienaymé–Galton–Watson (BGW) process with
immigration, whose immigration law is the size-biased offspring law shifted down by one.

This gives the mean generation sizes: `E Z n = m ^ n + (σ² / m) (1 + m + ⋯ + m ^ (n - 1))`, which is
`1 + n σ²` for a critical offspring law. By contrast, the generation sizes of the critical BGW tree
have mean `1`. No second moment is assumed: when `σ² = ∞`, the mean of `Z n` is infinite for every
`n ≥ 1`.

## Main statements

* `MeasureTheory.Measure.map_generationSize_kestenLaw`: the sequence of generation sizes has the law
  of one plus a BGW process with immigration.
* `MeasureTheory.Measure.isGaltonWatsonImmigration_generationSize_sub_one_kestenLaw`: the
  generation sizes minus one form a BGW process with immigration.
* `MeasureTheory.Measure.lintegral_generationSize_kestenLaw_eq_pow_add`: the mean generation sizes
  for every offspring mean `m ∈ (0, ∞)`, and
  `MeasureTheory.Measure.lintegral_generationSize_kestenLaw_eq_top_iff`: when they are infinite.
* `MeasureTheory.Measure.lintegral_generationSize_kestenLaw`: the critical case `1 + n σ²`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), §5, (5.7).
* R. Lyons, Y. Peres, *Probability on Trees and Networks*, §12.1.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.LocallyFiniteTree TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {ν ρ : Measure ℕ} [IsProbabilityMeasure ν]

/-! ### The generation sizes as a process with immigration -/

section Immigration

variable [IsProbabilityMeasure ρ]

/-- **The law of the generation sizes of Kesten's tree.** It is the law of one plus the BGW process
with offspring law `ν` whose immigration law `ρ` is the size-biased offspring law, with mass
`k ν {k} / m` at `k`, shifted down by one. Since `ρ` is a probability measure, the offspring mean
`m` lies in `(0, ∞)`. -/
theorem map_generationSize_kestenLaw
    (hρ : ρ = (ν.weighted fun k : ℕ ↦ (k : ℝ≥0)).map (· - 1)) :
    (kestenLaw ν).map (fun (T : LocallyFiniteTree) (n : ℕ) ↦ T.generationSize n) =
      (markovChainLaw (dirac 0) (ν.immigrationKernel ρ)).map fun x n ↦ x n + 1 := by
  obtain ⟨hm, hm'⟩ :=
    isProbabilityMeasure_map_weighted_sub_one_iff.1 (hρ ▸ ‹IsProbabilityMeasure ρ›)
  have hpath : Measurable fun (T : LocallyFiniteTree) (n : ℕ) ↦ T.generationSize n := by
    fun_prop
  have hlaw := isGaltonWatson_iff.1 (isGaltonWatson_generationSize ν)
  refine measure_eq_of_prefixProj_map_eq fun n ↦ Measure.ext fun A hA ↦ ?_
  have hs : MeasurableSet[Filtration.piLE n] (prefixProj ℕ n ⁻¹' A) := by
    refine (@measurable_pi_iff _ _ _ (Filtration.piLE n) _ _).2 (fun i ↦ ?_) hA
    simpa only [prefixProj_apply] using (Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℕ) i.val).mono
      (Filtration.piLE.mono i.is_lt.le) le_rfl
  have hs' : MeasurableSet (prefixProj ℕ n ⁻¹' A) := Filtration.le _ n _ hs
  have hdens : Measurable fun x : ℕ → ℕ ↦ (x n : ℝ≥0∞) / offspringMean ν ^ n := by fun_prop
  -- An event on the first `n` generation sizes is read off the truncation at height `n`.
  have htrunc : (fun (T : LocallyFiniteTree) (k : ℕ) ↦ T.generationSize k) ⁻¹'
      (prefixProj ℕ n ⁻¹' A) =
        truncate n ⁻¹' {t | (fun i : Fin n ↦ t.generationSize i) ∈ A} := by
    ext T
    have h : prefixProj ℕ n (fun k ↦ T.generationSize k) =
        fun i : Fin n ↦ (T.truncate n).generationSize i := by
      ext i
      simp [prefixProj_apply, generationSize_truncate, i.is_lt.le]
    simp [h]
  rw [map_apply (measurable_prefixProj n) hA, map_apply (measurable_prefixProj n) hA,
    markovChainLaw_immigrationKernel_map_add_one_apply hρ n hs, ← hlaw.map_eq,
    setLIntegral_map hs' hdens hpath, map_apply hpath hs', htrunc,
    kestenLaw_preimage_truncate hm hm']

/-- Under the law of Kesten's tree, the numbers of vertices off the spine at each depth, which are
the generation sizes minus one, form a BGW process with immigration. The offspring law is `ν` and
the immigration law `ρ` is the size-biased offspring law shifted down by one: the immigrants are the
children of the previous spine vertex which are not on the spine. -/
theorem isGaltonWatsonImmigration_generationSize_sub_one_kestenLaw
    (hρ : ρ = (ν.weighted fun k : ℕ ↦ (k : ℝ≥0)).map (· - 1)) :
    IsGaltonWatsonImmigration ν ρ (fun (n : ℕ) (T : LocallyFiniteTree) ↦ T.generationSize n - 1)
      (kestenLaw ν) := by
  have hpath : Measurable fun (T : LocallyFiniteTree) (n : ℕ) ↦ T.generationSize n := by
    fun_prop
  have hsub : Measurable fun (x : ℕ → ℕ) (n : ℕ) ↦ x n - 1 := by fun_prop
  refine isGaltonWatsonImmigration_iff.2 ⟨(hsub.comp hpath).aemeasurable, ?_⟩
  have h := congrArg (map fun (x : ℕ → ℕ) (n : ℕ) ↦ x n - 1) (map_generationSize_kestenLaw hρ)
  rw [map_map hsub hpath, map_map hsub (by fun_prop)] at h
  simpa [Function.comp_def] using h

end Immigration

/-! ### Mean generation sizes -/

/-- **The mean generation sizes of Kesten's tree.** For an offspring law of mean `m ∈ (0, ∞)` and
extended variance `σ²`, the mean number of vertices at depth `n` is
`m ^ n + (σ² / m) (1 + m + ⋯ + m ^ (n - 1))`, in `[0, ∞]`. When `m` is `0` or `∞`, `kestenLaw ν` is
zero and the formula fails. -/
theorem lintegral_generationSize_kestenLaw_eq_pow_add (hm : offspringMean ν ≠ 0)
    (hm' : offspringMean ν ≠ ∞) (n : ℕ) :
    ∫⁻ T, (T.generationSize n : ℝ≥0∞) ∂kestenLaw ν =
      offspringMean ν ^ n + eVar[fun k : ℕ ↦ (k : ℝ); ν] / offspringMean ν *
        ∑ i ∈ Finset.range n, offspringMean ν ^ i := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (ν.weighted fun k : ℕ ↦ (k : ℝ≥0)).map (· - 1) := ⟨_, rfl⟩
  have : IsProbabilityMeasure ρ :=
    hρ ▸ isProbabilityMeasure_map_weighted_sub_one_iff.2 ⟨hm, hm'⟩
  -- One more than the mean number of immigrants is the mean of the size-biased law.
  have hmean : ∫⁻ k, (k : ℝ≥0∞) ∂ρ + 1 =
      eVar[fun k : ℕ ↦ (k : ℝ); ν] / offspringMean ν + offspringMean ν := by
    rw [← offspringMean_weighted ν hm', ← map_add_one_map_weighted_sub_one, ← hρ,
      offspringMean_def, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [lintegral_add_right _ measurable_const, lintegral_one, measure_univ]
  have hpath : Measurable fun (T : LocallyFiniteTree) (n : ℕ) ↦ T.generationSize n := by
    fun_prop
  have hsize : ∫⁻ T, (T.generationSize n : ℝ≥0∞) ∂kestenLaw ν =
      (∫⁻ k, (k : ℝ≥0∞) ∂ρ) * ∑ i ∈ Finset.range n, offspringMean ν ^ i + 1 := by
    rw [← isGaltonWatsonImmigration_coord.lintegral_eq (ν := ν) (ρ := ρ) n,
      ← lintegral_map (f := fun x : ℕ → ℕ ↦ (x n : ℝ≥0∞)) (by fun_prop) hpath,
      map_generationSize_kestenLaw hρ, lintegral_map (by fun_prop) (by fun_prop)]
    simp [lintegral_add_right]
  have hS : ∑ i ∈ Finset.range n, offspringMean ν ^ i ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.pow_ne_top hm'
  have hgeom := (geom_sum_succ (x := offspringMean ν) (n := n)).symm.trans
    (geom_sum_succ' (x := offspringMean ν) (n := n))
  rw [hsize]
  set m := offspringMean ν
  set S := ∑ i ∈ Finset.range n, m ^ i
  set I := ∫⁻ k, (k : ℝ≥0∞) ∂ρ
  set v := eVar[fun k : ℕ ↦ (k : ℝ); ν] / m
  -- Add `S = 1 + m + ⋯ + m ^ (n - 1)` to both sides and use `m S + 1 = m ^ n + S`.
  refine (ENNReal.add_left_inj hS).1 ?_
  calc I * S + 1 + S = (I + 1) * S + 1 := by ring
    _ = v * S + (m * S + 1) := by rw [hmean]; ring
    _ = m ^ n + v * S + S := by rw [hgeom]; ring

/-- **The mean generation sizes of Kesten's tree, critical case** (Janson, (5.7)). For a critical
offspring law of extended variance `σ²`, the mean number of vertices at depth `n` is `1 + n σ²`, in
`[0, ∞]`. For `σ² = ∞` it is infinite as soon as `n ≠ 0`. -/
theorem lintegral_generationSize_kestenLaw (hcrit : offspringMean ν = 1) (n : ℕ) :
    ∫⁻ T, (T.generationSize n : ℝ≥0∞) ∂kestenLaw ν = 1 + n * eVar[fun k : ℕ ↦ (k : ℝ); ν] := by
  rw [lintegral_generationSize_kestenLaw_eq_pow_add (by simp [hcrit]) (by simp [hcrit])]
  simp [hcrit, mul_comm]

/-- For an offspring law of finite mean, the mean number of vertices of Kesten's tree at depth `n`
is infinite exactly when `n ≠ 0` and the offspring law has infinite second moment. For an offspring
law of infinite mean, `kestenLaw ν` is zero. -/
theorem lintegral_generationSize_kestenLaw_eq_top_iff
    (hm' : offspringMean ν ≠ ∞) {n : ℕ} :
    ∫⁻ T, (T.generationSize n : ℝ≥0∞) ∂kestenLaw ν = ∞ ↔
      n ≠ 0 ∧ ∫⁻ k, (k : ℝ≥0∞) ^ 2 ∂ν = ∞ := by
  by_cases hm : offspringMean ν = 0
  · rw [kestenLaw_eq_zero_iff.2 (.inl hm), eq_dirac_zero_of_offspringMean_eq_zero hm]
    simp
  have hsq := (measurable_of_countable fun k : ℕ ↦ (k : ℝ≥0)).aemeasurable
    (μ := ν).lintegral_coe_sq_eq_evariance_add
  simp only [ENNReal.coe_natCast, NNReal.coe_natCast, ← offspringMean_def] at hsq
  have hS : ∑ i ∈ Finset.range n, offspringMean ν ^ i = 0 ↔ n = 0 := by
    cases n <;> simp [Finset.sum_range_succ']
  have hS' : ∑ i ∈ Finset.range n, offspringMean ν ^ i ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.pow_ne_top hm'
  rw [lintegral_generationSize_kestenLaw_eq_pow_add hm hm', hsq]
  simp [ENNReal.mul_eq_top, hS, hS', hm, hm', and_comm]

end MeasureTheory.Measure
