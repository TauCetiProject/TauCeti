/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Martingale.Difference.Series
public import TauCeti.Probability.Process.Filtration.Measurable
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.Probability.Process.Filtration.Natural

/-!
# Martingale difference arrays

A martingale difference array on a measure space `(Ω, μ)` is a doubly indexed family of real
functions `X n j`, where row `n` has the finitely many entries `X n 0, …, X n (k n - 1)` and carries
its own filtration `ℱ n`. Entry `j` of row `n` is `ℱ n (j + 1)`-measurable, integrable, and has
conditional mean `0` given `ℱ n j`. Nothing relates the filtrations of different rows. This is the
setting of the central limit theorems for martingales, whose conclusions concern the row sums
`∑ j ∈ range (k n), X n j`.

This file defines the predicate and proves its basic stability and orthogonality properties: the
partial sums of a row form a martingale for the row's filtration, a martingale difference array
for `ℱ` stays one for any smaller filtration to which its entries are still adapted, multiplying
each entry by a factor measurable for the previous σ-algebra preserves the property as long as
the products stay integrable (in particular, stopping each row at a predictable time does), and
square-integrable entries of one row are orthogonal. It also builds the array of a single martingale
difference sequence scaled by a constant in each row, as in the central limit theorem, and the
array whose entries are integrable centred measurable functions of the terms of an independent
sequence.

## Main definitions

* `TauCeti.MeasureTheory.IsMartingaleDiffArray μ ℱ k X`: `X` is a martingale difference array
  with row lengths `k` for the row filtrations `ℱ`.

## Main results

* `TauCeti.MeasureTheory.IsMartingaleDiffArray.martingale_sum_range`: the partial sums of row `n`,
  frozen after time `k n`, form a martingale for `ℱ n`.
* `TauCeti.MeasureTheory.IsMartingaleDiffArray.smul_measure`: scaling the measure by a finite
  constant.
* `TauCeti.MeasureTheory.IsMartingaleDiffArray.of_filtration_le`: passing to a smaller
  filtration for which the entries are still adapted.
* `TauCeti.MeasureTheory.IsMartingaleDiffArray.of_forall_const`: from all constant row lengths to
  arbitrary ones.
* `TauCeti.MeasureTheory.IsMartingaleDiffArray.mul_left`,
  `TauCeti.MeasureTheory.IsMartingaleDiffArray.indicator`: multiplying entry `j` by an
  `ℱ n j`-measurable factor, provided the products stay integrable; for instance by the indicator
  of the event `{j < τ n}` of a predictable time `τ n`, which needs no integrability hypothesis.
* `TauCeti.MeasureTheory.IsMartingaleDiffArray.integral_sq_sum_range`: the second moment of a
  partial row sum of square-integrable entries is the sum of their second moments.
* `TauCeti.MeasureTheory.isMartingaleDiffArray_const_mul`: a martingale difference sequence,
  scaled by a constant in each row and cut to the row lengths, is a martingale difference array.
* `TauCeti.MeasureTheory.isMartingaleDiffArray_comp_succ_of_iIndepFun`: integrable centred
  measurable functions `g n j (U (j + 1))` of an independent sequence `U` form a martingale
  difference array for the natural filtration of `U`;
  `TauCeti.MeasureTheory.isMartingaleDiffArray_const_mul_succ_of_iIndepFun` is the case of
  independent centred variables scaled by a constant in each row.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, §8.2 (martingale difference
  arrays, p. 397).
* D. L. McLeish, *Dependent central limit theorems and invariance principles*, Ann. Probab. 2
  (1974).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

namespace MeasureTheory

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ 𝒢 : ℕ → Filtration ℕ m₀}
  {k : ℕ → ℕ} {X : ℕ → ℕ → Ω → ℝ}

/-- `X` is a **martingale difference array** with row lengths `k` for the row filtrations `ℱ`:
for every row `n` and every index `j < k n`, the entry `X n j` is `ℱ n (j + 1)`-measurable,
integrable, and its conditional expectation given `ℱ n j` vanishes almost everywhere. Entries with
`j ≥ k n` are not constrained, and the filtrations of different rows are unrelated. -/
structure IsMartingaleDiffArray (μ : Measure Ω) (ℱ : ℕ → Filtration ℕ m₀) (k : ℕ → ℕ)
    (X : ℕ → ℕ → Ω → ℝ) : Prop where
  /-- Entry `j` of row `n` is measurable for the next σ-algebra `ℱ n (j + 1)`. -/
  stronglyMeasurable ⦃n j : ℕ⦄ : j < k n → StronglyMeasurable[ℱ n (j + 1)] (X n j)
  /-- Every entry is integrable. -/
  integrable ⦃n j : ℕ⦄ : j < k n → Integrable (X n j) μ
  /-- Entry `j` of row `n` has conditional mean `0` given the previous σ-algebra `ℱ n j`. -/
  condExp_eq_zero ⦃n j : ℕ⦄ : j < k n → μ[X n j | ℱ n j] =ᵐ[μ] 0

namespace IsMartingaleDiffArray

/-! ### Measurability -/

/-- Entry `j` of row `n` is measurable for every later σ-algebra `ℱ n i`, `j < i`. -/
theorem measurable_of_lt (hX : IsMartingaleDiffArray μ ℱ k X) {n i j : ℕ} (hj : j < k n)
    (hji : j < i) : Measurable[ℱ n i] (X n j) :=
  ((hX.stronglyMeasurable hj).mono ((ℱ n).mono hji)).measurable

/-- Every entry of a martingale difference array is measurable. -/
theorem measurable (hX : IsMartingaleDiffArray μ ℱ k X) {n j : ℕ} (hj : j < k n) :
    Measurable (X n j) :=
  ((hX.stronglyMeasurable hj).mono ((ℱ n).le _)).measurable

/-- The row sums `∑_{j < k n} X n j` of a martingale difference array are measurable. -/
theorem measurable_sum_range (hX : IsMartingaleDiffArray μ ℱ k X) (n : ℕ) :
    Measurable fun ω ↦ ∑ j ∈ range (k n), X n j ω :=
  Finset.measurable_sum _ fun _ hj ↦ hX.measurable (mem_range.1 hj)

/-! ### Truncated rows

Replacing the entries of row `n` with index at least `c ≤ k n` by `0` gives a martingale difference
sequence indexed by all of `ℕ`, to which the results of
`TauCeti.Probability.Martingale.Difference.Series` apply. -/

private lemma stronglyMeasurable_truncate (hX : IsMartingaleDiffArray μ ℱ k X) {n c : ℕ}
    (hc : c ≤ k n) (j : ℕ) :
    StronglyMeasurable[ℱ n (j + 1)] (if j < c then X n j else 0) := by
  split_ifs with h
  · exact hX.stronglyMeasurable (h.trans_le hc)
  · exact stronglyMeasurable_zero

private lemma memLp_truncate {p : ENNReal} {n c : ℕ} (hX : ∀ j < c, MemLp (X n j) p μ) (j : ℕ) :
    MemLp (if j < c then X n j else 0) p μ := by
  split_ifs with h
  · exact hX j h
  · exact MemLp.zero

private lemma condExp_truncate (hX : IsMartingaleDiffArray μ ℱ k X) {n c : ℕ} (hc : c ≤ k n)
    (j : ℕ) : μ[if j < c then X n j else 0 | ℱ n j] =ᵐ[μ] 0 := by
  split_ifs with h
  · exact hX.condExp_eq_zero (h.trans_le hc)
  · rw [condExp_zero]

private lemma sum_range_truncate_apply (n c i : ℕ) (ω : Ω) :
    ∑ j ∈ range i, (if j < c then X n j else 0) ω = ∑ j ∈ range (min i c), X n j ω := by
  simp only [ite_apply, Pi.zero_apply, ← sum_filter]
  congr 1
  ext j
  simp [lt_min_iff]

/-- **Martingale property of the row sums.** The partial sums `∑_{j < min i (k n)} X n j` of row
`n`, which are constant from time `k n` on, form a martingale for the row filtration `ℱ n`. -/
theorem martingale_sum_range [IsFiniteMeasure μ] (hX : IsMartingaleDiffArray μ ℱ k X) (n : ℕ) :
    Martingale (fun i ω ↦ ∑ j ∈ range (min i (k n)), X n j ω) (ℱ n) μ := by
  have h := _root_.TauCeti.MeasureTheory.martingale_sum_range
    (hX.stronglyMeasurable_truncate (n := n) le_rfl)
    (fun j ↦ memLp_one_iff_integrable.1
      (memLp_truncate (n := n) (fun i hi ↦ memLp_one_iff_integrable.2 (hX.integrable hi)) j))
    (hX.condExp_truncate (n := n) le_rfl)
  simpa only [sum_range_truncate_apply] using h

/-- **Orthogonality of martingale differences.** For square-integrable entries, the second moment
of a partial row sum `∑_{j < i} X n j`, `i ≤ k n`, is the sum of the second moments of its
terms. -/
theorem integral_sq_sum_range [IsFiniteMeasure μ] (hX : IsMartingaleDiffArray μ ℱ k X)
    {n i : ℕ} (hi : i ≤ k n) (hL2 : ∀ j < i, MemLp (X n j) 2 μ) :
    ∫ ω, (∑ j ∈ range i, X n j ω) ^ 2 ∂μ = ∑ j ∈ range i, ∫ ω, X n j ω ^ 2 ∂μ := by
  have h := integral_sq_sum_range_of_condExp_eq_zero (hX.stronglyMeasurable_truncate hi)
    (memLp_truncate hL2)
    (hX.condExp_truncate hi) i
  simp only [sum_range_truncate_apply, min_self] at h
  rw [h]
  exact sum_congr rfl fun j hj ↦ by simp [mem_range.1 hj]

/-! ### Changing the measure, the filtration and the entries -/

/-- A martingale difference array stays one when the measure is scaled by a finite constant. -/
theorem smul_measure (hX : IsMartingaleDiffArray μ ℱ k X) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsMartingaleDiffArray (c • μ) ℱ k X where
  stronglyMeasurable := hX.stronglyMeasurable
  integrable _ _ hj := (hX.integrable hj).smul_measure hc
  condExp_eq_zero n j hj := (condExp_smul_measure hc (X n j) (ℱ n j)).trans
    (Measure.smul_absolutelyContinuous.ae_eq (hX.condExp_eq_zero hj))

/-- A martingale difference array for `ℱ` is one for any smaller filtration `𝒢 ≤ ℱ` for which
its entries are still adapted, for instance the filtration generated by the earlier entries of
each row. -/
theorem of_filtration_le (hX : IsMartingaleDiffArray μ ℱ k X) (h𝒢 : ∀ n, 𝒢 n ≤ ℱ n)
    (hX𝒢 : ∀ ⦃n j : ℕ⦄, j < k n → StronglyMeasurable[𝒢 n (j + 1)] (X n j)) :
    IsMartingaleDiffArray μ 𝒢 k X where
  stronglyMeasurable := hX𝒢
  integrable := hX.integrable
  condExp_eq_zero n j hj := by
    by_cases hσ : SigmaFinite (μ.trim ((ℱ n).le j))
    · -- By the tower property, `μ[X n j | 𝒢 n j] = μ[μ[X n j | ℱ n j] | 𝒢 n j] = μ[0 | 𝒢 n j]`.
      refine (condExp_condExp_of_le (h𝒢 n j) ((ℱ n).le j)).symm.trans ?_
      filter_upwards [condExp_congr_ae (m := 𝒢 n j) (hX.condExp_eq_zero hj)] with ω hω
      simp [hω]
    · -- Otherwise the trimmed measure on the smaller σ-algebra is not σ-finite either, and the
      -- conditional expectation is `0` by convention.
      have hσ𝒢 : ¬SigmaFinite (μ.trim ((𝒢 n).le j)) := fun h ↦
        hσ (sigmaFiniteTrim_mono ((ℱ n).le j) (h𝒢 n j))
      rw [condExp_of_not_sigmaFinite _ hσ𝒢]

/-- If `X` is a martingale difference array for every constant row length `K`, it is one for any row
lengths. -/
theorem of_forall_const (hX : ∀ K : ℕ, IsMartingaleDiffArray μ ℱ (fun _ ↦ K) X) (k : ℕ → ℕ) :
    IsMartingaleDiffArray μ ℱ k X where
  stronglyMeasurable _ j _ := (hX (j + 1)).stronglyMeasurable j.lt_succ_self
  integrable _ j _ := (hX (j + 1)).integrable j.lt_succ_self
  condExp_eq_zero _ j _ := (hX (j + 1)).condExp_eq_zero j.lt_succ_self

/-- Multiplying entry `j` of row `n` by an `ℱ n j`-measurable factor `H n j` keeps a martingale
difference array one, provided the products stay integrable (for instance when the factors are
bounded). This covers martingale transforms. -/
theorem mul_left (hX : IsMartingaleDiffArray μ ℱ k X) {H : ℕ → ℕ → Ω → ℝ}
    (hH : ∀ ⦃n j : ℕ⦄, j < k n → StronglyMeasurable[ℱ n j] (H n j))
    (hHX : ∀ ⦃n j : ℕ⦄, j < k n → Integrable (H n j * X n j) μ) :
    IsMartingaleDiffArray μ ℱ k fun n j ↦ H n j * X n j where
  stronglyMeasurable n j hj :=
    ((hH hj).mono ((ℱ n).mono j.le_succ)).mul (hX.stronglyMeasurable hj)
  integrable n j hj := hHX hj
  condExp_eq_zero n j hj := by
    simpa only [smul_eq_mul] using condExp_smul_eq_zero_of_condExp_eq_zero
      (hH hj).aestronglyMeasurable (by simpa only [smul_eq_mul] using hHX hj) (hX.integrable hj)
      (hX.condExp_eq_zero hj)

/-- **Stopping at a predictable time.** Keeping entry `j` of row `n` only on an event `A n j`
of the previous σ-algebra `ℱ n j`, and replacing it by `0` elsewhere, keeps a martingale difference
array one. With `A n j = {j < τ n}` for a random index `τ n` whose events `{j < τ n}` lie in
`ℱ n j`, this stops each row at the predictable time `τ n`. -/
theorem indicator (hX : IsMartingaleDiffArray μ ℱ k X) {A : ℕ → ℕ → Set Ω}
    (hA : ∀ ⦃n j : ℕ⦄, j < k n → MeasurableSet[ℱ n j] (A n j)) :
    IsMartingaleDiffArray μ ℱ k fun n j ↦ (A n j).indicator (X n j) where
  stronglyMeasurable n j hj :=
    (hX.stronglyMeasurable hj).indicator ((ℱ n).mono j.le_succ _ (hA hj))
  integrable n j hj := (hX.integrable hj).indicator ((ℱ n).le j _ (hA hj))
  condExp_eq_zero n j hj := by
    filter_upwards [condExp_indicator (hX.integrable hj) (hA hj), hX.condExp_eq_zero hj]
      with ω h₁ h₂
    simp [h₁, h₂]

end IsMartingaleDiffArray

/-! ### Arrays built from a single sequence -/

/-- A sequence `Y` of martingale differences for a filtration `ℱ` gives a martingale difference
array for the constant row filtration `ℱ`: row `n` consists of the first `k n` terms, each
multiplied by the constant `c n`. With `c n = (√n)⁻¹` and `k n = n` this is the normalization of
the central limit theorem. -/
theorem isMartingaleDiffArray_const_mul {ℱ : Filtration ℕ m₀} {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Y j)) (hint : ∀ j, Integrable (Y j) μ)
    (hc : ∀ j, μ[Y j | ℱ j] =ᵐ[μ] 0) (k : ℕ → ℕ) (c : ℕ → ℝ) :
    IsMartingaleDiffArray μ (fun _ ↦ ℱ) k fun n j ω ↦ c n * Y j ω := by
  have hY' : IsMartingaleDiffArray μ (fun _ ↦ ℱ) k fun _ j ↦ Y j :=
    ⟨fun _ j _ ↦ hY j, fun _ j _ ↦ hint j, fun _ j _ ↦ hc j⟩
  exact hY'.mul_left (H := fun n _ _ ↦ c n) (fun _ _ _ ↦ stronglyMeasurable_const)
    fun _ j _ ↦ (hint j).const_mul _

/-- **Centred functions of an independent sequence form a martingale difference array.** Let `U`
be an independent sequence of measurable maps `U j` into measurable spaces `E j`, and let `g n j`,
for `j < k n`, be measurable functions on `E (j + 1)` such that `g n j (U (j + 1))` is integrable
with mean `0`. Then the entries `g n j (U (j + 1))` form a martingale difference array with row
lengths `k`, every row carrying the natural filtration
`MeasureTheory.Filtration.naturalOfMeasurable` of `U`. The index is shifted because the natural
filtration at time `j` contains `U j`; the term `U 0` only enters the filtration. -/
theorem isMartingaleDiffArray_comp_succ_of_iIndepFun {E : ℕ → Type*} [∀ j, MeasurableSpace (E j)]
    {U : ∀ j, Ω → E j} (hUm : ∀ j, Measurable (U j)) (hind : iIndepFun U μ)
    {g : ℕ → ∀ j, E (j + 1) → ℝ} (hg : ∀ ⦃n j : ℕ⦄, j < k n → Measurable (g n j))
    (hint : ∀ ⦃n j : ℕ⦄, j < k n → Integrable (fun ω ↦ g n j (U (j + 1) ω)) μ)
    (hmean : ∀ ⦃n j : ℕ⦄, j < k n → ∫ ω, g n j (U (j + 1) ω) ∂μ = 0) :
    IsMartingaleDiffArray μ (fun _ ↦ Filtration.naturalOfMeasurable U hUm) k
      fun n j ω ↦ g n j (U (j + 1) ω) where
  stronglyMeasurable _ j hj := ((hg hj).comp
    ((Filtration.naturalOfMeasurable_le_iff U hUm _).1 le_rfl (j + 1))).stronglyMeasurable
  integrable := hint
  condExp_eq_zero _ j hj :=
    (hind.condExp_comp_naturalOfMeasurable_ae_eq_of_lt hUm j.lt_succ_self
      (hg hj).aestronglyMeasurable).trans (.of_forall fun _ ↦ hmean hj)

/-- For independent `ξ 0, ξ 1, …`, those with positive index being integrable and centred, the array
`c n * ξ (j + 1)` is a martingale difference array for the filtration `σ(ξ 0, …, ξ j)`, with any row
lengths. -/
theorem isMartingaleDiffArray_const_mul_succ_of_iIndepFun {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ j, StronglyMeasurable (ξ j)) (hind : iIndepFun ξ μ)
    (hint : ∀ j, Integrable (ξ (j + 1)) μ) (hmean : ∀ j, μ[ξ (j + 1)] = 0) (k : ℕ → ℕ)
    (c : ℕ → ℝ) :
    IsMartingaleDiffArray μ (fun _ ↦ Filtration.natural ξ hξ) k fun n j ω ↦ c n * ξ (j + 1) ω := by
  rw [Filtration.natural_eq_naturalOfMeasurable]
  refine isMartingaleDiffArray_comp_succ_of_iIndepFun _ hind (g := fun n _ x ↦ c n * x)
    (fun n _ _ ↦ measurable_const_mul (c n)) (fun n j _ ↦ (hint j).const_mul (c n))
    fun n j _ ↦ ?_
  rw [integral_const_mul, hmean j, mul_zero]

end MeasureTheory

end TauCeti
