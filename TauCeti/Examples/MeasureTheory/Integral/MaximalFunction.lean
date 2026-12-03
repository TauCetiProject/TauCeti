/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator

/-!
# The maximal inequalities in degenerate cases

This file tests the constants of the Hardy–Littlewood maximal inequalities
(`TauCeti.maximalFunction`) on two degenerate configurations, where the inequalities can be read
off exactly.

## Dimension zero

On a zero-dimensional real normed space `E`, every ball of positive radius is the whole space, so
`M f = ‖f‖ₑ` (`TauCeti.maximalFunction_of_subsingleton`). The maximal operator then preserves the
`Lᵖ` norm of every function, for every `p` (`eLpNorm_maximalFunction_of_subsingleton`): the strong
type `(p, p)` inequality holds with constant `1`, and `1` is its norm. The constant
`TauCeti.maximalFunctionConst n p = (2 p 2 ^ (p - 1) / (p - 1)) 4 ⁿ` of the general inequality
`TauCeti.lintegral_rpow_maximalFunction_le` exceeds `1` for every `n` and every `1 < p`
(`TauCeti.one_lt_maximalFunctionConst`); at `n = 0` and `p = 2` it is `8`
(`maximalFunctionConst_zero_two`). So that constant is a bound, not the norm of `M`.

## The vector-valued inequality on special families

The vector-valued maximal inequality of Fefferman and Stein bounds, for `1 < p, r < ∞`,

`∫⁻ (∑' i, (M fᵢ) ^ r) ^ (p / r) ≤ C ∫⁻ (∑' i, ‖fᵢ‖ₑ ^ r) ^ (p / r)`

(`TauCeti.lintegral_tsum_maximalFunction_rpow_le`,
`TauCeti.lintegral_rpow_tsum_maximalFunction_rpow_le_of_exponent_lt` and
`TauCeti.lintegral_rpow_tsum_maximalFunction_rpow_le_of_lt_exponent` give such `C`); it fails
when `p ≤ 1` or `r ≤ 1`. Two families test its constant against the scalar inequality. The lemmas
below take the vector-valued inequality with constant `C` as a hypothesis, so they only need
`0 < r` (and `0 < p` for the disjoint pieces).

* **A single function.** For the family `Pi.single i g`, with one nonzero member `g`, both sides
  are the two sides of the scalar inequality for `g`
  (`lintegral_rpow_tsum_maximalFunction_pi_single`,
  `TauCeti.lintegral_rpow_tsum_eNorm_pi_single`). So a constant `C` of the vector-valued
  inequality, for families indexed by any nonempty type, is a constant of the scalar strong type
  `(p, p)` inequality
  (`lintegral_rpow_maximalFunction_le_of_forall_lintegral_rpow_tsum_le`): the vector-valued
  constant is at least the scalar one.
* **Disjoint pieces.** For pairwise disjoint measurable sets `Qᵢ` and the pieces `1_{Qᵢ} g`, at
  most one piece is nonzero at each point, so the right side is the integral of `‖g‖ₑ ^ p` over
  `⋃ i, Qᵢ` (`TauCeti.lintegral_rpow_tsum_eNorm_indicator_rpow`), while the left side dominates
  the scalar left side `∫⁻ (M (1_{Qⱼ} g)) ^ p` of every piece
  (`lintegral_rpow_maximalFunction_le_lintegral_rpow_tsum`). So a constant `C` of the
  vector-valued inequality bounds `∫⁻ (M (1_{Qⱼ} g)) ^ p` by `C ∫⁻_{⋃ i, Qᵢ} ‖g‖ₑ ^ p` for every
  `j` (`lintegral_rpow_maximalFunction_indicator_le_of_forall_lintegral_rpow_tsum_le`). This
  right side integrates over the whole union `⋃ i, Qᵢ`, not only over `Qⱼ`, so the per-piece
  bound is weaker than the scalar bound `C ∫⁻ ‖1_{Qⱼ} g‖ₑ ^ p`.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press, 1970, Chapter I, §1, Theorem 1.
* C. Fefferman, E. M. Stein, *Some maximal inequalities*, Amer. J. Math. **93** (1971), 107–115,
  Theorem 1.
-/

open Function MeasureTheory Set
open scoped ENNReal

public section

namespace TauCeti.Examples.MaximalFunction

/-! ### Dimension zero -/

section DimensionZero

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [TopologicalSpace F]
  [ContinuousENorm F] (μ : Measure X) [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ]

/-- **The maximal operator in dimension zero.** On a space with at most one point, such as a
zero-dimensional real normed space (`Module.finrank_zero_iff`), where `M f = ‖f‖ₑ`, the maximal
function has the same `Lᵖ` norm as the function, for every exponent: the strong type `(p, p)`
inequality holds with constant `1`. -/
theorem eLpNorm_maximalFunction_of_subsingleton [Subsingleton X] (f : X → F) (p : ℝ≥0∞) :
    eLpNorm (maximalFunction μ f) p μ = eLpNorm f p μ := by
  rw [maximalFunction_of_subsingleton μ f, eLpNorm_eNorm f
    (stronglyMeasurable_const' fun x y => congrArg f (Subsingleton.elim x y)).aestronglyMeasurable]

end DimensionZero

/-- In dimension `0` and at `p = 2` the constant of the strong type `(p, p)` maximal inequality is
`2 · 2 · 2 / 1 · 4 ^ 0 = 8`. -/
theorem maximalFunctionConst_zero_two : maximalFunctionConst 0 2 = 8 := by
  rw [maximalFunctionConst_def]
  norm_num

/-! ### The vector-valued inequality for a single function -/

variable {X F ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [TopologicalSpace F]
  [ESeminormedAddMonoid F] (μ : Measure X)

/-- The left side of the vector-valued maximal inequality for the family `Pi.single i g` is the
left side `∫⁻ (M g) ^ p` of the scalar inequality. -/
theorem lintegral_rpow_tsum_maximalFunction_pi_single [DecidableEq ι] (i : ι) (g : X → F)
    {r : ℝ} (hr : 0 < r) (p : ℝ) :
    ∫⁻ x, (∑' j, maximalFunction μ ((Pi.single i g : ι → X → F) j) x ^ r) ^ (p / r) ∂μ =
      ∫⁻ x, maximalFunction μ g x ^ p ∂μ := by
  have hsum (x : X) :
      ∑' j, maximalFunction μ ((Pi.single i g : ι → X → F) j) x ^ r = maximalFunction μ g x ^ r :=
    (tsum_congr fun j => Pi.apply_single (fun _ (h : X → F) => maximalFunction μ h x ^ r)
      (fun _ => by rw [maximalFunction_zero, ENNReal.zero_rpow_of_pos hr]) i g j).trans
      (tsum_pi_single _ _)
  simp_rw [hsum, ENNReal.rpow_rpow_div hr.ne']

/-- **The vector-valued constant is a scalar constant.** If `C` is a constant of the vector-valued
maximal inequality in `Lᵖ(ℓʳ)`, `0 < r`, for all families indexed by a nonempty type `ι`, then `C`
is a constant of the scalar strong type `(p, p)` inequality: testing the vector-valued inequality
on the family `Pi.single i g` gives `∫⁻ (M g) ^ p ≤ C ∫⁻ ‖g‖ₑ ^ p`. -/
theorem lintegral_rpow_maximalFunction_le_of_forall_lintegral_rpow_tsum_le [Nonempty ι] {r p : ℝ}
    (hr : 0 < r) {C : ℝ≥0∞}
    (hC : ∀ f : ι → X → F, (∀ i, AEMeasurable (fun x => ‖f i x‖ₑ) μ) →
      ∫⁻ x, (∑' i, maximalFunction μ (f i) x ^ r) ^ (p / r) ∂μ ≤
        C * ∫⁻ x, (∑' i, ‖f i x‖ₑ ^ r) ^ (p / r) ∂μ)
    {g : X → F} (hg : AEMeasurable (fun x => ‖g x‖ₑ) μ) :
    ∫⁻ x, maximalFunction μ g x ^ p ∂μ ≤ C * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hf : ∀ j, AEMeasurable (fun x => ‖(Pi.single i g : ι → X → F) j x‖ₑ) μ := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simpa using hg
    · simp [Pi.single_eq_of_ne hj]
  simpa only [lintegral_rpow_tsum_maximalFunction_pi_single μ i g hr,
    lintegral_rpow_tsum_eNorm_pi_single μ i g hr] using hC _ hf

/-! ### The vector-valued inequality on disjoint pieces -/

/-- Each member of a family contributes to the left side of the vector-valued maximal inequality:
for `0 < r` and `0 ≤ p`, `∫⁻ (M fⱼ) ^ p ≤ ∫⁻ (∑' i, (M fᵢ) ^ r) ^ (p / r)`. -/
theorem lintegral_rpow_maximalFunction_le_lintegral_rpow_tsum (f : ι → X → F) (j : ι) {r p : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) :
    ∫⁻ x, maximalFunction μ (f j) x ^ p ∂μ ≤
      ∫⁻ x, (∑' i, maximalFunction μ (f i) x ^ r) ^ (p / r) ∂μ :=
  lintegral_mono fun x =>
    ENNReal.rpow_le_rpow_tsum_rpow_div (fun i => maximalFunction μ (f i) x) j hr hp

/-- **The vector-valued inequality on disjoint pieces.** If `C` is a constant of the vector-valued
maximal inequality in `Lᵖ(ℓʳ)`, `0 < r` and `0 < p`, for families indexed by a type `ι`,
then for pairwise disjoint measurable sets `Qᵢ` the maximal function of every piece `1_{Qⱼ} g`
satisfies `∫⁻ (M (1_{Qⱼ} g)) ^ p ≤ C ∫⁻_{⋃ i, Qᵢ} ‖g‖ₑ ^ p`: the right side of the
vector-valued inequality for the pieces is that of the scalar inequality for `1_{⋃ i, Qᵢ} g`, and
its left side dominates the scalar left side of each piece. -/
theorem lintegral_rpow_maximalFunction_indicator_le_of_forall_lintegral_rpow_tsum_le {r p : ℝ}
    (hr : 0 < r) (hp : 0 < p) {C : ℝ≥0∞}
    (hC : ∀ f : ι → X → F, (∀ i, AEMeasurable (fun x => ‖f i x‖ₑ) μ) →
      ∫⁻ x, (∑' i, maximalFunction μ (f i) x ^ r) ^ (p / r) ∂μ ≤
        C * ∫⁻ x, (∑' i, ‖f i x‖ₑ ^ r) ^ (p / r) ∂μ)
    {Q : ι → Set X} (hQ : Pairwise (Disjoint on Q)) (hQm : ∀ i, MeasurableSet (Q i)) {g : X → F}
    (hg : AEMeasurable (fun x => ‖g x‖ₑ) μ) (j : ι) :
    ∫⁻ x, maximalFunction μ ((Q j).indicator g) x ^ p ∂μ ≤ C * ∫⁻ x in ⋃ i, Q i, ‖g x‖ₑ ^ p ∂μ := by
  have hf : ∀ i, AEMeasurable (fun x => ‖(Q i).indicator g x‖ₑ) μ := fun i => by
    simpa only [eNorm_indicator_eq_indicator_eNorm] using hg.indicator (hQm i)
  calc ∫⁻ x, maximalFunction μ ((Q j).indicator g) x ^ p ∂μ
      ≤ ∫⁻ x, (∑' i, maximalFunction μ ((Q i).indicator g) x ^ r) ^ (p / r) ∂μ :=
        lintegral_rpow_maximalFunction_le_lintegral_rpow_tsum μ (fun i => (Q i).indicator g) j hr
          hp.le
    _ ≤ C * ∫⁻ x, (∑' i, ‖(Q i).indicator g x‖ₑ ^ r) ^ (p / r) ∂μ := hC _ hf
    _ ≤ C * ∫⁻ x in ⋃ i, Q i, ‖g x‖ₑ ^ p ∂μ := by
        simp_rw [rpow_tsum_eNorm_indicator_rpow hQ g hr hp]
        exact mul_le_mul_right (lintegral_indicator_le _ _) C

end TauCeti.Examples.MaximalFunction
