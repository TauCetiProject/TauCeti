/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The lopsided Lovász local lemma

Let `A : ι → Set Ω` be finitely many events in a probability space, let `Γ : ι → Finset ι` assign
to every index a set of neighbours, and let `x : ι → ℝ` be weights with `x i ≤ 1`. The *lopsided
local lemma* says that if, for every `i` and every finite set `S` of indices avoiding `i` and `Γ i`,

  `μ.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * μ.real (⋂ j ∈ S, (A j)ᶜ)`,

then the probability that no event occurs is at least `∏ i, (1 - x i)`. This is the form of the
local lemma due to Erdős and Spencer. Its symmetric form, with a constant bound `p` in place of
`x i * ∏ j ∈ Γ i, (1 - x j)`, is proved here too; the general and symmetric local lemmas for events
with a dependency digraph follow from these in
`TauCeti.Probability.LovaszLocalLemma.DependencyDigraph`.

The hypothesis is stated multiplicatively, without conditional probabilities, and the proof
never divides by a probability, so no positivity of the intersections `⋂ j ∈ S, (A j)ᶜ` has to
be established along the way. Ambient measurability of the sets `A i` is not needed either, as each
complement step uses only outer-measure subadditivity (`MeasureTheory.measureReal_union_le`).

## Main results

* `TauCeti.Probability.prod_one_sub_le_measureReal_iInter_compl_of_lopsided`: the lopsided
  local lemma, with the lower bound `∏ i, (1 - x i)`.
* `TauCeti.Probability.measure_iInter_compl_pos`: the symmetric local lemma in lopsided form; if
  every `Γ i` has at most `d` elements and the bound `x i * ∏ j ∈ Γ i, (1 - x j)` is replaced by a
  constant `p` with `e · p · (d + 1) ≤ 1`, the probability that no event occurs is positive.

## Implementation notes

The weights are only assumed to satisfy `x i ≤ 1`. If some `x i = 1` the bound is `0`; if all
weights are below `1`, the case `S = ∅` of the hypothesis forces them to be nonnegative. For
weights in `[0, 1]` one proves, by strong induction on `S`, the conditional bound
`μ.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ x i * μ.real (⋂ j ∈ S, (A j)ᶜ)` for `i ∉ S`, splitting `S` into
its part inside `Γ i` and its part outside `Γ i`; the conclusion then follows by the chain rule.

## References

* Yufei Zhao, *Probabilistic Methods in Combinatorics*, MIT 18.226 lecture notes (2022),
  Theorem 6.1.9 and its proof, Remark 6.1.11, and Theorem 6.5.1.
* P. Erdős and J. Spencer, *Lopsided Lovász local lemma and Latin transversals*, Discrete Appl.
  Math. 30 (1991).
-/

public section

open MeasureTheory Finset

namespace TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ι → Set Ω}

/-- One step of the chain rule via outer-measure subadditivity: avoiding `A i` and all `A j` with
`j ∈ S` has real outer measure at least that of avoiding the `A j` minus that of meeting `A i`
while avoiding them, without requiring measurability of `A i`. -/
private lemma sub_le_measureReal_biInter_compl_insert [DecidableEq ι] [IsFiniteMeasure μ]
    (i : ι) (S : Finset ι) :
    μ.real (⋂ j ∈ S, (A j)ᶜ) - μ.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤
      μ.real (⋂ j ∈ insert i S, (A j)ᶜ) := by
  have hU := measureReal_union_le (μ := μ)
    (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ((A i)ᶜ ∩ ⋂ j ∈ S, (A j)ᶜ)
  rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter] at hU
  rw [set_biInter_insert]
  linarith

/-- The chain rule, relative to a fixed set `W` of avoided events: if every event `A j` with
`j ∈ U` meets each intersection `⋂ k ∈ W ∪ V, (A k)ᶜ`, `V ⊆ U`, `j ∉ V`, with at most `x j`
times its outer probability, then avoiding all `A k` with `k ∈ W ∪ U` has outer probability at
least `∏ j ∈ U, (1 - x j)` times that of avoiding the `A k` with `k ∈ W`. -/
private lemma prod_mul_le_measureReal_biInter_compl_union [DecidableEq ι] [IsFiniteMeasure μ]
    {x : ι → ℝ} (W : Finset ι) {U : Finset ι}
    (hx : ∀ j ∈ U, x j ≤ 1)
    (hstep : ∀ V ⊆ U, ∀ j ∈ U, j ∉ V →
      μ.real (A j ∩ ⋂ k ∈ W ∪ V, (A k)ᶜ) ≤ x j * μ.real (⋂ k ∈ W ∪ V, (A k)ᶜ)) :
    (∏ j ∈ U, (1 - x j)) * μ.real (⋂ k ∈ W, (A k)ᶜ) ≤ μ.real (⋂ k ∈ W ∪ U, (A k)ᶜ) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert j U hj ih =>
    have ih := ih (fun k hk => hx k (mem_insert_of_mem hk))
      (fun V hV k hk hkV => hstep V (hV.trans (subset_insert j U)) k (mem_insert_of_mem hk) hkV)
    have hj1 := hstep U (subset_insert j U) j (mem_insert_self j U) hj
    have hsub := sub_le_measureReal_biInter_compl_insert (μ := μ) (A := A) j (W ∪ U)
    rw [prod_insert hj, mul_assoc, union_insert]
    nlinarith [hx j (mem_insert_self j U)]

/-- The conditional bound of the lopsided local lemma for weights in `[0, 1]`: under its
hypothesis, every event `A i` meets each intersection `⋂ j ∈ S, (A j)ᶜ` with `i ∉ S` with at
most `x i` times the outer probability of that intersection. -/
private lemma measureReal_inter_biInter_compl_le_of_lopsided [IsFiniteMeasure μ]
    {Γ : ι → Finset ι} {x : ι → ℝ} (hx₀ : ∀ i, 0 ≤ x i)
    (hx₁ : ∀ i, x i ≤ 1)
    (h : ∀ i (S : Finset ι), i ∉ S → Disjoint S (Γ i) →
      μ.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤
        x i * (∏ j ∈ Γ i, (1 - x j)) * μ.real (⋂ j ∈ S, (A j)ᶜ))
    (S : Finset ι) {i : ι} (hi : i ∉ S) :
    μ.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ x i * μ.real (⋂ j ∈ S, (A j)ᶜ) := by
  classical
  induction S using Finset.strongInduction generalizing i with
  | H S ih =>
  -- Split `S` into the indices outside `Γ i`, handled by the hypothesis, and those inside
  -- `Γ i`, handled by the chain rule and the induction hypothesis.
  have hprod : ∏ j ∈ Γ i, (1 - x j) ≤ ∏ j ∈ S ∩ Γ i, (1 - x j) :=
    prod_le_prod_of_subset_of_le_one₀ inter_subset_right (fun j _ => by linarith [hx₁ j])
      (fun j _ _ => by linarith [hx₀ j])
  have hchain := prod_mul_le_measureReal_biInter_compl_union (μ := μ) (A := A) (S \ Γ i)
    (U := S ∩ Γ i) (fun j _ => hx₁ j) fun V hV j hj hjV => by
      refine ih _ ?_ ?_
      · refine (ssubset_iff_of_subset (union_subset sdiff_subset (hV.trans inter_subset_left))).2
          ⟨j, (mem_inter.1 hj).1, ?_⟩
        simp [hjV, (mem_inter.1 hj).2]
      · simp [hjV, (mem_inter.1 hj).2]
  rw [sdiff_union_inter] at hchain
  calc μ.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ)
      ≤ μ.real (A i ∩ ⋂ j ∈ S \ Γ i, (A j)ᶜ) := by
        exact measureReal_mono <| Set.inter_subset_inter_right _ <|
          Set.biInter_subset_biInter_left fun j hj => (mem_sdiff.1 hj).1
    _ ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * μ.real (⋂ j ∈ S \ Γ i, (A j)ᶜ) :=
        h i _ (fun hi' => hi (mem_sdiff.1 hi').1) sdiff_disjoint
    _ ≤ x i * ((∏ j ∈ S ∩ Γ i, (1 - x j)) * μ.real (⋂ j ∈ S \ Γ i, (A j)ᶜ)) := by
        rw [← mul_assoc]
        have := hx₀ i
        gcongr
    _ ≤ x i * μ.real (⋂ j ∈ S, (A j)ᶜ) := mul_le_mul_of_nonneg_left hchain (hx₀ i)

/-- **The lopsided Lovász local lemma** (Erdős–Spencer). Let `A i` be events in a probability
space, `Γ : ι → Finset ι`, and `x i ≤ 1` weights such that for every `i` and every finite set `S`
of indices with `i ∉ S` and `S` disjoint from `Γ i`,
`μ.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * μ.real (⋂ j ∈ S, (A j)ᶜ)`.
Then the probability that no `A i` occurs is at least `∏ i, (1 - x i)`. -/
theorem prod_one_sub_le_measureReal_iInter_compl_of_lopsided [Fintype ι] [IsProbabilityMeasure μ]
    {Γ : ι → Finset ι} {x : ι → ℝ}
    (hx : ∀ i, x i ≤ 1)
    (h : ∀ i (S : Finset ι), i ∉ S → Disjoint S (Γ i) →
      μ.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤
        x i * (∏ j ∈ Γ i, (1 - x j)) * μ.real (⋂ j ∈ S, (A j)ᶜ)) :
    ∏ i, (1 - x i) ≤ μ.real (⋂ i, (A i)ᶜ) := by
  classical
  by_cases hlt : ∀ i, x i < 1
  swap
  · -- Some weight equals `1`, so the lower bound is `0`.
    obtain ⟨i, hi⟩ := not_forall.1 hlt
    rw [prod_eq_zero (mem_univ i) (by linarith [hx i])]
    exact measureReal_nonneg
  -- All weights lie in `[0, 1)`: the case `S = ∅` of the hypothesis rules out negative weights.
  have hx₀ (i : ι) : 0 ≤ x i := by
    have hpos : 0 < ∏ j ∈ Γ i, (1 - x j) := prod_pos fun j _ => by linarith [hlt j]
    have := h i ∅ (notMem_empty i) (disjoint_empty_left _)
    simp only [notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Set.inter_univ,
      probReal_univ, mul_one] at this
    exact nonneg_of_mul_nonneg_left (measureReal_nonneg.trans this) hpos
  have hchain := prod_mul_le_measureReal_biInter_compl_union (μ := μ) (A := A) ∅ (U := univ)
    (fun j _ => hx j) fun V _ j _ hjV =>
      measureReal_inter_biInter_compl_le_of_lopsided hx₀ hx h _ (by simpa using hjV)
  simpa using hchain

/-- The symmetric local lemma for a constant weight `y ∈ [0, 1)`: if every `Γ i` has at most `d`
elements and `p ≤ y * (1 - y) ^ d`, the lopsided hypothesis with bound `p` makes the probability
that no event occurs positive. -/
private lemma measure_iInter_compl_pos_of_le_mul_pow [Finite ι] [IsProbabilityMeasure μ]
    {Γ : ι → Finset ι} {p y : ℝ}
    {d : ℕ} (hd : ∀ i, #(Γ i) ≤ d) (hy₀ : 0 ≤ y) (hy₁ : y < 1) (hpy : p ≤ y * (1 - y) ^ d)
    (hp : ∀ i (S : Finset ι), i ∉ S → Disjoint S (Γ i) →
      μ.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ p * μ.real (⋂ j ∈ S, (A j)ᶜ)) :
    0 < μ (⋂ i, (A i)ᶜ) := by
  have := Fintype.ofFinite ι
  have hbound := prod_one_sub_le_measureReal_iInter_compl_of_lopsided (μ := μ) (A := A) (Γ := Γ)
    (x := fun _ => y) (fun _ => hy₁.le) fun i S hiS hS => by
      refine (hp i S hiS hS).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
      rw [prod_const]
      exact hpy.trans <| mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by linarith) (by linarith) (hd i)) hy₀
  rw [prod_const] at hbound
  have hpos : 0 < μ.real (⋂ i, (A i)ᶜ) := (pow_pos (by linarith) _).trans_le hbound
  rw [measureReal_def] at hpos
  exact (ENNReal.toReal_pos_iff.1 hpos).1

/-- **The symmetric Lovász local lemma**, in lopsided form. If every `Γ i` has at most `d`
elements, `μ.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ p * μ.real (⋂ j ∈ S, (A j)ᶜ)` for every `i` and every
finite set `S` of indices with `i ∉ S` and `S` disjoint from `Γ i`, and `e · p · (d + 1) ≤ 1`,
then with positive probability no event `A i` occurs. -/
theorem measure_iInter_compl_pos [Finite ι] [IsProbabilityMeasure μ]
    {Γ : ι → Finset ι} {p : ℝ} {d : ℕ}
    (hd : ∀ i, #(Γ i) ≤ d)
    (hp : ∀ i (S : Finset ι), i ∉ S → Disjoint S (Γ i) →
      μ.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ p * μ.real (⋂ j ∈ S, (A j)ᶜ))
    (h : Real.exp 1 * p * (d + 1) ≤ 1) :
    0 < μ (⋂ i, (A i)ᶜ) := by
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  rcases Nat.eq_zero_or_pos d with rfl | hd₀
  · -- For `d = 0` the weight `max p 0` works, since `p ≤ 1 / e < 1`.
    refine measure_iInter_compl_pos_of_le_mul_pow hd (le_max_right p 0)
      (max_lt ?_ one_pos) (by simp) hp
    simp only [Nat.cast_zero, zero_add, mul_one] at h
    nlinarith
  · -- For `d ≥ 1` the weight `1 / (d + 1)` works, since `(1 + 1 / d) ^ d ≤ e`.
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd₀
    refine measure_iInter_compl_pos_of_le_mul_pow hd (y := 1 / (d + 1)) (by positivity)
      ((div_lt_one (by positivity)).2 (by linarith)) ?_ hp
    have hq := Real.one_add_inv_pow_le_exp (n := d)
    have hy : 1 - 1 / ((d : ℝ) + 1) = (1 + (d : ℝ)⁻¹)⁻¹ := by field_simp; ring
    rw [hy, inv_pow]
    calc p ≤ 1 / (Real.exp 1 * (d + 1)) := by
          rw [le_div_iff₀ (by positivity)]; linarith [mul_assoc (Real.exp 1) p (d + 1)]
      _ ≤ 1 / ((1 + (d : ℝ)⁻¹) ^ d * (d + 1)) := by gcongr
      _ = 1 / (d + 1) * ((1 + (d : ℝ)⁻¹) ^ d)⁻¹ := by field_simp

end TauCeti.Probability
