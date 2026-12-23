/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Probability.Concentration.ConditionalFrequency
import TauCeti.Probability.Independence.Basic

/-!
# Colorings with small discrepancy on every test set

Let `p` be a probability distribution on a finite palette `κ`, and color the points of a set `ι`
independently at random according to `p`. For a finite set `T ⊆ ι` and a color `c`, the number
of points of `T` with color `c` has mean `p c * #T`, and by Hoeffding's inequality it deviates
from its mean by at least `a` with probability at most `2 * exp (-2 a² / #T)`
(`TauCeti.measureReal_le_abs_card_filter_sub_le`). A union bound over a finite family of test
sets and over the palette therefore gives a single coloring whose color counts are within `a` of
their means on every test set, as soon as the number of tests times the palette size times
`2 * exp (-2 a² / N)` is less than one, where `N` bounds the sizes of the test sets
(`TauCeti.exists_forall_abs_card_filter_sub_mul_card_lt`).

This is the probabilistic method for colorings of low discrepancy. It supplies quasi-random
colorings with prescribed color densities, for example colorings of the pairs between two vertex
sets in which every color has nearly the same density on every large rectangle.

## Main results

* `TauCeti.measureReal_le_abs_card_filter_sub_le`: Hoeffding's inequality for the number of
  points of a test set with a given color, under the product of a `PMF`.
* `TauCeti.exists_forall_abs_card_filter_sub_mul_card_lt`: a coloring of `ι` whose color counts
  on every test set are within `a` of their means.
* `TauCeti.two_mul_two_pow_mul_two_pow_add_mul_exp_lt` and
  `TauCeti.two_mul_two_pow_mul_two_pow_mul_exp_lt`: numerical exponential bounds used for union
  bounds over families of subrectangles of `s ×ˢ t` (with `r` optional auxiliary test sets) at
  deviation threshold `|η| * (#s * #t)`.

## Implementation notes

The events that the points of `T` have color `c` are independent under the product measure, so the
bound on a color count is Hoeffding's inequality for a number of independent events,
`ProbabilityTheory.iIndepSet.measureReal_le_abs_card_filter_sub_le`. The existence statement
first restricts to the finite union of the test sets, where the product measure exists, and
extends the coloring found there by an arbitrary color.

## References

* N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley (2016), Theorem 13.1.1
  and Appendix A.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer.
  Statist. Assoc. 58 (1963), 13–30.
-/

public section

open Finset Real MeasureTheory ProbabilityTheory

namespace TauCeti

variable {ι κ : Type*} [DecidableEq κ]

/-- **Hoeffding's inequality for a color count.** Color the points of a finite type `ι`
independently according to a `PMF` `q` on `κ`. The number of points of `T` with color `c`
deviates from its mean `q c * #T` by at least `a ≥ 0` with probability at most
`2 * exp (-2 a² / #T)`. -/
theorem measureReal_le_abs_card_filter_sub_le [Fintype ι] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (q : PMF κ) (T : Finset ι) (c : κ) {a : ℝ} (ha : 0 ≤ a) :
    (Measure.pi fun _ : ι ↦ q.toMeasure).real
        {x | a ≤ |(#{e ∈ T | x e = c} : ℝ) - (q c).toReal * #T|} ≤
      2 * exp (-2 * a ^ 2 / #T) := by
  obtain rfl | hT := T.eq_empty_or_nonempty
  · simpa using measureReal_le_one.trans one_le_two
  have hT0 : (#T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT.card_ne_zero
  have hm : MeasurableSet ({c} : Set κ) := measurableSet_singleton c
  have hind : iIndepSet (fun (e : ι) ↦ Function.eval e ⁻¹' {c})
      (Measure.pi fun _ : ι ↦ q.toMeasure) :=
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).iIndepSet_preimage fun _ ↦ hm
  have h := (hind.precomp Subtype.val_injective).measureReal_le_abs_card_filter_sub_le (s := T)
    (fun e _ ↦ (measurable_pi_apply e hm).nullMeasurableSet) (div_nonneg ha (Nat.cast_nonneg #T))
  have hp (e : ι) := (measurePreserving_eval (fun _ : ι ↦ q.toMeasure) e).measureReal_preimage
    hm.nullMeasurableSet
  rw [sum_congr rfl fun e _ ↦ hp e, sum_const, nsmul_eq_mul, measureReal_def q.toMeasure,
    PMF.toMeasure_apply_singleton _ _ hm, div_mul_cancel₀ _ hT0, mul_comm (#T : ℝ)] at h
  have hexp : -(2 * (a / #T) ^ 2 * #T) = -2 * a ^ 2 / #T := by field_simp
  simpa only [hexp, Set.mem_preimage, Function.eval, Set.mem_singleton_iff] using h

/-- The finite case of `TauCeti.exists_forall_abs_card_filter_sub_mul_card_lt`, by a union bound
under the product measure. -/
private theorem exists_forall_abs_card_filter_sub_mul_card_lt_of_finite [Fintype κ] [Finite ι]
    {p : κ → ℝ} (hp : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1) {I : Type*} [Fintype I]
    (T : I → Finset ι) {N : ℕ} (hT : ∀ i, #(T i) ≤ N) {a : ℝ} (ha : 0 < a)
    (h : 2 * Fintype.card I * Fintype.card κ * exp (-2 * a ^ 2 / N) < 1) :
    ∃ x : ι → κ, ∀ i c, |(#{e ∈ T i | x e = c} : ℝ) - p c * #(T i)| < a := by
  have := Fintype.ofFinite ι
  let : MeasurableSpace κ := ⊤
  have : MeasurableSingletonClass κ := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  let q : PMF κ := PMF.ofFintype (fun k ↦ ENNReal.ofReal (p k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hp k, hp1, ENNReal.ofReal_one])
  have hq (c : κ) : (q c).toReal = p c := by simp [q, ENNReal.toReal_ofReal (hp c)]
  set μ := Measure.pi fun _ : ι ↦ q.toMeasure
  set A : I × κ → Set (ι → κ) :=
    fun ic ↦ {x | a ≤ |(#{e ∈ T ic.1 | x e = ic.2} : ℝ) - p ic.2 * #(T ic.1)|}
  -- Each bad event has probability at most `2 * exp (-2 a² / N)`.
  have hA (ic : I × κ) : μ.real (A ic) ≤ 2 * exp (-2 * a ^ 2 / N) := by
    obtain ⟨i, c⟩ := ic
    rcases (#(T i)).eq_zero_or_pos with h0 | hpos
    · have : A (i, c) = ∅ := by
        rw [card_eq_zero] at h0
        ext x
        simp [A, h0, ha.not_ge]
      rw [this, measureReal_empty]
      positivity
    have hb := measureReal_le_abs_card_filter_sub_le q (T i) c ha.le
    simp only [hq] at hb
    refine hb.trans ?_
    have hT' : (#(T i) : ℝ) ≤ N := by exact_mod_cast hT i
    have _hpos' : (0 : ℝ) < #(T i) := by exact_mod_cast hpos
    rw [neg_mul, neg_div, neg_div]
    gcongr
  by_contra! hbad
  -- Every coloring lies in some bad event, so the bad events cover the whole probability space.
  have hcover : (Set.univ : Set (ι → κ)) ⊆ ⋃ ic, A ic := fun x _ ↦ by
    obtain ⟨i, c, hic⟩ := hbad x
    exact Set.mem_iUnion.2 ⟨(i, c), hic⟩
  refine h.not_ge ?_
  calc 1 = μ.real Set.univ := probReal_univ.symm
    _ ≤ μ.real (⋃ ic, A ic) := measureReal_mono hcover
    _ ≤ ∑ ic, μ.real (A ic) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _ic : I × κ, 2 * exp (-2 * a ^ 2 / N) := sum_le_sum fun ic _ ↦ hA ic
    _ = 2 * Fintype.card I * Fintype.card κ * exp (-2 * a ^ 2 / N) := by
        simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        ring

/-- **Colorings with small discrepancy.** Let `p` be a probability distribution on a finite
palette `κ` and `T i ⊆ ι`, for `i` in a finite index type `I`, test sets of size at most `N`.
If `2 * card I * card κ * exp (-2 a² / N) < 1` for some `a > 0`, then some coloring `x : ι → κ`
has, on every test set `T i` and for every color `c`, a number of points of color `c` within
`a` of `p c * #(T i)`. -/
theorem exists_forall_abs_card_filter_sub_mul_card_lt [Fintype κ] {p : κ → ℝ}
    (hp : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1) {I : Type*} [Fintype I] (T : I → Finset ι) {N : ℕ}
    (hT : ∀ i, #(T i) ≤ N) {a : ℝ} (ha : 0 < a)
    (h : 2 * Fintype.card I * Fintype.card κ * exp (-2 * a ^ 2 / N) < 1) :
    ∃ x : ι → κ, ∀ i c, |(#{e ∈ T i | x e = c} : ℝ) - p c * #(T i)| < a := by
  classical
  have : Nonempty κ := by
    by_contra! hκ
    simp at hp1
  -- Color the finite union `U` of the test sets, and give every other point an arbitrary color.
  set U := univ.biUnion T
  have hU {i : I} {e : ι} (he : e ∈ T i) : e ∈ U := mem_biUnion.2 ⟨i, mem_univ i, he⟩
  obtain ⟨y, hy⟩ := exists_forall_abs_card_filter_sub_mul_card_lt_of_finite hp hp1
    (fun i ↦ (T i).subtype (· ∈ U)) (fun i ↦ (card_subtype _ _).trans_le
      ((card_filter_le _ _).trans (hT i))) ha h
  refine ⟨fun e ↦ if he : e ∈ U then y ⟨e, he⟩ else Classical.arbitrary κ, fun i c ↦ ?_⟩
  have hcard : #((T i).subtype (· ∈ U)) = #(T i) := by
    rw [card_subtype, filter_true_of_mem fun e he ↦ hU he]
  have hcount : #{e ∈ T i | (if he : e ∈ U then y ⟨e, he⟩ else Classical.arbitrary κ) = c} =
      #{e ∈ (T i).subtype (· ∈ U) | y e = c} := by
    refine (card_bij (fun e _ ↦ e.val) (fun e he ↦ ?_) (fun _ _ _ _ ↦ Subtype.ext)
      fun e he ↦ ?_).symm
    · obtain ⟨he, hc⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨mem_subtype.1 he, by simpa [e.property] using hc⟩
    · obtain ⟨he, hc⟩ := mem_filter.1 he
      exact ⟨⟨e, hU he⟩, mem_filter.2 ⟨mem_subtype.2 he, by simpa [hU he] using hc⟩, rfl⟩
  simpa [hcount, hcard] using hy i c

omit [DecidableEq κ] in
/-- **Exponential union bound for rectangle tests.** If `card κ + r + 1 ≤ η ^ 2 * #s` and
`card κ + r + 1 ≤ η ^ 2 * #t`, then twice `2 ^ #s * 2 ^ #t + r` times `card κ` times
`exp (-2 (η (#s #t))² / (#s #t))` is strictly less than `1`. In probabilistic applications, this
gives a union bound at deviation threshold `|η| * (#s * #t)`. -/
theorem two_mul_two_pow_mul_two_pow_add_mul_exp_lt {α β : Type*} [Fintype κ]
    {η : ℝ} {r : ℕ} {s : Finset α} {t : Finset β}
    (hs : (Fintype.card κ + r + 1 : ℝ) ≤ η ^ 2 * #s)
    (ht : (Fintype.card κ + r + 1 : ℝ) ≤ η ^ 2 * #t) :
    2 * (2 ^ #s * 2 ^ #t + r : ℕ) * Fintype.card κ *
      exp (-2 * (η * (#s * #t : ℕ)) ^ 2 / (#s * #t : ℕ)) < 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with hκ0 | hκ_pos
  · simp [hκ0]
  have hs_pos : (0 : ℝ) < #s := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg η) h,
      Nat.cast_nonneg (α := ℝ) (Fintype.card κ), Nat.cast_nonneg (α := ℝ) r]
  have ht_pos : (0 : ℝ) < #t := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg η) h,
      Nat.cast_nonneg (α := ℝ) (Fintype.card κ), Nat.cast_nonneg (α := ℝ) r]
  have hs1 : (1 : ℝ) ≤ #s := Nat.one_le_cast.2 (Nat.cast_pos.1 hs_pos)
  have ht1 : (1 : ℝ) ≤ #t := Nat.one_le_cast.2 (Nat.cast_pos.1 ht_pos)
  have hK1 : (1 : ℝ) ≤ Fintype.card κ := Nat.one_le_cast.2 hκ_pos
  have hI : 2 ^ #s * 2 ^ #t + r ≤ 2 ^ (#s + #t + r) := by
    calc 2 ^ #s * 2 ^ #t + r = 2 ^ (#s + #t) + r := by rw [pow_add]
      _ ≤ 2 ^ (#s + #t) + 2 ^ (#s + #t) * r :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left r (Nat.two_pow_pos _)) _
      _ = 2 ^ (#s + #t) * (r + 1) := by rw [Nat.mul_add_one, Nat.add_comm]
      _ ≤ 2 ^ (#s + #t) * 2 ^ r := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ = 2 ^ (#s + #t + r) := by rw [← pow_add]
  have hN : ((#s + #t + r : ℕ) : ℝ) + Fintype.card κ + 1 ≤
      2 * η ^ 2 * ((#s * #t : ℕ) : ℝ) := by
    have hmul :
        (Fintype.card κ + r + 1 : ℝ) * #t + (Fintype.card κ + r + 1 : ℝ) * #s ≤
          (η ^ 2 * #s) * #t + (η ^ 2 * #t) * #s :=
      add_le_add (mul_le_mul_of_nonneg_right hs ht_pos.le)
        (mul_le_mul_of_nonneg_right ht hs_pos.le)
    have hgap : (1 : ℝ) ≤ (Fintype.card κ + r : ℝ) * (#s + #t - 1) := by
      simpa using mul_le_mul (by linarith : (1 : ℝ) ≤ Fintype.card κ + r)
        (by linarith : (1 : ℝ) ≤ #s + #t - 1) zero_le_one (by linarith)
    push_cast
    linarith
  simpa only [Nat.cast_mul] using
    two_mul_mul_exp_lt_of_le_two_pow hI hN

omit [DecidableEq κ] in
/-- Specialization of `TauCeti.two_mul_two_pow_mul_two_pow_add_mul_exp_lt` to `r = 0`: when
`card κ + 1 ≤ η ^ 2 * #s` and `card κ + 1 ≤ η ^ 2 * #t`, the union bound over all `2 ^ (#s + #t)`
subrectangles of `s ×ˢ t` succeeds at deviation threshold `|η| * (#s * #t)`. -/
theorem two_mul_two_pow_mul_two_pow_mul_exp_lt {α β : Type*} [Fintype κ]
    {η : ℝ} {s : Finset α} {t : Finset β}
    (hs : (Fintype.card κ + 1 : ℝ) ≤ η ^ 2 * #s)
    (ht : (Fintype.card κ + 1 : ℝ) ≤ η ^ 2 * #t) :
    2 * (2 ^ #s * 2 ^ #t : ℕ) * Fintype.card κ *
      exp (-2 * (η * (#s * #t : ℕ)) ^ 2 / (#s * #t : ℕ)) < 1 := by
  simpa using two_mul_two_pow_mul_two_pow_add_mul_exp_lt (r := 0) (by simpa using hs)
    (by simpa using ht)

end TauCeti
