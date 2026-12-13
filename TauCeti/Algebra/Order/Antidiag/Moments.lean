/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Algebra.Order.Antidiag.Finsupp.Basic
import TauCeti.Algebra.Order.Antidiag.Pi
import TauCeti.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Binomial moments of monomials of fixed degree

The exponent vectors of degree `N` in a finite set `s` of variables are counted by
`Finset.finsuppAntidiag s N`. At any coordinate `i ∈ s`, the sum of `choose (f i) k`
over these vectors is `choose (N + card s - 1) (k + card s - 1)`.

The first two binomial moments, stated with denominators cleared, give the mean exponent
`N / card s` and the mean `choose (f i) 2`, namely `N (N - 1) / (card s (card s + 1))`.
The second raw moment is `N (2 N + card s - 1) / (card s (card s + 1))`.
These exact finite counts are the inputs to exponential-moment estimates for
multihomogeneous auxiliary polynomials; in particular no limiting distribution is needed
to estimate their tails.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, §7.5.14 and Lemma 7.5.15.
-/

public section

namespace Finset

variable {ι : Type*} [DecidableEq ι]

/-- The binomial moment of the distinguished coordinate over the compositions supported on
`insert i t`, for `i ∉ t`. -/
private theorem sum_piAntidiag_insert_choose {t : Finset ι} {i : ι} (hi : i ∉ t) (N k : ℕ) :
    ∑ f ∈ piAntidiag (insert i t) N, (f i).choose k = (N + t.card).choose (k + t.card) := by
  induction t using Finset.cons_induction generalizing i N k with
  | empty => simp
  | cons j t hj ih =>
    have hit : i ∉ t := fun h ↦ hi (mem_cons_of_mem h)
    have hij : i ≠ j := fun h ↦ hi (by simp [h])
    have hji : j ∉ insert i t := by simp [hj, hij.symm]
    have heq : insert i (cons j t hj) = cons j (insert i t) hji := by
      ext x
      simp [or_left_comm]
    rw [heq, piAntidiag_cons hji, sum_disjiUnion]
    simp only [sum_map, addRightEmbedding_apply, Pi.add_apply, ite_eq_right hij, add_zero]
    simp_rw [ih hit]
    simp only [card_cons]
    exact Nat.sum_antidiagonal_snd_add_choose N k t.card

/-- The binomial moment of one coordinate of a uniformly counted composition of `N`.
The support set contains the chosen coordinate, so it is nonempty. -/
theorem sum_piAntidiag_choose {s : Finset ι} {i : ι} (hi : i ∈ s) (N k : ℕ) :
    ∑ f ∈ piAntidiag s N, (f i).choose k =
      (N + s.card - 1).choose (k + s.card - 1) := by
  have h := sum_piAntidiag_insert_choose (notMem_erase i s) N k
  rw [insert_erase hi, card_erase_of_mem hi] at h
  simpa [Nat.add_sub_assoc (card_pos.mpr ⟨i, hi⟩)] using h

/-- The sum of the `k`th binomial coefficient of a fixed exponent over all monomials
of degree `N` supported in `s`. This also holds when `k > N`, when both sides vanish. -/
theorem sum_finsuppAntidiag_choose {s : Finset ι} {i : ι} (hi : i ∈ s) (N k : ℕ) :
    ∑ f ∈ finsuppAntidiag s N, (f i).choose k =
      (N + s.card - 1).choose (k + s.card - 1) := by
  -- The finitely supported antidiagonal is the injective image of the function antidiagonal.
  rw [finsuppAntidiag, sum_map]
  exact (sum_attach (piAntidiag s N) (fun f ↦ (f i).choose k)).trans
    (sum_piAntidiag_choose hi N k)

/-- The mean exponent of a degree-`N` monomial in `s` is `N / card s`, with denominators
cleared so that the identity holds in `ℕ`. -/
theorem card_mul_sum_finsuppAntidiag_apply {s : Finset ι} {i : ι} (hi : i ∈ s) (N : ℕ) :
    s.card * (∑ f ∈ finsuppAntidiag s N, f i) = N * (finsuppAntidiag s N).card := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr ⟨i, hi⟩)
  have hs := sum_finsuppAntidiag_choose hi N 1
  simp only [Nat.choose_one_right] at hs
  rw [hs, card_finsuppAntidiag_nat_eq_choose, hm]
  simp only [Nat.succ_eq_add_one]
  have htop : N + (m + 1) - 1 = N + m := by omega
  have hbot : 1 + (m + 1) - 1 = m + 1 := by omega
  have hcard : m + 1 + N - 1 = N + m := by omega
  rw [htop, hbot, hcard, Nat.choose_symm_add]
  simpa [mul_comm] using Nat.choose_succ_right_eq (N + m) m

/-- Summing over the antidiagonal and normalizing by its size gives the mean of the weights. -/
theorem _root_.TauCeti.mean_normalized_sum_finsuppAntidiag [Fintype ι] [Nonempty ι]
    {d : ℕ} (hd : 0 < d)
    (w : ι → ℝ) :
    let S := (univ : Finset ι).finsuppAntidiag d
    (∑ e : S, (∑ i, (e.val i : ℝ) * w i) / d) / Fintype.card S =
      (∑ i, w i) / Fintype.card ι := by
  intro S
  have hne : S.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨Finsupp.single i d, (univ : Finset ι).single_mem_finsuppAntidiag (mem_univ i) d⟩
  rw [Fintype.card_coe, Finset.univ_eq_attach,
    sum_attach S (fun e ↦ (∑ i, (e i : ℝ) * w i) / d)]
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_ne_zero
  have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmoment (i : ι) :
      (Fintype.card ι : ℝ) * (∑ e ∈ S, (e i : ℝ)) = (d : ℝ) * S.card := by
    have h := card_mul_sum_finsuppAntidiag_apply (s := (univ : Finset ι)) (mem_univ i) d
    rw [card_univ] at h
    exact_mod_cast h
  simp_rw [← sum_div, sum_comm (s := S) (t := (univ : Finset ι)), ← sum_mul, div_div]
  apply (div_eq_div_iff (mul_ne_zero hd' hcard) hι).2
  rw [mul_comm _ (Fintype.card ι : ℝ), mul_sum, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, hmoment]
  ring

/-- The mean binomial square of an exponent of a degree-`N` monomial in `s` is
`N (N - 1) / (card s (card s + 1))`, with denominators cleared. This is the exact second
binomial moment used in exponential-moment bounds for monomials. -/
theorem card_mul_card_add_one_mul_sum_finsuppAntidiag_choose_two
    {s : Finset ι} {i : ι} (hi : i ∈ s) (N : ℕ) :
    s.card * (s.card + 1) * (∑ f ∈ finsuppAntidiag s N, (f i).choose 2) =
      N * (N - 1) * (finsuppAntidiag s N).card := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr ⟨i, hi⟩)
  rw [sum_finsuppAntidiag_choose hi, card_finsuppAntidiag_nat_eq_choose, hm]
  simp only [Nat.succ_eq_add_one]
  have htop : N + (m + 1) - 1 = N + m := by omega
  have hbot : 2 + (m + 1) - 1 = m + 1 + 1 := by omega
  have hcard : m + 1 + N - 1 = N + m := by omega
  rw [htop, hbot, hcard, Nat.choose_symm_add]
  have h₁ := Nat.choose_succ_right_eq (N + m) m
  have h₂ := Nat.choose_succ_right_eq (N + m) (m + 1)
  have hsub : N + m - (m + 1) = N - 1 := by omega
  rw [Nat.add_sub_cancel_right] at h₁
  rw [hsub] at h₂
  nlinarith [congrArg (fun x ↦ x * (N - 1)) h₁, congrArg (fun x ↦ x * (m + 1)) h₂]

/-- The second raw moment of an exponent of a uniformly counted degree-`N` monomial,
with denominators cleared. Together with the mean this controls quadratic exponential bounds. -/
theorem card_mul_card_add_one_mul_sum_finsuppAntidiag_sq
    {s : Finset ι} {i : ι} (hi : i ∈ s) (N : ℕ) :
    s.card * (s.card + 1) * (∑ f ∈ finsuppAntidiag s N, (f i) ^ 2) =
      N * (2 * N + s.card - 1) * (finsuppAntidiag s N).card := by
  have hpoint (n : ℕ) : n ^ 2 = 2 * n.choose 2 + n := by
    have h := Nat.choose_succ_right_eq n 1
    simp only [Nat.choose_one_right] at h
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel] at h; nlinarith only [h]
  calc
    _ = 2 * (s.card * (s.card + 1) * ∑ f ∈ finsuppAntidiag s N, (f i).choose 2) +
        (s.card + 1) * (s.card * ∑ f ∈ finsuppAntidiag s N, f i) := by
      simp_rw [hpoint, sum_add_distrib, ← mul_sum]
      ring
    _ = 2 * (N * (N - 1) * (finsuppAntidiag s N).card) +
        (s.card + 1) * (N * (finsuppAntidiag s N).card) := by
      rw [card_mul_card_add_one_mul_sum_finsuppAntidiag_choose_two hi,
        card_mul_sum_finsuppAntidiag_apply hi]
    _ = _ := by
      cases N with
      | zero => simp
      | succ N =>
        have hsub : 2 * (N + 1) + s.card - 1 = 2 * N + s.card + 1 := by omega
        rw [hsub]
        simp only [Nat.add_sub_cancel]
        ring

end Finset
