/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.LinearAlgebra.HermiteInterpolation

/-!
# Polynomial majorants and minorants of a step function

Let `R` be a linearly ordered field, and let `x 0 < x 1 < ⋯ < x n` be `n + 1` nodes in
`R` and `j` one of them. Hermite interpolation gives
a polynomial of degree at most `2n` that takes the value `1` at the nodes `x i` with `i ≤ j` and
`0` at the others, and whose derivative vanishes at every node other than `x j`. This polynomial
lies above the indicator of `(-∞, x j]` on all of `R`. Reflecting it gives a polynomial of
degree at most `2n` with the values of the indicator of `(-∞, x j)` at the nodes that lies below
that indicator.

These are the polynomials behind the Markov–Stieltjes inequalities for Gauss quadrature: the nodes
are the zeros of an orthogonal polynomial, and quadrature is exact in degree `2n`.

## Main results

* `Polynomial.exists_step_majorant`: a polynomial of degree at most `2n` with the values
  `if i ≤ j then 1 else 0` at the nodes, at least the indicator of `Set.Iic (x j)` everywhere.
* `Polynomial.exists_step_minorant`: a polynomial of degree at most `2n` with the values
  `if i < j then 1 else 0` at the nodes, at most the indicator of `Set.Iio (x j)` everywhere.

## Implementation notes

We construct the interpolant over `R` and prove the bound in a real closure of `R`.
The embedding preserves evaluation and reflects inequalities, so the bound holds over `R`.

For a node other than the last, the derivative `p'` of the Hermite interpolant has degree
at most `2n - 1` and vanishes at the `n` nodes other than `x j` and, by Rolle's theorem,
at one point `c i` in each of the `n - 1` gaps
`(x i, x (i + 1))` with equal values at both ends. These are `2n - 1` distinct roots, so
`p' = c · (t - x n) · ∏_{i ≠ j} (t - x i) (t - c i)`, and the mean value theorem on the gap where
the values drop from `1` to `0` makes the leading coefficient positive. The sign of `p'` is then
known everywhere: `p` decreases left of `x 0`, increases right of `x n`, decreases across the
gap of `x j`, and on every other gap first increases and then decreases, so it stays above the
common value at the two ends of the gap.

The construction follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMFMathlib/Analysis/Calculus/Polynomial/StepInterpolation.lean` (`exists_step_majorant`,
`exists_step_minorant`).

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 5.4.4, p. 254.
-/

open Set

namespace Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

namespace StepInterpolation

variable [IsRealClosed R]

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
/-- The Hermite interpolant with the step values `if i ≤ j then 1 else 0` at the nodes and with
derivative zero at the nodes other than `x j`, of degree at most `2n`. -/
private theorem exists_interpolant [CharZero R] {n : ℕ} {x : Fin (n + 1) → R}
    (hx : Function.Injective x) (j : Fin (n + 1)) :
    ∃ p : R[X], p.natDegree ≤ 2 * n ∧ (∀ i, p.eval (x i) = if i ≤ j then 1 else 0) ∧
      ∀ i, i ≠ j → p.derivative.eval (x i) = 0 := by
  let m (i : Fin (n + 1)) : ℕ := if i = j then 1 else 2
  let jet (i : Fin (n + 1)) (k : Fin (m i)) : R :=
    if k.val = 0 then (if i ≤ j then 1 else 0) else 0
  obtain ⟨p, hp⟩ := (ordinaryHermiteJet_bijective hx m
    (fun _ k _ => isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr k.factorial_ne_zero))).2 jet
  have hm : (∑ i, m i) = 2 * n + 1 := by
    simp only [m, Finset.sum_ite, Finset.filter_eq', Finset.filter_ne', Finset.mem_univ,
      ↓reduceIte, Finset.sum_const, Finset.card_singleton, Finset.card_erase_of_mem,
      Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right, smul_eq_mul, mul_one]
    omega
  have hdeg : (p : R[X]).degree < ((2 * n + 1 : ℕ) : WithBot ℕ) :=
    (mem_degreeLT.mp p.property).trans_le (WithBot.coe_le_coe.mpr hm.le)
  refine ⟨p, ?_, fun i => ?_, fun i hi => ?_⟩
  · by_cases hz : (p : R[X]) = 0
    · simp [hz]
    · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hz).mpr hdeg)
  · have hk : 0 < m i := by simp only [m]; split_ifs <;> decide
    simpa [ordinaryHermiteJet_apply, jet] using congrFun (congrFun hp i) ⟨0, hk⟩
  · have hk : 1 < m i := by simp [m, hi]
    simpa [ordinaryHermiteJet_apply, jet] using congrFun (congrFun hp i) ⟨1, hk⟩

omit [Field R] [IsStrictOrderedRing R] [IsRealClosed R] in
/-- A point strictly inside the gap `(x i, x (i + 1))` is not a node. -/
private theorem gap_point_ne_node {n : ℕ} {x : Fin (n + 1) → R} (hx : Monotone x)
    {i : Fin n} {z : R} (hz : z ∈ Ioo (x i.castSucc) (x i.succ)) (k : Fin (n + 1)) :
    z ≠ x k := by
  rcases le_or_gt k i.castSucc with hk | hk
  · exact ((hx hk).trans_lt hz.1).ne'
  · exact (hz.2.trans_le (hx (Fin.castSucc_lt_iff_succ_le.mp hk))).ne

omit [Field R] [IsStrictOrderedRing R] [IsRealClosed R] in
/-- Points in two different gaps are ordered as the gaps. -/
private theorem gap_point_lt {n : ℕ} {x : Fin (n + 1) → R} (hx : Monotone x)
    {i k : Fin n} (hik : i < k) {u v : R} (hu : u ∈ Ioo (x i.castSucc) (x i.succ))
    (hv : v ∈ Ioo (x k.castSucc) (x k.succ)) : u < v :=
  hu.2.trans_le ((hx (Fin.succ_le_castSucc_iff.mpr hik)).trans hv.1.le)

omit [IsRealClosed R] in
/-- For `t` in the gap of `i` and `c` in the gap of `k ≠ i`, `(t - x k) (t - c) > 0`. -/
private theorem pair_pos_of_other_gap {n : ℕ} {x : Fin (n + 1) → R} (hx : Monotone x)
    {i k : Fin n} {t c : R} (ht : t ∈ Ioo (x i.castSucc) (x i.succ))
    (hc : c ∈ Ioo (x k.castSucc) (x k.succ)) (hki : k ≠ i) :
    0 < (t - x k.castSucc) * (t - c) := by
  rcases lt_or_gt_of_ne hki with hk | hk
  · have hct := gap_point_lt hx hk hc ht
    exact mul_pos (sub_pos.mpr (hc.1.trans hct)) (sub_pos.mpr hct)
  · have htx : t < x k.castSucc :=
      ht.2.trans_le (hx (Fin.succ_le_castSucc_iff.mpr hk))
    exact mul_pos_of_neg_of_neg (sub_neg.mpr htx) (sub_neg.mpr (htx.trans hc.1))

/-- By the mean value theorem, `p'` is negative somewhere in the gap of `j`, where the values
drop from `1` to `0`. -/
private theorem exists_derivative_neg {n : ℕ} {x : Fin (n + 1) → R} {j : Fin n}
    (hlt : x j.castSucc < x j.succ) {p : R[X]}
    (hv : ∀ i, p.eval (x i) = if i ≤ j.castSucc then 1 else 0) :
    ∃ z ∈ Ioo (x j.castSucc) (x j.succ), p.derivative.eval z < 0 := by
  obtain ⟨z, hz, hd⟩ := p.exists_eval_sub_eq_derivative_eval_mul hlt
  rw [hv, hv, ite_eq_left le_rfl, ite_eq_right Fin.castSucc_lt_succ.not_ge] at hd
  refine ⟨z, hz, neg_of_mul_neg_left ?_ (sub_nonneg.mpr hlt.le)⟩
  rw [← hd]
  norm_num

omit [IsStrictOrderedRing R] [IsRealClosed R] in
/-- The derivative of the interpolant for the node `x j.castSucc`, written through its
`2n - 1` known roots: the nodes other than `x j.castSucc` and one Rolle point `c i` in every gap
`i ≠ j`. -/
private theorem derivative_eval_eq_prod {n : ℕ} {x : Fin (n + 1) → R} (hx : StrictMono x)
    {p : R[X]} {j : Fin n} (hd : ∀ i, i ≠ j.castSucc → p.derivative.eval (x i) = 0)
    (hdeg : p.natDegree ≤ 2 * n) {c : Fin n → R}
    (hc : ∀ i, i ≠ j → c i ∈ Ioo (x i.castSucc) (x i.succ) ∧ p.derivative.eval (c i) = 0) :
    ∀ z, p.derivative.eval z = p.derivative.leadingCoeff *
      (z - x (Fin.last n)) * ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i) := by
  rcases eq_or_ne p.derivative 0 with h0 | h0
  · simp [h0]
  set I := Finset.univ.erase j
  set A := I.image (fun i => x i.castSucc)
  set B := I.image c
  have hA : Set.InjOn (fun i : Fin n => x i.castSucc) I := fun i _ k _ h =>
    Fin.castSucc_injective _ (hx.injective h)
  have hm (i : Fin n) (hi : i ∈ I) : c i ∈ Ioo (x i.castSucc) (x i.succ) :=
    (hc i (Finset.mem_erase.mp hi).1).1
  have hB : Set.InjOn c I := fun i hi k hk h => by
    by_contra hik
    rcases lt_or_gt_of_ne hik with hik | hik
    · exact (gap_point_lt hx.monotone hik (hm i hi) (hm k hk)).ne h
    · exact (gap_point_lt hx.monotone hik (hm k hk) (hm i hi)).ne' h
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzA
    obtain ⟨k, hk, hcz⟩ := Finset.mem_image.mp hzB
    exact gap_point_ne_node hx.monotone (hm k hk) _ hcz
  have hlast : x (Fin.last n) ∉ A ∪ B := fun h => by
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact (hx (Fin.castSucc_lt_last i)).ne hi
    · obtain ⟨i, hi, hci⟩ := Finset.mem_image.mp h
      exact gap_point_ne_node hx.monotone (hm i hi) _ hci
  set S := insert (x (Fin.last n)) (A ∪ B)
  have hcard : S.card = 2 * n - 1 := by
    have := j.pos
    simp only [S, Finset.card_insert_of_notMem hlast, Finset.card_union_of_disjoint hAB, A, B,
      Finset.card_image_of_injOn hA, Finset.card_image_of_injOn hB, I,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  have hzero (z : R) (hz : z ∈ S) : p.derivative.eval z = 0 := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hd _ (Fin.castSucc_lt_last j).ne'
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact hd _ fun h => (Finset.mem_erase.mp hi).1 (Fin.castSucc_injective _ h)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact (hc i (Finset.mem_erase.mp hi).1).2
  have hle : p.derivative.natDegree ≤ S.card :=
    hcard ▸ (natDegree_derivative_le p).trans (Nat.sub_le_sub_right hdeg 1)
  have hr := roots_eq_of_natDegree_le_card_of_ne_zero hzero hle h0
  have hsplit : p.derivative.Splits := splits_iff_card_roots.mpr (by
    rw [hr, Finset.card_val]
    exact le_antisymm (by simpa only [hr, Finset.card_val] using card_roots' p.derivative) hle)
  intro z
  rw [hsplit.eval_eq_prod_roots, hr, Finset.prod_map_val, Finset.prod_insert hlast,
    Finset.prod_union hAB, Finset.prod_image hA, Finset.prod_image hB,
    ← Finset.prod_mul_distrib]
  ring

/-- The leading coefficient of `p'` is positive: in the gap of `j` all the paired factors are
positive, `z - x n` is negative, and `p'` is negative somewhere there. -/
private theorem leadingCoeff_derivative_pos {n : ℕ} {x : Fin (n + 1) → R} (hx : StrictMono x)
    {p : R[X]} {j : Fin n} (hv : ∀ i, p.eval (x i) = if i ≤ j.castSucc then 1 else 0)
    {c : Fin n → R} (hc : ∀ i, i ≠ j → c i ∈ Ioo (x i.castSucc) (x i.succ))
    (hfactor : ∀ z, p.derivative.eval z = p.derivative.leadingCoeff * (z - x (Fin.last n)) *
      ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i)) :
    0 < p.derivative.leadingCoeff := by
  obtain ⟨z, hz, hneg⟩ := exists_derivative_neg (hx Fin.castSucc_lt_succ) hv
  rw [hfactor] at hneg
  have hprod : 0 < ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i) :=
    Finset.prod_pos fun i hi => pair_pos_of_other_gap hx.monotone hz
      (hc i (Finset.mem_erase.mp hi).1) (Finset.mem_erase.mp hi).1
  have hright : z - x (Fin.last n) < 0 :=
    sub_neg.mpr (hz.2.trans_le (hx.monotone (Fin.le_last _)))
  by_contra! hle
  exact hneg.not_ge (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hle hright.le) hprod.le)

omit [IsRealClosed R] in
/-- Left of `x n`, `p'` is nonpositive wherever all the paired factors are nonnegative. -/
private theorem derivative_eval_nonpos {n : ℕ} {x : Fin (n + 1) → R} {p : R[X]} {j : Fin n}
    {c : Fin n → R}
    (hfactor : ∀ z, p.derivative.eval z = p.derivative.leadingCoeff * (z - x (Fin.last n)) *
      ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i))
    (hlead : 0 < p.derivative.leadingCoeff) {t : R} (ht : t ≤ x (Fin.last n))
    (h : ∀ i, i ≠ j → 0 ≤ (t - x i.castSucc) * (t - c i)) :
    p.derivative.eval t ≤ 0 := by
  rw [hfactor]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hlead.le (sub_nonpos.mpr ht))
    (Finset.prod_nonneg fun i hi => h i (Finset.mem_erase.mp hi).1)

/-- On a gap `i ≠ j`, where the values at both ends agree, `p` stays above the value at the left
end: it increases up to the Rolle point `c i` and decreases after it. -/
private theorem eval_ge_of_mem_gap {n : ℕ} {x : Fin (n + 1) → R} (hx : Monotone x)
    {p : R[X]} {j : Fin n} (hv : ∀ i, p.eval (x i) = if i ≤ j.castSucc then 1 else 0)
    {c : Fin n → R} (hc : ∀ i, i ≠ j → c i ∈ Ioo (x i.castSucc) (x i.succ))
    (hfactor : ∀ z, p.derivative.eval z = p.derivative.leadingCoeff * (z - x (Fin.last n)) *
      ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i))
    (hlead : 0 < p.derivative.leadingCoeff) {i : Fin n} (hij : i ≠ j) {t : R}
    (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    (if i.castSucc ≤ j.castSucc then (1 : R) else 0) ≤ p.eval t := by
  have hi := hc i hij
  have hiright : x i.succ ≤ x (Fin.last n) := hx (Fin.le_last _)
  rcases le_or_gt t (c i) with htc | htc
  · have hm : MonotoneOn (fun z => p.eval z) (Icc (x i.castSucc) (c i)) := by
      refine p.monotoneOn_of_derivative_nonneg fun z hz => ?_
      rw [hfactor, ← Finset.mul_prod_erase _ _
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)]
      have hp : 0 ≤ ∏ k ∈ (Finset.univ.erase j).erase i, (z - x k.castSucc) * (z - c k) := by
        refine Finset.prod_nonneg fun k hk => ?_
        obtain ⟨hki, hkj⟩ := Finset.mem_erase.mp hk
        exact (pair_pos_of_other_gap hx ⟨hz.1, hz.2.trans hi.2⟩
          (hc k (Finset.mem_erase.mp hkj).1) hki).le
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hlead.le
        (sub_nonpos.mpr (hz.2.le.trans (hi.2.le.trans hiright))))
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz.1.le) (sub_nonpos.mpr hz.2.le)) hp)
    rw [← hv]
    exact hm ⟨le_rfl, hi.1.le⟩ ⟨ht.1, htc⟩ ht.1
  · have hm : AntitoneOn (fun z => p.eval z) (Icc (c i) (x i.succ)) := by
      refine p.antitoneOn_of_derivative_nonpos fun z hz => ?_
      refine derivative_eval_nonpos hfactor hlead (hz.2.le.trans hiright) fun k hkj => ?_
      rcases eq_or_ne k i with rfl | hki
      · exact mul_nonneg (sub_nonneg.mpr (hi.1.trans hz.1).le) (sub_nonneg.mpr hz.1.le)
      · exact (pair_pos_of_other_gap hx ⟨hi.1.trans hz.1, hz.2⟩ (hc k hkj) hki).le
    -- the value at the left end of the gap equals the value at the right end
    have hval : (if i.castSucc ≤ j.castSucc then (1 : R) else 0) = p.eval (x i.succ) := by
      rw [hv]
      simp only [Fin.castSucc_le_castSucc_iff, Fin.succ_le_castSucc_iff, Ne.le_iff_lt hij]
    rw [hval]
    exact hm ⟨htc.le, ht.2⟩ ⟨hi.2.le, le_rfl⟩ ht.2

/-- Left of the first node `p ≥ 1`: `p` decreases there and `p (x 0) = 1`. -/
private theorem one_le_eval_of_le_first {n : ℕ} {x : Fin (n + 1) → R} (hx : Monotone x)
    {p : R[X]} {j : Fin n} (hv : ∀ i, p.eval (x i) = if i ≤ j.castSucc then 1 else 0)
    {c : Fin n → R} (hc : ∀ i, i ≠ j → c i ∈ Ioo (x i.castSucc) (x i.succ))
    (hfactor : ∀ z, p.derivative.eval z = p.derivative.leadingCoeff * (z - x (Fin.last n)) *
      ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i))
    (hlead : 0 < p.derivative.leadingCoeff) {t : R} (ht : t ≤ x 0) : 1 ≤ p.eval t := by
  have hm : AntitoneOn (fun z => p.eval z) (Icc t (x 0)) := by
    refine p.antitoneOn_of_derivative_nonpos fun z hz => ?_
    have hz0 (k : Fin (n + 1)) : z ≤ x k := hz.2.le.trans (hx (Fin.zero_le _))
    exact derivative_eval_nonpos hfactor hlead (hz0 _) fun i hi =>
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hz0 _))
        (sub_nonpos.mpr ((hz0 _).trans (hc i hi).1.le))
  have hfirst : p.eval (x 0) = 1 := by rw [hv, ite_eq_left (Fin.zero_le _)]
  rw [← hfirst]
  exact hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

/-- Right of the last node `p ≥ 0`: `p` increases there and `p (x n) = 0`. -/
private theorem eval_nonneg_of_last_le {n : ℕ} {x : Fin (n + 1) → R} (hx : Monotone x)
    {p : R[X]} {j : Fin n} (hv : ∀ i, p.eval (x i) = if i ≤ j.castSucc then 1 else 0)
    {c : Fin n → R} (hc : ∀ i, i ≠ j → c i ∈ Ioo (x i.castSucc) (x i.succ))
    (hfactor : ∀ z, p.derivative.eval z = p.derivative.leadingCoeff * (z - x (Fin.last n)) *
      ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i))
    (hlead : 0 < p.derivative.leadingCoeff) {t : R} (ht : x (Fin.last n) ≤ t) :
    0 ≤ p.eval t := by
  have hm : MonotoneOn (fun z => p.eval z) (Icc (x (Fin.last n)) t) := by
    refine p.monotoneOn_of_derivative_nonneg fun z hz => ?_
    have hzc (i : Fin n) (hi : i ≠ j) : c i ≤ z :=
      (hc i hi).2.le.trans ((hx (Fin.le_last _)).trans hz.1.le)
    rw [hfactor]
    exact mul_nonneg (mul_nonneg hlead.le (sub_nonneg.mpr hz.1.le))
      (Finset.prod_nonneg fun i hi => mul_nonneg
        (sub_nonneg.mpr (((hc i (Finset.mem_erase.mp hi).1).1.le).trans
          (hzc i (Finset.mem_erase.mp hi).1)))
        (sub_nonneg.mpr (hzc i (Finset.mem_erase.mp hi).1)))
  have hlast : p.eval (x (Fin.last n)) = 0 := by
    rw [hv, ite_eq_right (Fin.castSucc_lt_last j).not_ge]
  rw [← hlast]
  exact hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

/-- On every gap, `p` lies above the indicator of `(-∞, x j.castSucc]`. -/
private theorem indicator_le_eval_of_mem_gap {n : ℕ} {x : Fin (n + 1) → R} (hx : StrictMono x)
    {p : R[X]} {j : Fin n} (hv : ∀ i, p.eval (x i) = if i ≤ j.castSucc then 1 else 0)
    {c : Fin n → R} (hc : ∀ i, i ≠ j → c i ∈ Ioo (x i.castSucc) (x i.succ))
    (hfactor : ∀ z, p.derivative.eval z = p.derivative.leadingCoeff * (z - x (Fin.last n)) *
      ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i))
    (hlead : 0 < p.derivative.leadingCoeff) {i : Fin n} {t : R}
    (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    (if t ≤ x j.castSucc then 1 else 0) ≤ p.eval t := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hpos := eval_ge_of_mem_gap hx.monotone hv hc hfactor hlead hij.ne ht
    rw [ite_eq_left (Fin.castSucc_le_castSucc_iff.mpr hij.le)] at hpos
    exact (ite_le_one le_rfl zero_le_one).trans hpos
  · rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hv, ite_eq_left le_rfl, ite_eq_left le_rfl]
    rw [ite_eq_right h.not_ge]
    -- across the gap of `j` all paired factors are positive, so `p` decreases to `p (x j.succ)`
    have hm : AntitoneOn (fun z => p.eval z) (Icc (x i.castSucc) (x i.succ)) := by
      refine p.antitoneOn_of_derivative_nonpos fun z hz => ?_
      exact derivative_eval_nonpos hfactor hlead (hz.2.le.trans (hx.monotone (Fin.le_last _)))
        fun k hkj => (pair_pos_of_other_gap hx.monotone hz (hc k hkj) hkj).le
    have hs : p.eval (x i.succ) = 0 := by rw [hv, ite_eq_right Fin.castSucc_lt_succ.not_ge]
    rw [← hs]
    exact hm ht ⟨(hx Fin.castSucc_lt_succ).le, le_rfl⟩ ht.2
  · have hpos := eval_ge_of_mem_gap hx.monotone hv hc hfactor hlead hij.ne' ht
    have hcast : j.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hij
    rw [ite_eq_right hcast.not_ge] at hpos
    rwa [ite_eq_right ((hx hcast).trans_le ht.1).not_ge]

/-- The interpolant majorizes the step function in a real closed field. -/
private theorem indicator_le_eval_castSucc {n : ℕ} {x : Fin (n + 1) → R} (hx : StrictMono x)
    (j : Fin n) {p : R[X]} (hdeg : p.natDegree ≤ 2 * n)
    (hv : ∀ i, p.eval (x i) = if i ≤ j.castSucc then 1 else 0)
    (hd : ∀ i, i ≠ j.castSucc → p.derivative.eval (x i) = 0)
    (t : R) : (if t ≤ x j.castSucc then 1 else 0) ≤ p.eval t := by
  -- a Rolle point in every gap other than that of `j`
  have hgap (i : Fin n) :
      ∃ z, i ≠ j → z ∈ Ioo (x i.castSucc) (x i.succ) ∧ p.derivative.eval z = 0 := by
    by_cases hij : i = j
    · exact ⟨0, fun h => (h hij).elim⟩
    · have heq : p.eval (x i.castSucc) = p.eval (x i.succ) := by
        rw [hv, hv]
        simp only [Fin.castSucc_le_castSucc_iff, Fin.succ_le_castSucc_iff, Ne.le_iff_lt hij]
      obtain ⟨z, hz⟩ := p.exists_derivative_root (hx Fin.castSucc_lt_succ) heq
      exact ⟨z, fun _ => hz⟩
  choose c hc using hgap
  have hfactor := derivative_eval_eq_prod hx hd hdeg hc
  have hmem i hi := (hc i hi).1
  have hlead := leadingCoeff_derivative_pos hx hv hmem hfactor
  rcases le_or_gt t (x 0) with hleft | hleft
  · exact (ite_le_one le_rfl zero_le_one).trans
      (one_le_eval_of_le_first hx.monotone hv hmem hfactor hlead hleft)
  rcases le_or_gt (x (Fin.last n)) t with hright | hright
  · rw [ite_eq_right ((hx (Fin.castSucc_lt_last j)).trans_le hright).not_ge]
    exact eval_nonneg_of_last_le hx.monotone hv hmem hfactor hlead hright
  -- `t` lies in the gap after the last node `x k ≤ t`
  set S := Finset.univ.filter fun i => x i ≤ t
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft.le⟩⟩
  set k := S.max' hS
  have hk : x k ≤ t := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hkn : k ≠ Fin.last n := fun h => hright.not_ge (h ▸ hk)
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hkn
  refine indicator_le_eval_of_mem_gap hx hv hmem hfactor hlead (i := i) ⟨hi ▸ hk, ?_⟩
  by_contra! h
  have hle : i.succ ≤ k := S.le_max' i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le⟩)
  exact Fin.castSucc_lt_succ.not_ge (hi ▸ hle)

end StepInterpolation

open StepInterpolation in
/-- **A polynomial majorant of a step function.** For `n + 1` increasing nodes `x i` and a node
`x j`, some polynomial of degree at most `2n` takes the value `1` at the nodes `x i` with `i ≤ j`
and `0` at the others, and lies above the indicator of `(-∞, x j]` on all of `R`. -/
public theorem exists_step_majorant {n : ℕ} {x : Fin (n + 1) → R} (hx : StrictMono x)
    (j : Fin (n + 1)) : ∃ p : R[X], p.natDegree ≤ 2 * n ∧
      (∀ i, p.eval (x i) = if i ≤ j then 1 else 0) ∧
      ∀ t : R, (if t ≤ x j then 1 else 0) ≤ p.eval t := by
  induction j using Fin.lastCases with
  | last => exact ⟨1, by simp, fun i => by simp [Fin.le_last], fun t => by simp [ite_le_one]⟩
  | cast k =>
    obtain ⟨p, hdeg, hv, hd⟩ := exists_interpolant hx.injective k.castSucc
    refine ⟨p, hdeg, hv, fun t => ?_⟩
    obtain ⟨K, _, _, _, _, ι, hι, -⟩ := TauCeti.RealClosure.exists_realClosure R
    have h := indicator_le_eval_castSucc (hι.comp hx) k (p := p.map ι)
      (natDegree_map_le.trans hdeg)
      (fun i => by simp [Function.comp_apply, hv, apply_ite ι])
      (fun i hi => by simp [Function.comp_apply, derivative_map, hd i hi]) (ι t)
    apply hι.le_iff_le.mp
    simpa [Function.comp_apply, hι.le_iff_le, apply_ite ι] using h

/-- **A polynomial minorant of a step function.** For `n + 1` increasing nodes `x i` and a node
`x j`, some polynomial of degree at most `2n` takes the value `1` at the nodes `x i` with `i < j`
and `0` at the others, and lies below the indicator of `(-∞, x j)` on all of `R`. -/
public theorem exists_step_minorant {n : ℕ} {x : Fin (n + 1) → R} (hx : StrictMono x)
    (j : Fin (n + 1)) : ∃ p : R[X], p.natDegree ≤ 2 * n ∧
      (∀ i, p.eval (x i) = if i < j then 1 else 0) ∧
      ∀ t : R, p.eval t ≤ (if t < x j then 1 else 0) := by
  -- reflect: `1 - q (-t)` for the majorant `q` of the reflected nodes `-x (rev i)`
  have hy : StrictMono fun i => -x (Fin.rev i) := fun _ _ h =>
    neg_lt_neg (hx (Fin.rev_lt_rev.mpr h))
  obtain ⟨q, hdeg, hnodes, hq⟩ := exists_step_majorant hy (Fin.rev j)
  have heval (t : R) : (1 - q.comp (-X)).eval t = 1 - q.eval (-t) := by simp
  refine ⟨1 - q.comp (-X), ?_, fun i => ?_, fun t => ?_⟩
  · refine (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_comp_le.trans ?_))
    simpa using hdeg
  · have h := hnodes (Fin.rev i)
    simp only [Fin.rev_rev, Fin.rev_le_rev] at h
    rw [heval, h]
    by_cases h1 : i < j
    · rw [ite_eq_right (not_le.mpr h1), ite_eq_left h1, sub_zero]
    · rw [ite_eq_left (not_lt.mp h1), ite_eq_right h1, sub_self]
  · have h := hq (-t)
    simp only [Fin.rev_rev, neg_le_neg_iff] at h
    rw [heval]
    by_cases h1 : x j ≤ t
    · rw [ite_eq_left h1] at h
      rw [ite_eq_right (not_lt.mpr h1)]
      linarith
    · rw [ite_eq_right h1] at h
      rw [ite_eq_left (not_le.mp h1)]
      linarith

end Polynomial
