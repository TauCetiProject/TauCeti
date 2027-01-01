/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Multiplicity
public import TauCeti.Data.Nat.Factorization.OddExponentPart
import TauCeti.Data.Nat.Factorization.Basic
import TauCeti.Data.Nat.Interval

/-!
# Degrees and conductors of the symmetric-power moments of Kloosterman sums

Let `p` be a prime and `k ≥ 1`. The symmetric-power moments of the rank-two Kloosterman sums
over the finite fields `𝔽_{pᵐ}` assemble into a generating series `Z_k(p; T)`, which is a polynomial
with integer coefficients. Fresán, Sabbah and Yu [FSY, §5.1] describe its degree and the local
data of the moment motive by a few explicit arithmetic functions of `p` and `k`, which this file
defines and relates.

* The degree of `Z_k(p; T)` is `kloostermanMomentDegree p k`: `(k + 1)/2 − ⌊(k + p)/(2p)⌋` for odd
  `k` and odd `p`, `(k + 1)/2` for odd `k` and `p = 2`, `k/2 − ⌊k/(2p)⌋` for even `k` and odd `p`,
  and `⌊(k + 2)/4⌋` for even `k` and `p = 2` [FSY, (5.1)–(5.4)], after Fu–Wan and Yun; it is also
  the Swan conductor at `∞` of `Sym^k Kl₂`. That `Z_k(p; T)` is a polynomial of this degree is not
  proved here.
* The sets `Θ⁺_p` and `Θ⁻_p` (`kloostermanThetaPlus k p` and `kloostermanThetaMinus k p`) of odd
  `a ≥ 1` with `a p ≤ k` and `v_p(a)` odd, respectively even [FSY, §5.1.2]. For odd `k` they index
  the inertia-invariant, respectively ramified, extra lines of the moment motive at an odd prime
  `p`, so `|Θ⁻_p|` is the exponent of `p` in its conductor.
* The conductor of the odd moment motive, `kloostermanOddConductor k = ∏_{p odd} p^{|Θ⁻_p|}`, and
  the odd part of the conductor of the even moment motive,
  `kloostermanEvenConductor k = ∏_{p odd} p^{⌊k/(2p)⌋}` [FSY, (5.14) and §5.1.4].
* The dimension `kloostermanMiddleDim k = ⌊(k - 1)/2⌋ - δ_{4 ∣ k}` of the moment motive
  [FSY, (4.13)].

The content is elementary counting. Together `Θ⁺_p` and `Θ⁻_p` are the odd `a ≤ ⌊k/p⌋`, of which
there are `⌊(k + p)/(2p)⌋`; so for odd `k` and odd `p` the degree is `(k + 1)/2 − |Θ⁺_p| − |Θ⁻_p|`,
and it takes the uniform value `⌊(k + 1)/2⌋` once `p > k`. Multiplication by an odd prime `p`
matches the odd `a` with `a p ≤ k` and `v_p(a)` even with the odd `j ≤ k` with `v_p(j)` odd, so
the odd conductor is the product `∏_{j ≤ k odd} sf(j)` of the squarefree parts of `1, 3, …, k`
[FSY, Remark 5.15]. Likewise the even `j ≤ k` divisible by an odd prime `p` are the multiples of
`2p`, so the even conductor is the product of the odd radicals of `2, 4, …, k`. For instance the
odd conductor at `k = 9` is `sf(3) sf(5) sf(7) sf(9) = 3 · 5 · 7 · 1 = 105`, although the radical
of `9` is `3`, and the even conductor at `k = 6` is `3`.

## Main definitions

* `TauCeti.kloostermanMomentDegree p k`: the explicit degree of `Z_k(p; T)`.
* `TauCeti.kloostermanThetaPlus k p`, `TauCeti.kloostermanThetaMinus k p`: the sets `Θ⁺_p`, `Θ⁻_p`.
* `TauCeti.kloostermanOddConductor k`, `TauCeti.kloostermanEvenConductor k`: the conductors.
* `TauCeti.kloostermanMiddleDim k`: the dimension `d_k` of the moment motive.

## Main results

* `TauCeti.card_kloostermanThetaPlus_add_card_kloostermanThetaMinus`:
  `|Θ⁺_p| + |Θ⁻_p| = ⌊(k + p)/(2p)⌋`.
* `TauCeti.kloostermanThetaPlus_two`: `Θ⁺_2 = ∅`.
* `TauCeti.kloostermanThetaPlus_eq_empty_of_lt_sq`: `Θ⁺_p = ∅` for `k < p²`.
* `TauCeti.kloostermanMomentDegree_of_lt`: for `k < p` the degree is `⌊(k + 1)/2⌋`.
* `TauCeti.kloostermanMomentDegree_eq_sub_card`: for odd `k` and odd `p`, the degree is
  `(k + 1)/2 − |Θ⁺_p| − |Θ⁻_p|`.
* `TauCeti.kloostermanMomentDegree_of_even`: for even `k` the degree is `k/2 − ⌊k/(2p)⌋` at every
  `p`, including `p = 2`, where `k/2 − ⌊k/4⌋ = ⌊(k + 2)/4⌋`.
* `TauCeti.factorization_kloostermanOddConductor`, `TauCeti.factorization_kloostermanEvenConductor`:
  the exponent of a prime `q` in the conductors is `|Θ⁻_q|`, respectively `⌊k/(2q)⌋`, for odd `q`,
  and `0` for `q = 2`.
* `TauCeti.kloostermanOddConductor_eq_prod_oddExpPart`: the odd conductor is the product of the
  squarefree parts `Nat.oddExpPart 1 j` of the odd `j ≤ k`.
* `TauCeti.kloostermanEvenConductor_eq_prod_prod_primeFactors`: the even conductor is the
  product, over the even `j ≤ k`, of the odd primes dividing `j`.
* `TauCeti.kloostermanOddConductor_one`, `TauCeti.kloostermanOddConductor_three`,
  `TauCeti.kloostermanEvenConductor_eq_one_of_lt_six`: `N_1 = 1`, `N_3 = 3`, and `N'_k = 1` for
  `k < 6`.
* `TauCeti.kloostermanMiddleDim_of_four_dvd`, `TauCeti.kloostermanMiddleDim_of_not_four_dvd`,
  `TauCeti.kloostermanMiddleDim_of_odd`: the dimension is `(k - 1)/2 - 1` if `4 ∣ k` and
  `(k - 1)/2` otherwise, in particular for odd `k`; `d_2 = d_4 = 0`
  (`TauCeti.kloostermanMiddleDim_two`, `TauCeti.kloostermanMiddleDim_four`).

## References

* [FSY] J. Fresán, C. Sabbah and J.-D. Yu, *Hodge theory of Kloosterman connections*, Duke Math.
  J. **171** (2022), 1649–1747, §5.1: the degrees (5.1)–(5.4), the sets `Θ^±_p` of §5.1.2, the
  conductor (5.14) and Remark 5.15, and the even conductor of §5.1.4; (4.13) for the dimension.
* L. Fu and D. Wan, *L-functions for symmetric products of Kloosterman sums*, J. Reine Angew. Math.
  **589** (2005), 79–103: the degree for odd `p`.
* Z. Yun, *Galois representations attached to moments of Kloosterman sums and conjectures of
  Evans*, Compos. Math. **151** (2015), 68–120: the degree for `p = 2`.
-/

public section

open Finset

namespace TauCeti

/-! ### The sets `Θ⁺_p` and `Θ⁻_p` -/

/-- The set `Θ⁺_p` of odd integers `a ≥ 1` with `a p ≤ k` and `v_p(a)` odd [FSY, §5.1.2]. For odd
`k` and an odd prime `p`, it indexes the inertia-invariant extra lines of the `k`-th moment motive
at `p`. Membership is `mem_kloostermanThetaPlus`. -/
noncomputable def kloostermanThetaPlus (k p : ℕ) : Finset ℕ :=
  (range (k + 1)).filter fun a ↦ Odd a ∧ a * p ≤ k ∧ Odd (multiplicity p a)

/-- The set `Θ⁻_p` of odd integers `a ≥ 1` with `a p ≤ k` and `v_p(a)` even [FSY, §5.1.2]. For odd
`k` and an odd prime `p`, it indexes the ramified extra lines of the `k`-th moment motive at `p`,
and its cardinality is the exponent of `p` in the conductor. Membership is
`mem_kloostermanThetaMinus`. -/
noncomputable def kloostermanThetaMinus (k p : ℕ) : Finset ℕ :=
  (range (k + 1)).filter fun a ↦ Odd a ∧ a * p ≤ k ∧ Even (multiplicity p a)

variable {k p a : ℕ}

@[simp]
theorem mem_kloostermanThetaPlus (hp : p ≠ 0) :
    a ∈ kloostermanThetaPlus k p ↔ Odd a ∧ a * p ≤ k ∧ Odd (multiplicity p a) := by
  simp only [kloostermanThetaPlus, mem_filter, mem_range, and_iff_right_iff_imp]
  rintro ⟨-, h, -⟩
  have := Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hp)
  omega

@[simp]
theorem mem_kloostermanThetaMinus (hp : p ≠ 0) :
    a ∈ kloostermanThetaMinus k p ↔ Odd a ∧ a * p ≤ k ∧ Even (multiplicity p a) := by
  simp only [kloostermanThetaMinus, mem_filter, mem_range, and_iff_right_iff_imp]
  rintro ⟨-, h, -⟩
  have := Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hp)
  omega

/-- `Θ⁺_2` is empty: an odd integer has `2`-adic valuation `0`. -/
@[simp]
theorem kloostermanThetaPlus_two (k : ℕ) : kloostermanThetaPlus k 2 = ∅ := by
  refine filter_false_of_mem fun a _ ⟨ha, _, hv⟩ ↦ ?_
  rw [multiplicity_eq_zero_of_not_dvd ha.not_two_dvd_nat] at hv
  exact Nat.not_odd_zero hv

/-- `Θ⁺_p` is empty for `k < p²`: an `a` with `v_p(a)` odd is a positive multiple of `p`, so
`a p ≥ p²`. In particular `Θ⁺_p = ∅` for every prime `p > k`, and for every prime when `k ≤ 3`. -/
theorem kloostermanThetaPlus_eq_empty_of_lt_sq (h : k < p ^ 2) : kloostermanThetaPlus k p = ∅ := by
  refine filter_false_of_mem fun a _ ⟨ha, hap, hv⟩ ↦ ?_
  have hpa : p ≤ a := Nat.le_of_dvd ha.pos (dvd_of_multiplicity_pos (Nat.pos_of_ne_zero
    fun h0 ↦ Nat.not_odd_zero (h0 ▸ hv)))
  have : p * p ≤ a * p := Nat.mul_le_mul_right p hpa
  rw [sq] at h
  omega

theorem disjoint_kloostermanThetaPlus_kloostermanThetaMinus (k p : ℕ) :
    Disjoint (kloostermanThetaPlus k p) (kloostermanThetaMinus k p) :=
  disjoint_filter_filter' _ _ fun _ h₁ h₂ a ha ↦
    Nat.not_even_iff_odd.mpr (h₁ a ha).2.2 (h₂ a ha).2.2

/-- Together, `Θ⁺_p` and `Θ⁻_p` are the odd integers `a ≤ ⌊k/p⌋`. -/
theorem kloostermanThetaPlus_union_kloostermanThetaMinus (hp : p ≠ 0) :
    kloostermanThetaPlus k p ∪ kloostermanThetaMinus k p = (range (k / p + 1)).filter Odd := by
  ext a
  rw [mem_union, mem_kloostermanThetaPlus hp, mem_kloostermanThetaMinus hp, mem_filter, mem_range,
    Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hp)]
  rcases Nat.even_or_odd (multiplicity p a) with h | h
  · simp [h, Nat.not_odd_iff_even.mpr h, and_comm]
  · simp [h, Nat.not_even_iff_odd.mpr h, and_comm]

/-- **The number of extra lines.** `|Θ⁺_p| + |Θ⁻_p| = ⌊(k + p)/(2p)⌋ = ⌊k/(2p) + 1/2⌋`. -/
theorem card_kloostermanThetaPlus_add_card_kloostermanThetaMinus (hp : p ≠ 0) :
    #(kloostermanThetaPlus k p) + #(kloostermanThetaMinus k p) = (k + p) / (2 * p) := by
  rw [← card_union_of_disjoint (disjoint_kloostermanThetaPlus_kloostermanThetaMinus k p),
    kloostermanThetaPlus_union_kloostermanThetaMinus hp, Nat.card_filter_odd_range,
    ← Nat.add_div_right k (Nat.pos_of_ne_zero hp), Nat.div_div_eq_div_mul, mul_comm]

/-! ### The degree of the moment generating series -/

/-- The explicit value [FSY, (5.1)–(5.4)] of the degree of the generating series `Z_k(p; T)` of the
`k`-th symmetric-power moments of Kloosterman sums over the finite fields of characteristic `p`,
for `k ≥ 1`: `(k + 1)/2 − ⌊(k + p)/(2p)⌋` for odd `k` and odd `p`, `(k + 1)/2` for odd `k` and
`p = 2`, `k/2 − ⌊k/(2p)⌋` for even `k` and odd `p`, and `⌊(k + 2)/4⌋` for even `k` and `p = 2`.
The four cases unfold by `kloostermanMomentDegree_of_odd_of_ne_two`,
`kloostermanMomentDegree_two_of_odd` and `kloostermanMomentDegree_of_even`. -/
def kloostermanMomentDegree (p k : ℕ) : ℕ :=
  if Odd k then
    if p = 2 then (k + 1) / 2 else (k + 1) / 2 - (k + p) / (2 * p)
  else
    if p = 2 then (k + 2) / 4 else k / 2 - k / (2 * p)

theorem kloostermanMomentDegree_of_odd_of_ne_two (hk : Odd k) (hp : p ≠ 2) :
    kloostermanMomentDegree p k = (k + 1) / 2 - (k + p) / (2 * p) := by
  simp [kloostermanMomentDegree, hk, hp]

theorem kloostermanMomentDegree_two_of_odd (hk : Odd k) :
    kloostermanMomentDegree 2 k = (k + 1) / 2 := by
  simp [kloostermanMomentDegree, hk]

/-- For even `k` the degree is `k/2 − ⌊k/(2p)⌋` at every `p`: at `p = 2` the defining value
`⌊(k + 2)/4⌋` equals `k/2 − ⌊k/4⌋`. -/
theorem kloostermanMomentDegree_of_even (hk : Even k) :
    kloostermanMomentDegree p k = k / 2 - k / (2 * p) := by
  simp only [kloostermanMomentDegree, Nat.not_odd_iff_even.mpr hk, ite_false]
  split_ifs with hp
  · obtain ⟨m, rfl⟩ := hk
    subst hp
    omega
  · rfl

/-- **The uniform degree.** For `p > k` the degree is `⌊(k + 1)/2⌋`. -/
theorem kloostermanMomentDegree_of_lt (h : k < p) :
    kloostermanMomentDegree p k = (k + 1) / 2 := by
  have hp : 0 < 2 * p := by omega
  rcases Nat.even_or_odd k with hk | hk
  · rw [kloostermanMomentDegree_of_even hk, Nat.div_eq_of_lt (by omega : k < 2 * p)]
    obtain ⟨m, rfl⟩ := hk
    omega
  · rcases eq_or_ne p 2 with rfl | hp2
    · exact kloostermanMomentDegree_two_of_odd hk
    · rw [kloostermanMomentDegree_of_odd_of_ne_two hk hp2,
        Nat.div_eq_of_lt (by omega : k + p < 2 * p), Nat.sub_zero]

/-- For odd `k` and odd `p`, the degree is `(k + 1)/2 − |Θ⁺_p| − |Θ⁻_p|`: each extra line of the
moment motive at `p` lowers the degree of `Z_k(p; T)` by one. -/
theorem kloostermanMomentDegree_eq_sub_card (hk : Odd k) (hp₀ : p ≠ 0) (hp : p ≠ 2) :
    kloostermanMomentDegree p k =
      (k + 1) / 2 - #(kloostermanThetaPlus k p) - #(kloostermanThetaMinus k p) := by
  rw [kloostermanMomentDegree_of_odd_of_ne_two hk hp, Nat.sub_sub,
    card_kloostermanThetaPlus_add_card_kloostermanThetaMinus hp₀]

/-! ### The conductors -/

/-- The conductor `N_k = ∏_{p odd} p^{|Θ⁻_p|}` of the odd moment motive [FSY, (5.14)]; only the
odd primes `p ≤ k` contribute. It unfolds by `kloostermanOddConductor_def`, and it is the product
of the squarefree parts of `1, 3, …, k` (`kloostermanOddConductor_eq_prod_oddExpPart`). -/
noncomputable def kloostermanOddConductor (k : ℕ) : ℕ :=
  ∏ p ∈ (range (k + 1)).filter (fun p ↦ p.Prime ∧ p ≠ 2), p ^ #(kloostermanThetaMinus k p)

/-- The odd part `N′_k = ∏_{p odd} p^{⌊k/(2p)⌋}` of the conductor of the even moment motive
[FSY, §5.1.4]; only the odd primes `p ≤ k` contribute. It unfolds by
`kloostermanEvenConductor_def`, and it is the product of the odd radicals of `2, 4, …, k`
(`kloostermanEvenConductor_eq_prod_prod_primeFactors`). -/
def kloostermanEvenConductor (k : ℕ) : ℕ :=
  ∏ p ∈ (range (k + 1)).filter (fun p ↦ p.Prime ∧ p ≠ 2), p ^ (k / (2 * p))

theorem kloostermanOddConductor_def (k : ℕ) :
    kloostermanOddConductor k =
      ∏ p ∈ (range (k + 1)).filter (fun p ↦ p.Prime ∧ p ≠ 2), p ^ #(kloostermanThetaMinus k p) := by
  rw [kloostermanOddConductor]

theorem kloostermanEvenConductor_def (k : ℕ) :
    kloostermanEvenConductor k =
      ∏ p ∈ (range (k + 1)).filter (fun p ↦ p.Prime ∧ p ≠ 2), p ^ (k / (2 * p)) := by
  rw [kloostermanEvenConductor]

/-- A product `∏_{p ≤ k odd prime} p^{e(p)}` has exponent `e(q)` at an odd prime `q` and `0`
elsewhere, provided `e` vanishes beyond `k`. -/
private theorem factorization_prod_pow_oddPrime (k : ℕ) (e : ℕ → ℕ) (he : ∀ q, k < q → e q = 0)
    (q : ℕ) :
    (∏ p ∈ (range (k + 1)).filter (fun p ↦ p.Prime ∧ p ≠ 2), p ^ e p).factorization q =
      if q.Prime ∧ q ≠ 2 then e q else 0 := by
  rw [Nat.factorization_prod_pow_apply fun p hp ↦ (mem_filter.mp hp).2.1]
  simp only [mem_filter, mem_range, Nat.lt_succ_iff]
  by_cases hqk : q ≤ k
  · simp [hqk]
  · simp [hqk, he q (by omega)]

theorem kloostermanOddConductor_ne_zero (k : ℕ) : kloostermanOddConductor k ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hp ↦ pow_ne_zero _ (mem_filter.mp hp).2.1.ne_zero

theorem kloostermanEvenConductor_ne_zero (k : ℕ) : kloostermanEvenConductor k ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hp ↦ pow_ne_zero _ (mem_filter.mp hp).2.1.ne_zero

/-- The exponent of a prime `q` in the odd conductor is `|Θ⁻_q|` for odd `q`, and `0` for
`q = 2` [FSY, (5.14)]. -/
theorem factorization_kloostermanOddConductor (k q : ℕ) :
    (kloostermanOddConductor k).factorization q =
      if q.Prime ∧ q ≠ 2 then #(kloostermanThetaMinus k q) else 0 := by
  refine factorization_prod_pow_oddPrime k _ (fun q hq ↦ ?_) q
  refine card_eq_zero.mpr (filter_false_of_mem fun a _ ⟨ha, _, _⟩ ↦ ?_)
  have := Nat.le_mul_of_pos_left q ha.pos
  omega

/-- The exponent of a prime `q` in the even conductor is `⌊k/(2q)⌋` for odd `q`, and `0` for
`q = 2` [FSY, §5.1.4]. -/
theorem factorization_kloostermanEvenConductor (k q : ℕ) :
    (kloostermanEvenConductor k).factorization q =
      if q.Prime ∧ q ≠ 2 then k / (2 * q) else 0 :=
  factorization_prod_pow_oddPrime k _ (fun q hq ↦ Nat.div_eq_of_lt (by omega)) q

/-- Multiplication by an odd prime `p` matches `Θ⁻_p` with the odd `j ≤ k` of odd `p`-adic
valuation. -/
private theorem card_kloostermanThetaMinus_eq_card_filter (hp : p.Prime) (hp2 : p ≠ 2) :
    #(kloostermanThetaMinus k p) =
      #(((range (k + 1)).filter Odd).filter fun j ↦ Odd (j.factorization p)) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  rw [filter_filter]
  refine card_nbij' (· * p) (· / p) (fun a ha ↦ ?_) (fun j hj ↦ ?_) (fun a _ ↦ ?_)
    (fun j hj ↦ ?_)
  · beta_reduce
    rw [mem_coe, mem_kloostermanThetaMinus hp.ne_zero] at ha
    obtain ⟨ha, hak, hv⟩ := ha
    rw [mem_coe, mem_filter, mem_range, hp.factorization_mul_self_apply ha.pos.ne',
      Nat.factorization_def _ hp]
    exact ⟨by omega, ha.mul hpo, hv.add_one⟩
  · beta_reduce
    rw [mem_coe, mem_filter, mem_range] at hj
    obtain ⟨hjk, hj, hv⟩ := hj
    have hj' : j / p * p = j := Nat.div_mul_cancel (Nat.dvd_of_factorization_pos hv.pos.ne')
    rw [← hj'] at hj hv
    rw [hp.factorization_mul_self_apply (Nat.Odd.of_mul_left hj).pos.ne',
      Nat.factorization_def _ hp] at hv
    rw [mem_coe, mem_kloostermanThetaMinus hp.ne_zero]
    exact ⟨Nat.Odd.of_mul_left hj, by omega, Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hv)⟩
  · exact Nat.mul_div_cancel a hp.pos
  · rw [mem_coe, mem_filter] at hj
    exact Nat.div_mul_cancel (Nat.dvd_of_factorization_pos hj.2.2.pos.ne')

/-- **The odd conductor as a product of squarefree parts** [FSY, Remark 5.15]. The conductor of
the odd moment motive is `∏_{j ≤ k odd} sf(j)`, where the squarefree part `sf(j)`, the product of
the primes dividing `j` to an odd power, is `Nat.oddExpPart 1 j`. -/
theorem kloostermanOddConductor_eq_prod_oddExpPart (k : ℕ) :
    kloostermanOddConductor k = ∏ j ∈ (range (k + 1)).filter Odd, Nat.oddExpPart 1 j := by
  set P := (range (k + 1)).filter Nat.Prime
  set J := (range (k + 1)).filter Odd
  -- each `sf(j)` is a product over the primes `p ≤ k`
  have hsf : ∀ j ∈ J, Nat.oddExpPart 1 j = ∏ p ∈ P, if Odd (j.factorization p) then p else 1 := by
    intro j hj
    rw [mem_filter, mem_range] at hj
    have hj0 : j ≠ 0 := hj.2.pos.ne'
    rw [← prod_filter, Nat.oddExpPart_def]
    refine prod_congr (ext fun p ↦ ?_) fun _ _ ↦ rfl
    simp only [mem_filter, Nat.mem_primeFactors, mem_range, Nat.dvd_one, P]
    constructor
    · rintro ⟨⟨hp, hpj, -⟩, -, hv⟩
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hpj
      exact ⟨⟨by omega, hp⟩, hv⟩
    · rintro ⟨⟨-, hp⟩, hv⟩
      exact ⟨⟨hp, Nat.dvd_of_factorization_pos hv.pos.ne', hj0⟩, hp.ne_one, hv⟩
  rw [prod_congr rfl hsf, prod_comm]
  simp_rw [← prod_filter, prod_const]
  -- the prime `2` contributes nothing, and an odd prime `p` contributes `p ^ |Θ⁻_p|`
  have hsub : (range (k + 1)).filter (fun p ↦ p.Prime ∧ p ≠ 2) ⊆ P := fun p hp ↦ by
    simp only [mem_filter, P] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  rw [kloostermanOddConductor_def, ← prod_subset hsub fun p hp hp' ↦ ?_]
  · refine prod_congr rfl fun p hp ↦ ?_
    obtain ⟨-, hp, hp2⟩ := mem_filter.mp hp
    rw [card_kloostermanThetaMinus_eq_card_filter hp hp2]
  · have hp2 : p = 2 := by
      by_contra h
      simp only [mem_filter, P] at hp hp'
      exact hp' ⟨hp.1, hp.2, h⟩
    subst hp2
    rw [filter_false_of_mem fun j hj ↦ ?_, card_empty, pow_zero]
    rw [Nat.factorization_eq_zero_of_not_dvd (mem_filter.mp hj).2.not_two_dvd_nat]
    exact Nat.not_odd_zero

/-- The conductor of the first moment motive is `N_1 = 1`: there is no odd prime `p ≤ 1`. -/
@[simp]
theorem kloostermanOddConductor_one : kloostermanOddConductor 1 = 1 := by
  rw [kloostermanOddConductor_def]
  exact prod_eq_one fun p hp ↦ by grind [Nat.not_prime_zero, Nat.not_prime_one]

/-- The conductor of the third moment motive is `N_3 = 3`: `Θ⁻_3 = {1}`. -/
@[simp]
theorem kloostermanOddConductor_three : kloostermanOddConductor 3 = 3 := by
  have hΘ : #(kloostermanThetaMinus 3 3) = 1 := by
    have h := card_kloostermanThetaPlus_add_card_kloostermanThetaMinus (k := 3) (p := 3)
      (by norm_num)
    rwa [kloostermanThetaPlus_eq_empty_of_lt_sq (by norm_num), card_empty, zero_add] at h
  rw [kloostermanOddConductor_def, show (range 4).filter (fun p ↦ p.Prime ∧ p ≠ 2) = {3} by
    decide, prod_singleton, hΘ, pow_one]

/-- The odd part of the even conductor is trivial for `k < 6`: `⌊k/(2p)⌋ = 0` for every odd
prime `p`. The bound is sharp: `N'_6 = 3`. -/
theorem kloostermanEvenConductor_eq_one_of_lt_six (hk : k < 6) :
    kloostermanEvenConductor k = 1 := by
  rw [kloostermanEvenConductor_def]
  refine prod_eq_one fun p hp ↦ ?_
  rw [mem_filter, mem_range] at hp
  have := hp.2.1.two_le
  have : p ≠ 2 := hp.2.2
  rw [Nat.div_eq_of_lt (by omega), pow_zero]

/-- **The even conductor as a product of odd radicals.** The odd part of the conductor of the
even moment motive is the product, over the even `j` with `2 ≤ j ≤ k`, of the odd radical of `j`,
the product of the odd primes dividing `j`. -/
theorem kloostermanEvenConductor_eq_prod_prod_primeFactors (k : ℕ) :
    kloostermanEvenConductor k =
      ∏ j ∈ (Ioc 0 k).filter Even, ∏ p ∈ j.primeFactors.filter (· ≠ 2), p := by
  set P := (range (k + 1)).filter fun p ↦ p.Prime ∧ p ≠ 2
  -- each odd radical is a product over the odd primes `p ≤ k`
  have hrad : ∀ j ∈ (Ioc 0 k).filter Even,
      ∏ p ∈ j.primeFactors.filter (· ≠ 2), p = ∏ p ∈ P, if p ∣ j then p else 1 := by
    intro j hj
    rw [mem_filter, mem_Ioc] at hj
    rw [← prod_filter]
    refine prod_congr (ext fun p ↦ ?_) fun _ _ ↦ rfl
    simp only [mem_filter, Nat.mem_primeFactors, mem_range, P]
    constructor
    · rintro ⟨⟨hp, hpj, -⟩, hp2⟩
      exact ⟨⟨by have := Nat.le_of_dvd hj.1.1 hpj; omega, hp, hp2⟩, hpj⟩
    · rintro ⟨⟨-, hp, hp2⟩, hpj⟩
      exact ⟨⟨hp, hpj, by omega⟩, hp2⟩
  rw [kloostermanEvenConductor_def, prod_congr rfl hrad, prod_comm]
  simp_rw [← prod_filter, prod_const]
  refine prod_congr rfl fun p hp ↦ ?_
  obtain ⟨-, hp, hp2⟩ := mem_filter.mp hp
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
  -- the even `j ≤ k` divisible by the odd prime `p` are the multiples of `2 p`
  rw [filter_filter, ← Nat.Ioc_filter_dvd_card_eq_div k (2 * p)]
  congr 2
  refine filter_congr fun j _ ↦ ?_
  rw [even_iff_two_dvd]
  constructor
  · intro h
    exact ⟨(dvd_mul_right 2 p).trans h, (dvd_mul_left p 2).trans h⟩
  · rintro ⟨h2, hpj⟩
    exact hcop.mul_dvd_of_dvd_of_dvd h2 hpj

/-! ### The dimension of the moment motive -/

/-- The dimension `d_k = ⌊(k - 1)/2⌋ - δ_{4 ∣ k}` of the `k`-th moment motive for `k ≥ 1`
[FSY, (4.13)]: the number of gamma factors in its completed `L`-function. It unfolds by
`kloostermanMiddleDim_def`. -/
def kloostermanMiddleDim (k : ℕ) : ℕ :=
  (k - 1) / 2 - if 4 ∣ k then 1 else 0

theorem kloostermanMiddleDim_def (k : ℕ) :
    kloostermanMiddleDim k = (k - 1) / 2 - if 4 ∣ k then 1 else 0 :=
  (rfl)

/-- For `4 ∣ k` the dimension of the moment motive is `(k - 1)/2 - 1`. -/
theorem kloostermanMiddleDim_of_four_dvd (hk : 4 ∣ k) :
    kloostermanMiddleDim k = (k - 1) / 2 - 1 := by
  rw [kloostermanMiddleDim_def, ite_eq_left hk]

/-- For `¬ 4 ∣ k` the dimension of the moment motive is `(k - 1)/2`. -/
theorem kloostermanMiddleDim_of_not_four_dvd (hk : ¬ 4 ∣ k) :
    kloostermanMiddleDim k = (k - 1) / 2 := by
  rw [kloostermanMiddleDim_def, ite_eq_right hk, Nat.sub_zero]

/-- For odd `k` the dimension of the moment motive is `(k - 1)/2`. -/
theorem kloostermanMiddleDim_of_odd (hk : Odd k) :
    kloostermanMiddleDim k = (k - 1) / 2 :=
  kloostermanMiddleDim_of_not_four_dvd fun h ↦ (Nat.not_even_iff_odd.mpr hk)
    (even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4).trans h))

/-- For `k = 2` the moment motive is zero: `d_2 = 0`. -/
@[simp]
theorem kloostermanMiddleDim_two : kloostermanMiddleDim 2 = 0 :=
  kloostermanMiddleDim_of_not_four_dvd (by norm_num)

/-- For `k = 4` the moment motive is zero: `d_4 = 0`. -/
@[simp]
theorem kloostermanMiddleDim_four : kloostermanMiddleDim 4 = 0 :=
  kloostermanMiddleDim_of_four_dvd dvd_rfl

end TauCeti
