/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.NoCyclicRepetition
public import TauCeti.Combinatorics.Words.Primitive
public import TauCeti.RingTheory.WittVector.Big.TruncationSet.PTypicalLength
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Set.Finite.List
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.Words.Necklace
import TauCeti.Data.List.Chain
import TauCeti.Data.List.Cycle

/-!
# The index functions of the coordinate axes

Let `A_d = k[x₁, …, x_d] / (xᵢ xⱼ : i ≠ j)` be the ring of the coordinate axes in affine `d`-space,
and `I_d` the ideal of the origin. Speirs computes the groups `K_q(A_d, I_d)`. If `k` is an
algebraic extension of `ℚ`, then `K_q(A_d, I_d)` is a `k`-vector space of dimension `c_{d-1}(q)`,
the sum of the numbers `cyc_d(s)` over the divisors `s` of `q` of the same parity as `q`. If `k` is
a perfect field of characteristic `p`, then `K_q(A_d, I_d)` is a product of `p`-typical Witt vectors
`W_n(k)`, and the lengths `n` are given by two functions: for `m ≥ 1`, `t_ev(p,r,m)` is the unique
`t ≥ 1` with `p ^ (t - 1) * m ≤ 2 r < p ^ t * m`, and `t_od(p,r,m)` the unique `t ≥ 1` with
`p ^ (t - 1) * m ≤ 2 r + 1 < p ^ t * m`, or `0` if there is none. For odd `p` the groups are

`K_{2r} = ∏_m ∏_{s ∣ m, s even} ∏_{u < t_ev} W_{t_ev - u}(k) ^ cyc_d(p ^ u * s)`, over even `m`, and
`K_{2r+1} = ∏_m ∏_{s ∣ m} ∏_{u < t_od} W_{t_od - u}(k) ^ cyc_d(p ^ u * s)`, over odd `m`,

where `m` is prime to `p`. For `p = 2` they are

`K_{2r} = ∏_m ∏_{s ∣ m} ∏_{1 ≤ u < t_ev} W_{t_ev - u}(k) ^ cyc_d(2 ^ u * s)`, over odd `m`, and
`K_{2r+1} = ∏_m ∏_{s ∣ m} k ^ cyc_d(s)`, over odd `m ≤ 2 r + 1`.

None of these theorems is proved here. This file defines `t_ev`, `t_od` and `c_{d-1}`, and computes
the lengths over `W(k)` of the right-hand sides. The length does not depend on `p`: it is
`∑ c_{d-1}(n)` over the even `n ≤ 2 r`, respectively over the odd `n ≤ 2 r + 1`.

Both `t_ev` and `t_od` are `p`-typical lengths of truncation sets, `{1, …, 2 r}` and
`{1, …, 2 r + 1}`. So they agree unless `2 r + 1 = p ^ j * m` for some `j`.

## Main definitions

* `TauCeti.axesEvenIndex p r m`, `TauCeti.axesOddIndex p r m`: the functions `t_ev` and `t_od`.
* `TauCeti.axesMultiplicity d m`: the number `c_{d-1}(m)`.
* `TauCeti.axesCyclicWords ι m`: the cyclic words of length `m` in the alphabet `ι` without cyclic
  repetitions and with period of the same parity as `m`.

## Main results

* `TauCeti.axesEvenIndex_eq_add_one_iff`, `TauCeti.axesOddIndex_eq_add_one_iff`: the
  characterisations of `t_ev` and `t_od`.
* `TauCeti.axesOddIndex_eq_axesEvenIndex_iff`: `t_od = t_ev` unless `2 r + 1 = m * p ^ j` for some
  `j`, in which case `t_od = j + 1` and `t_ev = j`.
* `TauCeti.card_axesCyclicWords`: `c_{d-1}(m)` is the number of these words for `d` letters.
* `TauCeti.sum_axesEvenIndex_sub_mul`, `TauCeti.sum_axesOddIndex_sub_mul`,
  `TauCeti.sum_axesEvenIndex_two_sub_mul`: the lengths of the products above. For `p = 2` and odd
  degrees the length is `TauCeti.axesMultiplicity_of_odd`.

## References

* Martin Speirs, *On the K-theory of coordinate axes in affine space*, arXiv:1901.08550v2;
  Algebr. Geom. Topol. 21 (2021), 137–171, §1, Theorems 1, 2 and 31. The printed formula for `p = 2`
  in odd degrees has a product over `0 ≤ v ≤ t_ev`, which is infinite; the one above is corrected.
* L. Hesselholt, *On the K-theory of the coordinate axes in the plane*, Nagoya Math. J. 185
  (2007), 93–109: the formula for two coordinate axes, in `TauCeti.axesEvenIndex_two_mul`.
-/

public section

namespace TauCeti

open BigWitt

variable {d j m p r t : ℕ}

/-! ### The functions `t_ev` and `t_od` -/

/-- The function `t_ev(p,r,m)` of Speirs, defined as the `p`-typical length of `{1, …, 2 r}` at `m`.
For `p ≠ 0` it is the unique `t ≥ 1` with `m * p ^ (t - 1) ≤ 2 * r < m * p ^ t`, or `0` if there is
none. -/
noncomputable def axesEvenIndex (p r m : ℕ) : ℕ :=
  (TruncationSet.Ioc (2 * r)).pTypicalLength p m

/-- The function `t_od(p,r,m)` of Speirs, defined as the `p`-typical length of `{1, …, 2 r + 1}` at
`m`. For `p ≠ 0` it is the unique `t ≥ 1` with `m * p ^ (t - 1) ≤ 2 * r + 1 < m * p ^ t`, or `0` if
there is none. -/
noncomputable def axesOddIndex (p r m : ℕ) : ℕ :=
  (TruncationSet.Ioc (2 * r + 1)).pTypicalLength p m

theorem axesEvenIndex_def (p r m : ℕ) :
    axesEvenIndex p r m = (TruncationSet.Ioc (2 * r)).pTypicalLength p m :=
  (rfl)

theorem axesOddIndex_def (p r m : ℕ) :
    axesOddIndex p r m = (TruncationSet.Ioc (2 * r + 1)).pTypicalLength p m :=
  (rfl)

/-- For `p ≠ 0`, `t_ev(p,r,m)` is the unique `t + 1` with `m * p ^ t ≤ 2 r < m * p ^ (t + 1)`, if
there is one. -/
theorem axesEvenIndex_eq_add_one_iff (hp : p ≠ 0) :
    axesEvenIndex p r m = t + 1 ↔ m * p ^ t ≤ 2 * r ∧ 2 * r < m * p ^ (t + 1) :=
  TruncationSet.pTypicalLength_Ioc_eq_add_one_iff hp

/-- For `p ≠ 0`, `t_od(p,r,m)` is the unique `t + 1` with
`m * p ^ t ≤ 2 r + 1 < m * p ^ (t + 1)`, if there is one. -/
theorem axesOddIndex_eq_add_one_iff (hp : p ≠ 0) :
    axesOddIndex p r m = t + 1 ↔ m * p ^ t ≤ 2 * r + 1 ∧ 2 * r + 1 < m * p ^ (t + 1) :=
  TruncationSet.pTypicalLength_Ioc_eq_add_one_iff hp

/-- For `p ≠ 1`, `t_ev(p,r,m) = 0` exactly when `m` is not one of `1, …, 2 r`. -/
theorem axesEvenIndex_eq_zero_iff (hp : p ≠ 1) : axesEvenIndex p r m = 0 ↔ m = 0 ∨ 2 * r < m :=
  TruncationSet.pTypicalLength_Ioc_eq_zero_iff hp

/-- For `p ≠ 1`, `t_od(p,r,m) = 0` exactly when `m` is not one of `1, …, 2 r + 1`. -/
theorem axesOddIndex_eq_zero_iff (hp : p ≠ 1) :
    axesOddIndex p r m = 0 ↔ m = 0 ∨ 2 * r + 1 < m :=
  TruncationSet.pTypicalLength_Ioc_eq_zero_iff hp

/-- If `2 r + 1 = m * p ^ j` and `p ≠ 1`, then `t_ev(p,r,m) = j`. For `m = 2 r + 1` this is
`t_ev(p,r,m) = 0`. -/
theorem axesEvenIndex_of_mul_pow_eq (hp : p ≠ 1) (h : m * p ^ j = 2 * r + 1) :
    axesEvenIndex p r m = j :=
  TruncationSet.pTypicalLength_Ioc_of_mul_pow_eq_add_one hp h

/-- If `2 r + 1 = m * p ^ j` and `p ≠ 1`, then `t_od(p,r,m) = j + 1`. For `m = 2 r + 1` this is
`t_od(p,r,m) = 1`. -/
theorem axesOddIndex_of_mul_pow_eq (hp : p ≠ 1) (h : m * p ^ j = 2 * r + 1) :
    axesOddIndex p r m = j + 1 :=
  TruncationSet.pTypicalLength_Ioc_of_mul_pow_eq hp (2 * r).succ_ne_zero h

/-- For `p ≠ 1`, the functions `t_od` and `t_ev` differ at `m` exactly when `2 r + 1 = m * p ^ j`
for some `j`. Their values are then `j + 1` and `j`, by `axesOddIndex_of_mul_pow_eq` and
`axesEvenIndex_of_mul_pow_eq`. -/
theorem axesOddIndex_eq_axesEvenIndex_iff (hp : p ≠ 1) :
    axesOddIndex p r m = axesEvenIndex p r m ↔ ∀ j, m * p ^ j ≠ 2 * r + 1 := by
  refine ⟨fun h j hj ↦ ?_, TruncationSet.pTypicalLength_Ioc_add_one_of_forall_ne⟩
  rw [axesOddIndex_of_mul_pow_eq hp hj, axesEvenIndex_of_mul_pow_eq hp hj] at h
  omega

/-- At an even `m = 2 n` the function `t_ev(p,r,-)` is the `p`-typical length of `{1, …, r}` at `n`.
This turns Speirs' formula for two coordinate axes into Hesselholt's. -/
theorem axesEvenIndex_two_mul (p r n : ℕ) :
    axesEvenIndex p r (2 * n) = (TruncationSet.Ioc r).pTypicalLength p n := by
  rw [axesEvenIndex_def, mul_comm 2 n, ← TruncationSet.pTypicalLength_div, TruncationSet.Ioc_div,
    Nat.mul_div_cancel_left r two_pos]

/-- For `p = 2`, the `2`-typical length of `{1, …, r}` at `m` is `t_ev(2,r,m) - 1`. -/
theorem axesEvenIndex_two_sub_one (r m : ℕ) :
    axesEvenIndex 2 r m - 1 = (TruncationSet.Ioc r).pTypicalLength 2 m := by
  rw [← axesEvenIndex_two_mul, mul_comm, axesEvenIndex_def, axesEvenIndex_def,
    TruncationSet.pTypicalLength_mul_base]

/-! ### The multiplicities -/

/-- The multiplicity `c_{d-1}(m)` of Speirs: the number of cyclic words in `d` letters without
cyclic repetitions whose length and period `s` divides `m` and has the same parity as `m`. The
index counts the letters, so it is `d` here. For an algebraic extension `k` of `ℚ` it is the
dimension of `K_m` of the coordinate axes in affine `d`-space relative to the origin. -/
noncomputable def axesMultiplicity (d m : ℕ) : ℕ :=
  ∑ s ∈ m.divisors with (Even s ↔ Even m), noCyclicRepetitionCyclicWordCount d s

theorem axesMultiplicity_def (d m : ℕ) :
    axesMultiplicity d m =
      ∑ s ∈ m.divisors with (Even s ↔ Even m), noCyclicRepetitionCyclicWordCount d s :=
  (rfl)

/-- For even `m`, the multiplicity `c_{d-1}(m)` is the sum of `cyc_d(s)` over the even divisors `s`
of `m`. -/
theorem axesMultiplicity_of_even (d : ℕ) (hm : Even m) :
    axesMultiplicity d m =
      ∑ s ∈ m.divisors with Even s, noCyclicRepetitionCyclicWordCount d s := by
  simp [axesMultiplicity_def, hm]

/-- For odd `m`, the multiplicity `c_{d-1}(m)` is the sum of `cyc_d(s)` over all divisors `s` of
`m`. -/
theorem axesMultiplicity_of_odd (d : ℕ) (hm : Odd m) :
    axesMultiplicity d m = ∑ s ∈ m.divisors, noCyclicRepetitionCyclicWordCount d s := by
  rw [axesMultiplicity_def, Finset.filter_true_of_mem fun s hs ↦ ?_]
  simp [Nat.not_even_iff_odd.2 hm, Odd.of_dvd_nat hm (Nat.dvd_of_mem_divisors hs)]

@[simp]
theorem axesMultiplicity_zero_right (d : ℕ) : axesMultiplicity d 0 = 0 := by
  simp [axesMultiplicity_def]

@[simp]
theorem axesMultiplicity_one_right (d : ℕ) : axesMultiplicity d 1 = 0 := by
  simp [axesMultiplicity_of_odd]

/-- `c_{d-1}(2) = d (d - 1) / 2`. -/
@[simp]
theorem axesMultiplicity_two_right (d : ℕ) : axesMultiplicity d 2 = d.choose 2 := by
  simp [axesMultiplicity_of_even, Nat.prime_two.divisors, Finset.filter_insert,
    Finset.filter_singleton]

/-- For two letters, `c_1(m)` is `1` if `m` is even and positive, and `0` otherwise: the only
cyclic word is `x₁ x₂`. -/
theorem axesMultiplicity_two_left (hm : m ≠ 0) :
    axesMultiplicity 2 m = if Even m then 1 else 0 := by
  have h (s : ℕ) : noCyclicRepetitionCyclicWordCount 2 s = if s = 2 then 1 else 0 := by
    split_ifs with hs
    · simp [hs]
    · exact noCyclicRepetitionCyclicWordCount_two_left_eq_zero hs
  simp [axesMultiplicity_def, h, Finset.sum_ite_eq', hm, even_iff_two_dvd]

/-! ### The multiplicities as numbers of cyclic words -/

/-- The cyclic words of length `m` in the alphabet `ι` without cyclic repetitions and whose period
has the same parity as `m`. For `m ≠ 0` they are the powers `u ^ i`, with `m = s i`, of the cyclic
words `u` of length and period `s` without cyclic repetitions, for `s` even or `i` odd. -/
def axesCyclicWords (ι : Type*) (m : ℕ) : Set (Cycle ι) :=
  {ω | ω.length = m ∧ ω.Chain (· ≠ ·) ∧ (Even ω.period ↔ Even m)}

@[simp]
theorem mem_axesCyclicWords_iff {ι : Type*} {ω : Cycle ι} :
    ω ∈ axesCyclicWords ι m ↔ ω.length = m ∧ ω.Chain (· ≠ ·) ∧ (Even ω.period ↔ Even m) :=
  Iff.rfl

/-- For a word `w` with period `s` and `m = s i`, the condition on the period in `axesCyclicWords`
is that `s` is even or `i` is odd. -/
theorem coe_mem_axesCyclicWords_iff {ι : Type*} {w : List ι} {i : ℕ}
    (hi : m = w.primitiveRoot.length * i) : (w : Cycle ι) ∈ axesCyclicWords ι m ↔
      w.length = m ∧ (w : Cycle ι).Chain (· ≠ ·) ∧ (Even w.primitiveRoot.length ∨ Odd i) := by
  have h : (Even w.primitiveRoot.length ↔ Even m) ↔ Even w.primitiveRoot.length ∨ Odd i := by
    grind
  rw [mem_axesCyclicWords_iff, Cycle.length_coe, Cycle.period_coe, h]

/-- There are finitely many such words in a finite alphabet. -/
instance (ι : Type*) [Finite ι] (m : ℕ) : Finite (axesCyclicWords ι m) :=
  ((List.finite_length_eq ι m).image ((↑) : List ι → Cycle ι)).subset fun ω hω ↦ by
    induction ω using Quotient.inductionOn with
    | h w => exact ⟨w, (Cycle.length_coe w).symm.trans hω.1, rfl⟩

/-- The cyclic word of length `m` which is a power of a Lyndon word without cyclic repetitions, of
length `s` dividing `m` and of the same parity as `m`. -/
private noncomputable def axesCycleOfLyndon (d m : ℕ)
    (x : Σ s : {s ∈ m.divisors | (Even s ↔ Even m)},
      {w : Fin s → Fin d // (List.ofFn w).IsLyndon ∧ ∀ i, w i ≠ w (finRotate s i)}) :
    axesCyclicWords (Fin d) m :=
  ⟨((List.replicate (m / x.1) (List.ofFn x.2.val)).flatten : Cycle (Fin d)), by
    obtain ⟨⟨s, hs⟩, w, hw, hc⟩ := x
    obtain ⟨hs, hsm⟩ := Finset.mem_filter.1 hs
    have hm : m / s ≠ 0 := (Nat.div_ne_zero_iff_of_dvd (Nat.dvd_of_mem_divisors hs)).2
      ⟨Nat.ne_zero_of_mem_divisors hs, (Nat.pos_of_mem_divisors hs).ne'⟩
    refine ⟨by simp [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hs)], ?_, ?_⟩
    · exact (Cycle.chain_coe_flatten_replicate hm).2 ((Cycle.chain_coe_ofFn w).2 hc)
    · rwa [Cycle.period_coe, hw.isPrimitive.primitiveRoot_flatten_replicate hm, List.length_ofFn]⟩

private theorem card_axesCyclicWords_fin (d : ℕ) {m : ℕ} (hm : m ≠ 0) :
    Nat.card (axesCyclicWords (Fin d) m) = axesMultiplicity d m := by
  have hdiv {s : ℕ} (hs : s ∈ m.divisors) : m / s ≠ 0 :=
    (Nat.div_ne_zero_iff_of_dvd (Nat.dvd_of_mem_divisors hs)).2
      ⟨hm, (Nat.pos_of_mem_divisors hs).ne'⟩
  have hbij : Function.Bijective (axesCycleOfLyndon d m) := by
    constructor
    · rintro ⟨⟨s, hs⟩, w, hw, hc⟩ ⟨⟨s', hs'⟩, w', hw', hc'⟩ h
      have hs₀ := Finset.mem_filter.1 hs
      have hs₀' := Finset.mem_filter.1 hs'
      have h := (Cycle.coe_eq_coe.1 (congrArg Subtype.val h)).primitiveRoot
      rw [hw.isPrimitive.primitiveRoot_flatten_replicate (hdiv hs₀.1),
        hw'.isPrimitive.primitiveRoot_flatten_replicate (hdiv hs₀'.1)] at h
      have h := hw.eq_of_isRotated hw' h
      obtain rfl : s = s' := by simpa using congrArg List.length h
      obtain rfl := List.ofFn_injective h
      rfl
    · rintro ⟨ω, hω, hc, hp⟩
      obtain ⟨u, rfl⟩ : ∃ u : List (Fin d), (u : Cycle (Fin d)) = ω := Quotient.exists_rep ω
      rw [Cycle.length_coe] at hω
      obtain ⟨l, i, hl, hd, -, h⟩ := List.exists_isLyndon_rotate_flatten_replicate (w := u)
        (by rintro rfl; exact hm hω.symm)
      rw [hω] at h hd
      have hm₀ := hdiv (Nat.mem_divisors.2 ⟨hd, hm⟩)
      have hr : ((List.replicate (m / l.length) l).flatten : Cycle (Fin d)) = u :=
        Cycle.coe_eq_coe.2 ⟨i, h.symm⟩
      rw [← hr] at hc hp
      rw [Cycle.period_coe, hl.isPrimitive.primitiveRoot_flatten_replicate hm₀] at hp
      refine ⟨⟨⟨l.length, Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hd, hm⟩, hp⟩⟩, l.get,
        by rwa [List.ofFn_get], (Cycle.chain_coe_ofFn l.get).1 ?_⟩, Subtype.ext ?_⟩
      · rw [List.ofFn_get]
        exact (Cycle.chain_coe_flatten_replicate hm₀).1 hc
      · simpa [axesCycleOfLyndon] using hr
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_sigma, axesMultiplicity_def]
  simp only [← noCyclicRepetitionCyclicWordCount_def]
  exact Finset.sum_coe_sort {s ∈ m.divisors | (Even s ↔ Even m)} _

/-- **The multiplicity `c_{d-1}(m)` counts cyclic words**: it is the number of cyclic words of
length `m`, on an alphabet of `d` letters, without cyclic repetitions and whose period has the same
parity as `m`. -/
theorem card_axesCyclicWords (ι : Type*) [Finite ι] {m : ℕ} (hm : m ≠ 0) :
    Nat.card (axesCyclicWords ι m) = axesMultiplicity (Nat.card ι) m := by
  rw [← card_axesCyclicWords_fin _ hm]
  let e := Finite.equivFin ι
  refine Nat.card_congr (e.cycleCongr.subtypeEquiv fun ω ↦ ?_)
  rw [mem_axesCyclicWords_iff, mem_axesCyclicWords_iff, Equiv.coe_cycleCongr,
    Cycle.period_map e.injective, Cycle.chain_map]
  simp only [ne_eq, e.injective.eq_iff]
  induction ω using Quotient.inductionOn with
  | h w => simp

/-! ### The lengths -/

/-- For a prime `p`, the sum of `cyc_d(s)` over the pairs of `n ≤ N` and `s ∣ n` with `P n s` is a
sum over the `m ≤ N` prime to `p`, the `s ∣ m` and the `u` less than the `p`-typical length `t` of
`{1, …, N}` at `m`. The pair `(m * p ^ j, s * p ^ u)` contributes for `u ≤ j < t`; if `P` does not
depend on `j` there, this makes `t - u` equal terms. -/
private theorem sum_wordCount_eq (hp : p.Prime) (N d : ℕ) (P : ℕ → ℕ → Prop) (Q : ℕ → ℕ → ℕ → Prop)
    [∀ n s, Decidable (P n s)] [∀ m s u, Decidable (Q m s u)]
    (h : ∀ m s j u, ¬ p ∣ m → s ∣ m → u ≤ j → (P (m * p ^ j) (s * p ^ u) ↔ Q m s u)) :
    ∑ n ∈ Finset.Ioc 0 N, ∑ s ∈ n.divisors with P n s, noCyclicRepetitionCyclicWordCount d s =
      ∑ m ∈ Finset.Ioc 0 N with ¬ p ∣ m, ∑ s ∈ m.divisors,
        ∑ u ∈ Finset.range ((TruncationSet.Ioc N).pTypicalLength p m) with Q m s u,
          ((TruncationSet.Ioc N).pTypicalLength p m - u) *
            noCyclicRepetitionCyclicWordCount d (s * p ^ u) := by
  have key := TruncationSet.sum_sum_divisors_eq hp (S := TruncationSet.Ioc N) (by simp)
    fun n s ↦ if P n s then noCyclicRepetitionCyclicWordCount d s else 0
  simp only [TruncationSet.coe_Ioc, Set.toFinite_toFinset, Set.toFinset_Ioc] at key
  simp only [Finset.sum_filter (P _), key]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  generalize (TruncationSet.Ioc N).pTypicalLength p m = t
  rw [Finset.sum_comm' (t' := Finset.range t) (s' := fun u ↦ Finset.Ico u t)
    (by simp only [Finset.mem_range, Finset.mem_Ico]; omega), Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_congr rfl fun j hj ↦ if_congr (h m s j u (Finset.mem_filter.1 hm).2
    (Nat.dvd_of_mem_divisors hs) (Finset.mem_Ico.1 hj).1) rfl rfl]
  simp

/-- The sum of the multiplicities `c_{d-1}(n)` over the even `n ≤ N`, as a sum over pairs. -/
private theorem sum_even_axesMultiplicity (N d : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N with Even n, axesMultiplicity d n =
      ∑ n ∈ Finset.Ioc 0 N, ∑ s ∈ n.divisors with Even n ∧ Even s,
        noCyclicRepetitionCyclicWordCount d s := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs with hn <;> simp [axesMultiplicity_of_even, hn]

/-- **The length in even degrees, for odd `p`.** The left-hand side is the length over `W(k)` of
`∏_m ∏_s ∏_u W_{t_ev - u}(k) ^ cyc_d(p ^ u * s)`, over the even `m` prime to `p`, the even `s ∣ m`
and `u < t_ev(p,r,m)`, for a perfect field `k` of characteristic `p`. This is Speirs' formula for
`K_{2r}` of the coordinate axes in affine `d`-space relative to the origin. The `m > 2 r` are left
out, since `t_ev(p,r,m) = 0` for them. The right-hand side does not depend on `p`. -/
theorem sum_axesEvenIndex_sub_mul (hp : p.Prime) (hp₂ : p ≠ 2) (r d : ℕ) :
    ∑ m ∈ Finset.Ioc 0 (2 * r) with ¬ p ∣ m ∧ Even m, ∑ s ∈ m.divisors with Even s,
        ∑ u ∈ Finset.range (axesEvenIndex p r m),
          (axesEvenIndex p r m - u) * noCyclicRepetitionCyclicWordCount d (s * p ^ u) =
      ∑ n ∈ Finset.Ioc 0 (2 * r) with Even n, axesMultiplicity d n := by
  have hpow (k : ℕ) : ¬ Even (p ^ k) := Nat.not_even_iff_odd.2 (hp.odd_of_ne_two hp₂).pow
  rw [sum_even_axesMultiplicity, sum_wordCount_eq hp (2 * r) d _ (fun m s _ ↦ Even m ∧ Even s)
    fun m s j u _ _ _ ↦ by simp [Nat.even_mul, hpow], ← Finset.filter_filter,
    Finset.sum_filter Even]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs with hm
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hs <;> simp [hm, hs, axesEvenIndex_def]
  · simp [hm]

/-- **The length in odd degrees, for odd `p`.** The left-hand side is the length over `W(k)` of
`∏_m ∏_s ∏_u W_{t_od - u}(k) ^ cyc_d(p ^ u * s)`, over the odd `m` prime to `p`, all `s ∣ m` and
`u < t_od(p,r,m)`, for a perfect field `k` of characteristic `p`. This is Speirs' formula for
`K_{2r+1}` of the coordinate axes in affine `d`-space relative to the origin. The `m > 2 r + 1` are
left out, since `t_od(p,r,m) = 0` for them. The right-hand side does not depend on `p`. -/
theorem sum_axesOddIndex_sub_mul (hp : p.Prime) (hp₂ : p ≠ 2) (r d : ℕ) :
    ∑ m ∈ Finset.Ioc 0 (2 * r + 1) with ¬ p ∣ m ∧ Odd m, ∑ s ∈ m.divisors,
        ∑ u ∈ Finset.range (axesOddIndex p r m),
          (axesOddIndex p r m - u) * noCyclicRepetitionCyclicWordCount d (s * p ^ u) =
      ∑ n ∈ Finset.Ioc 0 (2 * r + 1) with Odd n, axesMultiplicity d n := by
  have hpow (k : ℕ) : Odd (p ^ k) := (hp.odd_of_ne_two hp₂).pow
  have h : ∑ n ∈ Finset.Ioc 0 (2 * r + 1) with Odd n, axesMultiplicity d n =
      ∑ n ∈ Finset.Ioc 0 (2 * r + 1), ∑ s ∈ n.divisors with Odd n,
        noCyclicRepetitionCyclicWordCount d s := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hn <;> simp [axesMultiplicity_of_odd, hn]
  rw [h, sum_wordCount_eq hp (2 * r + 1) d _ (fun m _ _ ↦ Odd m)
    fun m s j u _ _ _ ↦ by simp [Nat.odd_mul, hpow], ← Finset.filter_filter, Finset.sum_filter Odd]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs with hm <;> simp [hm, axesOddIndex_def]

/-- **The length in even degrees, for `p = 2`.** The left-hand side is the length over `W(k)` of
`∏_m ∏_s ∏_u W_{t_ev - u}(k) ^ cyc_d(2 ^ u * s)`, over the odd `m`, all `s ∣ m` and
`1 ≤ u < t_ev(2,r,m)`, for a perfect field `k` of characteristic `2`. This is Speirs' formula for
`K_{2r}` of the coordinate axes in affine `d`-space relative to the origin. The right-hand side is
the same as for odd `p`. -/
theorem sum_axesEvenIndex_two_sub_mul (r d : ℕ) :
    ∑ m ∈ Finset.Ioc 0 (2 * r) with Odd m, ∑ s ∈ m.divisors,
        ∑ u ∈ Finset.Ico 1 (axesEvenIndex 2 r m),
          (axesEvenIndex 2 r m - u) * noCyclicRepetitionCyclicWordCount d (s * 2 ^ u) =
      ∑ n ∈ Finset.Ioc 0 (2 * r) with Even n, axesMultiplicity d n := by
  have hodd (n : ℕ) : ¬ 2 ∣ n ↔ Odd n := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
  rw [sum_even_axesMultiplicity, sum_wordCount_eq Nat.prime_two (2 * r) d _ (fun _ _ u ↦ 1 ≤ u)
    fun m s j u hm hs hu ↦ by
      have hm' : ¬ Even m := even_iff_two_dvd.not.2 hm
      have hs' : ¬ Even s := fun h ↦ hm (h.two_dvd.trans hs)
      simp only [Nat.even_mul, hm', hs', Nat.even_pow, even_two, true_and, false_or]
      omega]
  simp only [hodd, ← axesEvenIndex_def]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp [and_comm]

end TauCeti
