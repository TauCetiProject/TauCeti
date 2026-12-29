/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.NumberTheory.Apollonian.Group

import Mathlib.Tactic.Linarith

/-!
# Root quadruples of the Apollonian group

A swap changes one entry of a Descartes quadruple, and at most one of the four swaps lowers its
entry. A quadruple which no swap lowers is called *swap-reduced* here. This file proves the
reduction theory of Graham, Lagarias, Mallows, Wilks and Yan: every integral Descartes quadruple
is carried to a swap-reduced one by a sequence of lowering swaps, and an orbit of the Apollonian
group contains at most one swap-reduced quadruple.

Sorting the entries of a swap-reduced quadruple gives a *root quadruple*, a Descartes quadruple with
`a₀ ≤ 0 ≤ a₁ ≤ a₂ ≤ a₃ ≤ a₀ + a₁ + a₂`. So up to the order of the entries every orbit of integral
Descartes quadruples contains exactly one root quadruple. Every entry of a quadruple in the orbit is
either the entry of the root quadruple in the corresponding place or at least its largest entry
`a₃`, which is why the entries of the root quadruple are the four smallest curvatures of the
corresponding Apollonian circle packing.

Integrality is used for the existence only; uniqueness and the lower bound hold over every ordered
commutative ring.

## Main definitions

* `TauCeti.IsSwapReduced`: the Descartes quadruples none of whose entries is lowered by a swap.
* `TauCeti.IsRootQuadruple`: the root quadruples.

## Main results

* `TauCeti.isRootQuadruple_iff_isSwapReduced_and_monotone`: the root quadruples are the
  nondecreasing swap-reduced quadruples.
* `TauCeti.IsDescartesQuadruple.exists_isSwapReduced_mem_apollonianOrbit`: the orbit of an integral
  Descartes quadruple contains a swap-reduced quadruple.
* `TauCeti.IsSwapReduced.eq_of_mem_apollonianOrbit`: an orbit contains at most one swap-reduced
  quadruple.
* `TauCeti.IsSwapReduced.eq_or_forall_le_of_mem_apollonianOrbit`,
  `TauCeti.IsRootQuadruple.eq_or_le_of_mem_apollonianOrbit`: the lower bound for the entries of the
  quadruples in the orbit.
* `TauCeti.IsDescartesQuadruple.existsUnique_isRootQuadruple`: up to the order of the entries the
  orbit of an integral Descartes quadruple contains exactly one root quadruple.

## References

* R. L. Graham, J. C. Lagarias, C. L. Mallows, A. R. Wilks and C. H. Yan, *Apollonian circle
  packings: number theory*, J. Number Theory 100 (2003), 1–45, §3, Definition 3.2, Lemma 3.1 and
  Theorems 3.2 and 3.3.
-/

public section

namespace TauCeti

open Finset Relation

variable {R : Type*} [CommRing R] [LinearOrder R] {a b r : Fin 4 → R}

/-! ### Swap-reduced and root quadruples -/

/-- A Descartes quadruple is *swap-reduced* if no swap lowers one of its entries. -/
@[mk_iff]
structure IsSwapReduced (a : Fin 4 → R) : Prop extends IsDescartesQuadruple a where
  /-- No swap lowers the entry which it changes. -/
  le_descartesSwap (i : Fin 4) : a i ≤ descartesSwap i a i

/-- A *root quadruple* is a Descartes quadruple `a` with `a₀ ≤ 0 ≤ a₁ ≤ a₂ ≤ a₃` and
`a₃ ≤ a₀ + a₁ + a₂`. -/
@[mk_iff]
structure IsRootQuadruple (a : Fin 4 → R) : Prop extends IsDescartesQuadruple a where
  /-- The first entry is at most zero. -/
  zero_nonpos : a 0 ≤ 0
  /-- The second entry is at least zero. -/
  one_nonneg : 0 ≤ a 1
  /-- The second entry is at most the third. -/
  one_le_two : a 1 ≤ a 2
  /-- The third entry is at most the fourth. -/
  two_le_three : a 2 ≤ a 3
  /-- The fourth entry is at most the sum of the other three. -/
  three_le_add : a 3 ≤ a 0 + a 1 + a 2

/-- Being a root quadruple is decidable by finitely many comparisons. -/
instance : DecidablePred (IsRootQuadruple (R := R)) :=
  fun _ => decidable_of_iff' _ (isRootQuadruple_iff _)

/-- Swap-reduced quadruples are stable under permutations of the entries. -/
@[simp]
theorem isSwapReduced_comp_perm_iff {σ : Equiv.Perm (Fin 4)} :
    IsSwapReduced (a ∘ σ) ↔ IsSwapReduced a := by
  simp only [isSwapReduced_iff, isDescartesQuadruple_comp_perm_iff, descartesSwap_comp_perm,
    Function.comp_apply]
  exact and_congr_right fun _ => σ.forall_congr_left.trans (by simp)

variable [IsStrictOrderedRing R]

/-- A Descartes quadruple is swap-reduced exactly when each entry is at most the sum of the other
three. -/
theorem isSwapReduced_iff_two_mul_le :
    IsSwapReduced a ↔ IsDescartesQuadruple a ∧ ∀ i, 2 * a i ≤ ∑ j, a j := by
  simp only [isSwapReduced_iff, le_descartesSwap_apply_self_iff]

/-- Being swap-reduced is decidable by finitely many comparisons. -/
instance : DecidablePred (IsSwapReduced (R := R)) :=
  fun _ => decidable_of_iff' _ isSwapReduced_iff_two_mul_le

/-- Each entry of a swap-reduced quadruple is at most the sum of the other three. -/
theorem IsSwapReduced.two_mul_le (h : IsSwapReduced a) (i : Fin 4) : 2 * a i ≤ ∑ j, a j :=
  (isSwapReduced_iff_two_mul_le.mp h).2 i

/-- The first entry of a nondecreasing swap-reduced quadruple is at most zero. -/
private theorem IsSwapReduced.zero_nonpos_of_monotone (h : IsSwapReduced a) (hm : Monotone a) :
    a 0 ≤ 0 := by
  by_contra! h0
  have h01 : a 0 ≤ a 1 := hm (by decide)
  have h12 : a 1 ≤ a 2 := hm (by decide)
  have h23 : a 2 ≤ a 3 := hm (by decide)
  have h3 := h.two_mul_le 3
  have hq := h.descartesForm_eq_zero
  rw [descartesForm_def] at hq
  simp only [Fin.sum_univ_four] at h3 hq
  -- The equation says that `(a₀ + a₁ + a₂ - a₃)² = 4 (a₀ a₁ + a₁ a₂ + a₂ a₀)`, which is larger
  -- than `(a₀ + a₁)²`; but `0 ≤ a₀ + a₁ + a₂ - a₃ ≤ a₀ + a₁`.
  have hsq : (a 0 + a 1 + a 2 - a 3) ^ 2 ≤ (a 0 + a 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith [mul_pos h0 (h0.trans_le h01), mul_le_mul_of_nonneg_left (h01.trans h12) h0.le,
    mul_le_mul_of_nonneg_left h12 (h0.trans_le h01).le]

/-- The root quadruples are the nondecreasing swap-reduced quadruples. -/
theorem isRootQuadruple_iff_isSwapReduced_and_monotone :
    IsRootQuadruple a ↔ IsSwapReduced a ∧ Monotone a := by
  constructor
  · intro h
    have hm : Monotone a := Fin.monotone_iff_le_succ.mpr fun i => by
      fin_cases i
      exacts [h.zero_nonpos.trans h.one_nonneg, h.one_le_two, h.two_le_three]
    refine ⟨isSwapReduced_iff_two_mul_le.mpr ⟨h.toIsDescartesQuadruple, fun i => ?_⟩, hm⟩
    have hi : a i ≤ a 3 := hm (Fin.le_last i)
    rw [Fin.sum_univ_four]
    linarith [h.three_le_add]
  · rintro ⟨h, hm⟩
    have h01 : a 0 ≤ a 1 := hm (by decide)
    have h0 := h.zero_nonpos_of_monotone hm
    refine ⟨h.toIsDescartesQuadruple, h0, ?_, hm (by decide), hm (by decide), ?_⟩
    · linarith [h.add_nonneg (i := 0) (j := 1) (by decide)]
    · have h3 := h.two_mul_le 3
      rw [Fin.sum_univ_four] at h3
      linarith

/-- A root quadruple is swap-reduced. -/
theorem IsRootQuadruple.isSwapReduced (h : IsRootQuadruple a) : IsSwapReduced a :=
  (isRootQuadruple_iff_isSwapReduced_and_monotone.mp h).1

/-- The entries of a root quadruple are nondecreasing. -/
theorem IsRootQuadruple.monotone (h : IsRootQuadruple a) : Monotone a :=
  (isRootQuadruple_iff_isSwapReduced_and_monotone.mp h).2

/-- Sorting the entries of a swap-reduced quadruple gives a root quadruple. -/
theorem IsSwapReduced.isRootQuadruple_comp_sort (h : IsSwapReduced a) :
    IsRootQuadruple (a ∘ Tuple.sort a) :=
  isRootQuadruple_iff_isSwapReduced_and_monotone.mpr
    ⟨isSwapReduced_comp_perm_iff.mpr h, Tuple.monotone_sort a⟩

/-! ### Lowering swaps -/

/-- The relation between a Descartes quadruple and the result of a swap which lowers an entry. -/
private def LoweringSwap (a b : Fin 4 → R) : Prop :=
  IsDescartesQuadruple a ∧ ∃ i, descartesSwap i a i < a i ∧ descartesSwap i a = b

/-- At most one swap lowers an entry of a Descartes quadruple. -/
private theorem LoweringSwap.rightUnique : Relator.RightUnique (LoweringSwap (R := R)) := by
  rintro a _ _ ⟨ha, i, hi, rfl⟩ ⟨-, j, hj, rfl⟩
  rw [descartesSwap_apply_self_lt_iff] at hi hj
  rw [ha.eq_of_sum_lt_two_mul hi hj]

omit [IsStrictOrderedRing R] in
/-- No lowering swap starts at a swap-reduced quadruple. -/
private theorem IsSwapReduced.not_loweringSwap (h : IsSwapReduced a) : ¬ LoweringSwap a b :=
  fun ⟨_, i, hi, _⟩ => hi.not_ge (h.le_descartesSwap i)

/-- Every quadruple in the orbit of a swap-reduced quadruple is carried to it by lowering swaps. -/
private theorem IsSwapReduced.reflTransGen_loweringSwap (h : IsSwapReduced a)
    (hb : b ∈ apollonianOrbit a) : ReflTransGen LoweringSwap b a := by
  have hD : ∀ {c}, ReflTransGen (fun x y => ∃ i, descartesSwap i x = y) a c →
      IsDescartesQuadruple c := fun hc =>
    (isDescartesQuadruple_iff_of_mem_apollonianOrbit
      (mem_apollonianOrbit_iff_reflTransGen.mpr hc)).mpr h.toIsDescartesQuadruple
  rw [mem_apollonianOrbit_iff_reflTransGen] at hb
  induction hb with
  | refl => exact .refl
  | @tail b c hab hstep ih =>
    obtain ⟨i, rfl⟩ := hstep
    obtain hlt | heq | hgt := lt_trichotomy (descartesSwap i b i) (b i)
    · -- The step is the only lowering swap from `b`, so the path from `b` to `a` starts with it.
      have hs : LoweringSwap b (descartesSwap i b) := ⟨hD hab, i, hlt, rfl⟩
      obtain rfl | ⟨c, hbc, hca⟩ := ih.cases_head
      · exact absurd hs h.not_loweringSwap
      · rwa [LoweringSwap.rightUnique hs hbc]
    · rwa [← update_descartesSwap_apply_self, heq, Function.update_eq_self]
    · exact ih.head ⟨hD (hab.tail ⟨i, rfl⟩), i, by simpa using hgt, by simp⟩

/-! ### Uniqueness and the lower bound -/

/-- **Uniqueness of the reduction.** An orbit of the Apollonian group contains at most one
swap-reduced quadruple. -/
theorem IsSwapReduced.eq_of_mem_apollonianOrbit (ha : IsSwapReduced a) (hb : IsSwapReduced b)
    (h : b ∈ apollonianOrbit a) : b = a := by
  obtain h | ⟨c, hbc, -⟩ := (ha.reflTransGen_loweringSwap h).cases_head
  · exact h
  · exact absurd hbc hb.not_loweringSwap

/-- An entry of a quadruple in the orbit of a swap-reduced quadruple `a` is the entry of `a` in the
same place, or at least as large as every entry of `a`. -/
theorem IsSwapReduced.eq_or_forall_le_of_mem_apollonianOrbit (ha : IsSwapReduced a)
    (h : b ∈ apollonianOrbit a) (i : Fin 4) : b i = a i ∨ ∀ j, a j ≤ b i := by
  replace h := ha.reflTransGen_loweringSwap h
  induction h using ReflTransGen.head_induction_on generalizing i with
  | refl => exact .inl rfl
  | @head b c hbc _ ih =>
    obtain ⟨hb, k, hk, rfl⟩ := hbc
    obtain rfl | hik := eq_or_ne i k
    · -- The entry which is lowered is larger than all entries after the swap, and each entry of `a`
      -- is at most one of these.
      refine .inr fun j => ?_
      have hle : descartesSwap i b j ≤ b i := by
        obtain rfl | hj := eq_or_ne j i
        · exact hk.le
        · simpa [hj] using
            (hb.lt_of_sum_lt_two_mul (descartesSwap_apply_self_lt_iff.mp hk) hj).le
      obtain hj | hj := ih j
      · exact hj ▸ hle
      · exact (hj j).trans hle
    · simpa [hik] using ih i

/-- If the root quadruple `r` is, up to the order of its entries, in the orbit of `a`, then an entry
of a quadruple in this orbit is the entry of `r` in the corresponding place, or at least the largest
entry of `r`. -/
theorem IsRootQuadruple.eq_or_le_of_mem_apollonianOrbit (hr : IsRootQuadruple r)
    {σ : Equiv.Perm (Fin 4)} (hra : r ∘ σ ∈ apollonianOrbit a) (hb : b ∈ apollonianOrbit a)
    (i : Fin 4) : b i = r (σ i) ∨ r 3 ≤ b i := by
  have hσ : IsSwapReduced (r ∘ σ) := isSwapReduced_comp_perm_iff.mpr hr.isSwapReduced
  have hbr := mem_apollonianOrbit_trans (mem_apollonianOrbit_comm.mp hra) hb
  refine (hσ.eq_or_forall_le_of_mem_apollonianOrbit hbr i).imp_right fun h => ?_
  simpa using h (σ⁻¹ 3)

/-- **Uniqueness of the root quadruple.** Two root quadruples which up to the order of their entries
lie in the same orbit of the Apollonian group are equal. -/
theorem IsRootQuadruple.eq_of_comp_perm_mem_apollonianOrbit {r s : Fin 4 → R}
    (hr : IsRootQuadruple r) (hs : IsRootQuadruple s) {σ τ : Equiv.Perm (Fin 4)}
    (hra : r ∘ σ ∈ apollonianOrbit a) (hsa : s ∘ τ ∈ apollonianOrbit a) : r = s := by
  have h : r ∘ σ = s ∘ τ :=
    (isSwapReduced_comp_perm_iff.mpr hs.isSwapReduced).eq_of_mem_apollonianOrbit
      (isSwapReduced_comp_perm_iff.mpr hr.isSwapReduced)
      (mem_apollonianOrbit_trans (mem_apollonianOrbit_comm.mp hsa) hra)
  have h' : r = s ∘ (τ * σ⁻¹) := by
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ← h, Function.comp_assoc]
    simp
  rw [h', Tuple.unique_monotone (h' ▸ hr.monotone) (τ := 1) hs.monotone]
  simp

/-! ### Existence over the integers -/

/-- **Existence of the reduction.** The orbit of an integral Descartes quadruple under the
Apollonian group contains a swap-reduced quadruple. -/
theorem IsDescartesQuadruple.exists_isSwapReduced_mem_apollonianOrbit {a : Fin 4 → ℤ}
    (ha : IsDescartesQuadruple a) : ∃ b ∈ apollonianOrbit a, IsSwapReduced b := by
  -- The sum of the entries is a positive integer, which every lowering swap decreases.
  induction hn : (∑ i, a i).toNat using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hred : ∀ i, a i ≤ descartesSwap i a i
    · exact ⟨a, self_mem_apollonianOrbit a, ha, hred⟩
    · push Not at hred
      obtain ⟨i, hi⟩ := hred
      have ha' : IsDescartesQuadruple (descartesSwap i a) :=
        isDescartesQuadruple_descartesSwap_iff.mpr ha
      have hpos := ha'.sum_pos
      have hsum := sum_descartesSwap i a
      rw [descartesSwap_apply_self_lt_iff] at hi
      obtain ⟨b, hb, hbr⟩ := ih _ (by omega) ha' rfl
      exact ⟨b, mem_apollonianOrbit_trans (by simp) hb, hbr⟩

/-- **The root quadruple of an orbit.** Up to the order of the entries, the orbit of an integral
Descartes quadruple under the Apollonian group contains exactly one root quadruple. -/
theorem IsDescartesQuadruple.existsUnique_isRootQuadruple {a : Fin 4 → ℤ}
    (ha : IsDescartesQuadruple a) :
    ∃! r : Fin 4 → ℤ, IsRootQuadruple r ∧ ∃ σ : Equiv.Perm (Fin 4), r ∘ σ ∈ apollonianOrbit a := by
  obtain ⟨b, hb, hred⟩ := ha.exists_isSwapReduced_mem_apollonianOrbit
  refine ⟨b ∘ Tuple.sort b, ⟨hred.isRootQuadruple_comp_sort, (Tuple.sort b)⁻¹, ?_⟩, ?_⟩
  · simpa [Function.comp_assoc] using hb
  · rintro r ⟨hr, σ, hσ⟩
    exact hr.eq_of_comp_perm_mem_apollonianOrbit (τ := (Tuple.sort b)⁻¹)
      hred.isRootQuadruple_comp_sort hσ (by simpa [Function.comp_assoc] using hb)

end TauCeti
