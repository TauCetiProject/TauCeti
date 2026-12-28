/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Roots

/-!
# Schur's products of linear factors plus or minus one

Let `a₁, …, aₙ` be distinct integers, given as a finite set `s`. This file proves three theorems
of Schur on irreducibility in `ℤ[X]`:

* `(x - a₁) ⋯ (x - aₙ) - 1` is irreducible for `n ≥ 1` (for `n = 0` it is `0`);
* `(x - a₁) ⋯ (x - aₙ) + 1` is irreducible exactly when `s` is neither `{c, c + 2}` nor
  `{c, c + 1, c + 2, c + 3}`; for these exceptional sets it is a square. For `n = 0` it is the
  prime `2`;
* `(x - a₁)² ⋯ (x - aₙ)² + 1` is irreducible. For `n = 0` it is the prime `2`.

For `n ≥ 1` the three polynomials are monic, so that irreducibility in `ℤ[X]` is the same as
irreducibility over `ℚ`, and a factorization has monic factors `g` and `h` of positive degree. At
each `aᵢ` the values of `g` and `h` are units with product `∓1`, which determines `h(aᵢ)` from
`g(aᵢ)` and, by the degrees, `h` from `g`.

* For the minus sign `g = -h`, which is impossible for monic polynomials.
* For the plus sign `g = h`, so that `∏ (x - aᵢ) = (g - 1)(g + 1)`. The set `s` is the disjoint
  union of the zeros `A` of `g - 1` and `B` of `g + 1`, which have the same size, and
  `∏_{b ∈ B} (a - b) = g(a) + 1 = 2` for each `a ∈ A`. The differences `a - b` are therefore
  distinct divisors of `2`, which leaves only the exceptional sets.
* For the squares, the factors have no real zero, hence are positive on `ℝ` and take the value `1`
  at each `aᵢ`. So `g - 1` and `h - 1` are divisible by `P = ∏ (x - aᵢ)`, and by the degrees
  `g = h = P + 1`, which contradicts `g h = P² + 1`.

## Main definitions

* `TauCeti.IsSchurExceptional`: the finite sets of integers `{c, c + 2}` and
  `{c, c + 1, c + 2, c + 3}`.

## Main results

* `TauCeti.irreducible_prod_X_sub_C_sub_one`: the minus sign.
* `TauCeti.irreducible_prod_X_sub_C_add_one_iff`: the plus sign.
* `TauCeti.IsSchurExceptional.exists_prod_X_sub_C_add_one_eq_sq`: the product plus one is a square
  for an exceptional set.
* `TauCeti.irreducible_prod_X_sub_C_sq_add_one`: the squares plus one.

## References

* Adapted from B. Braams, [lean-POLY](https://github.com/bjbraams/lean-POLY),
  `POLY/Irreducibility/SmallValues.lean`.
* G. Pólya and G. Szegő, *Problems and Theorems in Analysis II*, Springer (1976), Part VIII,
  Problems 121, 122 and 123, p. 133, with solutions on pp. 326–327.
* V. V. Prasolov, *Polynomials*, Springer (2004), Problem 2.6, p. 74.
* M. Mignotte and D. Stefanescu, *Polynomials: An Algorithmic Approach*, Springer (1999),
  Propositions 1.8.6, p. 62 (for `n ≥ 2`), and 1.8.7, p. 63 (for `n ≥ 6`).
-/

public section

open Finset Polynomial

namespace TauCeti

/-! ### The exceptional sets -/

/-- The exceptional sets of Schur's theorem with the plus sign: two integers at distance two, or
four consecutive integers. -/
def IsSchurExceptional (s : Finset ℤ) : Prop :=
  (∃ c, s = {c, c + 2}) ∨ ∃ c, s = Finset.Icc c (c + 3)

/-- A finite set of integers is exceptional if and only if it is `{c, c + 2}` or the interval
`[c, c + 3]` for some integer `c`. -/
theorem isSchurExceptional_iff {s : Finset ℤ} :
    IsSchurExceptional s ↔ (∃ c, s = {c, c + 2}) ∨ ∃ c, s = Finset.Icc c (c + 3) :=
  Iff.rfl

/-- Two integers at distance two form an exceptional set. -/
@[simp]
theorem isSchurExceptional_pair (c : ℤ) : IsSchurExceptional {c, c + 2} :=
  isSchurExceptional_iff.mpr (.inl ⟨c, rfl⟩)

/-- Four consecutive integers form an exceptional set. -/
@[simp]
theorem isSchurExceptional_Icc (c : ℤ) : IsSchurExceptional (Icc c (c + 3)) :=
  isSchurExceptional_iff.mpr (.inr ⟨c, rfl⟩)

/-- The empty set is not exceptional. -/
@[simp]
theorem not_isSchurExceptional_empty : ¬ IsSchurExceptional ∅ := by
  rw [isSchurExceptional_iff]
  rintro (⟨c, hc⟩ | ⟨c, hc⟩)
  · exact (insert_nonempty c {c + 2}).ne_empty hc.symm
  · exact (nonempty_Icc.mpr (by omega : c ≤ c + 3)).ne_empty hc.symm

/-- For an exceptional set, `(x - a₁) ⋯ (x - aₙ) + 1` is a square: `(x - c - 1)²` for
`{c, c + 2}` and `((x - c)² - 3(x - c) + 1)²` for `{c, c + 1, c + 2, c + 3}`. -/
theorem IsSchurExceptional.exists_prod_X_sub_C_add_one_eq_sq {s : Finset ℤ}
    (hs : IsSchurExceptional s) : ∃ g : ℤ[X], ∏ a ∈ s, (X - C a) + 1 = g ^ 2 := by
  rcases isSchurExceptional_iff.mp hs with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · refine ⟨X - C (c + 1), ?_⟩
    rw [prod_pair (by omega)]
    simp only [C_add, C_1, C_ofNat]
    ring
  · refine ⟨(X - C c) ^ 2 - 3 * (X - C c) + 1, ?_⟩
    have h : Icc c (c + 3) = {c, c + 1, c + 2, c + 3} := by
      ext x
      simp only [mem_Icc, mem_insert, mem_singleton]
      omega
    rw [h, prod_insert (by simp), prod_insert (by simp), prod_pair (by omega)]
    simp only [C_add, C_1, C_ofNat]
    ring

/-- A finite set `B` of integers with `∏_{b ∈ B} (a - b) = 2` is one of `{a - 2}`,
`{a - 1, a - 2}`, `{a + 1, a + 2}` and `{a - 1, a + 1, a + 2}`: the differences `a - b` are distinct
divisors of `2`. -/
private theorem eq_of_prod_sub_eq_two {a : ℤ} {B : Finset ℤ} (h : ∏ b ∈ B, (a - b) = 2) :
    B = {a - 2} ∨ B = {a - 1, a - 2} ∨ B = {a + 1, a + 2} ∨ B = {a - 1, a + 1, a + 2} := by
  set D := B.image (a - ·)
  have hD : ∏ d ∈ D, d = 2 := by rwa [prod_image sub_right_injective.injOn]
  have hsub : D ∈ ({-2, -1, 1, 2} : Finset ℤ).powerset := by
    refine mem_powerset.mpr fun d hd ↦ ?_
    have hdvd : d ∣ 2 := hD ▸ dvd_prod_of_mem _ hd
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero two_ne_zero hdvd
    have := Int.natAbs_le_of_dvd_ne_zero hdvd two_ne_zero
    simp only [mem_insert, mem_singleton]
    omega
  have hB : B = D.image (a - ·) := by simp [D, image_image]
  have key : ∀ D ∈ ({-2, -1, 1, 2} : Finset ℤ).powerset, ∏ d ∈ D, d = 2 →
      D = {2} ∨ D = {1, 2} ∨ D = {-1, -2} ∨ D = {1, -1, -2} := by decide
  rcases key D hsub hD with h' | h' | h' | h' <;> rw [hB, h'] <;> simp [image_insert]

/-- If two finite sets `A` and `B` of integers have the same positive size and
`∏_{b ∈ B} (a - b) = 2` for every `a ∈ A`, then `A ∪ B` is exceptional. -/
private theorem isSchurExceptional_union {A B : Finset ℤ} (hA : A.Nonempty)
    (hcard : #A = #B) (h : ∀ a ∈ A, ∏ b ∈ B, (a - b) = 2) : IsSchurExceptional (A ∪ B) := by
  -- It suffices to list the elements of `A`, and a set of size two is determined by two elements.
  have hpair {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (hB : #B = 2) : A = {x, y} :=
    (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      (by rw [hcard, hB, card_pair hxy])).symm
  obtain ⟨x, hx⟩ := hA
  by_cases hB1 : #B = 1
  · obtain ⟨y, rfl⟩ := card_eq_one.mp hB1
    obtain ⟨z, rfl⟩ := card_eq_one.mp (hcard.trans hB1)
    have := h z (mem_singleton_self z)
    rw [prod_singleton] at this
    refine isSchurExceptional_iff.mpr (.inl ⟨y, ?_⟩)
    grind
  have h2 : 1 < #A := by have := card_pos.mpr ⟨x, hx⟩; omega
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne h2 x
  -- Comparing the shapes of `B` seen from `x` and from `y` leaves `y = x ± 3`.
  have key : (y = x - 3 ∧ B = {x - 1, x - 2}) ∨ (y = x + 3 ∧ B = {x + 1, x + 2}) := by
    rcases eq_of_prod_sub_eq_two (h x hx) with hB | hB | hB | hB
    · exact absurd (by rw [hB, card_singleton]) hB1
    all_goals
      rcases eq_of_prod_sub_eq_two (h y hy) with hB' | hB' | hB' | hB' <;>
        grind
  rcases key with ⟨rfl, hB⟩ | ⟨rfl, hB⟩
  · refine isSchurExceptional_iff.mpr (.inr ⟨x - 3, ?_⟩)
    rw [hpair hx hy hyx.symm (by rw [hB, card_pair (by omega)]), hB]
    grind
  · refine isSchurExceptional_iff.mpr (.inr ⟨x, ?_⟩)
    rw [hpair hx hy hyx.symm (by rw [hB, card_pair (by omega)]), hB]
    grind

/-! ### The irreducibility theorems -/

/-- If a monic `g ∈ ℤ[X]` of positive degree `k` takes only the values `±1` on a set `s` of `2k`
integers, then `s` is exceptional. -/
private theorem isSchurExceptional_of_eval {g : ℤ[X]} (hg : g.Monic) (hk : 0 < g.natDegree)
    {s : Finset ℤ} (hs : #s = 2 * g.natDegree) (hv : ∀ a ∈ s, g.eval a = 1 ∨ g.eval a = -1) :
    IsSchurExceptional s := by
  -- The fibres `A` and `B` of `g` over `1` and `-1` have at most `k` elements each, hence exactly
  -- `k`, and `g = ∏_{b ∈ B} (x - b) - 1`.
  have hA (a : ℤ) (ha : a ∈ {a ∈ s | g.eval a = 1}) : g.eval a = 1 := (mem_filter.mp ha).2
  have hB (a : ℤ) (ha : a ∈ {a ∈ s | g.eval a = -1}) : g.eval a = -1 := (mem_filter.mp ha).2
  have hunion : {a ∈ s | g.eval a = 1} ∪ {a ∈ s | g.eval a = -1} = s := by
    rw [← filter_or, filter_true_of_mem hv]
  have hcard := card_union_le {a ∈ s | g.eval a = 1} {a ∈ s | g.eval a = -1}
  rw [hunion, hs] at hcard
  have hAle := card_le_natDegree_of_forall_eval_eq (by rintro rfl; simp at hk) hA
  have hBle := card_le_natDegree_of_forall_eval_eq (by rintro rfl; simp at hk) hB
  have hgB := hg.eq_prod_X_sub_C_add_C hk hB (by omega)
  rw [← hunion]
  refine isSchurExceptional_union (card_pos.mp (by omega)) (by omega) fun a ha ↦ ?_
  have := congrArg (eval a) hgB
  rw [hA a ha, eval_add, eval_C, eval_prod] at this
  simp only [eval_sub, eval_X, eval_C] at this
  omega

/-- A polynomial `∏_{a ∈ s} (x - a) + c` for nonempty `s` and an integer `c` is monic of degree the
number of elements of `s`. -/
private theorem monic_prod_add_C_and_natDegree {s : Finset ℤ} (hs : s.Nonempty) (c : ℤ) :
    (∏ a ∈ s, (X - C a) + C c : ℤ[X]).Monic ∧
      (∏ a ∈ s, (X - C a) + C c : ℤ[X]).natDegree = #s := by
  have hdeg : (∏ a ∈ s, (X - C a) : ℤ[X]).natDegree = #s :=
    natDegree_finsetProd_X_sub_C_eq_card s id
  refine ⟨(monic_prod_X_sub_C id s).add_of_left (degree_C_le.trans_lt ?_), ?_⟩
  · exact natDegree_pos_iff_degree_pos.mp (hdeg ▸ hs.card_pos)
  · rw [natDegree_add_C, hdeg]

/-- A monic `f ∈ ℤ[X]` of positive degree is irreducible if it admits no factorization `f = g h`
into monic factors `g` and `h` of positive degrees. -/
private theorem irreducible_of_forall_monic_mul_eq {f : ℤ[X]} (hf : f.Monic)
    (hf0 : 0 < f.natDegree)
    (H : ∀ g h : ℤ[X], g.Monic → h.Monic → g * h = f → 0 < g.natDegree → 0 < h.natDegree →
      g.natDegree + h.natDegree = f.natDegree → False) : Irreducible f := by
  refine hf.irreducible_iff_natDegree.mpr ⟨fun h1 ↦ ?_, fun g h hg hh hgh ↦ ?_⟩
  · rw [h1, natDegree_one] at hf0
    exact hf0.false
  by_contra! hdeg
  exact H g h hg hh hgh (Nat.pos_of_ne_zero hdeg.1) (Nat.pos_of_ne_zero hdeg.2)
    (by rw [← hgh, hg.natDegree_mul hh])

/-- If `g h = (∏_{b ∈ s} (x - b)) ^ m + c` with `m ≠ 0`, then `g(a) h(a) = c` for every `a ∈ s`. -/
private theorem eval_mul_eval_eq_of_mul_eq_prod_pow_add_C {g h : ℤ[X]} {s : Finset ℤ} {m : ℕ}
    {a c : ℤ} (hm : m ≠ 0) (hgh : g * h = (∏ b ∈ s, (X - C b)) ^ m + C c) (ha : a ∈ s) :
    g.eval a * h.eval a = c := by
  simpa [eval_prod, prod_eq_zero ha, hm] using congrArg (eval a) hgh

/-- **Schur's theorem, minus sign**: `(x - a₁) ⋯ (x - aₙ) - 1` is irreducible in `ℤ[X]` for
distinct integers `a₁, …, aₙ` with `n ≥ 1`. For `n = 0` this polynomial is `0`. -/
theorem irreducible_prod_X_sub_C_sub_one {s : Finset ℤ} (hs : s.Nonempty) :
    Irreducible (∏ a ∈ s, (X - C a) - 1 : ℤ[X]) := by
  obtain ⟨hf, hfdeg⟩ := monic_prod_add_C_and_natDegree hs (-1)
  rw [C_neg, C_1, ← sub_eq_add_neg] at hf hfdeg
  refine irreducible_of_forall_monic_mul_eq hf (hfdeg ▸ hs.card_pos)
    fun g h hg hh hgh hg0 hh0 hsum ↦ ?_
  rw [hfdeg] at hsum
  -- `g(a) h(a) = -1` at each `a ∈ s`, so that `g(a) = -h(a)`; hence `g = -h`.
  have heq : g = -h := by
    refine eq_of_natDegree_lt_card_of_eval_eq' g (-h) s (fun a ha ↦ ?_)
      (by rw [natDegree_neg]; omega)
    have := eval_mul_eval_eq_of_mul_eq_prod_pow_add_C one_ne_zero
      (by rw [hgh, pow_one, C_neg, C_1, sub_eq_add_neg]) ha
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h1, h2]
  have := hg.leadingCoeff
  rw [heq, leadingCoeff_neg, hh.leadingCoeff] at this
  omega

/-- The constant polynomial `2` is irreducible in `ℤ[X]`. -/
private theorem irreducible_two : Irreducible (1 + 1 : ℤ[X]) := by
  rw [← C_1, ← C_add]
  exact (prime_C_iff.mpr Int.prime_two).irreducible

/-- **Schur's theorem, plus sign**: for distinct integers `a₁, …, aₙ`, the polynomial
`(x - a₁) ⋯ (x - aₙ) + 1` is irreducible in `ℤ[X]` if and only if the set of the `aᵢ` is neither
`{c, c + 2}` nor `{c, c + 1, c + 2, c + 3}` for an integer `c`. For `n = 0` the polynomial is `2`,
which is irreducible. -/
theorem irreducible_prod_X_sub_C_add_one_iff (s : Finset ℤ) :
    Irreducible (∏ a ∈ s, (X - C a) + 1 : ℤ[X]) ↔ ¬ IsSchurExceptional s := by
  refine ⟨fun hirr hex ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hex.exists_prod_X_sub_C_add_one_eq_sq
    exact not_irreducible_pow (by omega : 2 ≠ 1) (hg ▸ hirr)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using irreducible_two
  obtain ⟨hf, hfdeg⟩ := monic_prod_add_C_and_natDegree hs 1
  rw [C_1] at hf hfdeg
  refine irreducible_of_forall_monic_mul_eq hf (hfdeg ▸ hs.card_pos)
    fun g h hg hh hgh hg0 hh0 hsum ↦ ?_
  rw [hfdeg] at hsum
  -- `g(a) h(a) = 1` at each `a ∈ s`, so that `g(a) = h(a) = ±1`; hence `g = h`.
  have heval (a : ℤ) (ha : a ∈ s) : (g.eval a = 1 ∧ h.eval a = 1) ∨
      (g.eval a = -1 ∧ h.eval a = -1) :=
    Int.eq_one_or_neg_one_of_mul_eq_one'
      (eval_mul_eval_eq_of_mul_eq_prod_pow_add_C one_ne_zero (by rw [hgh, pow_one, C_1]) ha)
  obtain rfl : g = h := eq_of_natDegree_lt_card_of_eval_eq' g h s
    (fun a ha ↦ by rcases heval a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]) (by omega)
  exact hne (isSchurExceptional_of_eval hg (by omega) (by omega)
    fun a ha ↦ (heval a ha).imp And.left And.left)

/-- If the product of two integer polynomials `g` and `h` has positive values on `ℝ` and `g` is
monic, then `g` has positive values at the integers. -/
private theorem eval_pos_of_monic_of_mul_pos {g h : ℤ[X]} (hg : g.Monic)
    (hpos : ∀ x : ℝ, 0 < ((g * h).map (Int.castRingHom ℝ)).eval x) (a : ℤ) : 0 < g.eval a := by
  have := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (P := g.map (Int.castRingHom ℝ))
    (x := a) (fun y hy ↦ absurd (hpos y) (by simp [Polynomial.map_mul, hy.eq_zero]))
    (by rw [(hg.map _).leadingCoeff]; exact zero_le_one)
  rw [eval_intCast_map] at this
  simpa using this

/-- **Schur's theorem, squares plus one**: `(x - a₁)² ⋯ (x - aₙ)² + 1` is irreducible in `ℤ[X]` for
distinct integers `a₁, …, aₙ`. For `n = 0` this polynomial is `2`. -/
theorem irreducible_prod_X_sub_C_sq_add_one (s : Finset ℤ) :
    Irreducible (∏ a ∈ s, (X - C a) ^ 2 + 1 : ℤ[X]) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using irreducible_two
  rw [prod_pow]
  set P : ℤ[X] := ∏ a ∈ s, (X - C a)
  have hP : P.Monic := monic_prod_X_sub_C id s
  have hPdeg : P.natDegree = #s := natDegree_finsetProd_X_sub_C_eq_card s id
  have hfdeg : (P ^ 2 + 1).natDegree = 2 * #s := by
    rw [← C_1, natDegree_add_C, natDegree_pow, hPdeg]
  have hf : (P ^ 2 + 1).Monic := (hP.pow 2).add_of_left (by
    rw [← C_1]
    refine degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp ?_)
    have := hs.card_pos
    rw [natDegree_pow, hPdeg]
    omega)
  refine irreducible_of_forall_monic_mul_eq hf (by rw [hfdeg]; have := hs.card_pos; omega)
    fun g h hg hh hgh hg0 hh0 hsum ↦ ?_
  rw [hfdeg] at hsum
  -- Both factors are positive on the real line, so that both are `1` at each `a ∈ s`.
  have hpos (x : ℝ) : 0 < ((g * h).map (Int.castRingHom ℝ)).eval x := by
    rw [hgh, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one, eval_add, eval_pow,
      eval_one]
    positivity
  have hone (a : ℤ) (ha : a ∈ s) : g.eval a = 1 ∧ h.eval a = 1 := by
    have hga := eval_pos_of_monic_of_mul_pos hg hpos a
    rcases Int.eq_one_or_neg_one_of_mul_eq_one'
      (eval_mul_eval_eq_of_mul_eq_prod_pow_add_C two_ne_zero (by rw [hgh, C_1]) ha) with h1 | h1
    · exact h1
    · omega
  -- Hence both degrees are at least `#s`, so that they are `#s`, and `g = h = P + 1`.
  have hgle := card_le_natDegree_of_forall_eval_eq (by rintro rfl; simp at hg0)
    fun a ha ↦ (hone a ha).1
  have hhle := card_le_natDegree_of_forall_eval_eq (by rintro rfl; simp at hh0)
    fun a ha ↦ (hone a ha).2
  rw [hg.eq_prod_X_sub_C_add_C (by omega) (fun a ha ↦ (hone a ha).1) (by omega),
    hh.eq_prod_X_sub_C_add_C (by omega) (fun a ha ↦ (hone a ha).2) (by omega), C_1] at hgh
  have : (2 : ℤ[X]) * P = 0 := by linear_combination hgh
  exact hP.ne_zero ((mul_eq_zero.mp this).resolve_left two_ne_zero)

end TauCeti
