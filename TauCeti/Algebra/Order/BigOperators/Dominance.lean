/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.UpperLower.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Order.Fin.Basic

/-!
# The dominance order on finite vectors

A vector `a : Fin n → M` *dominates* `g` when the two have the same total and every leading
partial sum `∑_{j < k} a j` is at most that of `g`. For monotone vectors of natural numbers, `a`
is then the more spread out of the two. This is the order along which the monomials of a Hecke
ring are triangular in its diagonal double cosets.

Dominance is reflexive and transitive, and it is antisymmetric when addition is left
cancellative, since the leading partial sums determine the vector. In an ordered cancellative
monoid, adding a common vector to both sides neither creates nor destroys dominance.

Dominance compares the prefix sums `TauCeti.prefixSum` of every length. In an ordered additive
commutative group, `a` dominates `g` exactly when `g - a` is a combination `∑ᵢ cᵢ (eᵢ - eᵢ₊₁)` of
the consecutive coordinate differences with nonnegative coefficients, the coefficient `cᵢ` being
the difference of the prefix sums of length `i + 1`; for integer vectors the coefficients are
natural numbers. The differences `eᵢ - eᵢ₊₁` are the simple coroots of `GL_(n+1)`, so on its
cocharacters dominance is the coroot order (`TauCeti.GeneralLinear.dominates_iff_rootLE_flip`). On
vectors of length one, dominance is equality.

Reversing the order of the coordinates and changing their signs preserves dominance in both
directions (`TauCeti.dominates_neg_comp_rev_iff`). The leading partial sum of length `k` of the
new vector is the partial sum of length `n - k` of the old one, minus the common total.

For vectors of natural numbers, `TauCeti.dominanceDefect g` sums the defects of the leading partial
sums of `g` from its total. It strictly decreases down the dominance order, so induction on it
is induction along that order.

The pairing `⟨2ρ, ν⟩ = ∑_{i < j} (νᵢ - νⱼ)` of a vector with the sum `2ρ` of the positive roots
`eᵢ - eⱼ` (`i < j`) of `GL_n` (`TauCeti.twoRhoPairing`) is additive and has coordinates
`n - 1 - 2i`. Once the total is added back, it is a positive combination of the prefix sums
(`TauCeti.twoRhoPairing_add_nsmul_sum`), so it is strictly monotone for dominance
(`TauCeti.Dominates.twoRhoPairing_lt`).

## Main definitions

* `TauCeti.Dominates`: the dominance order on `Fin n → M`.
* `TauCeti.dominanceDefect`: a natural-number measure strictly decreasing down that order.
* `TauCeti.twoRhoPairing ν`: the pairing `⟨2ρ, ν⟩ = ∑_{i < j} (νᵢ - νⱼ)`.

## Main results

* `TauCeti.Dominates.antisymm`: dominance is antisymmetric.
* `TauCeti.Dominates.add_right`, `TauCeti.Dominates.of_add_right`: dominance is compatible with
  adding a common vector.
* `TauCeti.dominates_iff_forall_prefixSum_le`: dominance compares prefix sums of every length.
* `TauCeti.dominates_iff_forall_isUpperSet_sum_le`: dominance compares the sums over upper sets of
  indices.
* `TauCeti.dominates_of_forall_prefixSum_le_of_lt`: for antitone vectors with the same total,
  dominance need only be tested at the lengths at which the first vector drops strictly.
* `TauCeti.dominates_intCast_iff`, `TauCeti.dominates_natCast_iff`: casting integer or natural
  vectors to an ordered ring preserves and reflects dominance.
* `TauCeti.Dominates.of_comp_perm`: a vector is dominated by `g` if its antitone rearrangement is.
* `TauCeti.Dominates.neg_comp_rev`, `TauCeti.dominates_neg_comp_rev_iff`: dominance is preserved
  by reversing the coordinates and changing their signs, and this operation is an involution.
* `TauCeti.dominates_iff_exists_nonneg_sub_eq_sum`, `TauCeti.dominates_iff_exists_nat_sub_eq_sum`:
  dominance is the order of nonnegative combinations of consecutive differences `eᵢ - eᵢ₊₁`.
* `TauCeti.dominates_iff_eq_fin_one`, `TauCeti.dominates_iff_fin_two`: on vectors of length one,
  dominance is equality; on vectors of length two, it compares totals and first coordinates.
* `TauCeti.Dominates.apply_le_apply_zero`, `TauCeti.Dominates.apply_last_le_apply`: the
  coordinates of an antitone vector dominated by `g` lie between the last and the first
  coordinate of `g`.
* `Antitone.prefixSum_const_lt_prefixSum`: if an antitone vector `g` with the total `n • c` is not
  constant, then its proper nonempty prefix sums are greater than those of `(c, …, c)`.
* `TauCeti.dominates_const_iff_nsmul_eq_sum`: the constant vector `(c, …, c)` lies below an
  antitone vector `g`, that is `(c, …, c) ≼ g`, exactly when `n • c` is the total of `g`.
* `TauCeti.Dominates.dominanceDefect_lt`: the defect strictly decreases down the order.
* `TauCeti.twoRhoPairing_eq_sum_zsmul`: `⟨2ρ, ν⟩ = ∑ᵢ (n - 1 - 2i) νᵢ`.
* `TauCeti.twoRhoPairing_ite_lt`: the vector with `a` entries `m` followed by `n - a` entries `0`
  pairs to `a (n - a) m`.
* `TauCeti.twoRhoPairing_ite_mem`: the pairing of a vector with two values in any order. If its
  values are `m` and `m + 1` and it is antitone, see
  `TauCeti.twoRhoPairing_eq_card_mul_card_compl`.
* `TauCeti.Dominates.twoRhoPairing_le`, `TauCeti.Dominates.twoRhoPairing_lt`,
  `TauCeti.Dominates.twoRhoPairing_eq_iff`: monotonicity of `⟨2ρ, ·⟩` along dominance, with
  equality only for equal vectors.
* `TauCeti.sum_twoRhoPairing_eq_sum_twoRhoPairing_iff`: for a finite family of dominances, the
  sums of the pairings agree only for equal families.
-/

public section

open Finset

namespace TauCeti

variable {M : Type*} {n : ℕ}

/-- `a` dominates `g`: the two vectors have the same total and every leading partial sum of `a`
is at most that of `g`. For monotone vectors of natural numbers, `a` is the more spread out of
the two. -/
def Dominates [AddCommMonoid M] [LE M] (a g : Fin n → M) : Prop :=
  ∑ i, g i = ∑ i, a i ∧ ∀ (k : ℕ) (hk : k ≤ n),
    ∑ j : Fin k, a (Fin.castLE hk j) ≤ ∑ j : Fin k, g (Fin.castLE hk j)

/-- The defining property of `TauCeti.Dominates`. -/
theorem dominates_def [AddCommMonoid M] [LE M] {a g : Fin n → M} :
    Dominates a g ↔ ∑ i, g i = ∑ i, a i ∧ ∀ (k : ℕ) (hk : k ≤ n),
      ∑ j : Fin k, a (Fin.castLE hk j) ≤ ∑ j : Fin k, g (Fin.castLE hk j) :=
  Iff.rfl

namespace Dominates

/-- Every vector dominates itself. -/
@[refl]
theorem refl [AddCommMonoid M] [Preorder M] (a : Fin n → M) : Dominates a a :=
  ⟨rfl, fun _ _ ↦ le_rfl⟩

/-- Dominance is transitive. -/
theorem trans [AddCommMonoid M] [Preorder M] {a g h : Fin n → M} (hag : Dominates a g)
    (hgh : Dominates g h) : Dominates a h :=
  ⟨hgh.1.trans hag.1, fun k hk ↦ (hag.2 k hk).trans (hgh.2 k hk)⟩

/-- Dominance is antisymmetric when addition is left cancellative: the leading partial sums
determine the vector. -/
theorem antisymm [AddCommMonoid M] [PartialOrder M] [IsLeftCancelAdd M] {a g : Fin n → M}
    (hag : Dominates a g) (hga : Dominates g a) : a = g :=
  Fin.eq_of_forall_sum_castLE_eq fun k hk ↦ (hag.2 k hk).antisymm (hga.2 k hk)

/-- Adding a common vector preserves dominance. -/
theorem add_right [AddCommMonoid M] [Preorder M] [AddRightMono M] {a g : Fin n → M}
    (h : Dominates a g) (f : Fin n → M) : Dominates (a + f) (g + f) := by
  refine ⟨?_, fun k hk ↦ ?_⟩
  · simp only [Pi.add_apply, sum_add_distrib, h.1]
  · simp only [Pi.add_apply, sum_add_distrib]
    gcongr ?_ + _
    exact h.2 k hk

/-- In an ordered cancellative monoid, a common summand can be cancelled from a dominance. -/
theorem of_add_right [AddCommMonoid M] [PartialOrder M] [IsOrderedCancelAddMonoid M]
    {a g f : Fin n → M} (h : Dominates (a + f) (g + f)) : Dominates a g := by
  refine ⟨?_, fun k hk ↦ ?_⟩
  · simpa only [Pi.add_apply, sum_add_distrib, add_left_inj] using h.1
  · simpa only [Pi.add_apply, sum_add_distrib, add_le_add_iff_right] using h.2 k hk

end Dominates

/-- Dominance compares the prefix sums `TauCeti.prefixSum k` of every length `k`; those of length
at least `n` are the totals. -/
theorem dominates_iff_forall_prefixSum_le [AddCommMonoid M] [LE M] {a g : Fin n → M} :
    Dominates a g ↔ ∑ i, g i = ∑ i, a i ∧ ∀ k, prefixSum k a ≤ prefixSum k g := by
  refine and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h k hk ↦ ?_⟩
  · rcases le_or_gt k n with hk | hk
    · simpa only [prefixSum_eq_sum_castLE hk] using h k hk
    · -- Only `LE M` is available, so the totals are compared through `h n` rather than
      -- through their equality and reflexivity.
      simpa only [prefixSum_of_le hk.le, Fin.castLE_rfl, id] using h n le_rfl
  · simpa only [prefixSum_eq_sum_castLE hk] using h k

/-- **Dominance through sums over upper sets.** In an ordered cancellative commutative monoid, `a`
dominates `g` exactly when the two have the same total and the sum of `g` over every upper set of
indices is at most that of `a`. These are the sums of the last coordinates. -/
theorem dominates_iff_forall_isUpperSet_sum_le [AddCommMonoid M] [LE M] [AddRightMono M]
    [AddRightReflectLE M] {a g : Fin n → M} :
    Dominates a g ↔ ∑ i, g i = ∑ i, a i ∧
      ∀ s : Finset (Fin n), IsUpperSet (s : Set (Fin n)) → ∑ i ∈ s, g i ≤ ∑ i ∈ s, a i := by
  rw [dominates_iff_forall_prefixSum_le]
  refine and_congr_right fun hsum ↦ ?_
  -- Complementary sets have complementary sums, so compare the sums over lower sets.
  have hcompl (s : Finset (Fin n)) :
      ∑ i ∈ s, g i ≤ ∑ i ∈ s, a i ↔ ∑ i ∈ sᶜ, a i ≤ ∑ i ∈ sᶜ, g i := by
    rw [← add_le_add_iff_right (∑ i ∈ sᶜ, a i), sum_add_sum_compl, ← hsum, ← sum_compl_add_sum s g,
      add_comm, add_le_add_iff_right]
  constructor
  · intro h s hs
    rw [hcompl]
    obtain ⟨m, hm⟩ := Fin.isLowerSet_iff_exists_eq_setOf_val_lt.mp hs.compl
    have hsm : sᶜ = univ.filter fun i : Fin n ↦ (i : ℕ) < m := by
      rw [← coe_inj, coe_compl, hm, coe_filter_univ]
    simpa only [hsm, prefixSum_def] using h m
  · intro h k
    have := (hcompl (univ.filter fun i : Fin n ↦ (i : ℕ) < k)ᶜ).mp (h _ ?_)
    · simpa only [compl_compl, prefixSum_def] using this
    · rw [coe_compl]
      exact IsLowerSet.compl fun i j hij hi ↦ by
        simpa using lt_of_le_of_lt (Fin.le_def.mp hij) (by simpa using hi)

/-- Casting integer vectors, for instance to `ℚ`, preserves and reflects dominance. -/
@[simp, norm_cast]
theorem dominates_intCast_iff [AddCommGroupWithOne M] [PartialOrder M] [AddLeftMono M]
    [ZeroLEOneClass M] [CharZero M] {a g : Fin n → ℤ} :
    Dominates (fun i ↦ (a i : M)) (fun i ↦ (g i : M)) ↔ Dominates a g := by
  simp only [dominates_def, ← Int.cast_sum, Int.cast_inj, Int.cast_le]

/-- Casting vectors of natural numbers, for instance to `ℤ`, preserves and reflects dominance. -/
@[simp, norm_cast]
theorem dominates_natCast_iff [AddCommMonoidWithOne M] [PartialOrder M] [AddLeftMono M]
    [ZeroLEOneClass M] [CharZero M] {a g : Fin n → ℕ} :
    Dominates (fun i ↦ (a i : M)) (fun i ↦ (g i : M)) ↔ Dominates a g := by
  simp only [dominates_def, ← Nat.cast_sum, Nat.cast_inj, Nat.cast_le]

/-- **Dominance can be tested at break points.** Let `a` and `g` be antitone with the same total.
Then `a ≼ g` as soon as the prefix sums of `a` are at most those of `g` at every length `m` at
which `a` drops strictly, that is, `a j < a i` for all `i < m ≤ j`. -/
theorem dominates_of_forall_prefixSum_le_of_lt [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] {a g : Fin n → M} (ha : Antitone a) (hg : Antitone g)
    (hsum : ∑ i, g i = ∑ i, a i)
    (h : ∀ m : ℕ, (∀ i j : Fin n, i.val < m → m ≤ j.val → a j < a i) →
      prefixSum m a ≤ prefixSum m g) :
    Dominates a g := by
  refine dominates_iff_forall_prefixSum_le.2 ⟨hsum, ?_⟩
  -- Take the least `m ≤ n` at which the difference `D` of the prefix sums is minimal.
  let D : ℕ → M := fun k ↦ prefixSum k g - prefixSum k a
  obtain ⟨m, hm, hmin⟩ := exists_min_image (range (n + 1)) (fun k ↦ toLex (D k, k))
    nonempty_range_add_one
  have hDn : D n = 0 := by simp [D, prefixSum_of_le, hsum]
  suffices hDm : 0 ≤ D m by
    intro k
    rcases le_total n k with hk | hk
    · rw [prefixSum_of_le hk, prefixSum_of_le hk, hsum]
    · refine sub_nonneg.1 (hDm.trans ?_)
      exact Prod.Lex.monotone_fst _ _ (hmin k (mem_range_succ_iff.2 hk))
  rcases Nat.eq_zero_or_pos m with rfl | hm₀
  · simp [D]
  rcases (mem_range_succ_iff.1 hm).eq_or_lt with rfl | hmn
  · exact hDn.ge
  -- At this `m` the vector `a` drops strictly.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hm₀
  have hD (k : ℕ) (hk : k < n) : D (k + 1) = D k + (g ⟨k, hk⟩ - a ⟨k, hk⟩) := by
    simp only [D, prefixSum_succ hk]
    abel
  have h₁ : g ⟨m, by omega⟩ < a ⟨m, by omega⟩ := by
    have := hmin m (by simp; omega)
    rw [Prod.Lex.toLex_le_toLex] at this
    have : D (m + 1) < D m := this.resolve_right fun h ↦ by simp at h
    rwa [hD m (by omega), add_lt_iff_neg_left, sub_neg] at this
  have h₂ : a ⟨m + 1, hmn⟩ ≤ g ⟨m + 1, hmn⟩ := by
    have : D (m + 1) ≤ D (m + 1 + 1) :=
      Prod.Lex.monotone_fst _ _ (hmin (m + 1 + 1) (mem_range_succ_iff.2 hmn))
    rwa [hD _ hmn, le_add_iff_nonneg_right, sub_nonneg] at this
  refine sub_nonneg.2 (h _ fun i j hi hj ↦ ?_)
  calc a j ≤ a ⟨m + 1, hmn⟩ := ha hj
    _ ≤ g ⟨m + 1, hmn⟩ := h₂
    _ ≤ g ⟨m, by omega⟩ := hg (Nat.le_succ m)
    _ < a ⟨m, by omega⟩ := h₁
    _ ≤ a i := ha (Nat.le_of_lt_succ hi)

/-- On vectors of length one, dominance is equality: only the totals are compared. -/
theorem dominates_iff_eq_fin_one [AddCommMonoid M] [Preorder M] {a g : Fin 1 → M} :
    Dominates a g ↔ a = g := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ Dominates.refl a⟩
  simpa only [Fin.sum_univ_one, Fin.fin_one_eq_zero i] using h.1.symm

/-- Rearranging a vector into decreasing order does not decrease its prefix sums. So a vector is
dominated by `g` if its decreasing rearrangement is. The converse fails: `(0, 2)` is dominated by
`(1, 1)`, but `(2, 0)` is not. -/
theorem Dominates.of_comp_perm [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]
    {a g : Fin n → M} {τ : Equiv.Perm (Fin n)} (hτ : Antitone (a ∘ τ)) (h : Dominates (a ∘ τ) g) :
    Dominates a g := by
  rw [dominates_iff_forall_prefixSum_le] at h ⊢
  refine ⟨h.1.trans (Equiv.sum_comp τ a), fun k ↦ le_trans ?_ (h.2 k)⟩
  have hk := hτ.sum_le_prefixSum ((univ.filter fun i : Fin n ↦ i.val < k).map τ.symm.toEmbedding)
  rw [card_map, Fin.card_filter_val_lt, min_comm, prefixSum_min] at hk
  simpa [sum_map, prefixSum_def] using hk

/-- On vectors of length two, dominance compares the totals and the first coordinates. -/
theorem dominates_iff_fin_two [AddCommMonoid M] [LE M] [@Std.Refl M (· ≤ ·)] {a g : Fin 2 → M} :
    Dominates a g ↔ g 0 + g 1 = a 0 + a 1 ∧ a 0 ≤ g 0 := by
  rw [dominates_iff_forall_prefixSum_le, Fin.sum_univ_two, Fin.sum_univ_two]
  refine and_congr_right fun hsum ↦ ⟨fun h ↦ prefixSum_one a ▸ prefixSum_one g ▸ h 1, fun h k ↦ ?_⟩
  rcases k with _ | _ | k
  · simpa only [prefixSum_zero] using refl_of (· ≤ ·) (0 : M)
  · rwa [prefixSum_one, prefixSum_one]
  · rw [prefixSum_of_le (by omega), prefixSum_of_le (by omega), Fin.sum_univ_two,
      Fin.sum_univ_two, hsum]
    exact refl_of (· ≤ ·) _

/-- If an antitone vector `a` is dominated by `g`, then every coordinate of `a` is at most the
first coordinate of `g`. -/
theorem Dominates.apply_le_apply_zero [AddCommMonoid M] [Preorder M] {a g : Fin (n + 1) → M}
    (h : Dominates a g) (ha : Antitone a) (i : Fin (n + 1)) : a i ≤ g 0 := by
  have h1 := (dominates_iff_forall_prefixSum_le.mp h).2 1
  rw [prefixSum_one, prefixSum_one] at h1
  exact (ha (Fin.zero_le i)).trans h1

/-- If an antitone vector `a` is dominated by `g`, then every coordinate of `a` is at least the
last coordinate of `g`. -/
theorem Dominates.apply_last_le_apply [AddCommMonoid M] [Preorder M]
    [IsOrderedCancelAddMonoid M] {a g : Fin (n + 1) → M} (h : Dominates a g) (ha : Antitone a)
    (i : Fin (n + 1)) : g (Fin.last n) ≤ a i := by
  have hn := (dominates_iff_forall_prefixSum_le.mp h).2 n
  -- `prefixSum_succ` names the last index `⟨n, _⟩`; identify it with `Fin.last n`.
  have hidx : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n :=
    Fin.ext (Fin.val_last n).symm
  -- the total is the prefix sum of length `n` plus the last coordinate
  have hlast (z : Fin (n + 1) → M) : ∑ j, z j = prefixSum n z + z (Fin.last n) := by
    rw [← prefixSum_of_le le_rfl, prefixSum_succ (Nat.lt_succ_self n), hidx]
  have htot := h.1
  rw [hlast, hlast] at htot
  have hle : prefixSum n a + a (Fin.last n) ≤ prefixSum n g + a (Fin.last n) := by gcongr
  exact (le_of_add_le_add_left (htot.trans_le hle)).trans (ha (Fin.le_last i))

/-- **Strict dominance over the constant vector.** If an antitone vector `g` of length `n` is not
constant and has the total `n • c`, then for `0 < k < n` the sum of its first `k` coordinates is
greater than the share `k • c` of the total, the corresponding sum of the vector `(c, …, c)`. -/
theorem _root_.Antitone.prefixSum_const_lt_prefixSum [AddCommMonoid M] [LinearOrder M]
    [IsOrderedCancelAddMonoid M] {c : M} {g : Fin n → M} (hg : Antitone g)
    (hc : n • c = ∑ i, g i) (hne : ∃ i j, g i ≠ g j) {k : ℕ} (hk₀ : 0 < k) (hk : k < n) :
    prefixSum k (fun _ : Fin n ↦ c) < prefixSum k g := by
  rw [prefixSum_def, prefixSum_def]
  have hmem {i : Fin n} : i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k) ↔ (i : ℕ) < k := by simp
  by_cases h : ∃ i : Fin n, k ≤ (i : ℕ) ∧ c < g i
  · -- a later coordinate exceeds `c`, so every earlier coordinate does
    obtain ⟨i, hki, hi⟩ := h
    exact sum_lt_sum_of_nonempty ⟨⟨0, hk₀.trans hk⟩, hmem.2 hk₀⟩ fun j hj ↦
      hi.trans_le (hg (Fin.le_def.2 ((hmem.1 hj).le.trans hki)))
  push Not at h
  by_cases h' : ∃ i : Fin n, k ≤ (i : ℕ) ∧ g i < c
  · -- the later coordinates have a smaller sum than those of the constant vector
    obtain ⟨i, hki, hi⟩ := h'
    have hlt : ∑ i with ¬ (i : Fin n).val < k, g i < ∑ i with ¬ (i : Fin n).val < k, c :=
      sum_lt_sum (fun j hj ↦ h j (by simpa using hj)) ⟨i, by simpa using hki, hi⟩
    by_contra! hle
    have hsum := add_lt_add_of_le_of_lt hle hlt
    rw [sum_filter_add_sum_filter_not, sum_filter_add_sum_filter_not, ← hc] at hsum
    simp at hsum
  · -- the later coordinates are equal to `c`, so an earlier one is greater
    push Not at h'
    have hle (i : Fin n) (hi : (i : ℕ) < k) : c ≤ g i :=
      (h' ⟨k, hk⟩ le_rfl).trans (hg (Fin.le_def.2 hi.le))
    refine sum_lt_sum (fun i hi ↦ hle i (hmem.1 hi)) ?_
    by_contra! hge
    have hconst (i : Fin n) : g i = c := by
      rcases lt_or_ge (i : ℕ) k with hi | hi
      exacts [(hge i (hmem.2 hi)).antisymm (hle i hi), (h i hi).antisymm (h' i hi)]
    obtain ⟨i, j, hij⟩ := hne
    exact hij ((hconst i).trans (hconst j).symm)

/-- **The constant vector below an antitone vector.** The constant vector `(c, …, c)` lies below
an antitone vector `g` of the same length (`(c, …, c) ≼ g`) exactly when `n • c` is the total of
`g`: every leading partial sum of `g` is at least the share `k • c` of the total. -/
theorem dominates_const_iff_nsmul_eq_sum [AddCommMonoid M] [LinearOrder M]
    [IsOrderedCancelAddMonoid M] {c : M} {g : Fin n → M} (hg : Antitone g) :
    Dominates (fun _ : Fin n ↦ c) g ↔ n • c = ∑ i, g i := by
  refine ⟨fun h ↦ by simpa using h.1.symm, fun hc ↦ ?_⟩
  rw [dominates_iff_forall_prefixSum_le]
  refine ⟨by simpa using hc.symm, fun k ↦ ?_⟩
  by_cases hne : ∃ i j, g i ≠ g j
  · rcases k.eq_zero_or_pos with rfl | hk₀
    · simp
    rcases lt_or_ge k n with hk | hk
    · exact (hg.prefixSum_const_lt_prefixSum hc hne hk₀ hk).le
    · simp [prefixSum_of_le hk, hc]
  · push Not at hne
    refine (congrArg (prefixSum k) (funext fun i ↦ ?_)).le
    exact (nsmul_right_strictMono i.pos.ne').injective (by simpa [hne _ i] using hc)

/-- **Dominance is the order of nonnegative combinations of consecutive differences.** In an
ordered additive commutative group, `a` dominates `g` exactly when `g - a` is a combination
`∑ᵢ cᵢ (eᵢ - eᵢ₊₁)` of the consecutive coordinate differences with nonnegative coefficients. The
coefficient `cᵢ` is the difference of the prefix sums of length `i + 1` of `g` and `a`. -/
theorem dominates_iff_exists_nonneg_sub_eq_sum [AddCommGroup M] [Preorder M]
    [IsOrderedAddMonoid M] {a g : Fin (n + 1) → M} :
    Dominates a g ↔ ∃ c : Fin n → M, 0 ≤ c ∧
      g - a = ∑ i, (Pi.single i.castSucc (c i) - Pi.single i.succ (c i)) := by
  rw [dominates_iff_forall_prefixSum_le]
  constructor
  · rintro ⟨hsum, h⟩
    refine ⟨fun i ↦ prefixSum (i + 1) (g - a), fun i ↦ ?_, eq_of_forall_prefixSum_eq fun k ↦ ?_⟩
    · simpa only [Pi.zero_apply, prefixSum_sub, sub_nonneg] using h (i + 1)
    rw [prefixSum_sum_single_castSucc_sub_single_succ]
    rcases k with _ | k
    · simp
    by_cases hk : k < n
    · rw [sum_eq_single_of_mem ⟨k, hk⟩ (by simp) fun j hj hne ↦
        (hne (Fin.ext (by simpa using hj))).elim]
    · rw [filter_false_of_mem fun j _ ↦ by have := j.isLt; omega, sum_empty,
        prefixSum_of_le (by omega : n + 1 ≤ k + 1)]
      simp only [Pi.sub_apply, sum_sub_distrib, hsum, sub_self]
  · rintro ⟨c, hc, hca⟩
    have key (k : ℕ) : prefixSum k g - prefixSum k a = ∑ i : Fin n with i.val + 1 = k, c i := by
      rw [← prefixSum_sub, hca, prefixSum_sum_single_castSucc_sub_single_succ]
    refine ⟨?_, fun k ↦ sub_nonneg.mp (key k ▸ sum_nonneg fun i _ ↦ hc i)⟩
    have htot := key (n + 1)
    rw [filter_false_of_mem fun j _ ↦ by have := j.isLt; omega, sum_empty,
      prefixSum_of_le le_rfl, prefixSum_of_le le_rfl] at htot
    exact sub_eq_zero.mp htot

/-- **Dominance of integer vectors is the order of natural combinations of consecutive
differences.** For `a g : Fin (n + 1) → ℤ`, `a` dominates `g` exactly when
`g - a = ∑ᵢ cᵢ (eᵢ - eᵢ₊₁)` with natural-number coefficients `cᵢ`. -/
theorem dominates_iff_exists_nat_sub_eq_sum {a g : Fin (n + 1) → ℤ} :
    Dominates a g ↔ ∃ c : Fin n → ℕ,
      g - a = ∑ i, c i • (Pi.single i.castSucc 1 - Pi.single i.succ 1 : Fin (n + 1) → ℤ) := by
  have hsmul (m : ℕ) (x y : Fin (n + 1)) :
      m • (Pi.single x 1 - Pi.single y 1 : Fin (n + 1) → ℤ) =
        Pi.single x (m : ℤ) - Pi.single y (m : ℤ) := by
    rw [nsmul_sub, ← Pi.single_nsmul, ← Pi.single_nsmul, nsmul_one]
  rw [dominates_iff_exists_nonneg_sub_eq_sum]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨fun i ↦ (c i).toNat, h.trans (sum_congr rfl fun i _ ↦ ?_)⟩
    rw [hsmul, Int.toNat_of_nonneg (hc i)]
  · rintro ⟨c, h⟩
    exact ⟨fun i ↦ c i, fun i ↦ Int.natCast_nonneg (c i),
      h.trans (sum_congr rfl fun i _ ↦ hsmul _ _ _)⟩

/-- The defects of the leading partial sums of `g` from its total, summed. It strictly decreases
down the dominance order (`TauCeti.Dominates.dominanceDefect_lt`), so induction on it is
induction along that order. -/
def dominanceDefect (g : Fin n → ℕ) : ℕ :=
  ∑ k : Fin (n + 1), (∑ i, g i - ∑ j : Fin k, g (Fin.castLE (Nat.lt_succ_iff.1 k.isLt) j))

/-- The defining equation of `TauCeti.dominanceDefect`. -/
theorem dominanceDefect_def (g : Fin n → ℕ) : dominanceDefect g =
    ∑ k : Fin (n + 1), (∑ i, g i - ∑ j : Fin k, g (Fin.castLE (Nat.lt_succ_iff.1 k.isLt) j)) :=
  (rfl)

/-- **The defect strictly decreases down the dominance order.** If `a` dominates `g` and
`a ≠ g`, then `dominanceDefect g < dominanceDefect a`. -/
theorem Dominates.dominanceDefect_lt {a g : Fin n → ℕ} (h : Dominates a g) (hne : a ≠ g) :
    dominanceDefect g < dominanceDefect a := by
  -- termwise, `∑ a - (partial sum of g) ≤ ∑ a - (partial sum of a)`, as `∑ g = ∑ a`
  have key (k : ℕ) (hk : k ≤ n) :
      ∑ j : Fin k, a (Fin.castLE hk j) ≤ ∑ j : Fin k, g (Fin.castLE hk j) ∧
        ∑ j : Fin k, g (Fin.castLE hk j) ≤ ∑ i, a i :=
    ⟨h.2 k hk, h.1 ▸ Fin.sum_castLE_le_sum hk g⟩
  rw [dominanceDefect_def, dominanceDefect_def, h.1]
  refine sum_lt_sum (fun k _ ↦ Nat.sub_le_sub_left (key k _).1 _) ?_
  -- some partial sum is strict, since the partial sums determine the vector
  by_contra! hle
  refine hne (Fin.eq_of_forall_sum_castLE_eq fun k hk ↦ ?_)
  have h₁ : ∑ i, a i - ∑ j : Fin k, a (Fin.castLE hk j) ≤
      ∑ i, a i - ∑ j : Fin k, g (Fin.castLE hk j) :=
    hle ⟨k, Nat.lt_succ_of_le hk⟩ (mem_univ _)
  have := key k hk
  omega

/-! ### The pairing with `2ρ` -/

section Pairing

variable [AddCommGroup M]

/-- The pairing `⟨2ρ, ν⟩ = ∑_{i < j} (νᵢ - νⱼ)` of a vector `ν` with the sum `2ρ` of the positive
roots `eᵢ - eⱼ` (`i < j`) of `GL_n` for its upper-triangular Borel subgroup. For the Newton vector
`ν_b` of a class `b` this is the integer `d_b = ⟨2ρ, ν_b⟩`, which for Shimura varieties of PEL
type is the dimension of the central leaves in the Newton stratum of `b`. -/
def twoRhoPairing (ν : Fin n → M) : M :=
  ∑ i, ∑ j ∈ Ioi i, (ν i - ν j)

/-- The defining formula of `TauCeti.twoRhoPairing`. -/
theorem twoRhoPairing_def (ν : Fin n → M) :
    twoRhoPairing ν = ∑ i, ∑ j ∈ Ioi i, (ν i - ν j) :=
  (rfl)

/-- The zero vector pairs to `0` with `2ρ`. -/
@[simp]
theorem twoRhoPairing_zero : twoRhoPairing (0 : Fin n → M) = 0 := by
  simp [twoRhoPairing_def]

/-- The pairing with `2ρ` is additive. -/
@[simp]
theorem twoRhoPairing_add (ν ν' : Fin n → M) :
    twoRhoPairing (ν + ν') = twoRhoPairing ν + twoRhoPairing ν' := by
  simp only [twoRhoPairing_def, Pi.add_apply, add_sub_add_comm, sum_add_distrib]

/-- The pairing with `2ρ` commutes with negation. -/
@[simp]
theorem twoRhoPairing_neg (ν : Fin n → M) : twoRhoPairing (-ν) = -twoRhoPairing ν :=
  eq_neg_of_add_eq_zero_left (by rw [← twoRhoPairing_add, neg_add_cancel, twoRhoPairing_zero])

/-- The pairing with `2ρ` commutes with subtraction. -/
@[simp]
theorem twoRhoPairing_sub (ν ν' : Fin n → M) :
    twoRhoPairing (ν - ν') = twoRhoPairing ν - twoRhoPairing ν' := by
  simp only [sub_eq_add_neg, twoRhoPairing_add, twoRhoPairing_neg]

/-- The pairing with `2ρ` commutes with finite sums. -/
@[simp]
theorem twoRhoPairing_sum {ι : Type*} (s : Finset ι) (ν : ι → Fin n → M) :
    twoRhoPairing (∑ i ∈ s, ν i) = ∑ i ∈ s, twoRhoPairing (ν i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [sum_cons, sum_cons, twoRhoPairing_add, ih]

/-- The pairing with `2ρ` commutes with scalar multiplication. -/
@[simp]
theorem twoRhoPairing_smul {R : Type*} [Monoid R] [DistribMulAction R M] (c : R)
    (ν : Fin n → M) : twoRhoPairing (c • ν) = c • twoRhoPairing ν := by
  simp only [twoRhoPairing_def, Pi.smul_apply, ← smul_sub, smul_sum]

section Average

open scoped BigOperators NNRat

variable {W G : Type*} [Fintype W] [Fintype G] [Module ℚ≥0 M]

/-- Pairing with the sum of the positive roots of `GL n` commutes with finite averages. -/
theorem twoRhoPairing_expect (μ : G → Fin n → M) :
    twoRhoPairing (fun i ↦ 𝔼 g, μ g i) = 𝔼 g, twoRhoPairing (μ g) := by
  simp only [twoRhoPairing_def, Finset.expect_sum_comm, Finset.expect_sub_distrib]

/-- Averaging over permutations of the factors preserves the total pairing with `2ρ`. -/
theorem sum_twoRhoPairing_expect_perm [Nonempty G] (σ : G → Equiv.Perm W)
    (μ : W → Fin n → M) :
    ∑ w, twoRhoPairing (fun i ↦ 𝔼 g, μ (σ g w) i) = ∑ w, twoRhoPairing (μ w) := by
  simp_rw [twoRhoPairing_expect]
  rw [← Finset.expect_sum_comm]
  exact (Finset.expect_congr rfl fun g _ ↦
    Equiv.sum_comp (σ g) (fun w ↦ twoRhoPairing (μ w))).trans (Fintype.expect_const _)

end Average

/-- **The coordinates of `2ρ`.** `⟨2ρ, ν⟩ = ∑ᵢ (n - 1 - 2i) νᵢ`. These coefficients are the
coordinates of the root-datum vector `2ρ` of the diagonal torus, computed for `GL_(n+1)` in
`TauCeti.GeneralLinear.twoWeylVector_diagonalRootBase_apply`. -/
theorem twoRhoPairing_eq_sum_zsmul (ν : Fin n → M) :
    twoRhoPairing ν = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * i) • ν i := by
  have hswap := (sum_sum_Iio_eq_sum_sum_Ioi fun i (_ : Fin n) ↦ ν i).symm
  rw [twoRhoPairing_def]
  simp only [sum_sub_distrib, hswap, sum_const, Fin.card_Ioi, Fin.card_Iio]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul]
  congr 1
  have := i.isLt
  omega

/-- **`⟨2ρ, ·⟩` through prefix sums.** Once the total is added back, `⟨2ρ, ν⟩` is the sum of the
prefix sums `S_k + S_(k+1)` of `ν` over `k < n`. Each prefix sum `S_k` with `0 < k < n` occurs
twice, so a vector with the same total and larger prefix sums has a larger pairing. -/
theorem twoRhoPairing_add_nsmul_sum (ν : Fin n → M) :
    twoRhoPairing ν + n • ∑ i, ν i =
      ∑ k ∈ range n, (prefixSum k ν + prefixSum (k + 1) ν) := by
  have h₁ (i : Fin n) : #{k ∈ range n | (i : ℕ) < k} = n - 1 - i := by
    rw [show {k ∈ range n | (i : ℕ) < k} = Ioo (i : ℕ) n by ext; simp; omega, Nat.card_Ioo]
    omega
  have h₂ (i : Fin n) : #{k ∈ range n | (i : ℕ) < k + 1} = n - i := by
    rw [show {k ∈ range n | (i : ℕ) < k + 1} = Ico (i : ℕ) n by ext; simp; omega, Nat.card_Ico]
  have e₁ : ∑ k ∈ range n, prefixSum k ν = ∑ i : Fin n, (n - 1 - (i : ℕ)) • ν i := by
    simp only [prefixSum_def]
    exact (sum_sum_filter_eq_sum_card_nsmul (range n) univ ν fun i k ↦ (i : ℕ) < k).trans
      (by simp only [h₁])
  have e₂ : ∑ k ∈ range n, prefixSum (k + 1) ν = ∑ i : Fin n, (n - (i : ℕ)) • ν i := by
    simp only [prefixSum_def]
    exact (sum_sum_filter_eq_sum_card_nsmul (range n) univ ν fun i k ↦ (i : ℕ) < k + 1).trans
      (by simp only [h₂])
  rw [sum_add_distrib, e₁, e₂, twoRhoPairing_eq_sum_zsmul, smul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← natCast_zsmul, ← natCast_zsmul, ← natCast_zsmul, ← add_smul, ← add_smul]
  congr 1
  have := i.isLt
  omega

/-- Adding a constant to every coordinate does not change `⟨2ρ, ν⟩`. -/
@[simp]
theorem twoRhoPairing_add_const (ν : Fin n → M) (c : M) :
    twoRhoPairing (fun i ↦ ν i + c) = twoRhoPairing ν := by
  simp only [twoRhoPairing_def, add_sub_add_right_eq_sub]

/-- A constant vector has `⟨2ρ, ν⟩ = 0`: central cocharacters pair trivially with every root. -/
@[simp]
theorem twoRhoPairing_const (c : M) : twoRhoPairing (fun _ : Fin n ↦ c) = 0 := by
  simp [twoRhoPairing_def]

/-- **Vectors with two values.** The vector with entries `x` on `J` and `y` outside `J` pairs with
`2ρ` to `x - y` times twice the number of pairs `i < j` with `i ∈ J` and `j ∉ J`, less the number of
all pairs of an element of `J` and one outside `J`. The pairs `i < j` correspond to the free entries
of a matrix in reduced echelon form with the set `J` of pivot columns. -/
theorem twoRhoPairing_ite_mem (J : Finset (Fin n)) (x y : M) :
    twoRhoPairing (fun i ↦ if i ∈ J then x else y) =
      (2 * (#{z : Fin n × Fin n | z.1 ∈ J ∧ z.2 ∉ J ∧ z.1 < z.2} : ℤ) - #J * #Jᶜ) • (x - y) := by
  -- The pairs `(i, j) ∈ J × Jᶜ` with `i < j` contribute `x - y`, those with `j < i` its negative.
  have h₁ : twoRhoPairing (fun i ↦ if i ∈ J then x else y) =
      ((#{z : Fin n × Fin n | z.1 ∈ J ∧ z.2 ∉ J ∧ z.1 < z.2} : ℤ) -
        #{z : Fin n × Fin n | z.1 ∉ J ∧ z.2 ∈ J ∧ z.1 < z.2}) • (x - y) := by
    simp only [twoRhoPairing_def, card_filter, Nat.cast_sum, ← univ_product_univ, sum_product,
      ← sum_sub_distrib, sum_smul, ← Finset.filter_lt_eq_Ioi, sum_filter]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp_all
  have h₂ : #{z : Fin n × Fin n | z.1 ∈ J ∧ z.2 ∉ J ∧ z.1 < z.2} +
      #{z : Fin n × Fin n | z.1 ∉ J ∧ z.2 ∈ J ∧ z.1 < z.2} = #J * #Jᶜ := by
    rw [← card_product, ← card_filter_add_card_filter_not (s := J ×ˢ Jᶜ) fun z ↦ z.1 < z.2]
    congr 1
    · congr 1
      ext z
      simp [and_assoc]
    · refine card_equiv (Equiv.prodComm _ _) fun z ↦ ?_
      have : z.1 ∉ J → z.2 ∈ J → z.1 ≠ z.2 := fun h h' e ↦ h (e ▸ h')
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mem_filter, mem_product,
        mem_compl, not_lt]
      grind
  rw [h₁, ← Nat.cast_mul, ← h₂]
  congr 1
  push_cast
  ring

/-- If the entries `x` of a vector with values `x` and `y` come before the entries `y`, then its
pairing with `2ρ` is `x - y` times the number of pairs of an entry `x` and an entry `y`. -/
theorem twoRhoPairing_ite_mem_of_forall_lt {J : Finset (Fin n)} (hJ : ∀ i ∈ J, ∀ j ∉ J, i < j)
    (x y : M) :
    twoRhoPairing (fun i ↦ if i ∈ J then x else y) = (#J * #Jᶜ) • (x - y) := by
  have h : ({z : Fin n × Fin n | z.1 ∈ J ∧ z.2 ∉ J ∧ z.1 < z.2} : Finset (Fin n × Fin n)) =
      J ×ˢ Jᶜ := by
    ext z
    simpa [and_assoc] using fun h h' ↦ hJ _ h _ h'
  rw [twoRhoPairing_ite_mem, h, card_product, ← natCast_zsmul]
  congr 1
  push_cast
  ring

/-- **Minuscule vectors.** The vector with `a` leading entries `m` and the remaining entries `0`
has `⟨2ρ, ν⟩ = a (n - a) m`. For `n = 2a` and `m = 1` this is `a²`, the dimension of a Shimura
variety of a unitary group of signature `(a, a)` at one infinite place. -/
theorem twoRhoPairing_ite_lt (a : ℕ) (m : M) :
    twoRhoPairing (fun i : Fin n ↦ if (i : ℕ) < a then m else 0) = (a * (n - a)) • m := by
  rcases le_or_gt a n with ha | ha
  swap
  · -- for `n < a` the vector is constant
    simp [show ∀ i : Fin n, (i : ℕ) < a from fun i ↦ i.isLt.trans ha, Nat.sub_eq_zero_of_le ha.le]
  have h := twoRhoPairing_ite_mem_of_forall_lt (J := {i : Fin n | (i : ℕ) < a})
    (by simp only [mem_filter_univ]; omega) m 0
  simpa only [mem_filter_univ, sub_zero, card_compl, Fintype.card_fin, Fin.card_filter_val_lt,
    min_eq_right ha] using h

/-- **Antitone vectors with values in `{m, m + 1}`** pair with `2ρ` to the number of entries `m`
times the number of entries `m + 1`. -/
theorem twoRhoPairing_eq_card_mul_card_compl {μ : Fin n → ℤ} (hμ : Antitone μ) {m : ℤ}
    (hm : ∀ i, μ i = m ∨ μ i = m + 1) :
    twoRhoPairing μ = #{i | μ i = m} * #({i | μ i = m} : Finset (Fin n))ᶜ := by
  let J : Finset (Fin n) := {i | μ i = m}
  have hJ : ∀ i ∈ Jᶜ, ∀ j ∉ Jᶜ, i < j := fun i hi j hj ↦ by
    by_contra! h
    have := hμ h
    have := hm i
    simp only [J, mem_compl, mem_filter_univ, not_not] at hi hj
    omega
  have h : μ = fun i ↦ if i ∈ Jᶜ then m + 1 else m := by
    ext i
    have := hm i
    simp only [J, mem_compl, mem_filter_univ]
    split_ifs <;> omega
  conv_lhs => rw [h]
  rw [twoRhoPairing_ite_mem_of_forall_lt hJ, compl_compl, add_sub_cancel_left, nsmul_one, mul_comm,
    Nat.cast_mul]

end Pairing

/-! ### Monotonicity of `⟨2ρ, ·⟩` along dominance -/

section Monotone

variable [AddCommGroup M] {a g : Fin n → M}

/-- **`⟨2ρ, ·⟩` is monotone for dominance.** If `a ≼ g`, that is `TauCeti.Dominates a g`: equal
totals and leading partial sums of `a` at most those of `g`, then `⟨2ρ, a⟩ ≤ ⟨2ρ, g⟩`. -/
theorem Dominates.twoRhoPairing_le [Preorder M] [IsOrderedAddMonoid M] (h : Dominates a g) :
    twoRhoPairing a ≤ twoRhoPairing g := by
  obtain ⟨htot, h'⟩ := dominates_iff_forall_prefixSum_le.mp h
  have key := twoRhoPairing_add_nsmul_sum a
  rw [← htot] at key
  rw [← add_le_add_iff_right (n • ∑ i, g i), key, twoRhoPairing_add_nsmul_sum g]
  exact sum_le_sum fun k _ ↦ add_le_add (h' k) (h' (k + 1))

variable [PartialOrder M] [IsOrderedAddMonoid M]

/-- **`⟨2ρ, ·⟩` is strictly monotone for dominance.** If `a ≼ g` (`TauCeti.Dominates a g`) and
`a ≠ g`, then `⟨2ρ, a⟩ < ⟨2ρ, g⟩`. -/
theorem Dominates.twoRhoPairing_lt (h : Dominates a g) (hne : a ≠ g) :
    twoRhoPairing a < twoRhoPairing g := by
  obtain ⟨htot, h'⟩ := dominates_iff_forall_prefixSum_le.mp h
  -- some prefix sum differs, necessarily one of length `k < n`, since longer ones are totals
  obtain ⟨k, hk⟩ : ∃ k, prefixSum k a ≠ prefixSum k g := by
    by_contra! hall
    exact hne (eq_of_forall_prefixSum_eq hall)
  have hkn : k < n := by
    by_contra! hkn
    exact hk (by rw [prefixSum_of_le hkn, prefixSum_of_le hkn, htot])
  have key := twoRhoPairing_add_nsmul_sum a
  rw [← htot] at key
  rw [← add_lt_add_iff_right (n • ∑ i, g i), key, twoRhoPairing_add_nsmul_sum g]
  exact sum_lt_sum (fun k _ ↦ add_le_add (h' k) (h' (k + 1)))
    ⟨k, mem_range.mpr hkn, add_lt_add_of_lt_of_le ((h' k).lt_of_ne hk) (h' (k + 1))⟩

/-- If `a ≼ g` (`TauCeti.Dominates a g`), then `⟨2ρ, a⟩ = ⟨2ρ, g⟩` only for `a = g`. -/
theorem Dominates.twoRhoPairing_eq_iff (h : Dominates a g) :
    twoRhoPairing a = twoRhoPairing g ↔ a = g :=
  ⟨fun heq ↦ by_contra fun hne ↦ (h.twoRhoPairing_lt hne).ne heq, fun h ↦ h ▸ rfl⟩

/-- **Families of dominances.** If `ν w ≼ μ w` (`TauCeti.Dominates (ν w) (μ w)`) for every `w` in a
finite type, then `∑_w ⟨2ρ, ν w⟩ = ∑_w ⟨2ρ, μ w⟩` only for `ν = μ`. Since each term is at most the
corresponding one (`TauCeti.Dominates.twoRhoPairing_le`), the family `μ` is then the only one on
which the sum attains its maximum. -/
theorem sum_twoRhoPairing_eq_sum_twoRhoPairing_iff {W : Type*} [Fintype W]
    {ν μ : W → Fin n → M} (h : ∀ w, Dominates (ν w) (μ w)) :
    ∑ w, twoRhoPairing (ν w) = ∑ w, twoRhoPairing (μ w) ↔ ν = μ := by
  rw [sum_eq_sum_iff_of_le fun w _ ↦ (h w).twoRhoPairing_le, funext_iff]
  exact forall_congr' fun w ↦ by rw [(h w).twoRhoPairing_eq_iff, imp_iff_right (mem_univ w)]

end Monotone

/-! ### Reversal with a change of sign -/

section Reversal

variable [AddCommGroup M] [LE M] [AddRightMono M] {a g : Fin n → M}

/-- **Reversal with a change of sign preserves dominance.** If `a` dominates `g`, then the vector
`i ↦ -a (n - 1 - i)` dominates `i ↦ -g (n - 1 - i)`. The leading partial sum of length `k` of
`i ↦ -x (n - 1 - i)` is the partial sum of length `n - k` of `x` minus the total of `x`. -/
theorem Dominates.neg_comp_rev (h : Dominates a g) :
    Dominates (fun i : Fin n ↦ -a i.rev) (fun i : Fin n ↦ -g i.rev) := by
  have tot (x : Fin n → M) : ∑ i : Fin n, -x i.rev = -∑ i, x i := by
    simpa using Equiv.sum_comp Fin.revPerm x
  obtain ⟨htot, hle⟩ := dominates_iff_forall_prefixSum_le.mp h
  refine dominates_iff_forall_prefixSum_le.mpr ⟨?_, fun k ↦ ?_⟩
  · exact (tot g).trans ((congrArg Neg.neg htot).trans (tot a).symm)
  · rw [prefixSum_neg_comp_rev, prefixSum_neg_comp_rev, htot]
    exact sub_le_sub_right (hle _) _

/-- Reversal with a change of sign is an involution that preserves and reflects dominance:
`a` dominates `g` exactly when `i ↦ -a (n - 1 - i)` dominates `i ↦ -g (n - 1 - i)`. -/
theorem dominates_neg_comp_rev_iff :
    Dominates (fun i : Fin n ↦ -a i.rev) (fun i : Fin n ↦ -g i.rev) ↔ Dominates a g :=
  ⟨fun h ↦ by simpa only [neg_neg, Fin.rev_rev] using h.neg_comp_rev, Dominates.neg_comp_rev⟩

end Reversal

end TauCeti
