/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import TauCeti.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.BigOperators.GroupWithZero.Finset
import TauCeti.Data.Fin.PartialProd
import TauCeti.Data.Fin.PrefixCount
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.Data.Fin.SuccAbove

/-!
# Sums and products over `Fin n`

A finite power sum splits into its constant term and its tail multiplied by the variable
(`Fin.sum_univ_mul_pow_succ`).

Successive differences along a finite sequence sum to the difference of its endpoints,
including the empty edge sequence. Reversing every difference reverses the endpoint difference.
The differences below an index `j` sum to the difference between `j` and `0`
(`Fin.sum_filter_castSucc_lt_succ_sub_castSucc`).
When `b ≤ a`, a product (sum) over the steps `k.castSucc → k.succ` from `a` to `b` is empty
(`Fin.prod_filter_le_castSucc_and_succ_le_eq_one_of_le`, additively
`Fin.sum_filter_le_castSucc_and_succ_le_eq_zero_of_le`).
Sums over consecutive natural intervals along nondecreasing boundaries concatenate into
the sum over the interval between the first and last boundaries (`Fin.sum_univ_sum_Ico`).
Around a cycle, where the successor of the last index is the first one, the increments
`f (finRotate n i) - f i` sum to zero (`Fin.sum_univ_finRotate_sub`, multiplicatively
`Fin.prod_univ_finRotate_div`).
Counting the indices of `Fin n` whose values satisfy a predicate is counting in
`Finset.range n` (`Fin.card_filter_univ_eq_card_filter_range`).
Read backwards, a sum over `Fin (n + 1)` is the sum over `Finset.range (n + 1)` of the values at
`n - i` (`Fin.sum_univ_eq_sum_range_sub`, multiplicatively `Fin.prod_univ_eq_prod_range_sub`).
The alternating sum over the faces of a simplex of the products of values on its front and back
faces splits as in the Leibniz rule for cup products (`Fin.sum_neg_one_pow_zsmul_mul_succAbove`).
Summing a tuple on `Fin (k + 1)` with one index left out, over all choices of the omitted
index, counts every entry `k` times (`Fin.sum_sum_succAbove`, multiplicatively
`Fin.prod_prod_succAbove`).
A product over the increasing pairs `i < j` of `Fin n` of a function of the underlying natural
numbers is a product over `i ∈ range n` and `j ∈ Ico (i + 1) n`
(`Fin.prod_prod_Ioi_eq_prod_range_prod_Ico`, additively `Fin.sum_sum_Ioi_eq_sum_range_sum_Ico`).
The sum `∑ₗ D l ∏_{l' ≠ l} A l'`, which replaces one entry of a product at a time, splits off its
first index (`Fin.sum_mul_prod_erase_succ`).
A product over `Fin (n + 2)` splits off its first two, its last two, or its first and last indices
(`Fin.prod_univ_succ_succ`, `Fin.prod_univ_castSucc_castSucc`, `Fin.prod_univ_castSucc_succ`).
The equivalence omitting the last index also reindexes sums by the preceding indices, and a
filtered product over `Fin (n + 1)` splits off its first index; when two such products agree and
so do their first factors, the products over the remaining indices agree. In particular a
product over the indices below `k.succ` splits off its first index (`Fin.prod_Iio_succ`).
A product over the indices `l` with `p l` and `l < j + 1` splits off its factor at `j` when `p j`
holds (`Fin.prod_filter_and_val_lt_add_one`, additively `Fin.sum_filter_and_val_lt_add_one`).
A partial product `∏_{l < j} f l` over `Fin n` gains the factor `f j` at the next step
(`Fin.prod_filter_val_lt_succ`, additively `Fin.sum_filter_val_lt_succ`).
In particular a product over `Fin (n + 1)` is the product over the indices below `n` times the last
factor (`Fin.prod_univ_eq_prod_filter_val_lt_mul_last`, additively
`Fin.sum_univ_eq_sum_filter_val_lt_add_last`).
A product over `Fin i` through `Fin.castLE` is the product over the indices below `i : Fin n`
(`Fin.prod_castLE_eq_prod_Iio`, additively `Fin.sum_castLE_eq_sum_Iio`).

A product (or sum) over all subsets `s : Finset (Fin n)` splits into `∅` and nonempty subsets
grouped by their maximum element `j : Fin n` (`Fin.prod_univ_finset_eq_mul_prod_insert_max`,
`Fin.sum_univ_finset_eq_add_sum_insert_max`). Inserting a maximum cut `j : Fin n` above
`t : Finset (Fin j.val)` preserves the first `t.card + 1` cut-set block sizes and appends a last
block of size `n - j.val`, splitting the product (or sum) of any function of block sizes
(`Fin.prod_card_filter_castSucc_lt_insert_max`, `Fin.sum_card_filter_castSucc_lt_insert_max`).

Along a divisibility chain `d₀ ∣ d₁ ∣ ⋯`, the product of the first `k` entries divides the
product of the entries at any `k` distinct positions. This is what makes the leading `k × k`
minors of a diagonal matrix with chained entries the smallest ones in divisibility.

A tuple is determined by its leading partial sums `∑_{j < k} a j`. In a canonically ordered
monoid each leading partial sum is at most the total. These are the facts about the dominance order
of exponent vectors (compare leading partial sums) that triangular expansions in Hecke rings use.

In a commutative monoid with zero and cancellation by nonzero factors, a tuple of nonzero
entries is determined by its leading partial products (`Fin.eq_of_forall_prod_castLE_eq₀`).
In a commutative group with zero, the product of the first `m` quotients `f (j + 1) / f j`
is `f m / f 0` if `f` does not vanish from `0` through `m` (`Fin.prod_castLE_div₀`).
These identities are used to recover and prescribe parameters of bidiagonal products.

A product over the pairs `Fin 2 → α` is the double product over their two entries, a product over
the triples `Fin 3 → α` is the triple product over their three entries, and a product over the
quadruples `Fin 4 → α` is the fourfold product over their four entries. More generally, a product
over the tuples on `Fin (n + 1)` splits off their first entry (`Fintype.prod_piFinSucc`), or
the entry at any position `i`
(`Fintype.prod_piFinSuccAbove`, adapted and generalized from
https://github.com/TauCetiProject/TauCeti/pull/51071 by @AprilCrystal). A product
(or sum) over `Fin R × Fin S` with reversed second coordinate `S - 1 - j` reindexes as a double
product (or sum) over `Finset.range R` and `Finset.range S` (`Fintype.prod_fin_prod_rev`,
`Fintype.sum_fin_prod_rev`). A double sum over pairs of paths `Fin (i + 1) → X` and
`Fin (j + 1) → X` meeting at an endpoint is a sum over the paths of length `i + j`
(`Fin.sum_sum_ite_apply_last_eq_apply_zero`). A sum over the pairs `(a, b)` with `P a` and a fixed
second entry `b` is the sum over the `a` with `P a`. Appending zero columns to the rows of a
nonempty family leaves the sum of the products of its columns unchanged
(`Fin.sum_prod_append_zero`).

Deleting the entry at position `p` of a tuple leaves its partial products up to `p` unchanged
(`Fin.partialProd_removeNth_of_le`); in a group, the later partial products of the shortened tuple
are those of the original one with the factor at `p` cancelled
(`Fin.partialProd_removeNth_of_ge`).

A strictly increasing list `a` on `Fin (n + 1)` in an additive group with a preorder (no
compatibility between the two is needed) telescopes (`StrictMono.eq_add_sum_ite_sub`): `a k` is
`a 0` plus the gaps below `a k`, and a finset sum of values in the list is the cardinality times
`a 0` plus, for each gap, the number of elements above its lower threshold times the gap
(`StrictMono.sum_eq_card_nsmul_add_sum_card_filter_nsmul_sub`).

Mathlib's `finSigmaFinEquiv` places the pair `⟨i, k⟩`, `k < m i`, at `∑_{i' < i} m i' + k`
(`val_finSigmaFinEquiv_eq_sum_filter`), so pairs with an earlier first entry come earlier
(`finSigmaFinEquiv_lt_of_fst_lt`). For `k + l` blocks the first `k` blocks and the last `l` blocks
are placed as for `k` and for `l` blocks alone (`finSigmaFinEquiv_castAdd`,
`finSigmaFinEquiv_natAdd`). Read as the positions of `r` consecutive blocks of lengths
`m i`, the cyclic successor `finRotate` moves inside a block to the next position of that block
(`Fin.finRotate_finSigmaFinEquiv_of_lt`), and from the last position of a block to the first
position of the cyclically next block, when that block is nonempty
(`Fin.finRotate_finSigmaFinEquiv_of_eq`). The list of values of a function on `Fin (∑ i, m i)`
is the concatenation of the lists of its values on the blocks (`List.ofFn_sum`), as `List.ofFn_mul`
says for blocks of equal length.
For a multi-index `α : Fin n → ℕ`, the blocks of lengths `αᵢ` give the word
`TauCeti.multiIndexWord α` listing each index `i` exactly `αᵢ` times, in increasing order
(`TauCeti.card_filter_multiIndexWord_eq`); a product over its letters is the monomial
`∏ᵢ gᵢ ^ αᵢ` (`TauCeti.prod_multiIndexWord`), and a sum over its letters is `∑ᵢ αᵢ • gᵢ`
(`TauCeti.sum_multiIndexWord`).
Conversely, a word `r : Fin k → Fin n` has the multi-index `TauCeti.wordMultiIndex r` counting
the occurrences of each index; it has order `k` (`TauCeti.wordMultiIndex_mem_piAntidiag`), and
`r` is a permutation of the ordered word of its multi-index
(`TauCeti.ofFn_perm_ofFn_multiIndexWord`).

The tuples `ω : ∀ i : Fin (n + 1), α i` with `P ω` are counted by their first entry
(`Fin.card_filter_eq_sum_card_filter_cons`).
-/

public section

namespace Fin

/-- A sum over a closed initial interval in `Fin n` is a sum over a natural range. -/
theorem sum_Iic_eq_sum_range {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : ℕ → M) (k : Fin n) :
    ∑ j ∈ Finset.Iic k, f j = ∑ j ∈ Finset.range (k + 1), f j := by
  rw [Nat.range_succ_eq_Iic, ← Fin.map_valEmbedding_Iic, Finset.sum_map]
  rfl

/-- Split a finite power sum into its constant term and its tail multiplied by `x`. -/
theorem sum_univ_mul_pow_succ {R : Type*} [Semiring R] {n : ℕ}
    (a : Fin (n + 1) → R) (x : R) :
    ∑ i, a i * x ^ (i : ℕ) = a 0 + (∑ i : Fin n, a i.succ * x ^ (i : ℕ)) * x := by
  rw [sum_univ_succ, Finset.sum_mul]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_assoc]

/-- A product over the increasing pairs `i < j` of `Fin n` of a function of the underlying natural
numbers, as a product over `i ∈ range n` and `j ∈ Ico (i + 1) n`. -/
@[to_additive /-- A sum over the increasing pairs `i < j` of `Fin n` of a function of the
underlying natural numbers, as a sum over `i ∈ range n` and `j ∈ Ico (i + 1) n`. -/]
theorem prod_prod_Ioi_eq_prod_range_prod_Ico {M : Type*} [CommMonoid M] (n : ℕ)
    (f : ℕ → ℕ → M) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, f i j := by
  rw [← Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ Finset.Ico (i + 1) n, f i j)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.Ico_add_one_left_eq_Ioo, ← Fin.map_valEmbedding_Ioi, Finset.prod_map]
  simp only [Fin.valEmbedding_apply]

/-- Reindex the product omitting an index by the order-preserving map `Fin.succAbove`. -/
@[to_additive /-- Reindex the sum omitting an index by the order-preserving map
`Fin.succAbove`. -/]
theorem prod_univ_succAbove_eq_erase {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → M) (j : Fin (n + 1)) :
    (∏ i : Fin n, f (j.succAbove i)) = ∏ i ∈ Finset.univ.erase j, f i := by
  classical
  simp only [univ_succAbove n j, Finset.erase_cons, Finset.prod_map, coe_succAboveEmb]

/-- A product over `Fin (n + 2)` splits off its first two indices. -/
@[to_additive /-- A sum over `Fin (n + 2)` splits off its first two indices. -/]
theorem prod_univ_succ_succ {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 2) → M) :
    ∏ i, f i = f 0 * f 1 * ∏ i : Fin n, f i.succ.succ := by
  rw [prod_univ_succ, prod_univ_succ, succ_zero_eq_one, mul_assoc]

/-- A product over `Fin (n + 2)` splits off its last two indices. -/
@[to_additive /-- A sum over `Fin (n + 2)` splits off its last two indices. -/]
theorem prod_univ_castSucc_castSucc {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 2) → M) :
    ∏ i, f i = (∏ i : Fin n, f i.castSucc.castSucc) * f (last n).castSucc * f (last (n + 1)) := by
  rw [prod_univ_castSucc, prod_univ_castSucc]

/-- A product over `Fin (n + 2)` splits off its first and last indices. -/
@[to_additive /-- A sum over `Fin (n + 2)` splits off its first and last indices. -/]
theorem prod_univ_castSucc_succ {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 2) → M) :
    ∏ i, f i = f 0 * (∏ i : Fin n, f i.castSucc.succ) * f (last (n + 1)) := by
  rw [prod_univ_succ, prod_univ_castSucc, succ_last, mul_assoc]

/-- Splitting off the first index in `∑ₗ D l ∏_{l' ≠ l} A l'`, the sum over `l` of the product of
`A` with its entry at `l` replaced by `D l`. -/
theorem sum_mul_prod_erase_succ {R : Type*} [CommSemiring R] {n : ℕ} (A D : Fin (n + 1) → R) :
    ∑ l, D l * ∏ l' ∈ Finset.univ.erase l, A l' =
      A 0 * ∑ m : Fin n, D m.succ * ∏ m' ∈ Finset.univ.erase m, A m'.succ +
        D 0 * ∏ m : Fin n, A m.succ := by
  -- `D l ∏_{l' ≠ l} A l'` is the product of `A` with its value at `l` replaced by `D l`.
  have hupd {n : ℕ} (A D : Fin n → R) (l : Fin n) :
      D l * ∏ l' ∈ Finset.univ.erase l, A l' = ∏ l', Function.update A l (D l) l' := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ l), Finset.sdiff_singleton_eq_erase]
  have h0 : ∏ l', Function.update A 0 (D 0) l' = D 0 * ∏ m : Fin n, A m.succ := by
    rw [prod_univ_succ, Function.update_self]
    exact congrArg (D 0 * ·)
      (Finset.prod_congr rfl fun m _ ↦ Function.update_of_ne (succ_ne_zero m) _ _)
  have hs (m : Fin n) : ∏ l', Function.update A m.succ (D m.succ) l' =
      A 0 * ∏ m', Function.update (fun m' ↦ A m'.succ) m (D m.succ) m' := by
    rw [prod_univ_succ, Function.update_of_ne (succ_ne_zero m).symm]
    exact congrArg (A 0 * ·) (Finset.prod_congr rfl fun m' _ ↦
      congrFun (Function.update_comp_eq_of_injective A (succ_injective n) m (D m.succ)) m')
  calc ∑ l, D l * ∏ l' ∈ Finset.univ.erase l, A l'
      = ∑ l, ∏ l', Function.update A l (D l) l' :=
        Finset.sum_congr rfl fun l _ ↦ hupd A D l
    _ = D 0 * ∏ m : Fin n, A m.succ +
          ∑ m : Fin n, A 0 * ∏ m', Function.update (fun m' ↦ A m'.succ) m (D m.succ) m' := by
        rw [sum_univ_succ, h0, Finset.sum_congr rfl fun m _ ↦ hs m]
    _ = _ := by
        rw [add_comm, ← Finset.mul_sum]
        refine congrArg (· + _) (congrArg (A 0 * ·) (Finset.sum_congr rfl fun m _ ↦ ?_))
        exact (hupd (fun m' ↦ A m'.succ) (fun m ↦ D m.succ) m).symm

/-- Sums over consecutive intervals along nondecreasing natural boundaries concatenate. -/
theorem sum_univ_sum_Ico {M : Type*} [AddCommMonoid M] {τ : ℕ → ℕ}
    (hτ : Monotone τ) (g : ℕ → M) (N : ℕ) :
    (∑ i : Fin N, ∑ j ∈ Finset.Ico (τ i.val) (τ (i.val + 1)), g j) =
      ∑ j ∈ Finset.Ico (τ 0) (τ N), g j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_univ_castSucc]
    simp only [val_castSucc, val_last, ih]
    exact Finset.sum_Ico_consecutive g (hτ (Nat.zero_le N)) (hτ N.le_succ)

/-- Successive differences telescope to the endpoint difference. -/
theorem sum_univ_succ_sub_castSucc {G : Type*} [AddCommGroup G] {n : ℕ}
    (f : Fin (n + 1) → G) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (last n) - f 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have hIic : Finset.Iic (last n) = Finset.univ := Finset.Iic_top
    simpa only [hIic, succ_last] using sum_Iic_sub (last n) f

/-- The successive differences below the index `j` telescope to the difference of `f`
between `j` and `0`. -/
theorem sum_filter_castSucc_lt_succ_sub_castSucc {G : Type*} [AddCommGroup G] {n : ℕ}
    (f : Fin (n + 1) → G) (j : Fin (n + 1)) :
    ∑ i : Fin n with i.castSucc < j, (f i.succ - f i.castSucc) = f j - f 0 := by
  refine cases ?_ (fun k ↦ ?_) j
  · simp
  · simpa only [castSucc_lt_succ_iff, ← Finset.filter_ge_eq_Iic] using sum_Iic_sub k f

open Finset in
/-- When `b ≤ a`, no `k : Fin n` has `a ≤ k.castSucc` and `k.succ ≤ b`, so a product over such
`k` (the steps `k.castSucc → k.succ` from `a` to `b`) is `1`. -/
@[to_additive /-- When `b ≤ a`, no `k : Fin n` has `a ≤ k.castSucc` and `k.succ ≤ b`, so a sum
over such `k` (the steps `k.castSucc → k.succ` from `a` to `b`) is `0`. -/]
theorem prod_filter_le_castSucc_and_succ_le_eq_one_of_le {M : Type*} [CommMonoid M] {n : ℕ}
    {a b : Fin (n + 1)} (hba : b ≤ a) (g : Fin n → M) :
    ∏ k : Fin n with a ≤ k.castSucc ∧ k.succ ≤ b, g k = 1 :=
  prod_eq_one fun _ hk ↦
    have hk := (mem_filter.mp hk).2
    (castSucc_lt_succ.not_ge (hk.2.trans (hba.trans hk.1))).elim

/-- Reversed successive differences telescope to the reversed endpoint difference. -/
theorem sum_univ_castSucc_sub_succ {G : Type*} [AddCommGroup G] {n : ℕ}
    (f : Fin (n + 1) → G) :
    ∑ i : Fin n, (f i.castSucc - f i.succ) = f 0 - f (last n) := by
  simpa only [neg_sub_neg] using sum_univ_succ_sub_castSucc (fun i ↦ -f i)

/-- The ratios `f (finRotate n i) / f i` around a cycle multiply to one. -/
@[to_additive /-- The increments `f (finRotate n i) - f i` around a cycle sum to zero. -/]
theorem prod_univ_finRotate_div {G : Type*} [CommGroup G] {n : ℕ} (f : Fin n → G) :
    ∏ i, f (finRotate n i) / f i = 1 := by
  rw [Finset.prod_div_distrib, Equiv.prod_comp, div_self']

/-- A product over `Fin (n + 1)` read backwards, as a product over `Finset.range (n + 1)` of the
values at `n - i`. -/
@[to_additive /-- A sum over `Fin (n + 1)` read backwards, as a sum over `Finset.range (n + 1)` of
the values at `n - i`. -/]
theorem prod_univ_eq_prod_range_sub {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    ∏ i, f i = ∏ i ∈ Finset.range (n + 1), f ⟨n - i, Nat.lt_succ_of_le (Nat.sub_le n i)⟩ := by
  rw [← prod_univ_eq_prod_range (fun i ↦ f ⟨n - i, Nat.lt_succ_of_le (Nat.sub_le n i)⟩),
    ← Equiv.prod_comp revPerm f]
  refine Fintype.prod_congr _ _ fun i ↦ congrArg f (Fin.ext ?_)
  simp only [revPerm_apply, val_rev]
  omega

/-- A sum of piece-indexed endpoint differences splits into the outer endpoint difference plus the
sum of interior jumps between consecutive pieces. -/
theorem sum_univ_sub_eq_boundary_add_sum_jump {G : Type*} [AddCommGroup G] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 2) → G) :
    ∑ i : Fin (n + 1), (f i i.succ - f i i.castSucc) =
      f (last n) (last (n + 1)) - f 0 0 +
        ∑ j : Fin n, (f j.castSucc j.succ.castSucc - f j.succ j.succ.castSucc) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_univ_castSucc, sum_univ_succ]
  simp only [succ_castSucc, succ_last, castSucc_zero]
  rw [add_comm (f 0 0), add_sub_add_comm, add_comm]

/-- The **Leibniz rule for front and back faces**. Let `α` and `β` assign values in a ring to the
maps of vertices `Fin (p + 1) → Fin (p + q + 2)` and `Fin (q + 1) → Fin (p + q + 2)`. The
alternating sum over the faces `j` of the products of `α` on the front `p`-face and `β` on the back
`q`-face of `j` is the alternating sum of the faces of `α` on the front `(p + 1)`-face times `β` on
the back `q`-face, plus `(-1) ^ p` times `α` on the front `p`-face times the alternating sum of the
faces of `β` on the back `(q + 1)`-face. The faces `j ≤ p` give the first sum, the faces `j ≥ p + 1`
the second, and the last face in the first sum cancels the first face in the second. This is the
combinatorial core of the Leibniz rule for cup products of simplicial cochains. -/
theorem sum_neg_one_pow_zsmul_mul_succAbove {A : Type*} [Ring A] {p q : ℕ}
    (α : (Fin (p + 1) → Fin (p + q + 2)) → A) (β : (Fin (q + 1) → Fin (p + q + 2)) → A) :
    ∑ j : Fin (p + q + 2), (-1 : ℤ) ^ (j : ℕ) •
        (α (j.succAbove ∘ castLE (by omega)) *
          β (j.succAbove ∘ fun i ↦ Fin.cast (by omega) (natAdd p i))) =
      (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • α (castLE (by omega) ∘ i.succAbove)) *
          β (fun i ↦ Fin.cast (by omega) (natAdd (p + 1) i)) +
        (-1 : ℤ) ^ p • (α (castLE (by omega)) *
          ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
            β ((fun i ↦ Fin.cast (by omega) (natAdd p i)) ∘ i.succAbove)) := by
  have hα {σ σ' : Fin (p + 1) → Fin (p + q + 2)} (h : ∀ i, (σ i : ℕ) = σ' i) : α σ = α σ' :=
    congrArg α (funext fun i ↦ Fin.ext (h i))
  have hβ {σ σ' : Fin (q + 1) → Fin (p + q + 2)} (h : ∀ i, (σ i : ℕ) = σ' i) : β σ = β σ' :=
    congrArg β (funext fun i ↦ Fin.ext (h i))
  rw [← sum_congr' _ (show p + 1 + (q + 1) = p + q + 2 by omega), sum_univ_add,
    sum_univ_castSucc (n := p + 1), sum_univ_succ (n := q + 1)]
  simp only [add_mul, mul_add, smul_add, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  have key {P₁ P₂ Q₁ Q₂ S T : A} (h₁ : P₁ = Q₁) (h₂ : P₂ = Q₂) (h : S + T = 0) :
      P₁ + P₂ = Q₁ + S + (T + Q₂) := by
    rw [h₁, h₂, add_assoc Q₁, ← add_assoc S, h, zero_add]
  refine key (Finset.sum_congr rfl fun x _ ↦ ?_) (Finset.sum_congr rfl fun x _ ↦ ?_) ?_
  · rw [smul_mul_assoc]
    congr 2
    · exact hα fun i ↦ by grind [val_succAbove]
    · exact hβ fun i ↦ by grind [val_succAbove]
  · rw [mul_smul_comm, smul_smul, ← pow_add]
    congr 2
    · simp only [val_cast, val_natAdd, val_succ]
      omega
    · exact hα fun i ↦ by grind [val_succAbove]
    · exact hβ fun i ↦ by grind [val_succAbove]
  · simp only [val_last, val_zero, pow_zero, one_smul, pow_succ, mul_neg_one, neg_smul, neg_mul,
      smul_mul_assoc, neg_add_eq_zero]
    congr 2
    · exact hα fun i ↦ by grind [val_succAbove]
    · exact hβ fun i ↦ by grind [val_succAbove]

/-- Multiplying the products of a tuple on `Fin (k + 1)` with one index left out, over all `k + 1`
choices of the omitted index, takes every entry `k` times. -/
@[to_additive /-- Summing a tuple on `Fin (k + 1)` with one index left out, over all `k + 1`
choices of the omitted index, counts every entry `k` times. -/]
theorem prod_prod_succAbove {M : Type*} [CommMonoid M] {k : ℕ} (f : Fin (k + 1) → M) :
    ∏ j : Fin (k + 1), ∏ i : Fin k, f (j.succAbove i) = (∏ i, f i) ^ k := by
  classical
  have h (j : Fin (k + 1)) :
      ∏ i : Fin k, f (j.succAbove i) = ∏ l ∈ Finset.univ.filter (· ≠ j), f l := by
    rw [Finset.filter_ne', ← Finset.prod_image fun _ _ _ _ h ↦ succAbove_right_injective h,
      image_succAbove_univ, Finset.compl_eq_univ_sdiff, Finset.sdiff_singleton_eq_erase]
  -- Exchanging the two products, each entry `f l` occurs once for every index `j ≠ l`.
  simp_rw [h, Finset.prod_filter]
  rw [Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [← Finset.prod_filter, Finset.prod_const]
  simp [Finset.filter_ne]

-- Adapted from [AINTLIB](https://github.com/CBirkbeck/AINTLIB) (Chris Birkbeck), Apache-2.0, at
-- commit `2baa76f742bdb4fb8ee323fabba41203bd390e08`,
-- `LeanModularForms/HeckeRIngs/GLn/DiagonalCosets.lean`, where it is a step in the uniqueness of
-- the Smith normal form; generalized here from `ℤ` to any commutative monoid.
/-- **The leading entries of a divisibility chain divide any equally many entries.** Along a
chain `d₀ ∣ d₁ ∣ ⋯`, the product of the first `k` entries divides the product of the entries
at any `k` distinct positions. -/
theorem prod_castLE_dvd_prod_of_injective {M : Type*} [CommMonoid M] {n : ℕ} {d : Fin n → M}
    (hd : ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) {k : ℕ} (hk : k ≤ n) {f : Fin k → Fin n}
    (hf : Function.Injective f) :
    ∏ j : Fin k, d (castLE hk j) ∣ ∏ j : Fin k, d (f j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    -- the position `f j₀` of largest index is at least `k`, by injectivity
    obtain ⟨j₀, -, hmax⟩ :=
      Finset.exists_max_image Finset.univ (fun j ↦ (f j : ℕ)) Finset.univ_nonempty
    have hge : k ≤ (f j₀ : ℕ) := by
      by_contra hlt
      push Not at hlt
      have := Fintype.card_le_of_injective
        (fun j : Fin (k + 1) ↦ (⟨f j, (hmax j (Finset.mem_univ _)).trans_lt hlt⟩ : Fin k))
        (fun j₁ j₂ heq ↦ hf (Fin.ext (mk.inj heq)))
      simp at this
    rw [prod_univ_castSucc, prod_univ_succAbove _ j₀, mul_comm (d (f j₀))]
    exact mul_dvd_mul (ih (by omega) (hf.comp succAbove_right_injective))
      (hd (le_def.mpr hge))

/-- **A tuple is determined by its leading partial sums.** If the sums of the first `k` entries
of `a` and `b` agree for every `k ≤ n`, then `a = b`: entry `i` is what the sum of the first
`i + 1` entries adds to the sum of the first `i`. -/
theorem eq_of_forall_sum_castLE_eq {M : Type*} [AddCommMonoid M] [IsLeftCancelAdd M] {n : ℕ}
    {a b : Fin n → M}
    (h : ∀ (k : ℕ) (hk : k ≤ n), ∑ j : Fin k, a (castLE hk j) = ∑ j : Fin k, b (castLE hk j)) :
    a = b := by
  funext i
  have h₁ := h (i + 1) i.isLt
  simp only [sum_univ_castSucc, castLE_castSucc] at h₁
  rw [h i i.isLt.le] at h₁
  exact (congrArg a (Fin.ext rfl)).trans ((add_left_cancel h₁).trans (congrArg b (Fin.ext rfl)))

/-- **A tuple without zero entries is determined by its leading partial products.** If the products
of the first `k` entries of `a` and `b` agree for every `k ≤ n` and no entry of `a` vanishes, then
`a = b`. -/
theorem eq_of_forall_prod_castLE_eq₀ {M : Type*} [CommMonoidWithZero M] [IsLeftCancelMulZero M]
    {n : ℕ} {a b : Fin n → M} (h0 : ∀ i, a i ≠ 0)
    (h : ∀ (k : ℕ) (hk : k ≤ n), ∏ j : Fin k, a (castLE hk j) = ∏ j : Fin k, b (castLE hk j)) :
    a = b := by
  funext i
  have : Nontrivial M := ⟨_, _, h0 i⟩
  have h₁ := h (i + 1) i.isLt
  simp only [prod_univ_castSucc, castLE_castSucc] at h₁
  rw [← h i i.isLt.le] at h₁
  have hi : castLE i.isLt (last i) = i := Fin.ext (by simp)
  simpa only [hi] using mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ ↦ h0 _) h₁

/-- **Telescoping product** in a commutative group with zero, for the leading partial products of
the tuple `j ↦ f (j + 1) / f j` on `Fin n`: if `f` does not vanish on `0, …, m`, then the product of
the first `m` entries is `f m / f 0`. -/
theorem prod_castLE_div₀ {G₀ : Type*} [CommGroupWithZero G₀] {m n : ℕ} (h : m ≤ n) {f : ℕ → G₀}
    (hf : ∀ i ≤ m, f i ≠ 0) :
    ∏ j : Fin m, f (castLE h j + 1) / f (castLE h j) = f m / f 0 := by
  simp only [val_castLE]
  rw [prod_univ_eq_prod_range (fun i ↦ f (i + 1) / f i), Finset.prod_range_div₀ hf]

/-- A product over `Fin i` through `Fin.castLE` is the product over the indices of `Fin n` below
`i`. -/
@[to_additive /-- A sum over `Fin i` through `Fin.castLE` is the sum over the indices of `Fin n`
below `i`. -/]
theorem prod_castLE_eq_prod_Iio {M : Type*} [CommMonoid M] {n : ℕ} (i : Fin n) (f : Fin n → M) :
    ∏ j : Fin i, f (castLE i.isLt.le j) = ∏ j ∈ Finset.Iio i, f j := by
  refine (Finset.prod_map Finset.univ (castLEEmb i.isLt.le) f).symm.trans
    (congrArg (fun s : Finset (Fin n) ↦ ∏ j ∈ s, f j) ?_)
  ext j
  simp only [Finset.mem_map, Finset.mem_univ, true_and, castLEEmb_apply, Finset.mem_Iio]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ Fin.lt_def.2 k.isLt, fun hj ↦ ⟨⟨j, hj⟩, Fin.ext rfl⟩⟩

/-- A leading partial sum of a tuple in a canonically ordered monoid is at most its total. -/
theorem sum_castLE_le_sum {M : Type*} [AddCommMonoid M] [Preorder M] [CanonicallyOrderedAdd M]
    {n k : ℕ} (hk : k ≤ n) (f : Fin n → M) :
    ∑ j : Fin k, f (castLE hk j) ≤ ∑ i, f i :=
  calc ∑ j : Fin k, f (castLE hk j) = ∑ i ∈ Finset.univ.map (castLEEmb hk), f i := by simp
    _ ≤ ∑ i, f i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Filtering a product over `Fin n` to indices `< k` equals the product over `Fin k` via
`Fin.castLE`. -/
theorem prod_ite_lt_eq_prod_castLE {M : Type*} [CommMonoid M] {n k : ℕ} (hk : k ≤ n)
    (f : Fin n → M) :
    ∏ i : Fin n, (if (i : ℕ) < k then f i else 1) = ∏ j : Fin k, f (castLE hk j) := by
  rw [← Finset.prod_filter]
  refine (Finset.prod_bij (fun j _ ↦ castLE hk j) (fun j _ ↦ by simp [j.isLt])
    (fun _ _ _ _ h ↦ castLE_injective hk h)
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).right⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- A product over the indices of `Fin (n + 1)` satisfying a predicate splits off the first
index. -/
@[to_additive /-- A sum over the indices of `Fin (n + 1)` satisfying a predicate splits off the
first index. -/]
theorem prod_filter_univ_succ {M : Type*} [CommMonoid M] {n : ℕ} (P : Fin (n + 1) → Prop)
    [DecidablePred P] (f : Fin (n + 1) → M) :
    ∏ i with P i, f i = (if P 0 then f 0 else 1) * ∏ i : Fin n with P i.succ, f i.succ := by
  rw [Finset.prod_filter, prod_univ_succ, Finset.prod_filter]

/-- The number of entries of `Fin.append x y` satisfying `p` is the sum of the
corresponding counts for `x` and `y`. -/
theorem card_filter_append {α : Type*} {m n : ℕ} (x : Fin m → α) (y : Fin n → α)
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin (m + n) ↦ p (Fin.append x y i)).card =
      (Finset.univ.filter fun i : Fin m ↦ p (x i)).card +
        (Finset.univ.filter fun i : Fin n ↦ p (y i)).card := by
  simp only [Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The number of indices `i : Fin n` whose underlying natural number satisfies `p` is the number
of `i ∈ range n` satisfying `p`. -/
theorem card_filter_univ_eq_card_filter_range (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ p i).card = ((Finset.range n).filter p).card := by
  simp only [Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ if p i then 1 else 0) n

/-- Appending `k` zero columns to the rows `v p` of a nonempty family leaves the sum of the
products of the columns unchanged: each new column contributes the product `0`. -/
theorem sum_prod_append_zero {ι R : Type*} [Fintype ι] [Nonempty ι] [CommSemiring R] {r k : ℕ}
    (v : ι → Fin r → R) :
    ∑ i : Fin (r + k), ∏ p, Fin.append (v p) (0 : Fin k → R) i = ∑ i, ∏ p, v p i := by
  simp [Fin.sum_univ_add, Finset.prod_const, Fintype.card_ne_zero]

/-- A product over the indices of `Fin (n + 1)` below `k.succ` splits off its first index. -/
@[to_additive /-- A sum over the indices of `Fin (n + 1)` below `k.succ` splits off the first
index. -/]
theorem prod_Iio_succ {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) (k : Fin n) :
    ∏ i ∈ Finset.Iio k.succ, f i = f 0 * ∏ i ∈ Finset.Iio k, f i.succ := by
  simp [← Finset.filter_gt_eq_Iio, prod_filter_univ_succ]

/-- A product over the indices `l : Fin n` with `p l` and `l < j + 1` splits off the factor at `j`
when `p j` holds. -/
@[to_additive sum_filter_and_val_lt_add_one /-- A sum over the indices `l : Fin n` with `p l`
and `l < j + 1` splits off the summand at `j` when `p j` holds. -/]
theorem prod_filter_and_val_lt_add_one {M : Type*} [CommMonoid M] {n : ℕ} {p : Fin n → Prop}
    [DecidablePred p] (f : Fin n → M) {j : Fin n} (hj : p j) :
    ∏ l ∈ Finset.univ.filter (fun l : Fin n ↦ p l ∧ (l : ℕ) < j + 1), f l =
      (∏ l ∈ Finset.univ.filter (fun l : Fin n ↦ p l ∧ (l : ℕ) < j), f l) * f j := by
  have : Finset.univ.filter (fun l : Fin n ↦ p l ∧ (l : ℕ) < j + 1) =
      insert j (Finset.univ.filter fun l : Fin n ↦ p l ∧ (l : ℕ) < j) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hl : l = j
    · subst hl
      simp [hj]
    · have : (l : ℕ) ≠ j := Fin.val_ne_of_ne hl
      simp only [hl, false_or]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by omega⟩
  rw [this, Finset.prod_insert (by simp), mul_comm]

/-- A partial product `f 0 * ⋯ * f (j - 1)` over `Fin n` gains the factor `f j` at the next
step. -/
@[to_additive /-- A partial sum `f 0 + ⋯ + f (j - 1)` over `Fin n` gains the term `f j` at the
next step. -/]
theorem prod_filter_val_lt_succ {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) {j : ℕ}
    (hj : j < n) :
    ∏ l : Fin n with l.val < j + 1, f l = (∏ l : Fin n with l.val < j, f l) * f ⟨j, hj⟩ := by
  have hfilter : (Finset.univ.filter fun l : Fin n => l.val < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter fun l : Fin n => l.val < j) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.prod_insert (by simp), mul_comm]

/-- A product over `Fin (n + 1)` is the product over the indices below `n` times the last factor.
Compare `Fin.prod_univ_castSucc`, where the first product is over `Fin n`. -/
@[to_additive /-- A sum over `Fin (n + 1)` is the sum over the indices below `n` plus the last
term. Compare `Fin.sum_univ_castSucc`, where the first sum is over `Fin n`. -/]
theorem prod_univ_eq_prod_filter_val_lt_mul_last {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → M) :
    ∏ i, f i = (∏ i with i.val < n, f i) * f (last n) := by
  have h := prod_filter_val_lt_succ f n.lt_succ_self
  rwa [Finset.filter_true_of_mem fun i _ ↦ i.isLt] at h

/-- If two filtered products over `Fin (n + 1)` agree, and their first factors are nonzero and
equal whenever the first index is selected, then the filtered products over the remaining indices
agree. -/
theorem prod_filter_succ_eq_of_prod_filter_eq {M : Type*} [CommMonoidWithZero M]
    [IsLeftCancelMulZero M] {n : ℕ}
    (P : Fin (n + 1) → Prop) [DecidablePred P] {f g : Fin (n + 1) → M}
    (h : ∏ i with P i, f i = ∏ i with P i, g i) (hf : P 0 → f 0 ≠ 0) (h0 : P 0 → f 0 = g 0) :
    ∏ i : Fin n with P i.succ, f i.succ = ∏ i : Fin n with P i.succ, g i.succ := by
  rw [prod_filter_univ_succ, prod_filter_univ_succ] at h
  by_cases hP : P 0
  · simp only [hP, ↓reduceIte, h0 hP] at h
    exact mul_left_cancel₀ (h0 hP ▸ hf hP) h
  · simpa only [hP, ↓reduceIte, one_mul] using h

/-- **Concatenating paths.** The pairs of paths `x` of length `i` and `y` of length `j` in `X`
with the end point of `x` the starting point of `y` are the paths `w` of length `i + j`, split at
the vertex `wᵢ`. -/
theorem sum_sum_ite_apply_last_eq_apply_zero {X N : Type*} [Fintype X] [DecidableEq X]
    [AddCommMonoid N] {i j n : ℕ} (h : i + j = n)
    (g : (Fin (i + 1) → X) → (Fin (j + 1) → X) → N) :
    ∑ x : Fin (i + 1) → X, ∑ y : Fin (j + 1) → X,
        (if x (last i) = y 0 then g x y else 0) =
      ∑ w : Fin (n + 1) → X,
        g (fun t => w ⟨t, by have := t.isLt; omega⟩)
          (fun t => w ⟨i + t, by have := t.isLt; omega⟩) := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun w => ((fun t => w ⟨t, by have := t.isLt; omega⟩),
      fun t => w ⟨i + t, by have := t.isLt; omega⟩))
    (fun p t => if ht : (t : ℕ) ≤ i then p.1 ⟨t, by omega⟩
      else p.2 ⟨t - i, by have := t.isLt; omega⟩)
    (fun w _ => by simp [val_last]) (fun _ _ => Finset.mem_univ _) (fun w _ => ?_)
    (fun p hp => ?_) (fun _ _ => rfl)
  · funext t
    split_ifs with ht
    · rfl
    · dsimp only
      exact congrArg w (Fin.ext (by simp only; omega))
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
    · simp [show (t : ℕ) ≤ i by have := t.isLt; omega]
    · by_cases ht : (t : ℕ) = 0
      · have h0 : t = 0 := Fin.ext ht
        subst h0
        have hi : (⟨i, by omega⟩ : Fin (i + 1)) = last i := Fin.ext (val_last i).symm
        simpa [hi] using hp
      · simp only [show ¬ (i + t ≤ i) by omega, dite_false]
        exact congrArg p.2 (Fin.ext (by simp))

/-- If the total product is `1`, the partial products satisfy the same successor
recurrence when the index wraps back to zero. -/
@[to_additive /-- If the total sum is `0`, the partial sums satisfy the same successor
recurrence when the index wraps back to zero. -/]
theorem partialProd_castSucc_finRotate_eq_mul_of_prod_eq_one {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin n → M) (h : ∏ i, f i = 1) (i : Fin n) :
    partialProd f (finRotate n i).castSucc = partialProd f i.castSucc * f i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    by_cases hi : i = last n
    · subst i
      rw [finRotate_last, castSucc_zero, partialProd_zero, ← h, ← partialProd_last,
        ← succ_last, partialProd_succ]
    · have hsucc : (finRotate (n + 1) i).castSucc = i.succ := by
        apply Fin.ext
        simp only [val_castSucc, val_succ, coe_finRotate_of_ne_last hi]
      rw [hsucc, partialProd_succ]

/-- Deleting the entry at position `p` does not change the partial products up to `p`. -/
@[to_additive /-- Deleting the entry at position `p` does not change the partial sums up to
`p`. -/]
theorem partialProd_removeNth_of_le {M : Type*} [Monoid M] {n : ℕ} (f : Fin (n + 1) → M)
    {p l : Fin (n + 1)} (h : l ≤ p) :
    partialProd (p.removeNth f) l = partialProd f l.castSucc := by
  induction l using Fin.induction with
  | zero => simp
  | succ l ih =>
    have hl : l.castSucc < p := lt_of_lt_of_le castSucc_lt_succ h
    rw [partialProd_succ, ih hl.le, removeNth_apply, succAbove_of_castSucc_lt _ _ hl,
      ← succ_castSucc, partialProd_succ]

/-- After the deleted position `p`, a partial product of the shortened tuple is the corresponding
partial product of the original tuple with the factor `f p` cancelled. -/
@[to_additive /-- After the deleted position `p`, a partial sum of the shortened tuple is the
corresponding partial sum of the original tuple with the term `f p` cancelled. -/]
theorem partialProd_removeNth_of_ge {G : Type*} [Group G] {n : ℕ} (f : Fin (n + 1) → G)
    {p l : Fin (n + 1)} (h : p ≤ l) :
    partialProd (p.removeNth f) l =
      partialProd f p.castSucc * (partialProd f p.succ)⁻¹ * partialProd f l.succ := by
  induction l using Fin.induction with
  | zero =>
    obtain rfl : p = 0 := nonpos_iff_eq_zero.1 h
    simp
  | succ l ih =>
    rcases (h.lt_or_eq) with hlt | rfl
    · have hpl : p ≤ l.castSucc := le_castSucc_iff.2 hlt
      rw [partialProd_succ, ih hpl, removeNth_apply, succAbove_of_le_castSucc _ _ hpl,
        mul_assoc _ (partialProd f l.castSucc.succ), succ_castSucc, ← partialProd_succ]
    · rw [partialProd_removeNth_of_le f le_rfl, inv_mul_cancel_right]

end Fin

namespace Fintype

/-- A sum over the pairs `(a, b)` with `P a` and second entry `b` is the sum of the values at
`(a, b)` over the `a` with `P a`. -/
theorem sum_filter_and_snd_eq {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [AddCommMonoid M] (h : α × β → M) (P : α → Prop) [DecidablePred P] (b : β) :
    ∑ x ∈ Finset.univ.filter (fun x : α × β ↦ P x.1 ∧ x.2 = b), h x =
      ∑ a ∈ Finset.univ.filter P, h (a, b) := by
  rw [Finset.sum_filter, Finset.sum_filter, sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hP : P a <;> simp [hP]

/-- **A product over the pairs `Fin 2 → α`** is the double product over their two entries. -/
@[to_additive /-- **A sum over the pairs `Fin 2 → α`** is the double sum over their two
entries. -/]
theorem prod_finTwoArrow {α M : Type*} [Fintype α] [CommMonoid M] (f : (Fin 2 → α) → M) :
    ∏ w, f w = ∏ p, ∏ q, f ![p, q] := by
  rw [← (finTwoArrowEquiv α).symm.prod_comp, prod_prod_type]
  rfl

/-- **A product over the triples `Fin 3 → α`** is the triple product over their three entries. -/
@[to_additive /-- **A sum over the triples `Fin 3 → α`** is the triple sum over their three
entries. -/]
theorem prod_finThreeArrow {α M : Type*} [Fintype α] [CommMonoid M] (f : (Fin 3 → α) → M) :
    ∏ w, f w = ∏ p, ∏ q, ∏ r, f ![p, q, r] := by
  rw [← (Fin.consEquiv fun _ ↦ α).prod_comp, prod_prod_type]
  exact Finset.prod_congr rfl fun p _ ↦ prod_finTwoArrow fun v ↦ f (Fin.cons p v)

/-- **A product over the tuples on `Fin (n + 1)`** is the product, over their first entry `a`, of
the product over the tuples `v` on the remaining indices, at `Fin.cons a v`. -/
@[to_additive /-- **A sum over the tuples on `Fin (n + 1)`** is the sum, over their first entry
`a`, of the sum over the tuples `v` on the remaining indices, at `Fin.cons a v`. -/]
theorem prod_piFinSucc {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, Fintype (α i)] {M : Type*}
    [CommMonoid M] (f : (∀ i, α i) → M) :
    ∏ w, f w = ∏ a : α 0, ∏ v : ∀ i : Fin n, α i.succ, f (Fin.cons a v) := by
  rw [← (Fin.consEquiv α).prod_comp, prod_prod_type]
  simp [Fin.consEquiv_apply]

/-- **A product over the quadruples `Fin 4 → α`** is the fourfold product over their four
entries. -/
@[to_additive /-- **A sum over the quadruples `Fin 4 → α`** is the fourfold sum over their four
entries. -/]
theorem prod_finFourArrow {α M : Type*} [Fintype α] [CommMonoid M] (f : (Fin 4 → α) → M) :
    ∏ w, f w = ∏ p, ∏ q, ∏ r, ∏ s, f ![p, q, r, s] := by
  rw [prod_piFinSucc]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simpa only [Matrix.Fin.cons_vecCons] using prod_finThreeArrow fun v ↦ f (Fin.cons p v)

open Finset in
/-- Count the tuples `ω : ∀ i : Fin (n + 1), α i` with `P ω` by their first entry. -/
theorem _root_.Fin.card_filter_eq_sum_card_filter_cons {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, Fintype (α i)] (P : (∀ i, α i) → Prop) [DecidablePred P] :
    #{ω | P ω} = ∑ a, #{ω' : ∀ i : Fin n, α i.succ | P (Fin.cons a ω')} := by
  simp only [card_filter]
  exact sum_piFinSucc _

/-- **A product over the tuples on `Fin (n + 1)`**, split at any position `i`, is the product, over
the tuples `v` of the other entries, of the product over the entry `a` at `i`. For `i = 0` this is
`Fintype.prod_piFinSucc` with the two products in the other order. -/
@[to_additive /-- **A sum over the tuples on `Fin (n + 1)`**, split at any position `i`, is the
sum, over the tuples `v` of the other entries, of the sum over the entry `a` at `i`. For `i = 0`
this is `Fintype.sum_piFinSucc` with the two sums in the other order. -/]
theorem prod_piFinSuccAbove {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, Fintype (α i)] {M : Type*}
    [CommMonoid M] (i : Fin (n + 1)) (f : (∀ j, α j) → M) :
    ∏ w, f w = ∏ v : ∀ j : Fin n, α (i.succAbove j), ∏ a : α i, f (i.insertNth a v) := by
  rw [← (Fin.insertNthEquiv α i).prod_comp, prod_prod_type_right]
  simp only [Fin.insertNthEquiv_apply]

/-- Reindexing a product over `Fin R × Fin S` with reversed second coordinate `S - 1 - j` as a
double product over `Finset.range R` and `Finset.range S`. -/
@[to_additive sum_fin_prod_rev /-- Reindexing a sum over `Fin R × Fin S` with reversed second
coordinate `S - 1 - j` as a double sum over `Finset.range R` and `Finset.range S`. -/]
theorem prod_fin_prod_rev {M : Type*} [CommMonoid M] (R S : ℕ) (f : ℕ → ℕ → M) :
    ∏ i : Fin R × Fin S, f i.1.val (S - 1 - i.2.val) =
      ∏ r ∈ Finset.range R, ∏ s ∈ Finset.range S, f r s := by
  rw [Fintype.prod_prod_type, Fin.prod_univ_eq_prod_range (fun r ↦ ∏ s : Fin S, f r (S - 1 - s))]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Fin.prod_univ_eq_prod_range (fun s ↦ f r (S - 1 - s)), Finset.prod_range_reflect]

end Fintype

/-- The position of the pair `⟨i, k⟩` in the lexicographic order is `∑_{i' < i} m i' + k`. -/
theorem val_finSigmaFinEquiv_eq_sum_filter {r : ℕ} {m : Fin r → ℕ}
    (x : (i : Fin r) × Fin (m i)) :
    (finSigmaFinEquiv x : ℕ) = ∑ i ∈ Finset.univ.filter (· < x.1), m i + x.2 := by
  rw [finSigmaFinEquiv_apply]
  congr 1
  refine (Finset.sum_map Finset.univ (Fin.castLEEmb x.1.isLt.le) m).symm.trans
    (congrArg (fun s : Finset (Fin r) => s.sum m) ?_)
  ext t
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_castLEEmb, Finset.mem_filter]
  exact ⟨fun ⟨u, hu⟩ => hu ▸ u.isLt, fun h => ⟨⟨t, h⟩, rfl⟩⟩

/-- A pair with an earlier first entry comes earlier in the lexicographic order. -/
theorem finSigmaFinEquiv_lt_of_fst_lt {r : ℕ} {m : Fin r → ℕ} {x y : (i : Fin r) × Fin (m i)}
    (h : x.1 < y.1) : finSigmaFinEquiv x < finSigmaFinEquiv y := by
  rw [Fin.lt_def, val_finSigmaFinEquiv_eq_sum_filter, val_finSigmaFinEquiv_eq_sum_filter]
  have hsub : insert x.1 (Finset.univ.filter (· < x.1)) ⊆ Finset.univ.filter (· < y.1) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with rfl | ht
    · exact h
    · exact ht.trans h
  have := Finset.sum_le_sum_of_subset (f := m) hsub
  rw [Finset.sum_insert (by simp)] at this
  have := x.2.isLt
  omega

/-- Among `k + l` consecutive blocks, the positions in the first `k` blocks are the positions in
these blocks alone. -/
theorem finSigmaFinEquiv_castAdd {k l : ℕ} {n : Fin (k + l) → ℕ} (i : Fin k)
    (j : Fin (n (Fin.castAdd l i))) :
    finSigmaFinEquiv ⟨Fin.castAdd l i, j⟩ = Fin.cast (Fin.sum_univ_add n).symm
      (Fin.castAdd _ (finSigmaFinEquiv (n := fun i ↦ n (Fin.castAdd l i)) ⟨i, j⟩)) := by
  have h (x : Fin l) : ¬ k + (x : ℕ) < i := by omega
  ext
  simp [-finSigmaFinEquiv_apply, val_finSigmaFinEquiv_eq_sum_filter, Finset.sum_filter,
    Fin.sum_univ_add, Fin.lt_def, h, -Fin.val_fin_lt]

/-- Among `k + l` consecutive blocks, the positions in the last `l` blocks are the positions in
these blocks alone, shifted by the total length of the first `k` blocks. -/
theorem finSigmaFinEquiv_natAdd {k l : ℕ} {n : Fin (k + l) → ℕ} (i : Fin l)
    (j : Fin (n (Fin.natAdd k i))) :
    finSigmaFinEquiv ⟨Fin.natAdd k i, j⟩ = Fin.cast (Fin.sum_univ_add n).symm
      (Fin.natAdd _ (finSigmaFinEquiv (n := fun i ↦ n (Fin.natAdd k i)) ⟨i, j⟩)) := by
  have h (x : Fin k) : (x : ℕ) < k + i := by omega
  ext
  simp [-finSigmaFinEquiv_apply, val_finSigmaFinEquiv_eq_sum_filter, Finset.sum_filter,
    Fin.sum_univ_add, Fin.lt_def, h, add_assoc, -Fin.val_fin_lt]

namespace Fin

open TauCeti

variable {r : ℕ} {m : Fin r → ℕ}

/-- The position of `⟨i, j⟩` in the concatenation is the total length of the blocks before `i`,
plus `j`. -/
private theorem coe_finSigmaFinEquiv (i : Fin r) (j : Fin (m i)) :
    (finSigmaFinEquiv ⟨i, j⟩ : ℕ) = prefixSum i m + j := by
  rw [finSigmaFinEquiv_apply, prefixSum_eq_sum_castLE i.isLt.le]

/-- Inside a block, the cyclic successor of a position is the next position of that block. -/
theorem finRotate_finSigmaFinEquiv_of_lt (i : Fin r) (j : Fin (m i)) (h : (j : ℕ) + 1 < m i) :
    finRotate _ (finSigmaFinEquiv ⟨i, j⟩) = finSigmaFinEquiv ⟨i, ⟨j + 1, h⟩⟩ := by
  apply Fin.ext
  have hlt := (finSigmaFinEquiv ⟨i, ⟨j + 1, h⟩⟩).is_lt
  rw [Fin.coe_finRotate_eq_ite, coe_finSigmaFinEquiv, coe_finSigmaFinEquiv]
  rw [coe_finSigmaFinEquiv] at hlt
  simp only at hlt ⊢
  split_ifs <;> omega

/-- The cyclic successor of the last position of a block is the first position `j'` of the
cyclically next block; the existence of `j'` says that this block is nonempty. -/
theorem finRotate_finSigmaFinEquiv_of_eq (i : Fin r) (j : Fin (m i)) (h : (j : ℕ) + 1 = m i)
    (j' : Fin (m (finRotate r i))) (hj' : (j' : ℕ) = 0) :
    finRotate _ (finSigmaFinEquiv ⟨i, j⟩) = finSigmaFinEquiv ⟨finRotate r i, j'⟩ := by
  apply Fin.ext
  have hlt := (finSigmaFinEquiv ⟨finRotate r i, j'⟩).is_lt
  have hstep : prefixSum (i + 1) m = prefixSum i m + m i := prefixSum_succ i.isLt m
  rw [Fin.coe_finRotate_eq_ite, coe_finSigmaFinEquiv, coe_finSigmaFinEquiv]
  rw [coe_finSigmaFinEquiv] at hlt
  rw [Fin.coe_finRotate_eq_ite i] at hlt ⊢
  by_cases hi : (i : ℕ) + 1 = r
  · rw [hi, prefixSum_of_le le_rfl] at hstep
    simp only [hi, ite_true, prefixSum_zero]
    split_ifs <;> omega
  · simp only [hi, ite_false] at hlt ⊢
    split_ifs <;> omega

end Fin

namespace List

/-- The list of values of a function on the concatenation of blocks of lengths `m i` is the
concatenation of the lists of its values on the blocks. -/
theorem ofFn_sum {α : Type*} {r : ℕ} {m : Fin r → ℕ} (f : Fin (∑ i, m i) → α) :
    ofFn f = (ofFn fun i => ofFn fun j => f (finSigmaFinEquiv ⟨i, j⟩)).flatten := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ofFn_congr (Fin.sum_univ_castSucc m), ofFn_add, ofFn_succ', concat_eq_append,
      flatten_append, flatten_singleton, ih]
    congr 3 <;> funext i
    · congr 1
      funext j
      congr 1
      ext
      simp [finSigmaFinEquiv_apply]
    · congr 1
      ext
      simp [finSigmaFinEquiv_apply]
      -- The two sums agree term by term: `Fin.castSucc` and `Fin.castLE` keep the value.
      rfl

end List

namespace TauCeti

/-- Reindex a sum over all indices except the last by the preceding finite ordinal. -/
theorem sum_finSuccAboveEquiv_last {M : Type*} [AddCommMonoid M] (n : ℕ)
    (z : {i : Fin (n + 1) // i ≠ Fin.last n} → M) :
    ∑ i : Fin n, z ⟨i.castSucc, Fin.castSucc_ne_last i⟩ = ∑ j, z j := by
  simpa only [finSuccAboveEquiv_last_apply] using
    Equiv.sum_comp (finSuccAboveEquiv (Fin.last n)) z

/-- The word in the indices `Fin n` listing each index `i` exactly `αᵢ` times, in increasing
order. Evaluating an iterated derivative on the directions of this word computes the monomial
`∂^α` in directional derivatives. -/
def multiIndexWord {n : ℕ} (α : Fin n → ℕ) (j : Fin (∑ i, α i)) : Fin n :=
  (finSigmaFinEquiv.symm j).1

/-- The letter of `TauCeti.multiIndexWord α` at a position in the block of `i` is `i`. -/
@[simp]
theorem multiIndexWord_finSigmaFinEquiv {n : ℕ} (α : Fin n → ℕ) (p : (i : Fin n) × Fin (α i)) :
    multiIndexWord α (finSigmaFinEquiv p) = p.1 := by
  simp [multiIndexWord]

open Finset in
/-- Each index `i` occurs exactly `αᵢ` times in `TauCeti.multiIndexWord α`. -/
@[simp]
theorem card_filter_multiIndexWord_eq {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    #{j | multiIndexWord α j = i} = α i := by
  rw [card_filter, ← Fintype.sum_equiv finSigmaFinEquiv (fun p ↦ if p.1 = i then 1 else 0)
    (fun j ↦ if multiIndexWord α j = i then 1 else 0) fun p ↦ by simp,
    Fintype.sum_sigma]
  simp [apply_ite]

/-- A product over the letters of `TauCeti.multiIndexWord α` is the monomial `∏ᵢ gᵢ ^ αᵢ`. -/
@[to_additive (attr := simp) /-- A sum over the letters of `TauCeti.multiIndexWord α` is
`∑ᵢ αᵢ • gᵢ`. -/]
theorem prod_multiIndexWord {n : ℕ} {M : Type*} [CommMonoid M] (α : Fin n → ℕ) (g : Fin n → M) :
    ∏ j, g (multiIndexWord α j) = ∏ i, g i ^ α i := by
  rw [← Fintype.prod_equiv finSigmaFinEquiv (fun p ↦ g p.1) _ fun p ↦ by simp]
  simp [Fintype.prod_sigma]

open Finset in
/-- The multi-index of a word `r` of indices: the number of occurrences of each index in `r`. -/
def wordMultiIndex {n k : ℕ} (r : Fin k → Fin n) (i : Fin n) : ℕ := #{j | r j = i}

open Finset in
/-- The `i`-th entry of the multi-index of a word `r` is the number of occurrences of `i`. -/
theorem wordMultiIndex_apply {n k : ℕ} (r : Fin k → Fin n) (i : Fin n) :
    wordMultiIndex r i = #{j | r j = i} :=
  (rfl)

/-- The entries of the multi-index of a word of length `k` sum to `k`. -/
@[simp]
theorem sum_wordMultiIndex {n k : ℕ} (r : Fin k → Fin n) : ∑ i, wordMultiIndex r i = k := by
  have h := Finset.card_eq_sum_card_fiberwise (f := r) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)
  simpa only [wordMultiIndex_apply, Finset.card_univ, Fintype.card_fin] using h.symm

/-- The multi-index of a word of length `k` has order `k`. -/
theorem wordMultiIndex_mem_piAntidiag {n k : ℕ} (r : Fin k → Fin n) :
    wordMultiIndex r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k :=
  Finset.mem_piAntidiag.2 ⟨sum_wordMultiIndex r, by simp⟩

/-- The multi-index of the ordered word `TauCeti.multiIndexWord α` is `α`. In the other order, a
word is only a permutation of the ordered word of its multi-index
(`TauCeti.ofFn_perm_ofFn_multiIndexWord`). -/
@[simp]
theorem wordMultiIndex_multiIndexWord {n : ℕ} (α : Fin n → ℕ) :
    wordMultiIndex (multiIndexWord α) = α := by
  funext i
  rw [wordMultiIndex_apply, card_filter_multiIndexWord_eq]

/-- A word is a permutation of the ordered word `TauCeti.multiIndexWord` of its multi-index. -/
theorem ofFn_perm_ofFn_multiIndexWord {n k : ℕ} (r : Fin k → Fin n) :
    (List.ofFn r).Perm (List.ofFn (multiIndexWord (wordMultiIndex r))) := by
  refine List.perm_iff_count.2 fun i ↦ ?_
  rw [List.count_ofFn, List.count_ofFn, card_filter_multiIndexWord_eq, wordMultiIndex_apply]

end TauCeti

namespace StrictMono

/-- Telescoping a strictly increasing list `a` in an additive group with a preorder expresses
`a k` as `a 0` plus the successive gaps below `a k`. -/
theorem eq_add_sum_ite_sub {R : Type*} [AddCommGroup R] [Preorder R] [DecidableLT R] {n : ℕ}
    {a : Fin (n + 1) → R} (ha : StrictMono a)
    (k : Fin (n + 1)) : a k = a 0 +
      ∑ j : Fin n, if a j.castSucc < a k then a j.succ - a j.castSucc else 0 := by
  simp_rw [ha.lt_iff_lt]
  rw [← Finset.sum_filter, Fin.sum_filter_castSucc_lt_succ_sub_castSucc, add_sub_cancel]

/-- When a finite strictly increasing list in an additive group with a preorder contains the
values of `c` on a finset `b`, the sum of `c` over `b` is its cardinality times `a 0` plus, for
each successive gap, the number of elements above its lower threshold times the gap. -/
theorem sum_eq_card_nsmul_add_sum_card_filter_nsmul_sub {R : Type*} [AddCommGroup R] [Preorder R]
    [DecidableLT R]
    {n : ℕ} {a : Fin (n + 1) → R}
    (ha : StrictMono a) {ι : Type*} {c : ι → R}
    (b : Finset ι) (hc : ∀ i ∈ b, c i ∈ Set.range a) :
    (∑ i ∈ b, c i) = b.card • a 0 +
      ∑ j : Fin n, (b.filter fun i ↦ a j.castSucc < c i).card • (a j.succ - a j.castSucc) := by
  classical
  have hci (i : ι) (hi : i ∈ b) : c i = a 0 +
      ∑ j : Fin n, if a j.castSucc < c i then a j.succ - a j.castSucc else 0 := by
    obtain ⟨k, hk⟩ := hc i hi
    simpa only [hk] using ha.eq_add_sum_ite_sub k
  calc
    (∑ i ∈ b, c i) = ∑ i ∈ b, (a 0 +
        ∑ j : Fin n, if a j.castSucc < c i then a j.succ - a j.castSucc else 0) :=
      Finset.sum_congr rfl hci
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const]

end StrictMono

namespace Fin

/-- Splitting a product over all subsets `s : Finset (Fin n)` into `s = ∅` and nonempty subsets
grouped by their maximum element `j : Fin n`. -/
@[to_additive
  /-- Splitting a sum over all subsets `s : Finset (Fin n)` into `s = ∅` and nonempty subsets
  grouped by their maximum element `j : Fin n`. -/]
theorem prod_univ_finset_eq_mul_prod_insert_max {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Finset (Fin n) → M) :
    ∏ s : Finset (Fin n), f s =
      f ∅ * ∏ j : Fin n, ∏ t : Finset (Fin j.val),
        f (insert j (t.map (Fin.castLEEmb j.isLt.le))) := by
  have h := Finset.prod_powerset_eq_mul_prod_insert_max (Finset.univ : Finset (Fin n)) f
  rw [Finset.powerset_univ] at h
  rw [h]; congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  symm
  refine Finset.prod_bij (fun t _ ↦ t.map (Fin.castLEEmb j.isLt.le))
    (fun t _ ↦ Finset.mem_powerset.mpr fun x hx ↦ ?_)
    (fun _ _ _ _ heq ↦ Finset.map_injective _ heq) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.lt_def.mpr (by rw [Fin.castLEEmb_apply, Fin.val_castLE]; exact y.isLt)⟩
  · refine ⟨Finset.univ.filter fun x : Fin j.val ↦ Fin.castLE j.isLt.le x ∈ s,
      Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    refine ⟨fun ⟨_, hy, hx⟩ ↦ hx ▸ hy, fun hxs ↦ ?_⟩
    have hlt : x.val < j.val :=
      Fin.lt_def.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hxs)).2
    have hcast : Fin.castLE j.isLt.le ⟨x.val, hlt⟩ = x := Fin.ext (Fin.val_castLE _ _)
    exact ⟨⟨x.val, hlt⟩, hcast.symm ▸ hxs, hcast⟩

/-- With `s := insert j (t.map (Fin.castLEEmb j.isLt.le))`, the product of `f` evaluated on the
cut-set block sizes of `s` in `Fin (n + 1)` equals the product of `f` on the cut-set block sizes
of `t` in `Fin (j.val + 1)` multiplied by `f (n - j.val)`. -/
@[to_additive
  /-- With `s := insert j (t.map (Fin.castLEEmb j.isLt.le))`, the sum of `f` evaluated on the
  cut-set block sizes of `s` in `Fin (n + 1)` equals the sum of `f` on the cut-set block sizes
  of `t` in `Fin (j.val + 1)` plus `f (n - j.val)`. -/]
theorem prod_card_filter_castSucc_lt_insert_max {M : Type*} [CommMonoid M]
    {n : ℕ} (j : Fin n) (t : Finset (Fin j.val)) (f : ℕ → M) :
    (∏ a ∈ Finset.range (t.card + 1),
        f (Fintype.card {i : Fin (j.val + 1) // (t.filter (·.castSucc < i)).card = a})) *
      f (n - j.val) =
      ∏ a ∈ Finset.range ((insert j (t.map (Fin.castLEEmb j.isLt.le))).card + 1),
        f (Fintype.card {i : Fin (n + 1) //
          ((insert j (t.map (Fin.castLEEmb j.isLt.le))).filter (·.castSucc < i)).card = a}) := by
  conv_rhs => rw [j.card_insert_map_castLEEmb, Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [j.card_filter_castSucc_lt_insert_max_of_le t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
  · rw [j.card_filter_castSucc_lt_insert_max_last]

end Fin

namespace Fin

/-- A sum over subsets of a one-element index set has the empty and singleton terms. -/
theorem sum_univ_finset_one {A : Type*} [AddCommMonoid A] (f : Finset (Fin 1) → A) :
    ∑ s, f s = f ∅ + f {0} := by
  have h : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  rw [h, Finset.sum_pair (by simp)]

/-- If the first `p` entries of `C` are the rows of `P` and the last `p` are their negatives,
then a sum over `C` splits into a sum over the rows of `P` and a sum over their negatives. -/
theorem sum_comp_eq_sum_add_sum_neg {α M : Type*} [Neg α] [AddCommMonoid M] {p : ℕ}
    {C : Fin (p + p) → α} {P : Fin p → α} (hpos : ∀ k, C (Fin.castAdd p k) = P k)
    (hneg : ∀ k, C (Fin.natAdd p k) = -P k) (f : α → M) :
    ∑ k, f (C k) = ∑ k, f (P k) + ∑ k, f (-P k) := by
  simp only [Fin.sum_univ_add, hpos, hneg]

end Fin
