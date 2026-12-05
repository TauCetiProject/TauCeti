/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
A product (or sum) over all subsets `s : Finset (Fin n)` splits into `∅` and nonempty
subsets grouped by their maximum element `j : Fin n`
(`Finset.prod_fin_eq_mul_prod_insert_max`, `Finset.sum_fin_eq_add_sum_insert_max`).
Inserting a maximum cut `j` above `t : Finset (Fin j.val)` preserves the first `t.card + 1`
cut-set block sizes and appends a last block of size `n - j.val`, splitting the product
(or sum) of any function of block sizes (`Finset.prod_card_filter_castSucc_lt_insert_max`,
`Finset.sum_card_filter_castSucc_lt_insert_max`).
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import TauCeti.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Data.Fin.Basic

/-!
# Sums and products over `Fin n`

Successive differences along a finite sequence sum to the difference of its endpoints,
including the empty edge sequence. Reversing every difference reverses the endpoint difference.
Around a cycle, where the successor of the last index is the first one, the increments
`f (finRotate n i) - f i` sum to zero (`Fin.sum_univ_finRotate_sub`, multiplicatively
`Fin.prod_univ_finRotate_div`).
The alternating sum over the faces of a simplex of the products of values on its front and back
faces splits as in the Leibniz rule for cup products (`Fin.sum_neg_one_pow_zsmul_mul_succAbove`).
Summing a tuple on `Fin (k + 1)` with one index left out, over all choices of the omitted
index, counts every entry `k` times (`Fin.sum_sum_succAbove`, multiplicatively
`Fin.prod_prod_succAbove`).
The sum `∑ₗ D l ∏_{l' ≠ l} A l'`, which replaces one entry of a product at a time, splits off its
first index (`Fin.sum_mul_prod_erase_succ`).
The equivalence omitting the last index also reindexes sums by the preceding indices, and a
filtered product over `Fin (n + 1)` splits off its first index; when two such products agree and
so do their first factors, the products over the remaining indices agree. In particular a
product over the indices below `k.succ` splits off its first index (`Fin.prod_Iio_succ`).

Along a divisibility chain `d₀ ∣ d₁ ∣ ⋯`, the product of the first `k` entries divides the
product of the entries at any `k` distinct positions. This is what makes the leading `k × k`
minors of a diagonal matrix with chained entries the smallest ones in divisibility.

A tuple is determined by its leading partial sums `∑_{j < k} a j`, and in a canonically ordered
monoid each of them is at most the total. These are the facts about the dominance order of
exponent vectors (compare leading partial sums) that triangular expansions in Hecke rings use.

A product over the pairs `Fin 2 → α` is the double product over their two entries, and a
product over the triples `Fin 3 → α` is the triple product over their three entries. More
generally, a product over the tuples on `Fin (n + 1)` splits off their first entry
(`Fintype.prod_piFinSucc`). A product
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
(`finSigmaFinEquiv_lt_of_fst_lt`). Read as the positions of `r` consecutive blocks of lengths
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
-/

public section

namespace Fin

/-- In the product over unordered pairs of indices, every entry occurs `n - 1` times. -/
theorem prod_prod_Ioi_mul {M : Type*} [CommMonoid M] {n : ℕ} (a : Fin n → M) :
    (∏ i, ∏ j ∈ Finset.Ioi i, a i * a j) = (∏ i, a i) ^ (n - 1) := by
  rw [Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun _ j ↦ a j)]
  simp [Finset.card_compl, ← Finset.prod_pow]

/-- Reindex the product omitting an index by the order-preserving map `Fin.succAbove`. -/
@[to_additive /-- Reindex the sum omitting an index by the order-preserving map
`Fin.succAbove`. -/]
theorem prod_univ_succAbove_eq_erase {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → M) (j : Fin (n + 1)) :
    (∏ i : Fin n, f (j.succAbove i)) = ∏ i ∈ Finset.univ.erase j, f i := by
  classical
  simp only [univ_succAbove n j, Finset.erase_cons, Finset.prod_map, coe_succAboveEmb]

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

/-- Successive differences telescope to the endpoint difference. -/
theorem sum_univ_succ_sub_castSucc {G : Type*} [AddCommGroup G] {n : ℕ}
    (f : Fin (n + 1) → G) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (last n) - f 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have hIic : Finset.Iic (last n) = Finset.univ := Finset.Iic_top
    simpa only [hIic, succ_last] using sum_Iic_sub (last n) f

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

/-- A leading partial sum of a tuple in a canonically ordered monoid is at most its total. -/
theorem sum_castLE_le_sum {M : Type*} [AddCommMonoid M] [Preorder M] [CanonicallyOrderedAdd M]
    {n k : ℕ} (hk : k ≤ n) (f : Fin n → M) :
    ∑ j : Fin k, f (castLE hk j) ≤ ∑ i, f i :=
  calc ∑ j : Fin k, f (castLE hk j) = ∑ i ∈ Finset.univ.map (castLEEmb hk), f i := by simp
    _ ≤ ∑ i, f i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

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

end TauCeti

namespace StrictMono

/-- Telescoping a strictly increasing list `a` in an additive group with a preorder expresses
`a k` as `a 0` plus the successive gaps below `a k`. -/
theorem eq_add_sum_ite_sub {R : Type*} [AddCommGroup R] [Preorder R] [DecidableLT R] {n : ℕ}
    {a : Fin (n + 1) → R} (ha : StrictMono a)
    (k : Fin (n + 1)) : a k = a 0 +
      ∑ j : Fin n, if a j.castSucc < a k then a j.succ - a j.castSucc else 0 := by
  simp_rw [ha.lt_iff_lt]
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · simp
  · simp only [Fin.castSucc_lt_succ_iff]
    rw [← Finset.sum_filter]
    have heq : Finset.univ.filter (fun j : Fin n ↦ j ≤ k) = Finset.Iic k := by
      ext j; simp
    rw [heq, Fin.sum_Iic_sub]
    rw [add_sub_cancel]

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

namespace Finset

/-- An index `j : Fin n` does not lie in the image of any `t : Finset (Fin j.val)` under
`Fin.castLEEmb j.isLt.le`. -/
theorem notMem_map_castLEEmb {n : ℕ} (j : Fin n) (t : Finset (Fin j.val)) :
    j ∉ t.map (Fin.castLEEmb j.isLt.le) := by
  intro h
  obtain ⟨y, _, hy⟩ := Finset.mem_map.mp h
  exact absurd (congrArg Fin.val hy) (Nat.ne_of_lt y.isLt)

/-- Inserting `j : Fin n` into `t.map (Fin.castLEEmb j.isLt.le)` increases the cardinality of `t`
by `1`. -/
theorem card_insert_map_castLEEmb {n : ℕ} (j : Fin n) (t : Finset (Fin j.val)) :
    (insert j (t.map (Fin.castLEEmb j.isLt.le))).card = t.card + 1 := by
  rw [Finset.card_insert_of_notMem (notMem_map_castLEEmb j t), Finset.card_map]

/-- Splitting a product over all subsets `s : Finset (Fin n)` into `s = ∅` and nonempty subsets
grouped by their maximum element `j : Fin n`. -/
@[to_additive
  /-- Splitting a sum over all subsets `s : Finset (Fin n)` into `s = ∅` and nonempty subsets
  grouped by their maximum element `j : Fin n`. -/]
theorem prod_fin_eq_mul_prod_insert_max {M : Type*} [CommMonoid M] (n : ℕ)
    (f : Finset (Fin n) → M) :
    ∏ s : Finset (Fin n), f s =
      f ∅ * ∏ j : Fin n, ∏ t : Finset (Fin j.val),
        f (insert j (t.map (Fin.castLEEmb j.isLt.le))) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n))), ← Fintype.prod_sigma']
  congr 1; symm
  refine Finset.prod_bij (fun p _ ↦ insert p.fst (p.snd.map (Fin.castLEEmb p.fst.isLt.le)))
    (fun p _ ↦ Finset.mem_erase.mpr ⟨(Finset.insert_nonempty _ _).ne_empty, Finset.mem_univ _⟩)
    (fun p₁ _ p₂ _ heq ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  · have hmax (p : (j : Fin n) × Finset (Fin j.val)) :
        (insert p.fst (p.snd.map (Fin.castLEEmb p.fst.isLt.le))).max'
          (Finset.insert_nonempty _ _) = p.fst :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ le_rfl)
        fun hx' ↦ by obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx'; exact le_of_lt y.isLt)
        (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
    have hfst : p₁.fst = p₂.fst := by
      simpa [Finset.insert_nonempty, hmax] using congrArg
        (fun u : Finset (Fin n) ↦ if h : u.Nonempty then u.max' h else p₁.fst) heq
    cases p₁ with | mk j₁ t₁ => cases p₂ with | mk j₂ t₂ =>
    simp only at hfst; subst hfst; congr 1
    have herase := congrArg (·.erase j₁) heq
    rw [Finset.erase_insert (notMem_map_castLEEmb j₁ t₁),
      Finset.erase_insert (notMem_map_castLEEmb j₁ t₂)] at herase
    exact Finset.map_injective _ herase
  · have hne : s.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hs).left
    let j : Fin n := s.max' hne
    refine ⟨⟨j, Finset.univ.filter fun x : Fin j.val ↦ Fin.castLE j.isLt.le x ∈ s⟩,
      Finset.mem_univ _, ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.castLEEmb_apply]
    exact ⟨fun h ↦ h.elim (· ▸ Finset.max'_mem s hne) (fun ⟨_, hy, hx⟩ ↦ hx ▸ hy),
      fun hxs ↦ if hxj : x = j then Or.inl hxj else Or.inr
        ⟨⟨x.val, lt_of_le_of_ne (Finset.le_max' s x hxs) (fun h ↦ hxj (Fin.ext h))⟩, hxs, rfl⟩⟩

/-- For `s := insert j (t.map (Fin.castLEEmb j.isLt.le))` and any block index `a ≤ t.card`, the
`a`-th cut-set block `{i : Fin (n + 1) // (s.filter (·.castSucc < i)).card = a}` has the same
cardinality as the `a`-th cut-set block of `t` in `Fin (j.val + 1)`. -/
theorem card_filter_castSucc_lt_insert_max_of_le {n : ℕ} (j : Fin n) (t : Finset (Fin j.val))
    {a : ℕ} (ha : a ≤ t.card) :
    Fintype.card {i : Fin (n + 1) //
        ((insert j (t.map (Fin.castLEEmb j.isLt.le))).filter (·.castSucc < i)).card = a} =
      Fintype.card {i : Fin (j.val + 1) // (t.filter (·.castSucc < i)).card = a} := by
  set s : Finset (Fin n) := insert j (t.map (Fin.castLEEmb j.isLt.le))
  -- For `i ≤ j`, `j.castSucc` is not `< i`, so `s` and `t` have the same cuts below `i`.
  have hcount_le (i : Fin (j.val + 1)) :
      (s.filter (·.castSucc < Fin.castLE (Nat.succ_le_succ j.isLt.le) i)).card =
        (t.filter (·.castSucc < i)).card := by
    rw [← Finset.card_map (Fin.castLEEmb j.isLt.le)]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map, Fin.castLEEmb_apply, s]
    exact ⟨fun ⟨hx, hxi⟩ ↦ hx.elim
      (fun h ↦ absurd (h ▸ hxi) (not_lt_of_ge (Nat.le_of_lt_succ i.isLt)))
      (fun ⟨y, hyt, hyx⟩ ↦ ⟨y, ⟨hyt, by subst hyx; exact hxi⟩, hyx⟩),
      fun ⟨y, ⟨hyt, hyi⟩, hyx⟩ ↦ ⟨Or.inr ⟨y, hyt, hyx⟩, by subst hyx; exact hyi⟩⟩
  -- For `i > j`, every element of `s` lies below `i`, so the filter cardinality is `t.card + 1`.
  have hlt_of_le (i : Fin (n + 1)) (hi : (s.filter (·.castSucc < i)).card = a) :
      i.val < j.val + 1 := by
    by_contra h
    have hgt : j.castSucc < i := Fin.lt_def.mpr (by dsimp; omega)
    have hall : s.filter (·.castSucc < i) = s := Finset.filter_true_of_mem fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hgt
      · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx'
        exact lt_trans (Fin.lt_def.mpr (by simp)) hgt
    rw [hall, card_insert_map_castLEEmb] at hi
    omega
  -- Hence `Fin.castLE` gives a bijection between the two `a`-th blocks.
  symm
  refine Fintype.card_congr
    { toFun := fun ⟨i, hi⟩ ↦ ⟨Fin.castLE (Nat.succ_le_succ j.isLt.le) i,
        (hcount_le i).trans hi⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨⟨i.val, hlt_of_le i hi⟩,
        (hcount_le ⟨i.val, hlt_of_le i hi⟩).symm.trans (by
          have : Fin.castLE (Nat.succ_le_succ j.isLt.le) ⟨i.val, hlt_of_le i hi⟩ = i :=
            Fin.ext (by simp)
          exact this.symm ▸ hi)⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext (by simp))
      right_inv := fun _ ↦ Subtype.ext (Fin.ext (by simp)) }

/-- For `s := insert j (t.map (Fin.castLEEmb j.isLt.le))`, the last cut-set block
`{i : Fin (n + 1) // (s.filter (·.castSucc < i)).card = t.card + 1}` consists of the indices
strictly above `j`, and thus has cardinality `n - j.val`. -/
theorem card_filter_castSucc_lt_insert_max_last {n : ℕ} (j : Fin n) (t : Finset (Fin j.val)) :
    Fintype.card {i : Fin (n + 1) //
        ((insert j (t.map (Fin.castLEEmb j.isLt.le))).filter (·.castSucc < i)).card =
          t.card + 1} =
      n - j.val := by
  set s : Finset (Fin n) := insert j (t.map (Fin.castLEEmb j.isLt.le))
  -- An index `i` lies in the last block iff `j.castSucc < i`.
  have hiff (i : Fin (n + 1)) :
      (s.filter (·.castSucc < i)).card = t.card + 1 ↔ j.castSucc < i := by
    refine ⟨fun hi ↦ ?_, fun hgt ↦ ?_⟩
    · by_contra h
      have hj : j ∉ s.filter (·.castSucc < i) := fun hm ↦ h (Finset.mem_filter.mp hm).2
      have hsub : s.filter (·.castSucc < i) ⊆ s.erase j :=
        fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxj ↦ hj (hxj ▸ hx), (Finset.mem_filter.mp hx).1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.erase_insert (notMem_map_castLEEmb j t), Finset.card_map] at hle
      omega
    · have hall : s.filter (·.castSucc < i) = s := Finset.filter_true_of_mem fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hgt
        · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx'
          exact lt_trans (Fin.lt_def.mpr (by simp)) hgt
      rw [hall, card_insert_map_castLEEmb]
  symm
  refine (Fintype.card_fin (n - j.val)).symm.trans <| Fintype.card_congr
    { toFun := fun r ↦ ⟨⟨r.val + j.val + 1, by omega⟩,
        (hiff _).mpr (Fin.lt_def.mpr (by dsimp; omega))⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i.val - (j.val + 1), by
        have : j.val < i.val := (hiff i).mp hi
        omega⟩
      left_inv := fun r ↦ Fin.ext (by dsimp; omega)
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by
        have : j.val < i.val := (hiff i).mp hi
        dsimp; omega)) }

/-- With `s := insert j (t.map (Fin.castLEEmb j.isLt.le))`, the product of `f` evaluated on the
cut-set block sizes of `s` in `Fin (n + 1)` equals the product of `f` on the cut-set block sizes
of `t` in `Fin (j.val + 1)` multiplied by `f (n - j.val)`. -/
@[to_additive
  /-- With `s := insert j (t.map (Fin.castLEEmb j.isLt.le))`, the sum of `f` evaluated on the
  cut-set block sizes of `s` in `Fin (n + 1)` equals the sum of `f` on the cut-set block sizes
  of `t` in `Fin (j.val + 1)` plus `f (n - j.val)`. -/]
theorem prod_card_filter_castSucc_lt_insert_max {M : Type*} [CommMonoid M]
    (n : ℕ) (j : Fin n) (t : Finset (Fin j.val)) (f : ℕ → M) :
    (∏ a ∈ Finset.range (t.card + 1),
        f (Fintype.card {i : Fin (j.val + 1) // (t.filter (·.castSucc < i)).card = a})) *
      f (n - j.val) =
      ∏ a ∈ Finset.range ((insert j (t.map (Fin.castLEEmb j.isLt.le))).card + 1),
        f (Fintype.card {i : Fin (n + 1) //
          ((insert j (t.map (Fin.castLEEmb j.isLt.le))).filter (·.castSucc < i)).card = a}) := by
  conv_rhs => rw [card_insert_map_castLEEmb, Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [card_filter_castSucc_lt_insert_max_of_le j t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
  · rw [card_filter_castSucc_lt_insert_max_last]

end Finset
