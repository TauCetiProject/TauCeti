/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.LinearAlgebra.Pi.FunLeft

/-!
# Block tuples and the telescoping decomposition of a tuple

For `j : ℕ` and `a b : M`, the *block tuple* of `(a, b)` at `j` is the tuple in `Fin n → M` whose
coordinate `i` (counted from `0`) is `a` for `i < j` and `b` for `j ≤ i`. These tuples organise the
additive characters of the diagonal torus of `GL_n(K)`, for a local field `K`: identifying such a
character with the tuple `(ψ_i)` of additive characters of `Kˣ` with `ψ(t) = ∑ ψ_i(t_i)`, the block
tuple of `(a, b)` at `1 ≤ j ≤ n - 1` is the character `t ↦ a (t_1 ⋯ t_j) + b (t_{j+1} ⋯ t_n)`
pulled back from the two block determinants of the Levi subgroup of the maximal standard parabolic
`P_j`, and the constant tuple `a` is `a ∘ det`.

The main result is the telescoping identity: every tuple `v : Fin (m + 1) → M` is the constant
tuple at its last coordinate plus the sum over `j < m` of the block tuples of
`(v j - v (j + 1), 0)` at `j + 1`. Consequently the constant tuples and the block tuples at
`0 < j < n` span `Fin n → M`. For `2 ≤ n` and nontrivial `M` this sum is never direct, because
every constant tuple is a block tuple.

## Main definitions

* `TauCeti.blockTuple R M n j`: the linear map `M × M →ₗ[R] Fin n → M` sending `(a, b)` to its
  block tuple at `j`.

## Main results

* `TauCeti.mem_range_blockTuple_iff`: the block tuples are precisely the tuples fixed by all
  permutations within the two blocks.
* `TauCeti.blockTuple_injective`, `TauCeti.finrank_range_blockTuple`: for `0 < j < n` the block
  tuples at `j` form a copy of `M × M`.
* `TauCeti.range_const_le_range_blockTuple`: every constant tuple is a block tuple at every `j`.
* `TauCeti.const_add_sum_blockTuple`: the telescoping decomposition of a tuple.
* `TauCeti.range_const_sup_iSup_range_blockTuple`: the constant tuples and the block tuples at
  `0 < j < n` span `Fin n → M`.
* `TauCeti.not_iSupIndep_range_const_blockTuple`: for `2 ≤ n` and nontrivial `M` this sum is not
  direct.

## References

* Y. Ding, *p-adic Hodge parameters in the crystabelline representations of `GL_n`*,
  Publ. Math. IHÉS 142 (2025); proof of Theorem 3.21. The direct-sum decomposition (3.43) stated
  there is false for `n ≥ 2`; only the spanning proved here is used in that proof.
-/

public section

open Module

namespace TauCeti

section Semiring

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- The block tuple map at `j`: it sends `(a, b)` to the tuple in `Fin n → M` whose coordinate `i`
is `a` for `i < j` and `b` for `j ≤ i`. -/
def blockTuple (n j : ℕ) : M × M →ₗ[R] Fin n → M :=
  LinearMap.pi fun i ↦ if (i : ℕ) < j then LinearMap.fst R M M else LinearMap.snd R M M

variable {R M} {n j : ℕ}

/-- Coordinate `i` of the block tuple of `(a, b)` at `j` is `a` if `i < j` and `b` otherwise. -/
@[simp]
theorem blockTuple_apply (p : M × M) (i : Fin n) :
    blockTuple R M n j p i = if (i : ℕ) < j then p.1 else p.2 := by
  simp only [blockTuple, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- Coordinates before `j` of a block tuple at `j` carry its first entry. -/
theorem blockTuple_apply_of_lt (p : M × M) {i : Fin n} (hi : (i : ℕ) < j) :
    blockTuple R M n j p i = p.1 := by
  simp [hi]

/-- Coordinates from `j` on of a block tuple at `j` carry its second entry. -/
theorem blockTuple_apply_of_le (p : M × M) {i : Fin n} (hi : j ≤ (i : ℕ)) :
    blockTuple R M n j p i = p.2 := by
  simp [hi.not_gt]

/-- At `j = 0` the block tuple of `(a, b)` is the constant tuple `b`. -/
theorem blockTuple_zero (p : M × M) : blockTuple R M n 0 p = Function.const _ p.2 := by
  ext i
  simp

/-- At `j ≥ n` the block tuple of `(a, b)` is the constant tuple `a`. -/
theorem blockTuple_of_le (hj : n ≤ j) (p : M × M) :
    blockTuple R M n j p = Function.const _ p.1 := by
  ext i
  simp [i.isLt.trans_le hj]

/-- The block tuple of `(a, a)` is the constant tuple `a`. -/
@[simp]
theorem blockTuple_self (a : M) : blockTuple R M n j (a, a) = Function.const _ a := by
  ext i
  simp

/-- Pulling back the two entries along the Boolean cut gives their block tuple. -/
theorem blockTuple_eq_funLeft (a b : M) :
    blockTuple R M n j (a, b) =
      LinearMap.funLeft R M (fun i : Fin n ↦ decide (i.val < j)) (fun u ↦ if u then a else b) := by
  funext i
  simp [LinearMap.funLeft_apply]

/-- The block tuples are exactly the pullbacks along the Boolean map recording whether a
coordinate lies before the cut. This includes cuts with an empty block. -/
theorem range_blockTuple_eq_range_funLeft :
    LinearMap.range (blockTuple R M n j) =
      LinearMap.range (LinearMap.funLeft R M (fun i : Fin n ↦ decide (i.val < j))) := by
  apply le_antisymm
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨_, (blockTuple_eq_funLeft a b).symm⟩
  · rintro _ ⟨u, rfl⟩
    refine ⟨(u true, u false), ?_⟩
    rw [blockTuple_eq_funLeft]
    exact congrArg _ (funext fun t ↦ by cases t <;> rfl)

open scoped Pointwise in
/-- A tuple belongs to the block space exactly when it is fixed by every permutation
preserving the cut. In particular the Weyl group of the two blocks acts trivially on
the block space, even though it can move other tuples. -/
theorem mem_range_blockTuple_iff {v : Fin n → M} :
    v ∈ LinearMap.range (blockTuple R M n j) ↔
      ∀ σ ∈ MulAction.stabilizer (Equiv.Perm (Fin n)) {i : Fin n | i.val < j}, v ∘ σ = v := by
  rw [range_blockTuple_eq_range_funLeft, LinearMap.mem_range_funLeft_iff_forall_perm]
  refine forall_congr' fun σ ↦ imp_congr ?_ Iff.rfl
  rw [funext_iff, MulAction.mem_stabilizer_set]
  simp only [Function.comp_apply, decide_eq_decide, Equiv.Perm.smul_def, Set.mem_ofPred_eq]

/-- Every constant tuple is a block tuple at every `j`. -/
theorem range_const_le_range_blockTuple :
    LinearMap.range (LinearMap.const : M →ₗ[R] Fin n → M) ≤
      LinearMap.range (blockTuple R M n j) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨(a, a), by simp⟩

/-- For `0 < j < n` the block tuple at `j` determines both of its entries. -/
theorem blockTuple_injective (hj₀ : 0 < j) (hjn : j < n) :
    Function.Injective (blockTuple R M n j) := by
  intro p q h
  have h₁ := congr_fun h ⟨0, hj₀.trans hjn⟩
  have h₂ := congr_fun h ⟨j, hjn⟩
  simp only [blockTuple_apply, hj₀, ite_true, lt_irrefl, ite_false] at h₁ h₂
  exact Prod.ext h₁ h₂

/-- For `0 < j < n` the block tuples at `j` form a submodule of twice the dimension of `M`. -/
theorem finrank_range_blockTuple [StrongRankCondition R] [Module.Free R M]
    (hj₀ : 0 < j) (hjn : j < n) :
    finrank R (LinearMap.range (blockTuple R M n j)) = 2 * finrank R M := by
  rw [LinearMap.finrank_range_of_inj (blockTuple_injective hj₀ hjn)]
  by_cases hM : Module.Finite R M
  · rw [Module.finrank_prod, two_mul]
  · rw [finrank_of_not_finite hM,
      finrank_of_not_finite fun h ↦ hM (.of_surjective (LinearMap.fst R M M) Prod.fst_surjective)]

variable (R) in
/-- For `2 ≤ n` and nontrivial `M`, the constant tuples and the block tuples at the `0 < j < n` are
not independent: the constant tuples lie in every space of block tuples. -/
theorem not_iSupIndep_range_const_blockTuple [Nontrivial M] {n : ℕ} (hn : 2 ≤ n) :
    ¬ iSupIndep fun o : Option (Set.Ioo 0 n) ↦ o.elim
      (LinearMap.range (LinearMap.const : M →ₗ[R] Fin n → M))
      fun j ↦ LinearMap.range (blockTuple R M n j) := by
  intro h
  have hd : Disjoint (LinearMap.range (LinearMap.const : M →ₗ[R] Fin n → M))
      (LinearMap.range (blockTuple R M n 1)) :=
    h.pairwiseDisjoint (Option.some_ne_none (⟨1, by simp; omega⟩ : Set.Ioo 0 n)).symm
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  have hmem : Function.const (Fin n) a ∈ LinearMap.range (LinearMap.const : M →ₗ[R] Fin n → M) :=
    ⟨a, rfl⟩
  have := (Submodule.disjoint_def.1 hd) _ hmem (range_const_le_range_blockTuple hmem)
  exact ha (congr_fun this ⟨0, by omega⟩)

end Semiring

section AddCommGroup

variable (R : Type*) {M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- The telescoping decomposition of a tuple: `v` is the constant tuple at its last coordinate plus,
for each `j < m`, the block tuple of `(v j - v (j + 1), 0)` at `j + 1`. -/
theorem const_add_sum_blockTuple {m : ℕ} (v : Fin (m + 1) → M) :
    Function.const _ (v (Fin.last m)) +
        ∑ j : Fin m, blockTuple R M (m + 1) (j + 1) (v j.castSucc - v j.succ, 0) = v := by
  ext i
  set u : ℕ → M := fun k ↦ if h : k < m + 1 then v ⟨k, h⟩ else 0
  have hu : ∀ k : Fin (m + 1), v k = u k := fun k ↦ by simp only [u, k.isLt, dite_true]
  simp only [Pi.add_apply, Function.const_apply, Finset.sum_apply, blockTuple_apply, hu,
    Fin.val_castSucc, Fin.val_succ, Fin.val_last]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if (i : ℕ) < k + 1 then u k - u (k + 1) else 0) m]
  simp_rw [Nat.lt_succ_iff]
  rw [← Finset.sum_filter, ← Nat.Ico_zero_eq_range, Finset.Ico_filter_le, Nat.zero_max]
  have := Finset.sum_Ico_sub (fun k ↦ -u k) (Nat.lt_succ_iff.1 i.isLt)
  simp only [neg_sub_neg] at this
  rw [this, add_sub_cancel]

/-- The constant tuples and the block tuples at `0 < j < n` span `Fin n → M`. -/
theorem range_const_sup_iSup_range_blockTuple (n : ℕ) :
    LinearMap.range (LinearMap.const : M →ₗ[R] Fin n → M) ⊔
        ⨆ j ∈ Set.Ioo 0 n, LinearMap.range (blockTuple R M n j) = ⊤ := by
  rcases n with _ | m
  · exact Subsingleton.elim _ _
  refine eq_top_iff.2 fun v _ ↦ ?_
  rw [← const_add_sum_blockTuple R v]
  refine Submodule.add_mem_sup ⟨v (Fin.last m), rfl⟩ (Submodule.sum_mem _ fun j _ ↦ ?_)
  exact Submodule.mem_iSup_of_mem (j + 1 : ℕ)
    (Submodule.mem_iSup_of_mem (⟨j.succ_pos, by omega⟩ : (j : ℕ) + 1 ∈ Set.Ioo 0 (m + 1))
      ⟨_, rfl⟩)

end AddCommGroup

end TauCeti
