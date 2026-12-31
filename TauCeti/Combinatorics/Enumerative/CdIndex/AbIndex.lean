/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.List.Intervals
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MobiusChains
public import TauCeti.LinearAlgebra.FreeAlgebra
public import TauCeti.RingTheory.GradedAlgebra.Generators
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finset.Image

/-!
# The ab-index of a graded poset

Let `P` be a finite bounded poset graded by `ℕ` with `grade ℕ ⊥ = 0`, of rank `n = grade ℕ ⊤`. Its
**ab-index** is the noncommutative polynomial `Ψ_P(a, b) = ∑_{S ⊆ (0, n)} β(S) u_S`, where
`β = flagH P` is the flag h-vector and `u_S = e₁ ⋯ e_{n-1}` is the word with `e_i = b` for `i ∈ S`
and `e_i = a` otherwise. The definition `TauCeti.abIndex` does not require `grade ℕ ⊥ = 0`; without
this normalisation its value may depend on the grading and need not be the ab-index of the poset.

The substitution `a ↦ a + b` turns the flag h-vector into the flag f-vector:
`Ψ_P(a + b, b) = ∑_S α(S) u_S`. Since `α(S)` counts chains, `Ψ_P(a, b)` is a sum over the chains
`C` from `⊥` to `⊤` of the words of their grade sets in the letters `a - b` and `b`
(`TauCeti.abIndex_eq_abChainSum`). Such sums over the chains from `⊥` to any element satisfy a
recursion, obtained by removing the last step of a chain (`TauCeti.abChainSum_eq_add_sum_Ioo`).

The linear map `flagPolynomial R n` encodes any function on rank sets by the same word
expansion. Its coefficients recover the interior entries, so it is injective on functions
extended by zero outside the interior rank sets. Every image is homogeneous of degree `n - 1`,
and the flag h-vector of a graded poset maps to its ab-index.

Words and chain sums are defined for two elements `a` and `b` of any monoid or semiring, so that
the substitutions are instances of the general statements.

## Main definitions

* `TauCeti.abWord a b n S`: the word `e₁ ⋯ e_{n-1}` with `e_i = b` for `i ∈ S` and `e_i = a`
  otherwise.
* `TauCeti.flagPolynomial R n`: the linear polynomial encoding of functions on rank sets.
* `TauCeti.abIndex P R`: the noncommutative polynomial of the flag h-vector of `P`, with
  coefficients in `R`; it is the ab-index of `P` when `grade ℕ ⊥ = 0`.
* `TauCeti.abChainSum a b u`: the sum of the words of the grade sets of the chains from `⊥` to `u`.

## Main results

* `TauCeti.abWord_add_self_left`: `u_S(a + b, b) = ∑_{S ⊆ T ⊆ (0, n)} u_T(a, b)` for
  `S ⊆ (0, n)`.
* `TauCeti.abWord_union_image_add`: the word of `S₁ ∪ (S₂ + (p - 1))` is the product of the words of
  `S₁` and `S₂`.
* `TauCeti.sum_smul_abWord_add_self_left`: the substitution `a ↦ a + b` in `∑_S v(S) u_S(a, b)`
  replaces each coefficient `v(S)` by `∑_{T ⊆ S} v(T)`.
* `TauCeti.sum_flagH_smul_abWord_add_self_left`: `∑_S β(S) u_S(a + b, b) = ∑_S α(S) u_S(a, b)`.
* `TauCeti.abIndex_eq_abChainSum`: `Ψ_P` is the sum over the chains from `⊥` to `⊤` of the words of
  their grade sets in `a - b` and `b`.
* `TauCeti.abChainSum_eq_add_sum_Ioo`: the recursion for the chain sums.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.17, (3.80), (3.81),
  and the proof of Theorem 3.17.2.
* The definition of the ab-index is adapted from `posetABIndex` in
  `EnumerativeCombinatorics/Definitions.lean`, and the statements and proofs from the files
  `EnumerativeCombinatorics/Poset/Eulerian/ABIndex.lean` and
  `EnumerativeCombinatorics/Poset/Eulerian/CDIndex.lean`, of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, by Colin Defant).
-/

public section

namespace TauCeti

open Finset FreeAlgebra
open TauCeti.GradedAlgebra (wordSpan prod_mem_wordSpan_of_eq)

section Words

section Monoid

variable {M N : Type*} [Monoid M] [Monoid N]

/-- The word `e₁ e₂ ⋯ e_{n-1}` of length `n - 1` with `e_i = b` for `i ∈ S` and `e_i = a`
otherwise. Elements of `S` outside `(0, n)` play no role. -/
def abWord (a b : M) (n : ℕ) (S : Finset ℕ) : M :=
  ((List.Ico 1 n).map fun i => if i ∈ S then b else a).prod

theorem abWord_def (a b : M) (n : ℕ) (S : Finset ℕ) :
    abWord a b n S = ((List.Ico 1 n).map fun i => if i ∈ S then b else a).prod := by
  rw [abWord]

/-- The word of the empty set is a power of `a`. -/
@[simp]
theorem abWord_empty (a b : M) (n : ℕ) : abWord a b n ∅ = a ^ (n - 1) := by
  simp [abWord_def]

/-- The word `abWord a b n S` only depends on the elements of `S` in `(0, n)`. -/
theorem abWord_congr (a b : M) {n : ℕ} {S T : Finset ℕ} (h : ∀ i ∈ Ioo 0 n, i ∈ S ↔ i ∈ T) :
    abWord a b n S = abWord a b n T := by
  rw [abWord_def, abWord_def]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  simp only [h i (mem_Ioo.2 (List.Ico.mem.1 hi))]

/-- The free-monoid word of a rank set, written as a list of letters. -/
@[simp]
theorem toList_abWord (n : ℕ) (S : Finset ℕ) :
    (abWord (FreeMonoid.of (0 : Fin 2)) (FreeMonoid.of 1) n S).toList =
      (List.Ico 1 n).map (fun i => if i ∈ S then (1 : Fin 2) else 0) := by
  simp only [abWord_def, FreeMonoid.toList_prod, List.map_map, Function.comp_def]
  generalize List.Ico 1 n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : i ∈ S <;> simp_all

/-- Distinct subsets of the interior ranks give distinct free-monoid words. -/
theorem abWord_freeMonoid_injOn (n : ℕ) :
    Set.InjOn (abWord (FreeMonoid.of (0 : Fin 2)) (FreeMonoid.of 1) n)
      {S | S ⊆ Ioo 0 n} := by
  intro S hS T hT h
  have hletters := congrArg FreeMonoid.toList h
  rw [toList_abWord, toList_abWord, List.map_inj_left] at hletters
  ext i
  by_cases hi : i ∈ Ioo 0 n
  · have he := hletters i (List.Ico.mem.2 (mem_Ioo.1 hi))
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp_all
  · exact iff_of_false (fun h => hi (hS h)) (fun h => hi (hT h))

/-- Restricting `S` to `(0, n)` does not change its word. -/
@[simp]
theorem abWord_inter_Ioo (a b : M) (n : ℕ) (S : Finset ℕ) :
    abWord a b n (S ∩ Ioo 0 n) = abWord a b n S :=
  abWord_congr a b fun _ hi => by simp [mem_Ioo.1 hi]

/-- Monoid homomorphisms act on words letter by letter. -/
@[simp]
theorem map_abWord {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (φ : F) (a b : M) (n : ℕ)
    (S : Finset ℕ) : φ (abWord a b n S) = abWord (φ a) (φ b) n S := by
  simp only [abWord_def, map_list_prod, List.map_map, Function.comp_def, apply_ite φ]

/-- For `n ≥ 1`, the last letter of the word of length `n` of `S` is `b` if `n ∈ S` and `a`
otherwise, and the letters before it form the word of length `n - 1` of `S`. -/
theorem abWord_succ (a b : M) {n : ℕ} (hn : 0 < n) (S : Finset ℕ) :
    abWord a b (n + 1) S = abWord a b n S * if n ∈ S then b else a := by
  simp [abWord_def, List.Ico.succ_top hn]

/-- If `m ∈ (0, n)` is larger than every element of `S`, then the word of `insert m S` is the word
of `S` of length `m - 1`, followed by `b` and by a power of `a`. -/
theorem abWord_insert_of_lt (a b : M) {m n : ℕ} {S : Finset ℕ} (hm : 0 < m) (hmn : m < n)
    (hS : ∀ i ∈ S, i < m) :
    abWord a b n (insert m S) = abWord a b m S * b * a ^ (n - m - 1) := by
  have hIco : List.Ico 1 n = List.Ico 1 m ++ m :: List.Ico (m + 1) n := by
    rw [← List.Ico.eq_cons hmn, List.Ico.append_consecutive hm hmn.le]
  have hlt : ∀ i ∈ List.Ico 1 m,
      (if i ∈ insert m S then b else a) = if i ∈ S then b else a := fun i hi => by
    simp [(List.Ico.mem.1 hi).2.ne]
  have hgt : ∀ i ∈ List.Ico (m + 1) n, (if i ∈ insert m S then b else a) = a := fun i hi => by
    have hmi : m < i := (List.Ico.mem.1 hi).1
    have hiS : i ∉ S := fun h => hmi.not_gt (hS i h)
    simp [hmi.ne', hiS]
  simp [abWord_def, hIco, List.map_congr_left hlt, List.map_congr_left hgt, mul_assoc,
    Nat.sub_sub, -mem_insert, mem_insert_self]

/-- **Words of joined rank sets.** If `q ≥ 1`, every element of `S₁` is less than `p`, and
`0 ∉ S₂`, then the word of length `p - 1 + q - 1` of `S₁ ∪ (S₂ + (p - 1))` is the word of length
`p - 1` of `S₁` followed by the word of length `q - 1` of `S₂`. The grade sets of a join of posets
of ranks `p` and `q` have this form. -/
theorem abWord_union_image_add (a b : M) {p q : ℕ} (hq : 0 < q) {S₁ S₂ : Finset ℕ}
    (h₁ : ∀ i ∈ S₁, i < p) (h₂ : 0 ∉ S₂) :
    abWord a b (p - 1 + q) (S₁ ∪ S₂.image (· + (p - 1))) = abWord a b p S₁ * abWord a b q S₂ := by
  obtain rfl | hp := p.eq_zero_or_pos
  · obtain rfl : S₁ = ∅ := eq_empty_of_forall_notMem fun i hi => (h₁ i hi).not_ge (Nat.zero_le _)
    simp [abWord_def]
  have hIco : List.Ico 1 (p - 1 + q) = List.Ico 1 p ++ (List.Ico 1 q).map ((p - 1) + ·) := by
    rw [List.Ico.map_add, show 1 + (p - 1) = p by omega, show q + (p - 1) = p - 1 + q by omega,
      List.Ico.append_consecutive hp (by omega)]
  rw [abWord_def, hIco, List.map_append, List.prod_append, List.map_map, abWord_def, abWord_def]
  congr 1
  · refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    have hi := List.Ico.mem.1 hi
    simp only [mem_union_image_add_iff_of_le h₂ (Nat.le_sub_one_of_lt hi.2)]
  · refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    have hi := List.Ico.mem.1 hi
    simp only [Function.comp_apply, add_comm (p - 1) i,
      add_mem_union_image_add_iff (fun j hj => Nat.le_sub_one_of_lt (h₁ j hj)) hi.1]

end Monoid

/-- For `n ≥ 1`, the sum of the words of length `n` of the sets `S ⊆ (0, n + 1)` with `P S`, split
by the last letter: it is `a` for `n ∉ S` and `b` for `n ∈ S`. -/
theorem sum_abWord_succ {A : Type*} [Semiring A] (a b : A) {n : ℕ} (hn : 0 < n)
    (P : Finset ℕ → Prop) [DecidablePred P] :
    ∑ S ∈ (Ioo 0 (n + 1)).powerset with P S, abWord a b (n + 1) S =
      (∑ S ∈ (Ioo 0 n).powerset with P S, abWord a b n S) * a +
        (∑ S ∈ (Ioo 0 n).powerset with P (insert n S), abWord a b n S) * b := by
  simp only [sum_filter, sum_mul]
  rw [Ioo_add_one_right_eq_Ioc, ← insert_right_Ioo hn, sum_powerset_insert right_notMem_Ioo]
  congr 1 <;> refine sum_congr rfl fun S hS ↦ ?_
  · simp [abWord_succ a b hn, notMem_of_mem_powerset_of_notMem hS right_notMem_Ioo]
  · have h : ∀ i ∈ Ioo 0 n, i ∈ insert n S ↔ i ∈ S := by grind
    simp [abWord_succ a b hn, abWord_congr a b h]

/-- A rank-set word in the free generators is the corresponding free-monoid basis vector. -/
theorem abWord_eq_basisFreeMonoid (R : Type*) [CommSemiring R] (n : ℕ) (S : Finset ℕ) :
    abWord (ι R (0 : Fin 2)) (ι R 1) n S =
      basisFreeMonoid R (Fin 2) (abWord (FreeMonoid.of 0) (FreeMonoid.of 1) n S) := by
  rw [basisFreeMonoid_apply, toList_abWord]
  simp only [List.map_map, Function.comp_def, apply_ite, abWord_def]

/-- Rank-set words in the free generators are homogeneous of degree `n - 1`. -/
theorem abWord_mem_wordSpan (R : Type*) [CommSemiring R] (n : ℕ) (S : Finset ℕ) :
    abWord (ι R (0 : Fin 2)) (ι R 1) n S ∈ wordSpan R (ι R) (fun _ => 1) (n - 1) := by
  rw [abWord_eq_basisFreeMonoid, basisFreeMonoid_apply]
  apply prod_mem_wordSpan_of_eq
  simp [toList_abWord, Function.comp_def]

/-- For `S ⊆ (0, n)`, substituting `a + b` for `a` in the word of `S` gives the sum of the words of
all sets `T` with `S ⊆ T ⊆ (0, n)`. -/
theorem abWord_add_self_left {A : Type*} [Semiring A] (a b : A) {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Ioo 0 n) : abWord (a + b) b n S = ∑ T ∈ Icc S (Ioo 0 n), abWord a b n T := by
  have hIoo : (List.Ico 1 n).toFinset = Ioo 0 n := by
    rw [Nat.Ioo_eq_range', List.toFinset_eq]
    simp [List.Ico]
  have h : abWord (a + b) b n S =
      ((List.Ico 1 n).map fun i => (if i ∈ S then 0 else a) + b).prod := by
    rw [abWord_def]
    congr 2 with i
    split_ifs <;> simp
  rw [h, List.prod_map_add_eq_sum_powerset (List.Ico.nodup 1 n), hIoo]
  symm
  refine sum_subset_zero_on_sdiff (fun T hT => mem_powerset.2 (mem_Icc.1 hT).2) (fun T hT => ?_)
    fun T hT => ?_
  · simp only [mem_sdiff, mem_powerset, mem_Icc, not_and'] at hT
    obtain ⟨i, hiS, hiT⟩ := not_subset.1 (hT.2 hT.1)
    refine List.prod_eq_zero (List.mem_map.2 ⟨i, ?_, by simp [hiS, hiT]⟩)
    rw [← List.mem_toFinset, hIoo]
    exact hS hiS
  · rw [abWord_def]
    congr 2 with i
    by_cases hi : i ∈ T
    · simp [hi]
    · have hiS : i ∉ S := fun h => hi ((mem_Icc.1 hT).1 h)
      simp [hi, hiS]

/-- The substitution `a ↦ a + b` replaces the coefficients of a combination of words by their sums
over subsets: `∑_S v(S) u_S(a + b, b) = ∑_S (∑_{T ⊆ S} v(T)) u_S(a, b)`, with `S` ranging over the
subsets of `(0, n)`. -/
theorem sum_smul_abWord_add_self_left {R A : Type*} [Semiring R] [Semiring A] [Module R A]
    (v : Finset ℕ → R) (a b : A) (n : ℕ) :
    ∑ S ∈ (Ioo 0 n).powerset, v S • abWord (a + b) b n S =
      ∑ S ∈ (Ioo 0 n).powerset, (∑ T ∈ S.powerset, v T) • abWord a b n S := by
  calc _ = ∑ S ∈ (Ioo 0 n).powerset, ∑ T ∈ Icc S (Ioo 0 n), v S • abWord a b n T :=
        sum_congr rfl fun S hS => by rw [abWord_add_self_left a b (mem_powerset.1 hS), smul_sum]
    _ = ∑ T ∈ (Ioo 0 n).powerset, ∑ S ∈ T.powerset, v S • abWord a b n T :=
        (sum_powerset_sum_powerset_eq_sum_powerset_sum_Icc _ _).symm
    _ = _ := sum_congr rfl fun T _ => (sum_smul ..).symm

end Words

/-- The linear map encoding a function on rank sets by its noncommutative generating polynomial.
Only the values on subsets of `(0, n)` contribute. -/
noncomputable def flagPolynomial (R : Type*) [CommSemiring R] (n : ℕ) :
    (Finset ℕ → R) →ₗ[R] FreeAlgebra R (Fin 2) :=
  ∑ S ∈ (Ioo 0 n).powerset,
    (LinearMap.proj S).smulRight (abWord (ι R 0) (ι R 1) n S)

/-- The rank-set expansion of `flagPolynomial`. -/
theorem flagPolynomial_apply (R : Type*) [CommSemiring R] (n : ℕ) (v : Finset ℕ → R) :
    flagPolynomial R n v = ∑ S ∈ (Ioo 0 n).powerset,
      v S • abWord (ι R 0) (ι R 1) n S := by
  simp [flagPolynomial]

/-- The coefficient of the word of `S` recovers the value at `S` for every interior rank set. -/
@[simp]
theorem basisFreeMonoid_repr_flagPolynomial (R : Type*) [CommSemiring R] (n : ℕ)
    (v : Finset ℕ → R) {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) :
    (basisFreeMonoid R (Fin 2)).repr (flagPolynomial R n v)
      (abWord (FreeMonoid.of 0) (FreeMonoid.of 1) n S) = v S := by
  classical
  rw [flagPolynomial_apply]
  simp only [map_sum, map_smul, sum_apply, smul_apply, abWord_eq_basisFreeMonoid,
    Module.Basis.repr_self_apply]
  rw [sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne : abWord (FreeMonoid.of (0 : Fin 2)) (FreeMonoid.of 1) n T ≠
        abWord (FreeMonoid.of 0) (FreeMonoid.of 1) n S :=
      fun h => hTS (abWord_freeMonoid_injOn n (mem_powerset.1 hT) hS h)
    rw [ite_eq_right hne, smul_zero]
  · simp [mem_powerset.2 hS]

/-- Two generating polynomials agree precisely when their interior rank-set entries agree. -/
theorem flagPolynomial_eq_iff (R : Type*) [CommSemiring R] (n : ℕ)
    (v w : Finset ℕ → R) :
    flagPolynomial R n v = flagPolynomial R n w ↔ ∀ S ⊆ Ioo 0 n, v S = w S := by
  constructor
  · intro h S hS
    have hc := congrArg
      (fun f => (basisFreeMonoid R (Fin 2)).repr f
        (abWord (FreeMonoid.of 0) (FreeMonoid.of 1) n S)) h
    simpa only [basisFreeMonoid_repr_flagPolynomial R n v hS,
      basisFreeMonoid_repr_flagPolynomial R n w hS] using hc
  · intro h
    simp only [flagPolynomial_apply]
    exact sum_congr rfl fun S hS => by rw [h S (mem_powerset.1 hS)]

/-- Encoding is injective on functions extended by zero outside the interior rank sets. -/
theorem flagPolynomial_injOn (R : Type*) [CommSemiring R] (n : ℕ) :
    Set.InjOn (flagPolynomial R n)
      {v | ∀ S, ¬S ⊆ Ioo 0 n → v S = 0} := by
  intro v hv w hw h
  ext S
  by_cases hS : S ⊆ Ioo 0 n
  · exact (flagPolynomial_eq_iff R n v w).1 h S hS
  · rw [hv S hS, hw S hS]

/-- Every flag generating polynomial is homogeneous of degree `n - 1`. -/
theorem flagPolynomial_mem_wordSpan (R : Type*) [CommSemiring R] (n : ℕ)
    (v : Finset ℕ → R) :
    flagPolynomial R n v ∈ wordSpan R (ι R) (fun _ => 1) (n - 1) := by
  rw [flagPolynomial_apply]
  exact Submodule.sum_mem _ fun S _ =>
    Submodule.smul_mem _ _ (abWord_mem_wordSpan R n S)

section FlagVectors

variable (P : Type*) [PartialOrder P] [GradeOrder ℕ P]

/-- The substitution `a ↦ a + b` turns the generating function of the flag h-vector into that of
the flag f-vector: `∑_S β(S) u_S(a + b, b) = ∑_S α(S) u_S(a, b)`, with `S` ranging over the subsets
of `(0, n)`. -/
theorem sum_flagH_smul_abWord_add_self_left {A : Type*} [Ring A] (a b : A) (n : ℕ) :
    ∑ S ∈ (Ioo 0 n).powerset, flagH P S • abWord (a + b) b n S =
      ∑ S ∈ (Ioo 0 n).powerset, flagF P S • abWord a b n S := by
  simp only [sum_smul_abWord_add_self_left, sum_powerset_flagH, natCast_zsmul]

/-- The **ab-index** of a finite bounded graded poset `P` with `grade ℕ ⊥ = 0`, with coefficients
in `R`: the noncommutative polynomial `∑_{S ⊆ (0, n)} β(S) u_S` in the letters `a = ι 0` and
`b = ι 1`, where `n = grade ℕ ⊤` is the rank and `β` is the flag h-vector of `P`.

When the grade of `⊥` is `0`, as it is under `GradeMinOrder ℕ P`, this is the ab-index of Stanley
(*Enumerative Combinatorics*, Volume 1, §3.17): in §3.1 the rank function is `0` on minimal
elements. The definition assumes only `GradeOrder ℕ P`, which allows `⊥` to have any grade, and it
always takes the grade of `⊤` as `n`. When the grade of `⊥` is not `0`, the value may differ from
the ab-index. For example, the two-element chain has ab-index `1`, which is the value for the grades
`0` and `1`, but for the grades `1` and `2` the value is `a`. -/
noncomputable def abIndex (R : Type*) [CommRing R] [OrderTop P] : FreeAlgebra R (Fin 2) :=
  ∑ S ∈ (Ioo 0 (grade ℕ (⊤ : P))).powerset,
    flagH P S • abWord (FreeAlgebra.ι R 0) (FreeAlgebra.ι R 1) (grade ℕ (⊤ : P)) S

theorem abIndex_def (R : Type*) [CommRing R] [OrderTop P] :
    abIndex P R = ∑ S ∈ (Ioo 0 (grade ℕ (⊤ : P))).powerset,
      flagH P S • abWord (FreeAlgebra.ι R 0) (FreeAlgebra.ι R 1) (grade ℕ (⊤ : P)) S := by
  rw [abIndex]

/-- Extending the scalars of the ab-index with coefficients in `R` gives the ab-index with
coefficients in the larger ring. -/
@[simp]
theorem lift_ι_abIndex (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [OrderTop P] : FreeAlgebra.lift R (FreeAlgebra.ι S) (abIndex P R) = abIndex P S := by
  simp only [abIndex_def, map_sum, map_zsmul, map_abWord, lift_ι_apply]

variable {P} in
/-- An order isomorphism that preserves the grade preserves the ab-index. -/
theorem _root_.OrderIso.abIndex_eq {Q : Type*} [PartialOrder Q] [GradeOrder ℕ Q] [OrderTop P]
    [OrderTop Q] (e : P ≃o Q) (he : ∀ x, grade ℕ (e x) = grade ℕ x) (R : Type*) [CommRing R] :
    abIndex P R = abIndex Q R := by
  simp only [abIndex_def, e.flagH_eq he, ← e.map_top, he]

end FlagVectors

/-- Encoding the flag h-vector of a graded poset gives `abIndex`. -/
@[simp]
theorem flagPolynomial_flagH (P R : Type*) [PartialOrder P] [GradeOrder ℕ P]
    [OrderTop P] [CommRing R] :
    flagPolynomial R (grade ℕ (⊤ : P)) (fun S => (flagH P S : R)) = abIndex P R := by
  simp only [flagPolynomial_apply, abIndex_def, Int.cast_smul_eq_zsmul]

/-- Encoding the flag h-vector of a graded poset, extended by zero outside the interior rank sets,
gives `abIndex`. -/
@[simp]
theorem flagPolynomial_ite_flagH (P R : Type*) [PartialOrder P] [GradeOrder ℕ P]
    [OrderTop P] [CommRing R] :
    flagPolynomial R (grade ℕ (⊤ : P))
      (fun S => if S ⊆ Ioo 0 (grade ℕ (⊤ : P)) then (flagH P S : R) else 0) = abIndex P R := by
  rw [← flagPolynomial_flagH, flagPolynomial_eq_iff]
  exact fun S hS => ite_eq_left hS

/-- The value of `abIndex` is homogeneous of degree `grade ℕ ⊤ - 1`, in natural-number subtraction.
When `⊥` has grade `0`, the grade of `⊤` is the rank. -/
theorem abIndex_mem_wordSpan (P R : Type*) [PartialOrder P] [GradeOrder ℕ P]
    [OrderTop P] [CommRing R] :
    abIndex P R ∈ wordSpan R (ι R) (fun _ => 1) (grade ℕ (⊤ : P) - 1) := by
  rw [← flagPolynomial_flagH]
  exact flagPolynomial_mem_wordSpan R _ _

section ChainSums

variable {P A : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
  [GradeMinOrder ℕ P] [Semiring A]

/-- The sum of the words `abWord a b (grade ℕ u) (C.image (grade ℕ))` over the chains `C` from `⊥`
to `u`. For a chain `⊥ = t₀ < t₁ < ⋯ < t_k = u` with steps of heights `r₁, …, r_k ≥ 1`, this word
is `a ^ (r₁ - 1) * b * a ^ (r₂ - 1) * b * ⋯ * b * a ^ (r_k - 1)`. -/
noncomputable def abChainSum [OrderBot P] (a b : A) (u : P) : A :=
  ∑ C ∈ chainsBetween ⊥ u, abWord a b (grade ℕ u) (C.image (grade ℕ))

theorem abChainSum_def [OrderBot P] (a b : A) (u : P) :
    abChainSum a b u = ∑ C ∈ chainsBetween ⊥ u, abWord a b (grade ℕ u) (C.image (grade ℕ)) := by
  rw [abChainSum]

@[simp]
theorem abChainSum_bot [OrderBot P] (a b : A) : abChainSum a b (⊥ : P) = 1 := by
  simp [abChainSum_def, chainsBetween_self, abWord_def, List.Ico.eq_nil_of_le]

/-- Ring homomorphisms act on the sums of the words of chains letter by letter. -/
@[simp]
theorem map_abChainSum [OrderBot P] {B F : Type*} [Semiring B] [FunLike F A B] [RingHomClass F A B]
    (φ : F) (a b : A) (u : P) : φ (abChainSum a b u) = abChainSum (φ a) (φ b) u := by
  simp only [abChainSum_def, map_sum, map_abWord]

/-- The word of a chain from `⊥` to `y < u`, extended by the step from `y` to `u`. -/
private theorem abWord_image_insert [OrderBot P] (a b : A) {y u : P} (hy : ⊥ < y) (hyu : y < u)
    {D : Finset P} (hD : D ∈ chainsBetween ⊥ y) :
    abWord a b (grade ℕ u) ((insert u D).image (grade ℕ)) =
      abWord a b (grade ℕ y) (D.image (grade ℕ)) * b * a ^ (grade ℕ u - grade ℕ y - 1) := by
  obtain ⟨hsub, -, -, hyD⟩ := mem_chainsBetween.1 hD
  have hlt : ∀ i ∈ (D.erase y).image (grade ℕ), i < grade ℕ y := by
    intro i hi
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hi
    exact grade_strictMono
      ((mem_Icc.1 (hsub (mem_of_mem_erase hz))).2.lt_of_ne (ne_of_mem_erase hz))
  have hpos : 0 < grade ℕ y := by
    simpa using (grade_strictMono hy : grade ℕ (⊥ : P) < grade ℕ y)
  have hD' : D.image (grade ℕ) = insert (grade ℕ y) ((D.erase y).image (grade ℕ)) := by
    rw [← image_insert, insert_erase hyD]
  rw [image_insert, abWord_congr a b (T := D.image (grade ℕ)) fun i hi => by
      simp [(mem_Ioo.1 hi).2.ne], hD', abWord_insert_of_lt a b hpos (grade_strictMono hyu) hlt]
  congr 2
  exact abWord_congr a b fun i hi => by simp [(mem_Ioo.1 hi).2.ne]

/-- Removing the last step of a chain gives a recursion for the sums of the words of chains: for
`u ≠ ⊥`, either the chain has a single step, or its last step starts at some `t ∈ (⊥, u)`. -/
theorem abChainSum_eq_add_sum_Ioo [OrderBot P] (a b : A) {u : P} (hu : u ≠ ⊥) :
    abChainSum a b u = a ^ (grade ℕ u - 1) +
      ∑ t ∈ Ioo ⊥ u, abChainSum a b t * b * a ^ (grade ℕ u - grade ℕ t - 1) := by
  rw [abChainSum_def, sum_chainsBetween_eq_sum_Ico hu.symm,
    ← insert_left_Ioo (bot_lt_iff_ne_bot.2 hu), sum_insert left_notMem_Ioo]
  congr 1
  · rw [chainsBetween_self, sum_singleton, ← abWord_empty a b]
    exact abWord_congr a b fun i hi => by simp [(mem_Ioo.1 hi).1.ne', (mem_Ioo.1 hi).2.ne]
  · refine sum_congr rfl fun t ht => ?_
    rw [abChainSum_def, sum_mul, sum_mul]
    exact sum_congr rfl fun D hD =>
      abWord_image_insert a b (mem_Ioo.1 ht).1 (mem_Ioo.1 ht).2 hD

/-- The ab-index of a finite bounded graded poset is the sum, over the chains
`⊥ = t₀ < t₁ < ⋯ < t_k = ⊤`, of the products
`(a - b) ^ (r₁ - 1) * b * (a - b) ^ (r₂ - 1) * b * ⋯ * b * (a - b) ^ (r_k - 1)`, where `r_i` is the
difference of the grades of `t_i` and `t_{i-1}`. -/
theorem abIndex_eq_abChainSum (R : Type*) [CommRing R] [BoundedOrder P] :
    abIndex P R =
      abChainSum (FreeAlgebra.ι R 0 - FreeAlgebra.ι R 1) (FreeAlgebra.ι R (1 : Fin 2)) (⊤ : P) := by
  have h := sum_flagH_smul_abWord_add_self_left P
    (FreeAlgebra.ι R (0 : Fin 2) - FreeAlgebra.ι R 1) (FreeAlgebra.ι R 1) (grade ℕ (⊤ : P))
  rw [sub_add_cancel] at h
  rw [abIndex_def, h, ← sum_chainsBetween_bot_top_eq_sum_flagF_smul, abChainSum_def]
  simp

end ChainSums

end TauCeti
