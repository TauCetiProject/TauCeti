/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PPartition.GeneratingFunction
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.Algebra.Order.Antidiag.Pi
import TauCeti.Combinatorics.Enumerative.PPartition.Chain

/-!
# Functions compatible with a permutation

Let `σ` be a permutation of `Fin n`. A function `f : Fin n → T` to an ordered type is
*`σ`-compatible* (`Equiv.Perm.IsCompatible`) when

`f (σ 0) ≥ f (σ 1) ≥ ⋯ ≥ f (σ (n - 1))`,

with a strict inequality `f (σ j) > f (σ (j + 1))` at every descent `j` of `σ`, that is, whenever
`σ (j + 1) < σ j`. In other words, `f` is an order-reversing P-partition of the chain
`σ 0 < σ 1 < ⋯ < σ (n - 1)` (`Equiv.Perm.isCompatible_iff_isPPartition`).

For a linear order `T`, every function is compatible with exactly one permutation, its descending
stable sort `Tuple.sortDesc f` (`Equiv.Perm.isCompatible_iff_eq_sortDesc`). So the functions
`Fin n → T` are the disjoint union, over the permutations `σ`, of the `σ`-compatible ones
(`TauCeti.sigmaIsCompatibleEquiv`). Counting the `σ`-compatible functions by the size of the
alphabet records the number of descents of `σ`, and counting those with values in `ℕ` by their sum
records its major index. Summed over all permutations, such counts give identities for the
distributions of these two statistics.

## Main definitions

* `Equiv.Perm.IsCompatible σ f`: the function `f` is `σ`-compatible.
* `TauCeti.sigmaIsCompatibleEquiv`: the pairs of a permutation `σ` and a `σ`-compatible function
  are the functions.

## Main results

* `Equiv.Perm.isCompatible_iff_antitone_and_lt`: the inequalities between all pairs of positions,
  instead of adjacent ones.
* `Equiv.Perm.isCompatible_iff_isPPartition`: compatible functions are P-partitions of a chain.
* `Equiv.Perm.isCompatible_iff_eq_sortDesc`, `Equiv.Perm.isCompatible_iff_standardize_eq`,
  `Tuple.existsUnique_isCompatible`: every function is compatible with exactly one permutation.
* `Equiv.Perm.card_filter_isCompatible`: the number of `σ`-compatible functions with values in a
  finite linear order.
* `Equiv.Perm.mk_card_isCompatible_mul_one_sub_X_pow`: the generating function of the numbers of
  `σ`-compatible functions with values in `Fin m`, for `m ≥ 1`.
* `Equiv.Perm.mk_card_isCompatible_mul_prod_one_sub_X_pow`: the generating function of the
  `σ`-compatible functions with values in `ℕ`, by their sum.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.4, Definition 1.4.10,
  Lemmas 1.4.11 and 1.4.12, and equations (1.45)–(1.47), (1.50) and (1.51).
* AxiomMath/EnumerativeCombinatorics, `EnumerativeCombinatorics/Permutation/CompatibleFunction.lean`
  and `EnumerativeCombinatorics/Definitions.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Colin Defant, Apache-2.0): the definition follows
  `IsCompatible` there, and the statements follow `existsUnique_isCompatible`,
  `card_compatibleSetBounded`, `powerSeries_card_compatibleSetBounded`,
  `powerSeries_ncard_compatibleSet` and `exists_equiv_sigma_compatibleSet`. The proof of
  `Equiv.Perm.mk_card_isCompatible_mul_one_sub_X_pow` follows
  `powerSeries_card_compatibleSetBounded`; the other proofs go through P-partitions.
-/

public section

open Finset OrderDual TauCeti

namespace Equiv.Perm

variable {n : ℕ} {T : Type*} {σ : Perm (Fin n)} {f : Fin n → T}

section Preorder

variable [Preorder T]

/-- A function `f : Fin n → T` is **`σ`-compatible**, for a permutation `σ` of `Fin n`, when
`f (σ (j + 1)) ≤ f (σ j)` for all `j` with `j + 1 < n`, with strict inequality whenever `j` is a
descent of `σ`, that is, `σ (j + 1) < σ j`. -/
def IsCompatible (σ : Perm (Fin n)) (f : Fin n → T) : Prop :=
  ∀ (j : ℕ) (h : j + 1 < n), f (σ ⟨j + 1, h⟩) ≤ f (σ ⟨j, by omega⟩) ∧
    (σ ⟨j + 1, h⟩ < σ ⟨j, by omega⟩ → f (σ ⟨j + 1, h⟩) < f (σ ⟨j, by omega⟩))

/-- The defining inequalities of a `σ`-compatible function, between adjacent positions. -/
theorem isCompatible_def (σ : Perm (Fin n)) (f : Fin n → T) :
    σ.IsCompatible f ↔ ∀ (j : ℕ) (h : j + 1 < n), f (σ ⟨j + 1, h⟩) ≤ f (σ ⟨j, by omega⟩) ∧
      (σ ⟨j + 1, h⟩ < σ ⟨j, by omega⟩ → f (σ ⟨j + 1, h⟩) < f (σ ⟨j, by omega⟩)) :=
  Iff.rfl

/-- **Compatible functions are P-partitions of a chain**: `f` is `σ`-compatible exactly when the
word `f ∘ σ`, with its values in the reversed order, is a P-partition of the chain `Fin n` labelled
by `σ`. -/
theorem isCompatible_iff_isPPartition :
    σ.IsCompatible f ↔ IsPPartition σ (toDual ∘ f ∘ σ) := by
  cases n with
  | zero => simp [isCompatible_def, isPPartition_fin_iff_monotone_descentSet, Subsingleton.monotone]
  | succ k =>
    rw [isCompatible_def, isPPartition_fin_iff, Fin.forall_iff]
    simp only [Nat.succ_lt_succ_iff, Function.comp_apply, toDual_le_toDual, toDual_lt_toDual,
      Fin.succ_mk, Fin.castSucc_mk]

/-- A function `f` is `σ`-compatible exactly when `f ∘ σ` is antitone and strictly decreases along
every inversion of `σ`. -/
theorem isCompatible_iff_antitone_and_lt :
    σ.IsCompatible f ↔ Antitone (f ∘ σ) ∧ ∀ i j, i < j → σ j < σ i → f (σ j) < f (σ i) := by
  rw [isCompatible_iff_isPPartition, ← monotone_toDual_comp_iff]
  exact ⟨fun h ↦ ⟨h.monotone, fun _ _ hij hσ ↦ toDual_lt_toDual.mp (h.lt hij hσ)⟩,
    fun h ↦ ⟨h.1, fun i j hij hσ ↦ toDual_lt_toDual.mpr (h.2 i j hij hσ)⟩⟩

/-- A `σ`-compatible function weakly decreases along `σ`. -/
theorem IsCompatible.antitone (h : σ.IsCompatible f) : Antitone (f ∘ σ) :=
  (isCompatible_iff_antitone_and_lt.mp h).1

/-- A `σ`-compatible function strictly decreases along every inversion of `σ`. -/
theorem IsCompatible.lt (h : σ.IsCompatible f) {i j : Fin n} (hij : i < j) (hσ : σ j < σ i) :
    f (σ j) < f (σ i) :=
  (isCompatible_iff_antitone_and_lt.mp h).2 i j hij hσ

/-- The functions compatible with the identity are the antitone functions. -/
@[simp]
theorem isCompatible_one_iff : (1 : Perm (Fin n)).IsCompatible f ↔ Antitone f := by
  simpa [isCompatible_iff_antitone_and_lt] using fun _ i j hij hji ↦ absurd hij hji.not_gt

/-- Changing the alphabet along an order embedding preserves compatibility. -/
theorem isCompatible_comp_iff {U : Type*} [Preorder U] (e : T ↪o U) :
    σ.IsCompatible (e ∘ f) ↔ σ.IsCompatible f := by
  simp [isCompatible_def]

/-- Reading the positions backwards and the labels `σ i` in the reversed order turns `σ`-compatible
functions into P-partitions without reversing the order of the values. -/
private theorem isCompatible_iff_isPPartition_comp_rev :
    σ.IsCompatible f ↔ IsPPartition (toDual ∘ σ ∘ Fin.rev) (f ∘ σ ∘ Fin.rev) := by
  rw [isCompatible_iff_isPPartition, ← isPPartition_orderDual_iff]
  -- the values are now in `Tᵒᵈᵒᵈ`, which is `T` by definition (`OrderIso.dualDual`)
  exact ⟨fun h ↦ h.comp Fin.revOrderIso.symm.strictMono,
    fun h ↦ .of_comp (w := Fin.revOrderIso.symm.toEquiv) Fin.revOrderIso.strictMono h⟩

end Preorder

section LinearOrder

variable [LinearOrder T]

/-- A function `f` is `σ`-compatible exactly when `σ⁻¹` is the standardization of `f` for the
reversed order of the letters. -/
theorem isCompatible_iff_standardize_eq :
    σ.IsCompatible f ↔ Tuple.standardize (toDual ∘ f) = σ⁻¹ := by
  rw [Tuple.standardize_eq_iff_isPPartition, inv_inv, isCompatible_iff_isPPartition,
    Function.comp_assoc]

/-- A function `f` is `σ`-compatible exactly when `σ` is the descending stable sort of `f`. -/
theorem isCompatible_iff_eq_sortDesc : σ.IsCompatible f ↔ σ = Tuple.sortDesc f := by
  rw [isCompatible_iff_standardize_eq, Tuple.standardize_def, inv_inj, eq_comm, Tuple.sortDesc]

instance : Decidable (σ.IsCompatible f) :=
  decidable_of_iff _ isCompatible_iff_eq_sortDesc.symm

/-- **Stanley's Lemma 1.4.12(a)**: for a finite linear order `T` with `m` elements and a permutation
`σ` of `Fin n` with `d` descents, the number of `σ`-compatible functions `Fin n → T` is the number
of multisets of size `n` drawn from `m - d` elements. The subtraction is truncated: for `n ≥ 1` and
`m ≤ d` there are no such functions. -/
theorem card_filter_isCompatible (σ : Perm (Fin n)) (T : Type*) [LinearOrder T] [Fintype T] :
    #{f : Fin n → T | σ.IsCompatible f} =
      (Fintype.card T - #(descentSet σ)).multichoose n := by
  have h : #{f : Fin n → T | σ.IsCompatible f} =
      #{f : Fin n → Tᵒᵈ | Tuple.standardize f = σ⁻¹} :=
    card_equiv (Equiv.arrowCongr (Equiv.refl _) toDual) fun f ↦ by
      have hf : Equiv.arrowCongr (Equiv.refl _) toDual f = toDual ∘ f := by
        ext i
        simp
      simp [hf, isCompatible_iff_standardize_eq]
  rw [h, Tuple.card_filter_standardize_eq, inv_inv, Fintype.card_orderDual, Nat.multichoose_eq]
  obtain hd | hd := le_total #(descentSet σ) (Fintype.card T)
  · congr 1
    omega
  · cases n with
    | zero => simp
    | succ n => rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

end LinearOrder

section GeneratingFunction

open PowerSeries

variable (σ : Perm (Fin n)) (R : Type*) [CommRing R]

/-- **The generating function of the numbers of compatible functions**: for a permutation `σ` of
`Fin n` with `d` descents, the numbers `a_m` of `σ`-compatible functions `Fin n → Fin m` satisfy
`(∑_(m ≥ 1) a_m x^m) (1 - x)^(n + 1) = x^(1 + d)`. -/
theorem mk_card_isCompatible_mul_one_sub_X_pow :
    PowerSeries.mk (fun m ↦ if m = 0 then 0 else (#{f : Fin n → Fin m | σ.IsCompatible f} : R)) *
      (1 - X) ^ (n + 1) = X ^ (1 + #(descentSet σ)) := by
  have h : PowerSeries.mk (fun m ↦ if m = 0 then 0 else
        (#{f : Fin n → Fin m | σ.IsCompatible f} : R)) =
      X ^ (1 + #(descentSet σ)) * PowerSeries.mk fun m ↦ ((n + m).choose n : R) := by
    have hd : #(descentSet σ) ≤ n - 1 := by simpa using card_le_card (descentSet_subset_range σ)
    ext m
    rw [coeff_mk, coeff_X_pow_mul', coeff_mk, card_filter_isCompatible, Fintype.card_fin,
      Nat.multichoose_eq]
    split_ifs with h₀ h₁ h₁
    · omega
    · rfl
    · congr 2
      omega
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [h, mul_assoc, mk_add_choose_mul_one_sub_pow_eq_one, mul_one]

/-- **The generating function of the compatible functions by their sum**: for a permutation `σ` of
`Fin n`, the numbers `a_k` of `σ`-compatible functions `f : Fin n → ℕ` with `∑ i, f i = k` satisfy
`(∑_k a_k q^k) ∏_(i=1)^n (1 - q^i) = q^(maj(σ))`, where `maj(σ)` is the major index of `σ`. -/
theorem mk_card_isCompatible_mul_prod_one_sub_X_pow :
    PowerSeries.mk (fun k ↦ (#{f ∈ piAntidiag (univ : Finset (Fin n)) k | σ.IsCompatible f} : R)) *
      ∏ i ∈ range n, (1 - X ^ (i + 1)) = X ^ maj (descentSet σ) := by
  classical
  rw [← comaj_descentSet_toDual_comp_rev, ← pPartitionGenFun_fin_mul_prod_one_sub_X_pow]
  congr 1
  ext k
  rw [coeff_mk, coeff_pPartitionGenFun]
  congr 1
  -- reading `f` along `σ`, backwards, preserves the sum
  simpa [Function.comp_def, isCompatible_iff_isPPartition_comp_rev] using
    card_filter_piAntidiag_univ_comp k (Fin.revPerm.trans σ)
      (IsPPartition (toDual ∘ σ ∘ Fin.rev))

end GeneratingFunction

end Equiv.Perm

namespace Tuple

variable {n : ℕ} {T : Type*} [LinearOrder T]

/-- Every function is compatible with its descending stable sort. -/
@[simp]
theorem isCompatible_sortDesc (f : Fin n → T) : (sortDesc f).IsCompatible f :=
  Equiv.Perm.isCompatible_iff_eq_sortDesc.mpr rfl

/-- **Stanley's Lemma 1.4.11**: every function from `Fin n` to a linear order is compatible with
exactly one permutation, its descending stable sort. -/
theorem existsUnique_isCompatible (f : Fin n → T) :
    ∃! σ : Equiv.Perm (Fin n), σ.IsCompatible f := by
  simp [Equiv.Perm.isCompatible_iff_eq_sortDesc]

end Tuple

namespace TauCeti

/-- **The functions `Fin n → T` are the disjoint union, over the permutations `σ`, of the
`σ`-compatible ones**: forgetting `σ` is a bijection from the pairs of a permutation `σ` and a
`σ`-compatible function onto the functions. Its inverse sends `f` to the pair of the descending
stable sort `Tuple.sortDesc f` and `f`. -/
def sigmaIsCompatibleEquiv (n : ℕ) (T : Type*) [LinearOrder T] :
    (Σ σ : Equiv.Perm (Fin n), {f : Fin n → T // σ.IsCompatible f}) ≃ (Fin n → T) :=
  (Equiv.sigmaCongrRight fun _ ↦ Equiv.subtypeEquivRight fun _ ↦
    Equiv.Perm.isCompatible_iff_eq_sortDesc.trans eq_comm).trans
    (Equiv.sigmaFiberEquiv Tuple.sortDesc)

variable {n : ℕ} {T : Type*} [LinearOrder T]

/-- The bijection `TauCeti.sigmaIsCompatibleEquiv` forgets the permutation. -/
@[simp]
theorem sigmaIsCompatibleEquiv_apply
    (x : Σ σ : Equiv.Perm (Fin n), {f : Fin n → T // σ.IsCompatible f}) :
    sigmaIsCompatibleEquiv n T x = x.2 :=
  (rfl)

/-- The inverse of `TauCeti.sigmaIsCompatibleEquiv` pairs a function with its descending stable
sort. -/
@[simp]
theorem sigmaIsCompatibleEquiv_symm_apply (f : Fin n → T) :
    (sigmaIsCompatibleEquiv n T).symm f = ⟨Tuple.sortDesc f, f, Tuple.isCompatible_sortDesc f⟩ :=
  (rfl)

end TauCeti
