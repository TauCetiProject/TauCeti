/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import TauCeti.Algebra.Polynomial.Linearized
public import TauCeti.Algebra.Polynomial.PermutationPolynomial
import TauCeti.Algebra.Polynomial.Degree.Map
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.FieldTheory.Finite.LinearPow

/-!
# Linearized polynomials over finite fields

Let `q` be the number of elements of a finite field `K` and let the coefficients of a
`q`-polynomial `L` (`Polynomial.IsLinearized`) lie in a commutative semiring `F`. Then `L` defines a
`K`-linear map on every commutative `F`-algebra that is also a `K`-algebra.
If `F` is a commutative ring and `L ≠ 0`, its roots in a domain containing `F` and `K` form a
`K`-subspace. Since `L(X + β) = L(X)` for a root `β`, all roots there have the same multiplicity,
that of the root `0`. If `F` is a finite `K`-algebra, then `L` permutes `F` exactly when `0` is its
only root in `F`.

The theorem `Polynomial.aeval_C_X_add_Y_eq_iff_mem_span` describes the additive polynomials in prime
characteristic `p` as the linear combinations of the `X ^ (p ^ i)`, the case where `q` is prime.

## Main definitions

* `Polynomial.IsLinearized.aevalLinearMap`: the `K`-linear map `β ↦ L(β)` of a `q`-polynomial.

## Main results

* `Polynomial.IsLinearized.aeval_add`, `Polynomial.IsLinearized.aeval_smul`: additivity and
  homogeneity.
* `Polynomial.IsLinearized.exists_submodule_eq_rootSet`: for `L ≠ 0`, the roots in a domain
  containing `F` and `K` form a `K`-subspace.
* `Polynomial.IsLinearized.rootMultiplicity_eq_natTrailingDegree`: the multiplicity of each root is
  the trailing degree, which is a power of `q` when `L ≠ 0`
  (`Polynomial.IsLinearized.exists_natTrailingDegree_eq_pow`).
* `Polynomial.IsLinearized.natTrailingDegree_mul_ncard_rootSet`: the number of roots.
* `Polynomial.IsLinearized.isPermutationPolynomial_iff`: the permutation criterion.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Theorem 3.50, p. 108, and Theorem 7.9, p. 351.

Adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), file
`POLY/FiniteField/Linearized.lean`.
-/

public section

namespace Polynomial

section FiniteField

variable {K F A : Type*} [Field K] [Finite K]

namespace IsLinearized

section Semiring

variable [CommSemiring F] [CommSemiring A] [Algebra F A] [Algebra K A] {L : F[X]}

/-- **Additivity**: for `q = |K|`, a `q`-polynomial `L` over a commutative semiring `F`
satisfies `L(β + γ) = L(β) + L(γ)` in every commutative `F`-algebra that is also a `K`-algebra. -/
theorem aeval_add (hL : IsLinearized (Nat.card K) L) (β γ : A) :
    aeval (β + γ) L = aeval β L + aeval γ L := by
  simp only [aeval_def, eval₂_eq_sum, Polynomial.sum_def, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨i, rfl⟩ := isLinearized_iff.1 hL n hn
  have h : (β + γ) ^ Nat.card K ^ i = β ^ Nat.card K ^ i + γ ^ Nat.card K ^ i :=
    (TauCeti.FiniteField.isLinearMap_pow_of_mem_powers K ⟨i, rfl⟩).map_add β γ
  rw [h]

/-- **Homogeneity**: for `q = |K|`, a `q`-polynomial `L` over a commutative semiring `F`
satisfies `L(c β) = c L(β)` for `c ∈ K` in every `F`-algebra that is also a `K`-algebra. -/
theorem aeval_smul {A : Type*} [Semiring A] [Algebra F A] [Algebra K A]
    (hL : IsLinearized (Nat.card K) L) (c : K) (β : A) :
    aeval (c • β) L = c • aeval β L := by
  simp only [aeval_def, eval₂_eq_sum, Polynomial.sum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨i, rfl⟩ := isLinearized_iff.1 hL n hn
  let _ := Fintype.ofFinite K
  rw [smul_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_pow, mul_smul_comm]

/-- The `K`-linear map `β ↦ L(β)` of a commutative algebra `A` over both `K` and `F` defined by a
`q`-polynomial `L` over `F`, where `q = |K|`. -/
noncomputable def aevalLinearMap (hL : IsLinearized (Nat.card K) L) (A : Type*) [CommSemiring A]
    [Algebra F A] [Algebra K A] : A →ₗ[K] A where
  toFun β := aeval β L
  map_add' := hL.aeval_add
  map_smul' := hL.aeval_smul

/-- The value of the linear map of a `q`-polynomial `L` at `β` is `L(β)`. -/
@[simp]
theorem aevalLinearMap_apply (hL : IsLinearized (Nat.card K) L) (β : A) :
    hL.aevalLinearMap A β = aeval β L :=
  (rfl)

/-- **Translation by a root**: for `q = |K|`, `L(X + β) = L(X)` for a root `β` of a `q`-polynomial
`L` evaluated in a commutative algebra over both `F` and `K`. -/
theorem map_comp_X_add_C (hL : IsLinearized (Nat.card K) L) {β : A}
    (hβ : aeval β L = 0) :
    (L.map (algebraMap F A)).comp (X + C β) = L.map (algebraMap F A) := by
  have hC : aeval (C β : A[X]) L = 0 := by
    rw [← algebraMap_eq, aeval_algebraMap_apply, hβ, map_zero]
  simp only [comp_eq_aeval, aeval_map_algebraMap, hL.aeval_add, hC, add_zero, aeval_X_left_eq_map]

/-- **Equal multiplicities**: for `q = |K|`, every root of a `q`-polynomial `L` over a commutative
semiring `F` in a commutative ring containing `F` and `K` has multiplicity `natTrailingDegree L`. -/
theorem rootMultiplicity_eq_natTrailingDegree {A : Type*} [CommRing A] [Algebra F A]
    [Algebra K A] [FaithfulSMul F A] (hL : IsLinearized (Nat.card K) L) {β : A}
    (hβ : aeval β L = 0) :
    (L.map (algebraMap F A)).rootMultiplicity β = L.natTrailingDegree := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, hL.map_comp_X_add_C hβ]
  exact natTrailingDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective F A) L

/-- **Permutation criterion**: for `q = |K|`, a `q`-polynomial over a finite commutative `K`-algebra
`F` is a permutation polynomial of `F` exactly when `0` is its only root in `F`. -/
theorem isPermutationPolynomial_iff [Algebra K F] [Finite F] (hL : IsLinearized (Nat.card K) L) :
    IsPermutationPolynomial L ↔ ∀ β : F, L.eval β = 0 → β = 0 := by
  let _ : CommRing F := (algebraMap K F).commSemiringToCommRing
  have h : (fun β : F ↦ L.eval β) = hL.aevalLinearMap F := by
    ext β
    rw [aevalLinearMap_apply, coe_aeval_eq_eval]
  rw [Polynomial.isPermutationPolynomial_iff, ← Finite.injective_iff_bijective, h,
    injective_iff_map_eq_zero]
  simp only [← h]

end Semiring

variable [CommRing F] {L : F[X]}

/-- If `L` remains nonzero over the domain `E`, its root set is the kernel of evaluation. -/
theorem coe_ker_aevalLinearMap (hL : IsLinearized (Nat.card K) L) {E : Type*}
    [CommRing E] [IsDomain E] [Algebra F E] [Algebra K E] (hL0 : L.map (algebraMap F E) ≠ 0) :
    ((hL.aevalLinearMap E).ker : Set E) = L.rootSet E := by
  ext β
  simp [mem_rootSet', hL0]

/-- **The roots form a subspace**: for `q = |K|`, the roots of a nonzero `q`-polynomial over a
commutative ring `F` in a domain `E` that contains `F` and `K` form a `K`-subspace of `E`. -/
theorem exists_submodule_eq_rootSet (hL : IsLinearized (Nat.card K) L) (hL0 : L ≠ 0) (E : Type*)
    [CommRing E] [IsDomain E] [Algebra F E] [FaithfulSMul F E] [Algebra K E] :
    ∃ U : Submodule K E, (U : Set E) = L.rootSet E :=
  ⟨_, hL.coe_ker_aevalLinearMap
    ((Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective F E)).2 hL0)⟩

/-- **The number of roots**: if a `q`-polynomial `L` over a commutative ring `F`, with `q = |K|`,
splits in a domain `E` containing `F` and `K`, then its number of distinct roots in `E` times its
trailing degree is its degree. -/
theorem natTrailingDegree_mul_ncard_rootSet {E : Type*} [CommRing E] [IsDomain E]
    [Algebra F E] [Algebra K E] [FaithfulSMul F E] (hL : IsLinearized (Nat.card K) L)
    (hs : (L.map (algebraMap F E)).Splits) :
    L.natTrailingDegree * (L.rootSet E).ncard = L.natDegree := by
  classical
  have hinj := FaithfulSMul.algebraMap_injective F E
  let P := L.map (algebraMap F E)
  have hmult (β : E) (hβ : β ∈ P.roots.toFinset) :
      P.rootMultiplicity β = L.natTrailingDegree := by
    apply hL.rootMultiplicity_eq_natTrailingDegree
    rw [← eval_map_algebraMap]
    exact isRoot_of_mem_roots (Multiset.mem_toFinset.mp hβ)
  calc
    _ = P.roots.toFinset.card • L.natTrailingDegree := by
      rw [rootSet_def, Set.ncard_coe_finset, smul_eq_mul, mul_comm]
    _ = ∑ β ∈ P.roots.toFinset, P.rootMultiplicity β :=
      (Finset.sum_eq_card_nsmul hmult).symm
    _ = P.roots.card := P.sum_rootMultiplicity_roots_toFinset_eq_card_roots
    _ = L.natDegree := hs.natDegree_eq_card_roots.symm.trans (natDegree_map_eq_of_injective hinj L)

end IsLinearized

end FiniteField

end Polynomial
