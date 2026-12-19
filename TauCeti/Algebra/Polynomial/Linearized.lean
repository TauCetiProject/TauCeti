/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.Polynomial.PermutationPolynomial
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Polynomial.Roots

/-!
# Linearized polynomials

A *`q`-polynomial*, or linearized polynomial, is a polynomial `L = ∑ aᵢ X ^ (q ^ i)`: every exponent
that occurs in it is a power of `q`. Let `q` be the number of elements of a finite field `K` and let
the coefficients of `L` lie in a commutative ring `F`. Then `L` defines a `K`-linear map on every
commutative `F`-algebra that is also a `K`-algebra. So the roots of `L` in an extension form a
`K`-subspace. Suppose now that `F` is a `K`-algebra. Since `L(X + β) = L(X)` for a root `β`, all
roots have the same multiplicity, that of the root `0`. If `F` is finite, then `L` permutes `F`
exactly when `0` is its only root in `F`.

The theorem `Polynomial.aeval_C_X_add_Y_eq_iff_mem_span` describes the additive polynomials in prime
characteristic `p` as the linear combinations of the `X ^ (p ^ i)`, the case where `q` is prime.

## Main definitions

* `Polynomial.IsLinearized q L`: every exponent occurring in `L` is a power of `q`.
* `Polynomial.IsLinearized.aevalLinearMap`: the `K`-linear map `β ↦ L(β)` of a `q`-polynomial.

## Main results

* `Polynomial.IsLinearized.aeval_add`, `Polynomial.IsLinearized.aeval_smul`: additivity and
  homogeneity.
* `Polynomial.IsLinearized.exists_submodule_eq_rootSet`: the roots form a `K`-subspace.
* `Polynomial.IsLinearized.rootMultiplicity_eq_natTrailingDegree`: the multiplicity of each root is
  the trailing degree, which is a power of `q` when `L ≠ 0`
  (`Polynomial.IsLinearized.exists_natTrailingDegree_eq_pow`).
* `Polynomial.IsLinearized.natTrailingDegree_mul_ncard_rootSet`: the number of roots.
* `Polynomial.IsLinearized.isPermutationPolynomial_iff`: the permutation criterion.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Definition 3.49 and Theorem 3.50, p. 108, and
  Theorem 7.9, p. 351.

Adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), file
`POLY/FiniteField/Linearized.lean`.
-/

public section

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R] {q : ℕ} {L M : R[X]}

/-- A polynomial `L` is a **`q`-polynomial**, or linearized polynomial, if it has the form
`∑ aᵢ X ^ (q ^ i)`: every exponent occurring in `L` is a power of `q`. -/
def IsLinearized (q : ℕ) (L : R[X]) : Prop :=
  ∀ n ∈ L.support, ∃ i : ℕ, n = q ^ i

/-- Unfolding lemma for `Polynomial.IsLinearized`. -/
theorem isLinearized_iff : IsLinearized q L ↔ ∀ n ∈ L.support, ∃ i : ℕ, n = q ^ i :=
  Iff.rfl

/-- The zero polynomial is a `q`-polynomial. -/
@[simp]
theorem isLinearized_zero (q : ℕ) : IsLinearized q (0 : R[X]) := by
  simp [isLinearized_iff]

/-- The monomials `a X ^ (q ^ i)` are `q`-polynomials. -/
theorem isLinearized_monomial (q i : ℕ) (a : R) : IsLinearized q (monomial (q ^ i) a) :=
  fun _ hn ↦ ⟨i, Finset.mem_singleton.mp (support_monomial_subset _ _ hn)⟩

/-- The powers `X ^ (q ^ i)` are `q`-polynomials. -/
theorem isLinearized_X_pow (q i : ℕ) : IsLinearized q (X ^ q ^ i : R[X]) := by
  rw [X_pow_eq_monomial]
  exact isLinearized_monomial q i 1

/-- The variable `X = X ^ (q ^ 0)` is a `q`-polynomial. -/
@[simp]
theorem isLinearized_X (q : ℕ) : IsLinearized q (X : R[X]) := by
  simpa using isLinearized_X_pow (R := R) q 0

/-- Sums of `q`-polynomials are `q`-polynomials. -/
theorem IsLinearized.add (hL : IsLinearized q L) (hM : IsLinearized q M) :
    IsLinearized q (L + M) := fun n hn ↦ by
  classical
  exact (Finset.mem_union.mp (support_add hn)).elim (hL n) (hM n)

/-- Scalar multiples of `q`-polynomials are `q`-polynomials. -/
theorem IsLinearized.C_mul (hL : IsLinearized q L) (a : R) : IsLinearized q (C a * L) :=
  fun n hn ↦ hL n (support_smul a L (by rwa [smul_eq_C_mul]))

/-- Finite sums of `q`-polynomials are `q`-polynomials. -/
theorem isLinearized_sum {ι : Type*} (s : Finset ι) {f : ι → R[X]}
    (h : ∀ i ∈ s, IsLinearized q (f i)) : IsLinearized q (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsLinearized q) (fun _ _ ↦ .add) (isLinearized_zero q) h

/-- The trailing degree of a nonzero `q`-polynomial is a power of `q`. -/
theorem IsLinearized.exists_natTrailingDegree_eq_pow (hL : IsLinearized q L) (hL0 : L ≠ 0) :
    ∃ i : ℕ, L.natTrailingDegree = q ^ i :=
  hL _ (natTrailingDegree_mem_support_of_ne_zero hL0)

/-- For `q ≠ 0`, the trailing degree of a `q`-polynomial is `1` exactly when the coefficient of
`X` is not zero. -/
theorem IsLinearized.natTrailingDegree_eq_one_iff (hL : IsLinearized q L) (hq : q ≠ 0) :
    L.natTrailingDegree = 1 ↔ L.coeff 1 ≠ 0 := by
  -- the exponent `0` is not a power of `q ≠ 0`, so the constant coefficient vanishes
  have h0 : L.coeff 0 = 0 := by
    by_contra h
    obtain ⟨i, hi⟩ := hL 0 (mem_support_iff.2 h)
    exact pow_ne_zero i hq hi.symm
  simpa [h0] using Polynomial.natTrailingDegree_eq_one_iff (p := L)

end Semiring

section Ring

variable {R : Type*} [Ring R] {q : ℕ} {L M : R[X]}

/-- The negative of a `q`-polynomial is a `q`-polynomial. -/
theorem IsLinearized.neg (hL : IsLinearized q L) : IsLinearized q (-L) :=
  fun n hn ↦ hL n (by rwa [support_neg] at hn)

/-- Differences of `q`-polynomials are `q`-polynomials. -/
theorem IsLinearized.sub (hL : IsLinearized q L) (hM : IsLinearized q M) :
    IsLinearized q (L - M) := by
  rw [sub_eq_add_neg]
  exact hL.add hM.neg

end Ring

section FiniteField

variable {K F A : Type*} [Field K] [Finite K] [CommRing F] [CommRing A] [Algebra F A]
  {L : F[X]}

namespace IsLinearized

section

variable [Algebra K A]

/-- **Additivity**: for `q = |K|`, a `q`-polynomial `L` over a commutative ring `F` satisfies
`L(β + γ) = L(β) + L(γ)` in every commutative `F`-algebra that is also a `K`-algebra. -/
theorem aeval_add (hL : IsLinearized (Nat.card K) L) (β γ : A) :
    aeval (β + γ) L = aeval β L + aeval γ L := by
  have := Fintype.ofFinite K
  simp only [aeval_def, eval₂_eq_sum, Polynomial.sum_def, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨i, rfl⟩ := hL n hn
  have h := map_add (FiniteField.frobeniusAlgHom K A ^ i) β γ
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] at h
  rw [Nat.card_eq_fintype_card, h]

/-- **Homogeneity**: for `q = |K|`, a `q`-polynomial `L` over a commutative ring `F` satisfies
`L(c β) = c L(β)` for `c ∈ K` in every commutative `F`-algebra that is also a `K`-algebra. -/
theorem aeval_smul (hL : IsLinearized (Nat.card K) L) (c : K) (β : A) :
    aeval (c • β) L = c • aeval β L := by
  have := Fintype.ofFinite K
  simp only [aeval_def, eval₂_eq_sum, Polynomial.sum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨i, rfl⟩ := hL n hn
  rw [smul_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_pow, mul_smul_comm]

/-- The `K`-linear map `β ↦ L(β)` of a commutative algebra `A` over both `K` and `F` defined by a
`q`-polynomial `L` over `F`, where `q = |K|`. -/
noncomputable def aevalLinearMap (hL : IsLinearized (Nat.card K) L) (A : Type*) [CommRing A]
    [Algebra F A] [Algebra K A] : A →ₗ[K] A where
  toFun β := aeval β L
  map_add' := hL.aeval_add
  map_smul' := hL.aeval_smul

/-- The value of the linear map of a `q`-polynomial `L` at `β` is `L(β)`. -/
@[simp]
theorem aevalLinearMap_apply (hL : IsLinearized (Nat.card K) L) (β : A) :
    hL.aevalLinearMap A β = aeval β L :=
  (rfl)

/-- **The roots form a subspace**: for `q = |K|`, the roots of a nonzero `q`-polynomial over a
commutative ring `F` in a domain `E` that contains `F` and `K` form a `K`-subspace of `E`. -/
theorem exists_submodule_eq_rootSet (hL : IsLinearized (Nat.card K) L) (hL0 : L ≠ 0) (E : Type*)
    [CommRing E] [IsDomain E] [Algebra F E] [FaithfulSMul F E] [Algebra K E] :
    ∃ U : Submodule K E, (U : Set E) = L.rootSet E := by
  refine ⟨(hL.aevalLinearMap E).ker, Set.ext fun β ↦ ?_⟩
  simp [mem_rootSet_of_injective (FaithfulSMul.algebraMap_injective F E) hL0]

end

section

variable [Algebra K F]

/-- **Translation by a root**: for `q = |K|`, `L(X + β) = L(X)` for a root `β` of a `q`-polynomial
`L` over a commutative `K`-algebra. -/
theorem map_comp_X_add_C (hL : IsLinearized (Nat.card K) L) {β : A} (hβ : aeval β L = 0) :
    (L.map (algebraMap F A)).comp (X + C β) = L.map (algebraMap F A) := by
  let _ : Algebra K A := ((algebraMap F A).comp (algebraMap K F)).toAlgebra
  rw [comp_eq_aeval, aeval_map_algebraMap, hL.aeval_add, ← algebraMap_eq,
    aeval_algebraMap_apply, hβ, map_zero, add_zero, aeval_X_left_eq_map]

/-- **Equal multiplicities**: for `q = |K|`, every root of a `q`-polynomial `L` over a commutative
`K`-algebra `F` in a commutative ring containing `F` has multiplicity `natTrailingDegree L`. -/
theorem rootMultiplicity_eq_natTrailingDegree [FaithfulSMul F A]
    (hL : IsLinearized (Nat.card K) L) {β : A} (hβ : aeval β L = 0) :
    (L.map (algebraMap F A)).rootMultiplicity β = L.natTrailingDegree := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, hL.map_comp_X_add_C hβ]
  exact natTrailingDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective F A) L

/-- **The number of roots**: if a `q`-polynomial `L`, with `q = |K|`, splits in a domain `E`
containing `F`, then its number of distinct roots in `E` times its trailing degree is its degree. -/
theorem natTrailingDegree_mul_ncard_rootSet {E : Type*} [CommRing E] [IsDomain E] [Algebra F E]
    [FaithfulSMul F E] (hL : IsLinearized (Nat.card K) L)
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

/-- **Permutation criterion**: for `q = |K|`, a `q`-polynomial over a finite commutative `K`-algebra
`F` is a permutation polynomial of `F` exactly when `0` is its only root in `F`. -/
theorem isPermutationPolynomial_iff [Finite F] (hL : IsLinearized (Nat.card K) L) :
    IsPermutationPolynomial L ↔ ∀ β : F, L.eval β = 0 → β = 0 := by
  have h : (fun β : F ↦ L.eval β) = hL.aevalLinearMap F := by
    ext β
    rw [aevalLinearMap_apply, coe_aeval_eq_eval]
  rw [Polynomial.isPermutationPolynomial_iff, ← Finite.injective_iff_bijective, h,
    injective_iff_map_eq_zero]
  simp only [← h]

end

end IsLinearized

end FiniteField

end Polynomial
