/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Character.Relabel
public import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Character.Laurent
import TauCeti.Algebra.MonoidAlgebra.RingInverse
import TauCeti.RingTheory.MvPolynomial.PermInvariant.FiberSubgroup.Generators
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# Functions on a split torus symmetric in blocks of coordinates

The coordinate ring of the split torus with coordinates `t i`, for `i` in a finite type `sigma`, is
the group algebra `R[ℤ^sigma]` of its character lattice, a Laurent polynomial ring. Let `f` label
the coordinates. This file gives generators for the functions fixed by the relabelling of the
characters along every permutation in `TauCeti.fiberSubgroup f`, that is, along those preserving the
labels: the coefficients of the polynomials `∏ (X - t i)`, the product being over the coordinates
with a fixed label, and the inverse of the product of all the coordinates
(`TauCeti.SplitTorus.mem_adjoin_of_forall_domCongr_characterRelabel_eq`).

These are the Weyl-invariant functions on the diagonal torus of a block-diagonal subgroup of `GL_N`,
and the generators are the restrictions of the coefficients of the characteristic polynomials of the
blocks and of the inverse of the determinant.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2.
-/

public section

open Polynomial

namespace TauCeti.SplitTorus

variable {sigma κ : Type*} [Fintype sigma] [DecidableEq κ] {R : Type*} [CommRing R]

/-- **Generators for the functions on a split torus symmetric in each block of coordinates.** Let
`f` label the coordinates `t i` of a split torus. A function on the torus fixed by the relabellings
of the characters along the permutations preserving `f` is a polynomial in the coefficients of the
products `∏ (X - t i)` over the coordinates with a fixed label and the inverse of the product of all
the coordinates. -/
theorem mem_adjoin_of_forall_domCongr_characterRelabel_eq (f : sigma → κ)
    {p : MonoidAlgebra R (Multiplicative (sigma →₀ ℤ))}
    (hp : ∀ e ∈ fiberSubgroup f,
      MonoidAlgebra.domCongr R R (characterRelabel e) p = p) :
    p ∈ Algebra.adjoin R (insert
      (MonoidAlgebra.single (Multiplicative.ofAdd (-∑ i, Finsupp.single i (1 : ℤ))) (1 : R))
      (Set.range fun x : κ × ℕ ↦ (∏ i : {i // f i = x.1}, (X - C (MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (i : sigma) (1 : ℤ))) (1 : R)))).coeff x.2)) := by
  let φ := AddMonoidAlgebra.toMultiplicativeAlgEquiv R R (sigma →₀ ℤ)
  have hx := mem_adjoin_of_forall_laurentRenameEquiv_eq (R := R) (S := LaurentRing R sigma)
    (f := f) (x := φ.symm p) fun e he ↦ φ.injective <| by
      rw [toMultiplicativeAlgEquiv_laurentRenameEquiv, AlgEquiv.apply_symm_apply, hp e he]
  -- Transport the generators of the Laurent polynomials to the group algebra.
  rw [← φ.apply_symm_apply p]
  refine (Algebra.adjoin_le (Set.insert_subset ?_ ?_) :
    Algebra.adjoin R _ ≤ (Algebra.adjoin R _).comap φ.toAlgHom) hx
  · -- The inverse of the product of the variables is a monomial.
    refine Algebra.subset_adjoin (Set.mem_insert_iff.2 (Or.inl ?_))
    have h := congrArg φ (IsLocalization.Away.mul_invSelf (S := LaurentRing R sigma)
      (∏ i, MvPolynomial.X i : MvPolynomial sigma R))
    rw [map_mul, map_one, LaurentRing.algebraMap_eq_toLaurent,
      toMultiplicativeAlgEquiv_toLaurent] at h
    refine ((Ring.eq_mul_inverse_iff_mul_eq _ 1 _ (.of_mul_eq_one _ h)).2
      ((mul_comm _ _).trans h)).trans ?_
    rw [one_mul]
    simp only [map_prod, MvPolynomial.aeval_X, ← MonoidAlgebra.of_apply]
    rw [← map_prod, ← ofAdd_sum, ofAdd_neg]
    exact MonoidAlgebra.ringInverse_single_one _
  · rintro _ ⟨⟨k, j⟩, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgEquiv.toAlgHom_apply,
      LaurentRing.algebraMap_eq_toLaurent,
      toMultiplicativeAlgEquiv_toLaurent, MvPolynomial.aeval_rename]
    obtain hj | hj := le_or_gt j (Fintype.card {i // f i = k})
    · rw [MvPolynomial.aeval_esymm_eq_coeff_prod_X_sub_C _ hj]
      refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (Algebra.subset_adjoin
        (Set.mem_insert_of_mem _ ⟨(k, Fintype.card {i // f i = k} - j), rfl⟩))
    · simp [MvPolynomial.esymm_eq_zero_of_card_lt, hj]

end TauCeti.SplitTorus
