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
(`TauCeti.SplitTorus.mem_adjoin_of_forall_domCongr_characterRelabel_eq`). The coordinates of the
diagonal torus of `GL_N` are indexed by `ULift (Fin N)`; for coordinates indexed by a lifted type,
`TauCeti.SplitTorus.mem_adjoin_of_forall_domCongr_characterRelabel_permCongr_eq` is the statement in
terms of permutations and labels of the type itself.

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

universe u

variable {sigma κ : Type*} [Fintype sigma] [DecidableEq κ] {R : Type*} [CommRing R]

/-- The inverse of the product of the variables of the Laurent polynomial ring is the monomial whose
exponents are all `-1`. -/
private theorem toMultiplicativeAlgEquiv_invSelf_prod_X :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv R R (sigma →₀ ℤ)
        (IsLocalization.Away.invSelf (S := LaurentRing R sigma)
          (∏ i, MvPolynomial.X i : MvPolynomial sigma R)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (-∑ i, Finsupp.single i (1 : ℤ))) 1 := by
  have h := congrArg (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R (sigma →₀ ℤ))
    (IsLocalization.Away.mul_invSelf (S := LaurentRing R sigma)
      (∏ i, MvPolynomial.X i : MvPolynomial sigma R))
  -- The product of the variables is the monomial whose exponents are all `1`.
  simp only [map_mul, map_one, LaurentRing.algebraMap_eq_toLaurent,
    MvPolynomial.toMultiplicativeAlgEquiv_toLaurent, map_prod, MvPolynomial.aeval_X,
    ← MonoidAlgebra.of_apply] at h
  rw [← map_prod, ← ofAdd_sum] at h
  -- Both sides are inverse to that monomial.
  refine left_inv_eq_right_inv ((mul_comm _ _).trans h) ?_
  rw [ofAdd_neg, ← MonoidAlgebra.of_apply, ← map_mul, mul_inv_cancel, map_one]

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
      rw [laurentRenameEquiv_laurentRing, LaurentRing.renameEquiv_apply,
        e.toMultiplicativeAlgEquiv_rename, AlgEquiv.apply_symm_apply, hp e he]
  -- Transport the generators of the Laurent polynomials to the group algebra.
  rw [← φ.apply_symm_apply p]
  refine (Algebra.adjoin_le (Set.insert_subset ?_ ?_) :
    Algebra.adjoin R _ ≤ (Algebra.adjoin R _).comap φ.toAlgHom) hx
  · exact Algebra.subset_adjoin
      (Set.mem_insert_iff.2 (Or.inl toMultiplicativeAlgEquiv_invSelf_prod_X))
  · rintro _ ⟨⟨k, j⟩, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgEquiv.toAlgHom_apply,
      LaurentRing.algebraMap_eq_toLaurent, MvPolynomial.toMultiplicativeAlgEquiv_toLaurent,
      MvPolynomial.aeval_rename]
    obtain hj | hj := le_or_gt j (Fintype.card {i // f i = k})
    · rw [MvPolynomial.aeval_esymm_eq_coeff_prod_X_sub_C _ hj]
      refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (Algebra.subset_adjoin
        (Set.mem_insert_of_mem _ ⟨(k, Fintype.card {i // f i = k} - j), rfl⟩))
    · simp [MvPolynomial.esymm_eq_zero_of_card_lt, hj]

/-- **Generators for the functions symmetric in each block of coordinates, for lifted
coordinates.** This is `mem_adjoin_of_forall_domCongr_characterRelabel_eq` for a split torus with
coordinates `t i` indexed by `ULift ι`, in terms of a labelling `f` of `ι` and the permutations of
`ι` preserving it. -/
theorem mem_adjoin_of_forall_domCongr_characterRelabel_permCongr_eq {ι : Type*} [Fintype ι]
    (f : ι → κ) {p : MonoidAlgebra R (Multiplicative (ULift.{u} ι →₀ ℤ))}
    (hp : ∀ σ ∈ fiberSubgroup f, MonoidAlgebra.domCongr R R
      (characterRelabel (Equiv.ulift.{u}.symm.permCongr σ)) p = p) :
    p ∈ Algebra.adjoin R (insert (MonoidAlgebra.single
        (Multiplicative.ofAdd (-∑ i, Finsupp.single (ULift.up i) (1 : ℤ))) (1 : R))
      (Set.range fun x : κ × ℕ ↦ (∏ i : {i // f i = x.1}, (X - C
        (MonoidAlgebra.single (Multiplicative.ofAdd
          (Finsupp.single (ULift.up (i : ι)) (1 : ℤ))) (1 : R)))).coeff x.2)) := by
  have h := mem_adjoin_of_forall_domCongr_characterRelabel_eq
    (fun i : ULift.{u} ι ↦ f i.down) (p := p) fun e he ↦ by
      have h := hp (Equiv.ulift.{u}.permCongr e) <| mem_fiberSubgroup.mpr fun i ↦ by
        simpa using mem_fiberSubgroup.mp he (ULift.up i)
      rwa [← Equiv.permCongr_symm, Equiv.symm_apply_apply] at h
  -- Reindex the sum and the products along `Equiv.ulift`.
  have he (k : κ) (F : ULift.{u} ι → (MonoidAlgebra R (Multiplicative (ULift.{u} ι →₀ ℤ)))[X]) :
      ∏ i : {i : ULift.{u} ι // f i.down = k}, F i = ∏ i : {i : ι // f i = k}, F (ULift.up i) := by
    rw [← (Equiv.ulift.{u}.symm.subtypeEquiv fun _ ↦ by simp :
      {i : ι // f i = k} ≃ {i : ULift.{u} ι // f i.down = k}).prod_comp]
    simp only [Equiv.subtypeEquiv_apply, Equiv.ulift_symm_apply]
  rw [← Equiv.ulift.{u}.symm.sum_comp] at h
  simpa only [he _ fun i ↦ X - C (MonoidAlgebra.single (Multiplicative.ofAdd
    (Finsupp.single i (1 : ℤ))) (1 : R)), Equiv.ulift_symm_apply] using h

end TauCeti.SplitTorus
