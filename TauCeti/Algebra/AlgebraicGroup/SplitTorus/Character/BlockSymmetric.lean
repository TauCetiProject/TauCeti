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
import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Fiberwise
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# Functions on a split torus symmetric in blocks of coordinates

The coordinate ring of the split torus with coordinates `t i`, for `i` in a finite type `sigma`, is
the group algebra `R[ℤ^sigma]` of its character lattice, a Laurent polynomial ring. Let `f` label
the coordinates. This file gives generators for the functions fixed by the relabelling of the
characters along every permutation `e` with `f ∘ e = f`: the coefficients of the polynomials `∏ (X -
t i)`, the product being over the coordinates with a fixed label, and the inverse of the product of
all the coordinates (`TauCeti.SplitTorus.mem_adjoin_of_forall_domCongr_characterRelabel_eq`).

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

/-- The Laurent ring in the variables `sigma`, as the coordinate ring of the split torus. -/
private noncomputable def laurentEquiv :
    LaurentRing R sigma ≃ₐ[R] MonoidAlgebra R (Multiplicative (sigma →₀ ℤ)) :=
  AddMonoidAlgebra.toMultiplicativeAlgEquiv R R (sigma →₀ ℤ)

omit [Fintype sigma] in
private theorem laurentEquiv_single (m : sigma →₀ ℤ) (r : R) :
    laurentEquiv (AddMonoidAlgebra.single m r : LaurentRing R sigma) =
      MonoidAlgebra.single (Multiplicative.ofAdd m) r :=
  AddMonoidAlgebra.toMultiplicativeAlgEquiv_single m r

omit [Fintype sigma] in
private theorem laurentEquiv_algebraMap (p : MvPolynomial sigma R) :
    laurentEquiv (algebraMap (MvPolynomial sigma R) (LaurentRing R sigma) p) =
      MvPolynomial.aeval (fun i ↦ MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) (1 : R)) p := by
  have h : laurentEquiv.toAlgHom.comp
      (IsScalarTower.toAlgHom R (MvPolynomial sigma R) (LaurentRing R sigma)) =
      MvPolynomial.aeval (fun i ↦ MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) (1 : R)) :=
    MvPolynomial.algHom_ext fun i ↦ by
      simp [LaurentRing.X_def, laurentEquiv_single]
  exact AlgHom.congr_fun h p

private theorem laurentEquiv_laurentRenameEquiv (e : Equiv.Perm sigma) (x : LaurentRing R sigma) :
    laurentEquiv (laurentRenameEquiv R (LaurentRing R sigma) e x) =
      MonoidAlgebra.domCongr R R (characterRelabel e) (laurentEquiv x) := by
  rw [laurentRenameEquiv_laurentRing]
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m r =>
    rw [laurentEquiv_single, MonoidAlgebra.domCongr_single, characterRelabel_ofAdd,
      LaurentRing.renameEquiv_apply, LaurentRing.rename_single, laurentEquiv_single,
      Finsupp.equivMapDomain_eq_mapDomain]

/-- **Generators for the functions on a split torus symmetric in each block of coordinates.** Let
`f` label the coordinates `t i` of a split torus. A function on the torus fixed by the relabellings
of the characters along the permutations preserving `f` is a polynomial in the coefficients of the
products `∏ (X - t i)` over the coordinates with a fixed label and the inverse of the product of all
the coordinates. -/
theorem mem_adjoin_of_forall_domCongr_characterRelabel_eq (f : sigma → κ)
    {p : MonoidAlgebra R (Multiplicative (sigma →₀ ℤ))}
    (hp : ∀ e : Equiv.Perm sigma, f ∘ e = f →
      MonoidAlgebra.domCongr R R (characterRelabel e) p = p) :
    p ∈ Algebra.adjoin R (insert
      (MonoidAlgebra.single (Multiplicative.ofAdd (-∑ i, Finsupp.single i (1 : ℤ))) (1 : R))
      (Set.range fun x : κ × ℕ ↦ (∏ i : {i // f i = x.1}, (X - C (MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (i : sigma) (1 : ℤ))) (1 : R)))).coeff x.2)) := by
  have hx := mem_adjoin_of_forall_laurentRenameEquiv_eq (R := R) (S := LaurentRing R sigma)
    (f := f) (x := laurentEquiv.symm p) fun e he ↦ laurentEquiv.injective <| by
      rw [laurentEquiv_laurentRenameEquiv, AlgEquiv.apply_symm_apply, hp e he]
  -- Transport the generators of the Laurent polynomials to the group algebra.
  suffices h : Algebra.adjoin R _ ≤ (Algebra.adjoin R _).comap laurentEquiv.toAlgHom by
    simpa using h hx
  refine Algebra.adjoin_le (Set.insert_subset ?_ ?_)
  · -- The inverse of the product of the variables is a monomial.
    refine Algebra.subset_adjoin (Set.mem_insert_iff.2 (Or.inl ?_))
    have h := congrArg laurentEquiv (IsLocalization.Away.mul_invSelf (S := LaurentRing R sigma)
      (∏ i, MvPolynomial.X i : MvPolynomial sigma R))
    rw [map_mul, map_one, laurentEquiv_algebraMap] at h
    refine inv_unique h ?_
    simp only [map_prod, MvPolynomial.aeval_X, ← MonoidAlgebra.of_apply]
    rw [← map_prod, ← map_mul, ← ofAdd_sum, mul_inv_cancel, map_one]
  · rintro _ ⟨⟨k, j⟩, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgEquiv.toAlgHom_apply, laurentEquiv_algebraMap,
      MvPolynomial.aeval_rename]
    obtain hj | hj := le_or_gt j (Fintype.card {i // f i = k})
    · rw [MvPolynomial.aeval_esymm_eq_coeff_prod_X_sub_C _ hj]
      refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (Algebra.subset_adjoin
        (Set.mem_insert_of_mem _ ⟨(k, Fintype.card {i // f i = k} - j), rfl⟩))
    · simp [MvPolynomial.esymm_eq_zero_of_card_lt, hj]

end TauCeti.SplitTorus
