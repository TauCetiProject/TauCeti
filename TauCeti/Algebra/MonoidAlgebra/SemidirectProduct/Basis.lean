/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Algebra.MonoidAlgebra.CosetBasis

/-!
# A basis of a semidirect product group algebra

For groups `L` and `W`, an action `φ : W →* MulAut L` and a semiring `A`,
`MonoidHom.basisSemidirectProduct` gives a `W`-indexed basis of `A[L ⋊[φ] W]`
over `A[L]` acting on the left through `inl`. This gives the translation coordinates
for the parameter-one group algebra of a lattice and its Weyl group.

Under the same hypotheses, `MonoidHom.basisSemidirectProduct_apply` identifies the
basis vectors with the monomials at `inr w`. The lemmas
`MonoidHom.basisSemidirectProduct_repr_single` and
`MonoidHom.coeff_basisSemidirectProduct_repr` describe the coordinates of a monomial
and of an arbitrary element.

## References

* G. Lusztig, *Affine Hecke algebras and their graded version*, §3, Proposition 3.11
  and §3.12, p. 610, for the affine Hecke algebra context.
* This basis and `TauCeti.MonoidAlgebra.basisCosets` both specialize
  `MonoidHom.basisOfRightTransversal` in `TauCeti/Algebra/MonoidAlgebra/CosetBasis.lean`.
  Here the canonical representatives `inr w` replace the inverses of chosen representatives.
-/

public section

noncomputable section

namespace MonoidHom

open MonoidAlgebra SemidirectProduct

variable {L W : Type*} [Group L] [Group W] (φ : W →* MulAut L)

/-- The monomials at `inr w` form a basis over the left action of `A[L]` via `inl`. -/
def basisSemidirectProduct (A : Type*) [Semiring A] :
    letI := (mapDomainRingHom A (SemidirectProduct.inl (φ := φ))).toModule
    Module.Basis W A[L] A[L ⋊[φ] W] := by
  letI := (mapDomainRingHom A (SemidirectProduct.inl (φ := φ))).toModule
  exact (SemidirectProduct.inl (φ := φ)).basisOfRightTransversal SemidirectProduct.inr
    ((Equiv.prodComm W L).trans equivProd.symm) (fun w v ↦ mk_eq_inl_mul_inr w v) A

variable {A : Type*} [Semiring A]

/-- The monomial at `inl v * inr w` has the single coordinate `single v r` at `w`. -/
@[simp]
theorem basisSemidirectProduct_repr_single (v : L) (w : W) (r : A) :
    let _ := (mapDomainRingHom A (SemidirectProduct.inl (φ := φ))).toModule
    (basisSemidirectProduct φ A).repr
      (single (SemidirectProduct.inl v * SemidirectProduct.inr w) r) =
      Finsupp.single w (single v r) := by
  rw [basisSemidirectProduct]
  exact basisOfRightTransversal_repr_single _ _ _ _ w v r

/-- The basis vector at `w` is the monomial at the canonical representative `inr w`. -/
@[simp]
theorem basisSemidirectProduct_apply (w : W) :
    basisSemidirectProduct φ A w = single (SemidirectProduct.inr w) (1 : A) := by
  rw [basisSemidirectProduct]
  exact basisOfRightTransversal_apply _ _ _ _ w

/-- The coefficient at `v` of the `w`-th coordinate is the coefficient at `⟨v, w⟩`. -/
@[simp]
theorem coeff_basisSemidirectProduct_repr (x : A[L ⋊[φ] W]) (w : W) (v : L) :
    let _ := (mapDomainRingHom A (SemidirectProduct.inl (φ := φ))).toModule
    ((basisSemidirectProduct φ A).repr x w).coeff v = x.coeff ⟨v, w⟩ := by
  rw [basisSemidirectProduct, mk_eq_inl_mul_inr]
  exact coeff_basisOfRightTransversal_repr _ _ _ _ x w v

end MonoidHom
