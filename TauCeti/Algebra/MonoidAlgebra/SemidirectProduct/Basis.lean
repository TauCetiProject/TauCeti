/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# A basis of a semidirect product group algebra

For groups `L` and `W`, an action `φ : W →* MulAut L` and a semiring `A`,
`MonoidAlgebra.basisSemidirectProduct` gives a `W`-indexed basis of `A[L ⋊[φ] W]`
over `A[L]` acting on the left through `inl`. This gives the translation coordinates
for the parameter-one group algebra of a lattice and its Weyl group.

Under the same hypotheses, `MonoidAlgebra.basisSemidirectProduct_apply` identifies the
basis vectors with the monomials at `inr w`. The lemmas
`MonoidAlgebra.basisSemidirectProduct_repr_single` and
`MonoidAlgebra.coeff_basisSemidirectProduct_repr` describe the coordinates of a monomial
and of an arbitrary element.

## References

* G. Lusztig, *Affine Hecke algebras and their graded version*, §3, Proposition 3.11
  and §3.12, p. 610, for the affine Hecke algebra context.
* The construction follows `TauCeti.MonoidAlgebra.basisCosets` and its coordinate formulas
  in `TauCeti/Algebra/MonoidAlgebra/CosetBasis.lean` (lines 54–108 and 121–137).
  Here the canonical representatives `inr w` replace the inverses of chosen representatives.
-/

public section

noncomputable section

namespace MonoidAlgebra

open SemidirectProduct

variable {L W : Type*} [Group L] [Group W] (φ : W →* MulAut L)

/-- The monomials at `inr w` form a basis over the left action of `A[L]` via `inl`. -/
def basisSemidirectProduct (A : Type*) [Semiring A] :
    letI := (mapDomainRingHom A (inl (φ := φ))).toModule
    Module.Basis W A[L] A[L ⋊[φ] W] := by
  letI := (mapDomainRingHom A (inl (φ := φ))).toModule
  let index : W × L ≃ L ⋊[φ] W := (Equiv.prodComm W L).trans equivProd.symm
  let e : (W →₀ A[L]) ≃+ A[L ⋊[φ] W] :=
    (Finsupp.mapRange.addEquiv coeffAddEquiv).trans <|
      Finsupp.curryAddEquiv.symm.trans <|
        (Finsupp.domCongr index).trans coeffAddEquiv.symm
  have hs (w : W) (a : A[L]) :
      e (Finsupp.single w a) = mapDomain inl a * single (inr w) 1 := by
    induction a using induction_linear with
    | zero => simp
    | add a b ha hb => simp [Finsupp.single_add, ha, hb, mapDomain_add, add_mul]
    | single v r =>
      simp [e, index, Finsupp.curryAddEquiv, Finsupp.curryEquiv, single_mul_single, equivProd]
  let linear : (W →₀ A[L]) ≃ₗ[A[L]] A[L ⋊[φ] W] := by
    refine { e with map_smul' := ?_ }
    intro a x
    simp only [AddEquiv.toFun_eq_coe, RingHom.id_apply]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [smul_add, hx, hy]
    | single w b =>
      rw [Finsupp.smul_single, smul_eq_mul, hs, hs, RingHom.toModule_smul]
      simp [mapDomainRingHom_apply, mapDomain_mul, mul_assoc]
  exact ⟨linear.symm⟩

variable {A : Type*} [Semiring A]

/-- The monomial at `inl v * inr w` has the single coordinate `single v r` at `w`. -/
@[simp]
theorem basisSemidirectProduct_repr_single (v : L) (w : W) (r : A) :
    let _ := (mapDomainRingHom A (inl (φ := φ))).toModule
    (basisSemidirectProduct φ A).repr (single (inl v * inr w) r) =
      Finsupp.single w (single v r) := by
  let _ := (mapDomainRingHom A (inl (φ := φ))).toModule
  rw [← mk_eq_inl_mul_inr]
  simp [basisSemidirectProduct, Finsupp.curryAddEquiv, Finsupp.curryEquiv,
    Finsupp.curry_single]

/-- The basis vector at `w` is the monomial at the canonical representative `inr w`. -/
@[simp]
theorem basisSemidirectProduct_apply (w : W) :
    basisSemidirectProduct φ A w = single (inr w) (1 : A) := by
  let _ := (mapDomainRingHom A (inl (φ := φ))).toModule
  apply (basisSemidirectProduct φ A).repr.injective
  have h : (inr w : L ⋊[φ] W) = inl 1 * inr w := by rw [map_one, one_mul]
  rw [Module.Basis.repr_self, h, basisSemidirectProduct_repr_single, one_def]

/-- The coefficient at `v` of the `w`-th coordinate is the coefficient at `⟨v, w⟩`. -/
@[simp]
theorem coeff_basisSemidirectProduct_repr (x : A[L ⋊[φ] W]) (w : W) (v : L) :
    let _ := (mapDomainRingHom A (inl (φ := φ))).toModule
    ((basisSemidirectProduct φ A).repr x w).coeff v = x.coeff ⟨v, w⟩ := by
  let _ := (mapDomainRingHom A (inl (φ := φ))).toModule
  simp [basisSemidirectProduct, Finsupp.curry_apply, equivProd]

end MonoidAlgebra
