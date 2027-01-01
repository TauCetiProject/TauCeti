/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.BaseChange

/-!
# Class functions under isomorphisms of affine groups

Restricting a coordinate Hopf algebra isomorphism to class functions gives the geometric
pullback used in descent. After flat scalar extension, this pullback can also be expressed
on tensors of class functions defined over the base ring. In both descriptions, the
inverse equivalence is induced by the inverse of the coordinate isomorphism.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra
open scoped TensorProduct

namespace CategoryTheory.Iso

variable {k : Type*} [CommRing k] {H H' : CommHopfAlgCat k}

/-- An isomorphism `e : H' ≅ H` of commutative Hopf algebras over `k` restricts to an
isomorphism from class functions in `H'` to class functions in `H`. -/
noncomputable def classFunctionsEquiv (e : H' ≅ H) :
    classFunctions k H' ≃ₐ[k] classFunctions k H :=
  AlgEquiv.ofAlgHom (classFunctionsMap e.hom.hom) (classFunctionsMap e.inv.hom)
    (AlgHom.ext fun f ↦ Subtype.ext <| by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, coe_classFunctionsMap]
      exact _root_.CommHopfAlgCat.hom_inv_apply e (f : H))
    (AlgHom.ext fun f ↦ Subtype.ext <| by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, coe_classFunctionsMap]
      exact _root_.CommHopfAlgCat.inv_hom_apply e (f : H'))

/-- On a class function in `H'`, the restricted isomorphism acts by the coordinate map
`e.hom` of commutative Hopf algebras over `k`. -/
@[simp]
theorem coe_classFunctionsEquiv (e : H' ≅ H) (f : classFunctions k H') :
    (e.classFunctionsEquiv f : H) = e.hom.hom (f : H') := by
  simp [classFunctionsEquiv]

/-- The inverse of the restriction of a Hopf algebra isomorphism to class functions
is the restriction of the inverse Hopf algebra isomorphism. -/
@[simp]
theorem classFunctionsEquiv_symm (e : H' ≅ H) :
    e.classFunctionsEquiv.symm = e.symm.classFunctionsEquiv := by
  simp only [classFunctionsEquiv, AlgEquiv.ofAlgHom_symm, Iso.symm_hom, Iso.symm_inv]

section BaseChange

variable {L : Type*} [CommRing L] [Algebra k L] [Module.Flat k L]

/-- An isomorphism from the scalar extension of `H'` to that of `H` over a flat
commutative `k`-algebra `L` transports tensors of class functions via the base-change
comparisons. -/
noncomputable def tensorClassFunctionsEquiv
    (e : baseChange (K := L) H' ≅ baseChange (K := L) H) :
    L ⊗[k] classFunctions k H' ≃ₐ[L] L ⊗[k] classFunctions k H :=
  (classFunctionsBaseChangeEquiv k L H').trans <|
    e.classFunctionsEquiv.trans (classFunctionsBaseChangeEquiv k L H).symm

/-- After comparison with geometric class functions, the tensor equivalence for a flat
scalar extension from `k` to `L` acts on a tensor of class functions by the coordinate
isomorphism from the base change of `H'` to that of `H`. -/
@[simp]
theorem coe_tensorClassFunctionsEquiv (e : baseChange (K := L) H' ≅ baseChange (K := L) H)
    (z : L ⊗[k] classFunctions k H') :
    (classFunctionsBaseChangeEquiv k L H (e.tensorClassFunctionsEquiv z) : L ⊗[k] H) =
      e.hom.hom (classFunctionsBaseChangeEquiv k L H' z : L ⊗[k] H') := by
  simpa only [tensorClassFunctionsEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply] using
    e.coe_classFunctionsEquiv (classFunctionsBaseChangeEquiv k L H' z)

/-- For a flat scalar extension, the inverse of the induced equivalence on tensors
of class functions is induced by the inverse of the scalar-extended isomorphism. -/
@[simp]
theorem tensorClassFunctionsEquiv_symm (e : baseChange (K := L) H' ≅ baseChange (K := L) H) :
    e.tensorClassFunctionsEquiv.symm = e.symm.tensorClassFunctionsEquiv := by
  apply AlgEquiv.ext
  intro z
  simp only [tensorClassFunctionsEquiv, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
    AlgEquiv.trans_apply]
  rw [classFunctionsEquiv_symm e]

end BaseChange

end CategoryTheory.Iso
