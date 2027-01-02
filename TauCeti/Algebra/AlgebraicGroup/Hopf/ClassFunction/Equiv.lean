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
equivalences respect identity, composition, and inversion of the coordinate isomorphism.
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

/-- Over a commutative base ring `k`, the inverse of the restriction of a commutative
Hopf algebra isomorphism to class functions is the restriction of its inverse. -/
@[simp]
theorem classFunctionsEquiv_symm (e : H' ≅ H) :
    e.classFunctionsEquiv.symm = e.symm.classFunctionsEquiv := by
  simp only [classFunctionsEquiv, AlgEquiv.ofAlgHom_symm, Iso.symm_hom, Iso.symm_inv]

/-- The identity of a commutative Hopf algebra over `k` restricts to the identity on class
functions. -/
@[simp]
theorem classFunctionsEquiv_refl :
    (Iso.refl H).classFunctionsEquiv = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro f
  simp only [classFunctionsEquiv, AlgEquiv.ofAlgHom_apply, Iso.refl_hom]
  -- The underlying bialgebra map of the categorical identity is the identity.
  change classFunctionsMap (BialgHom.id k H) f = f
  simp only [classFunctionsMap_id, AlgHom.id_apply]

/-- Restricting a composite of commutative Hopf algebra isomorphisms over `k` to class
functions composes their restrictions in the same order. -/
@[simp]
theorem classFunctionsEquiv_trans {H'' : CommHopfAlgCat k} (e' : H'' ≅ H') (e : H' ≅ H) :
    (e' ≪≫ e).classFunctionsEquiv = e'.classFunctionsEquiv.trans e.classFunctionsEquiv := by
  apply AlgEquiv.ext
  intro f
  simp only [classFunctionsEquiv, AlgEquiv.ofAlgHom_apply, Iso.trans_hom,
    _root_.CommHopfAlgCat.hom_comp, AlgEquiv.trans_apply, classFunctionsMap_comp,
    AlgHom.comp_apply]

section BaseChange

variable {L : Type*} [CommRing L] [Algebra k L] [Module.Flat k L]

/-- An isomorphism from the scalar extension of `H'` to that of `H` over a flat
commutative `k`-algebra `L` transports tensors of class functions of the commutative Hopf
algebras `H'` and `H` via the base-change comparisons. -/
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

/-- After extension to a flat commutative `k`-algebra `L`, the inverse equivalence on
tensors of class functions is induced by the inverse commutative Hopf algebra isomorphism. -/
@[simp]
theorem tensorClassFunctionsEquiv_symm (e : baseChange (K := L) H' ≅ baseChange (K := L) H) :
    e.tensorClassFunctionsEquiv.symm = e.symm.tensorClassFunctionsEquiv := by
  apply AlgEquiv.ext
  intro z
  simp only [tensorClassFunctionsEquiv, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
    AlgEquiv.trans_apply]
  rw [classFunctionsEquiv_symm e]

/-- After flat scalar extension to a commutative `k`-algebra `L`, the identity coordinate
isomorphism acts as the identity on tensors of class functions. -/
@[simp]
theorem tensorClassFunctionsEquiv_refl :
    (Iso.refl (baseChange (K := L) H)).tensorClassFunctionsEquiv = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro z
  simp only [tensorClassFunctionsEquiv, classFunctionsEquiv_refl, AlgEquiv.trans_apply]
  exact (classFunctionsBaseChangeEquiv k L H).symm_apply_apply z

/-- After flat scalar extension to a commutative `k`-algebra `L`, a composite of coordinate
isomorphisms induces the composite of the equivalences on tensors of class functions. -/
@[simp]
theorem tensorClassFunctionsEquiv_trans {H'' : CommHopfAlgCat k}
    (e' : baseChange (K := L) H'' ≅ baseChange (K := L) H')
    (e : baseChange (K := L) H' ≅ baseChange (K := L) H) :
    (e' ≪≫ e).tensorClassFunctionsEquiv =
      e'.tensorClassFunctionsEquiv.trans e.tensorClassFunctionsEquiv := by
  apply AlgEquiv.ext
  intro z
  simp only [tensorClassFunctionsEquiv, classFunctionsEquiv_trans, AlgEquiv.trans_apply,
    AlgEquiv.apply_symm_apply]

end BaseChange

end CategoryTheory.Iso
