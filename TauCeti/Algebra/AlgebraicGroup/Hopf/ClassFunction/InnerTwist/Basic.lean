/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Action
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Equiv
public import TauCeti.Algebra.TensorProduct.Galois

/-!
# Class functions of inner forms

An inner twist induces an isomorphism of the algebras of class functions over the base field.
Its scalar extension is the pullback of geometric class functions along the twist. Consequently
the affine conjugacy quotients of the two groups are canonically isomorphic. The isomorphism is
compatible with identities and composition of twists and is invariant under inner conjugation.

We use `TauCeti.HopfAlgebra.classFunctionsBaseChangeEquiv` and `AlgEquiv.galoisDescend`.
See M. Kisin and R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to
abelian varieties*, §6.1.1 and Remark 6.2.8.
-/

public section

open CategoryTheory TensorProduct
open TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra
open scoped TensorProduct

namespace TauCeti.GaloisPoints

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable {H H' H'' : _root_.CommHopfAlgCat.{u} k}
variable {e : baseChange (K := L) H' ≅ baseChange (K := L) H}

private noncomputable def tensorClassFunctionsEquiv
    (e : baseChange (K := L) H' ≅ baseChange (K := L) H) :
    L ⊗[k] classFunctions k H' ≃ₐ[L] L ⊗[k] classFunctions k H :=
  (classFunctionsBaseChangeEquiv k L H').trans <|
    e.classFunctionsEquiv.trans
      (classFunctionsBaseChangeEquiv k L H).symm

private theorem coe_tensorClassFunctionsEquiv (z : L ⊗[k] classFunctions k H') :
    (classFunctionsBaseChangeEquiv k L H (tensorClassFunctionsEquiv e z) : L ⊗[k] H) =
      e.hom.hom (classFunctionsBaseChangeEquiv k L H' z : L ⊗[k] H') := by
  simpa only [tensorClassFunctionsEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply] using
    e.coe_classFunctionsEquiv (classFunctionsBaseChangeEquiv k L H' z)

private theorem tensorClassFunctionsEquiv_smul (he : IsInnerTwist e) (σ : L ≃ₐ[k] L)
    (z : L ⊗[k] classFunctions k H') :
    tensorClassFunctionsEquiv e (σ • z) = σ • tensorClassFunctionsEquiv e z := by
  obtain ⟨g, hg⟩ := isInnerTwist_iff.mp he σ
  let f := classFunctionsBaseChangeEquiv k L H' (σ • z)
  have hfixed : e.hom.hom.scalarConj σ f = e.hom.hom f := by
    rw [hg, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
    exact conjIso_apply_of_mem_classFunctions g (map_mem_classFunctions e.hom.hom f.property)
  apply (classFunctionsBaseChangeEquiv k L H).injective
  apply Subtype.ext
  simpa only [coe_tensorClassFunctionsEquiv, coe_classFunctionsBaseChangeEquiv_smul,
    BialgHom.scalarConj_apply, ScalarAut.inv_smul_smul_tensor, f] using hfixed.symm

variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- The pullback isomorphism of class functions over the fixed field of an inner twist. -/
noncomputable def classFunctionsInnerTwistEquiv (he : IsInnerTwist e) :
    classFunctions k H' ≃ₐ[k] classFunctions k H :=
  (tensorClassFunctionsEquiv e).galoisDescend (tensorClassFunctionsEquiv_smul he)

/-- Over the splitting field the inner-twist isomorphism is the geometric pullback, evaluated
on the scalar extension of a class function from the base field. -/
theorem one_tmul_classFunctionsInnerTwistEquiv_apply (he : IsInnerTwist e)
    (f : classFunctions k H') :
    (1 : L) ⊗ₜ[k] (classFunctionsInnerTwistEquiv he f : H) =
      e.hom.hom ((1 : L) ⊗ₜ[k] (f : H')) := by
  have h : (1 : L) ⊗ₜ[k] classFunctionsInnerTwistEquiv he f = tensorClassFunctionsEquiv e
      ((1 : L) ⊗ₜ[k] f) := by
    exact (tensorClassFunctionsEquiv e).one_tmul_galoisDescend
      (tensorClassFunctionsEquiv_smul he) f
  simpa only [coe_classFunctionsBaseChangeEquiv_tmul, coe_tensorClassFunctionsEquiv] using
    congrArg (fun z ↦ (classFunctionsBaseChangeEquiv k L H z : L ⊗[k] H)) h

/-- An isomorphism of class functions with the prescribed geometric pullback is unique. -/
theorem eq_classFunctionsInnerTwistEquiv (he : IsInnerTwist e)
    (a : classFunctions k H' ≃ₐ[k] classFunctions k H)
    (ha : ∀ f : classFunctions k H', (1 : L) ⊗ₜ[k] (a f : H) =
      e.hom.hom ((1 : L) ⊗ₜ[k] (f : H'))) :
    a = classFunctionsInnerTwistEquiv he := by
  apply AlgEquiv.ext
  intro f
  apply Subtype.ext
  exact Algebra.TensorProduct.includeRight_injective
    (A := L) (algebraMap k L).injective
    ((ha f).trans (one_tmul_classFunctionsInnerTwistEquiv_apply he f).symm)

/-- The identity twist induces the identity on the algebra of class functions. -/
theorem classFunctionsInnerTwistEquiv_refl :
    classFunctionsInnerTwistEquiv (isInnerTwist_refl L H) = AlgEquiv.refl := by
  symm
  apply eq_classFunctionsInnerTwistEquiv
  intro f
  simp [hom_id_eq_bialgHom_id]

/-- Pullbacks of class functions compose with inner twists. -/
theorem classFunctionsInnerTwistEquiv_trans
    {e' : baseChange (K := L) H'' ≅ baseChange (K := L) H'}
    (he : IsInnerTwist e) (he' : IsInnerTwist e') :
    classFunctionsInnerTwistEquiv (he.trans he') =
      (classFunctionsInnerTwistEquiv he').trans (classFunctionsInnerTwistEquiv he) := by
  symm
  apply eq_classFunctionsInnerTwistEquiv
  intro f
  simp only [AlgEquiv.trans_apply, one_tmul_classFunctionsInnerTwistEquiv_apply, Iso.trans_hom,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]

/-- Precomposing a geometric inner twist by conjugation preserves the descended pullback. -/
theorem classFunctionsInnerTwistEquiv_trans_conjIso (he : IsInnerTwist e)
    (g : GaloisPoints k H L) :
    classFunctionsInnerTwistEquiv ((isInnerTwist_conjIso g).trans he) =
      classFunctionsInnerTwistEquiv he := by
  symm
  apply eq_classFunctionsInnerTwistEquiv
  intro f
  rw [one_tmul_classFunctionsInnerTwistEquiv_apply, Iso.trans_hom,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
  exact (conjIso_apply_of_mem_classFunctions g
    (map_mem_classFunctions e.hom.hom (tmul_mem_classFunctions_baseChange 1 f.property))).symm

end TauCeti.GaloisPoints
