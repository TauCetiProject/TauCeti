/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Action
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Equiv

/-!
# Class functions of inner forms

If the automorphisms of `L` over `k` have fixed field the base
field, an inner twist induces an isomorphism of the base-field algebras of class functions.
On scalar extensions of base-field class functions, it agrees with the geometric pullback.
The descended pullbacks respect identity, inversion and composition and are invariant under
inner conjugation. They induce the affine conjugation quotient isomorphisms constructed in
`TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.InnerTwist.Scheme`.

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

section Equivariance

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] [Module.Flat k L]
variable {H H' : _root_.CommHopfAlgCat.{u} k}
variable {e : baseChange (K := L) H' ≅ baseChange (K := L) H}

private theorem tensorClassFunctionsEquiv_smul (he : IsInnerTwist e) (σ : L ≃ₐ[k] L)
    (z : L ⊗[k] classFunctions k H') :
    e.tensorClassFunctionsEquiv (σ • z) = σ • e.tensorClassFunctionsEquiv z := by
  obtain ⟨g, hg⟩ := isInnerTwist_iff.mp he σ
  let f := classFunctionsBaseChangeEquiv k L H' (σ • z)
  have hfixed : e.hom.hom.scalarConj σ f = e.hom.hom f := by
    rw [hg, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
    exact conjIso_apply_of_mem_classFunctions g (map_mem_classFunctions e.hom.hom f.property)
  apply (classFunctionsBaseChangeEquiv k L H).injective
  apply Subtype.ext
  simpa only [Iso.coe_tensorClassFunctionsEquiv, AlgEquiv.coe_classFunctionsBaseChangeEquiv_smul,
    BialgHom.scalarConj_apply, ScalarAut.inv_smul_smul_tensor, f] using hfixed.symm

end Equivariance

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable {H H' : _root_.CommHopfAlgCat.{u} k}
variable {e : baseChange (K := L) H' ≅ baseChange (K := L) H}
variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- The pullback isomorphism of class functions for an inner twist over a field extension `L/k`
whose `k`-automorphisms have fixed field `k`. -/
noncomputable def classFunctionsInnerTwistEquiv (he : IsInnerTwist e) :
    classFunctions k H' ≃ₐ[k] classFunctions k H :=
  (e.tensorClassFunctionsEquiv).galoisDescend (tensorClassFunctionsEquiv_smul he)

/-- If the automorphisms of `L` over `k` have fixed field `k`, the inner-twist isomorphism agrees
with the geometric pullback on each tensor `1 ⊗ f` of a class function over `k`. -/
@[simp]
theorem one_tmul_classFunctionsInnerTwistEquiv_apply (he : IsInnerTwist e)
    (f : classFunctions k H') :
    (1 : L) ⊗ₜ[k] (classFunctionsInnerTwistEquiv he f : H) =
      e.hom.hom ((1 : L) ⊗ₜ[k] (f : H')) := by
  have h : (1 : L) ⊗ₜ[k] classFunctionsInnerTwistEquiv he f = e.tensorClassFunctionsEquiv
      ((1 : L) ⊗ₜ[k] f) := by
    exact (e.tensorClassFunctionsEquiv).one_tmul_galoisDescend
      (tensorClassFunctionsEquiv_smul he) f
  simpa only [coe_classFunctionsBaseChangeEquiv_tmul, Iso.coe_tensorClassFunctionsEquiv] using
    congrArg (fun z ↦ (classFunctionsBaseChangeEquiv k L H z : L ⊗[k] H)) h

/-- If the automorphisms of `L` over `k` have fixed field `k`, an isomorphism of class functions
that agrees with the geometric inner twist on every `1 ⊗ f` is the descended pullback. -/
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

/-- If the automorphisms of `L` over `k` have fixed field `k`, the inverse of the descended
class-function pullback is the pullback of the inverse inner twist. -/
@[simp]
theorem classFunctionsInnerTwistEquiv_symm (he : IsInnerTwist e) :
    (classFunctionsInnerTwistEquiv he).symm = classFunctionsInnerTwistEquiv he.symm := by
  simp only [classFunctionsInnerTwistEquiv, AlgEquiv.symm_galoisDescend,
    Iso.tensorClassFunctionsEquiv_symm]

/-- If the automorphisms of `L` over `k` have fixed field `k`, the identity twist induces the
identity on the algebra of class functions. -/
@[simp]
theorem classFunctionsInnerTwistEquiv_refl :
    classFunctionsInnerTwistEquiv (isInnerTwist_refl L H) = AlgEquiv.refl := by
  symm
  apply eq_classFunctionsInnerTwistEquiv
  intro f
  simp [hom_id_eq_bialgHom_id]

/-- If the automorphisms of `L` over `k` have fixed field `k`, the descended pullbacks for two
composable inner twists compose. -/
theorem classFunctionsInnerTwistEquiv_trans
    {H'' : _root_.CommHopfAlgCat.{u} k}
    {e' : baseChange (K := L) H'' ≅ baseChange (K := L) H'}
    (he : IsInnerTwist e) (he' : IsInnerTwist e') :
    classFunctionsInnerTwistEquiv (he.trans he') =
      (classFunctionsInnerTwistEquiv he').trans (classFunctionsInnerTwistEquiv he) := by
  symm
  apply eq_classFunctionsInnerTwistEquiv
  intro f
  simp only [AlgEquiv.trans_apply, one_tmul_classFunctionsInnerTwistEquiv_apply, Iso.trans_hom,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]

/-- If the automorphisms of `L` over `k` have fixed field `k`, precomposing an inner twist of
groups by conjugation by an `L`-point preserves the descended pullback. On coordinate algebras
the conjugation is postcomposed. -/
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

/-- If the automorphisms of `L` over `k` have fixed field `k`, evaluating a class function pulled
back along an inner twist at an `L`-algebra map `g` to a semiring agrees with evaluation at the
twisted point `g.comp e.hom.hom.toAlgHom`. -/
theorem apply_classFunctionsInnerTwistEquiv {A : Type*} [Semiring A] [Algebra L A]
    (he : IsInnerTwist e) (g : (L ⊗[k] H) →ₐ[L] A) (f : classFunctions k H') :
    g ((1 : L) ⊗ₜ[k] (classFunctionsInnerTwistEquiv he f : H)) =
      (g.comp e.hom.hom.toAlgHom) ((1 : L) ⊗ₜ[k] (f : H')) := by
  rw [one_tmul_classFunctionsInnerTwistEquiv_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom]

end TauCeti.GaloisPoints
