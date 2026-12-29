/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.HopfModuleCat.Pretorsion.Basic
public import TauCeti.Algebra.Category.HopfModuleCat.RestrictScalars.FullSubcategory
public import TauCeti.CategoryTheory.Abelian.RightDerived.TensorIdentity
public import TauCeti.CategoryTheory.Monoidal.Subcategory.EpiMono

/-!
# The tensor identity for coinduction between classes of modules over Hopf algebras

Let `f : S → H` be a homomorphism of bialgebras over a field `k`, let `P` be a hereditary pretorsion
class of `H`-modules, and let `Q` be a class of `S`-modules that contains the restrictions of the
modules in `P`. Suppose that both classes contain the trivial module and are closed under tensor
products over `k`. Then restriction `P ⥤ Q` is a monoidal functor
(`BialgHom.monoidalHopfRestriction`). So the tensor identity `V ⊗ R N ≅ R (V ⊗ N)` holds for its
right adjoint `R`, the coinduction, and for every `V` in `P` with a right dual in `P`. If `Q` is
also a hereditary pretorsion class, it holds for the right derived functors of `R`.

If `H` is a Hopf algebra, `V` is finite-dimensional and the contragredient dual of `V` is in `P`,
then this dual is a right dual of `V` in `P`, by `HopfModuleCat.exactPairingDual` and
`ObjectProperty.exactPairingFullSubcategory`.

An example is the restriction of type-1 modules over a quantum group to its Borel part. Its right
adjoint is quantum induction.

## Main definitions

* `BialgHom.hopfCoinduction`: coinduction between classes of modules over bialgebras.
* `BialgHom.hopfCoinductionAdjunction`: it is right adjoint to `BialgHom.hopfRestriction`.
* `BialgHom.hopfCoinductionTensorIdentityIso`: the tensor identity.
* `BialgHom.hopfCoinductionRightDerivedTensorIdentityIso`: the tensor identity for the right derived
  functors.

## Main results

* `BialgHom.hopfCoinductionTensorIdentityIso_hom_app_tmul_apply_one`: the tensor identity in
  formulas.
* `whiskerLeft_toRightDerivedZero_app_comp_hopfCoinductionRightDerivedTensorIdentityIso_hom_app`,
  in the namespace `BialgHom`: in degree zero the tensor identity for the derived functors is the
  one for coinduction.
* `BialgHom.hopfCoinductionTensorIdentityIso_def`,
  `BialgHom.hopfCoinductionRightDerivedTensorIdentityIso_def`: the two isomorphisms are those of
  the adjunction between restriction and coinduction.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.6, I.4.8.
* H. H. Andersen, P. Polo, K. X. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1--59, for quantum induction.
-/

public section

noncomputable section

namespace BialgHom

open CategoryTheory MonoidalCategory ObjectProperty TauCeti TauCeti.BialgebraModule

universe u v w

variable {k : Type u} [Field k]

section TensorIdentity

variable {S : Type v} {H : Type u} [Ring S] [Ring H] [Bialgebra k S] [Bialgebra k H]
  (f : S →ₐc[k] H) {P : ObjectProperty (HopfModuleCat k H)}
  [IsHereditaryPretorsionClass (A := H) P] {Q : ObjectProperty (HopfModuleCat k S)}
  (h : ∀ M : ModuleCat.{u} H, P M →
    Q ((ModuleCat.restrictScalars (f : S →+* H)).obj M))

variable (P Q) in
/-- Coinduction along a homomorphism `f : S → H` of bialgebras. This is `pretorsionCoinduction`,
between classes of objects of `HopfModuleCat`, where the tensor product over `k` is available. -/
abbrev hopfCoinduction : Q.FullSubcategory ⥤ P.FullSubcategory :=
  pretorsionCoinduction.{0} (f : S →+* H) P Q

/-- Frobenius reciprocity for `hopfCoinduction`. -/
abbrev hopfCoinductionAdjunction : hopfRestriction f h ⊣ hopfCoinduction f P Q :=
  pretorsionCoinductionAdjunction.{0} (f : S →+* H) h

/-- Coinduction is an additive functor. -/
instance additive_hopfCoinduction : (hopfCoinduction f P Q).Additive :=
  -- The instance for `pretorsionCoinduction` is stated for classes of objects of `ModuleCat`. The
  -- category `HopfModuleCat k H` and its preadditive structure are those of `ModuleCat H` by
  -- definition, but instance search does not unfold them, so `inferInstance` fails here.
  have h0 : Functor.Additive (C := FullSubcategory (C := ModuleCat.{u} S) Q)
    (D := FullSubcategory (C := ModuleCat.{u} H) P)
      (pretorsionCoinduction.{0} (f : S →+* H) P Q) := inferInstance
  ⟨h0.map_add⟩

variable [P.IsMonoidal] [Q.IsMonoidal]

/-- **The tensor identity for coinduction**: `V ⊗ R N ≅ R (V ⊗ N)`, naturally in `N`, where `R` is
the coinduction from `Q` to `P` and `V` is a module in `P` with a right dual in `P`. -/
def hopfCoinductionTensorIdentityIso (V V' : P.FullSubcategory) [ExactPairing V V'] :
    hopfCoinduction f P Q ⋙ tensorLeft V ≅
      tensorLeft ((hopfRestriction f h).obj V) ⋙ hopfCoinduction f P Q :=
  (hopfCoinductionAdjunction f h).tensorIdentityIso V V'

/-- `hopfCoinductionTensorIdentityIso` is the tensor identity of the adjunction between restriction
and coinduction. -/
theorem hopfCoinductionTensorIdentityIso_def (V V' : P.FullSubcategory) [ExactPairing V V'] :
    hopfCoinductionTensorIdentityIso f h V V' =
      (hopfCoinductionAdjunction f h).tensorIdentityIso V V' :=
  (rfl)

/-- The tensor identity sends `v ⊗ g`, for a map `g : H → N`, to a map with the value `v ⊗ g(1)` at
`1`. -/
theorem hopfCoinductionTensorIdentityIso_hom_app_tmul_apply_one (V V' : P.FullSubcategory)
    [ExactPairing V V'] (N : Q.FullSubcategory) (v : V.obj)
    (g : pretorsionPart.{0} P ((ModuleCat.coextendScalars (f : S →+* H)).obj N.obj)) :
    (((hopfCoinductionTensorIdentityIso f h V V').hom.app N).hom.hom (tmul k H v g)).val (1 : H) =
      tmul k S (M := ((hopfRestriction f h).obj V).obj) v (g.val (1 : H)) := by
  have h1 :=
    Adjunction.homEquiv_symm_tensorIdentityIso_hom_app (hopfCoinductionAdjunction f h) V V' N
  have h2 := pretorsionCoinductionAdjunction_homEquiv_symm_apply.{0} (f : S →+* H) h
    ((hopfCoinductionTensorIdentityIso f h V V').hom.app N) (tmul k H v g)
  refine h2.symm.trans ((congrArg (fun φ => φ.hom.hom (tmul k H v g)) h1).trans ?_)
  -- The steps are given as terms, since the carrier of `(hopfCoinduction f P Q).obj N` is a type of
  -- maps `H → N` only by definition.
  have h3 := δ_hopfRestriction_tmul f h V ((hopfCoinduction f P Q).obj N) v g
  have h4 := HopfModuleCat.whiskerLeft_tmul (M := ((hopfRestriction f h).obj V).obj)
    ((hopfCoinductionAdjunction f h).counit.app N).hom v g
  have h5 := pretorsionCoinductionAdjunction_counit_app_apply.{0} _ h N g
  exact (congrArg (((hopfRestriction f h).obj V).obj ◁
    ((hopfCoinductionAdjunction f h).counit.app N).hom).hom h3).trans
      (h4.trans (congrArg (tmul k S (M := ((hopfRestriction f h).obj V).obj) v) h5))

end TensorIdentity

section RightDerived

variable {S H : Type u} [Ring S] [Ring H] [Bialgebra k S] [Bialgebra k H] (f : S →ₐc[k] H)
  {P : ObjectProperty (HopfModuleCat k H)} [IsHereditaryPretorsionClass (A := H) P]
  {Q : ObjectProperty (HopfModuleCat k S)} [IsHereditaryPretorsionClass (A := S) Q]
  (h : ∀ M : ModuleCat.{u} H, P M → Q ((ModuleCat.restrictScalars (f : S →+* H)).obj M))
  [P.IsMonoidal] [Q.IsMonoidal]

/-- **The tensor identity for the derived functors of coinduction**: `V ⊗ Rⁿ N ≅ Rⁿ (V ⊗ N)`,
naturally in `N`, where `R` is the coinduction from `Q` to `P` and `V` is a module in `P` with a
right dual in `P`. -/
def hopfCoinductionRightDerivedTensorIdentityIso (V V' : P.FullSubcategory) [ExactPairing V V']
    (n : ℕ) :
    (hopfCoinduction f P Q).rightDerived n ⋙ tensorLeft V ≅
      tensorLeft ((hopfRestriction f h).obj V) ⋙ (hopfCoinduction f P Q).rightDerived n :=
  (hopfCoinductionAdjunction f h).rightDerivedTensorIdentityIso V V' n

/-- `hopfCoinductionRightDerivedTensorIdentityIso` is the tensor identity for the right derived
functors of the adjunction between restriction and coinduction. Its value on an injective resolution
is given by `Adjunction.rightDerivedTensorIdentityIso_app_injectiveResolution`. -/
theorem hopfCoinductionRightDerivedTensorIdentityIso_def (V V' : P.FullSubcategory)
    [ExactPairing V V'] (n : ℕ) : hopfCoinductionRightDerivedTensorIdentityIso f h V V' n =
      (hopfCoinductionAdjunction f h).rightDerivedTensorIdentityIso V V' n :=
  (rfl)

/-- In degree zero the tensor identity for the derived functors is the tensor identity for
coinduction, compared along the canonical maps `R ⟶ R⁰`. -/
@[reassoc]
theorem whiskerLeft_toRightDerivedZero_app_comp_hopfCoinductionRightDerivedTensorIdentityIso_hom_app
    (V V' : P.FullSubcategory) [ExactPairing V V'] (N : Q.FullSubcategory) :
    V ◁ (hopfCoinduction f P Q).toRightDerivedZero.app N ≫
        (hopfCoinductionRightDerivedTensorIdentityIso f h V V' 0).hom.app N =
      (hopfCoinductionTensorIdentityIso f h V V').hom.app N ≫
        (hopfCoinduction f P Q).toRightDerivedZero.app ((hopfRestriction f h).obj V ⊗ N) :=
  (hopfCoinductionAdjunction f h)
    |>.whiskerLeft_toRightDerivedZero_app_comp_rightDerivedTensorIdentityIso_hom_app V V' N

end RightDerived

end BialgHom
