/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Adjunction.Linear
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.RigidAdjunction

/-!
# Duals of module endofunctors are adjoint module functors

Module endofunctors of a category `M` with a left action of a monoidal category `C` form the
monoidal category `ModuleFunctor R C M M`, with tensor product `F ⊗ G = G ⋙ F`; it underlies the
dual category `C*_M`. This file shows that duals in it are adjoints, with evaluation the counit and
coevaluation the unit:

* `ModuleFunctor.exactPairingOfAdjunction`: an adjunction `F ⊣ G` of module endofunctors with
  left-linear unit and counit is an exact pairing of `G` with `F`, and conversely
  `ModuleFunctor.adjunctionOfExactPairing` turns an exact pairing of `G` with `F` into an
  adjunction `F ⊣ G` of the underlying functors.
* `ModuleFunctor.rightAdjoint` and `ModuleFunctor.leftAdjoint`: over a right (left) rigid
  category, the right (left) adjoint of a module functor `M ⥤ N` is a module functor (with
  lineators `ModuleFunctor.rightAdjoint_μₗ`, `ModuleFunctor.rightAdjoint_δₗ`,
  `ModuleFunctor.leftAdjoint_μₗ`, `ModuleFunctor.leftAdjoint_δₗ`), and the unit and counit are
  morphisms of module functors.
* `ModuleFunctor.hasLeftDual`, `ModuleFunctor.hasRightDual`: the left dual of a module endofunctor
  is its right adjoint and the right dual is its left adjoint
  (`ModuleFunctor.leftDual_eq_rightAdjoint`, `ModuleFunctor.rightDual_eq_leftAdjoint`,
  `ModuleFunctor.leftDual_toFunctor`, `ModuleFunctor.rightDual_toFunctor`). Dual morphisms are
  the conjugate transformations of the adjunctions (`ModuleFunctor.leftAdjointMate_val`,
  `ModuleFunctor.rightAdjointMate_val`).
* `ModuleFunctor.rigidCategory`: over a rigid category, module endofunctors form a rigid category
  as soon as every module endofunctor has both adjoints, with the one-sided versions
  `ModuleFunctor.leftRigidCategory` and `ModuleFunctor.rightRigidCategory`.

The existence of adjoints is a hypothesis here: for exact module categories over a finite tensor
category, module functors are exact and so have adjoints.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.12: the
  adjoints of a module functor are module functors, which makes the dual category rigid.
-/

public section
noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  {N : Type*} [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]

namespace ModuleFunctor

section ExactPairing

variable {F G : ModuleFunctor R C M M} (adj : F.toFunctor ⊣ G.toFunctor)
  [hunit : NatTrans.IsLeftLinear adj.unit C] [hcounit : NatTrans.IsLeftLinear adj.counit C]

/-- An adjunction `F ⊣ G` of module endofunctors whose unit and counit are left-linear is an exact
pairing of `G` with `F` in the monoidal category of module endofunctors: the coevaluation
`𝟙 ⟶ G ⊗ F = F ⋙ G` is the unit and the evaluation `F ⊗ G = G ⋙ F ⟶ 𝟙` is the counit. -/
@[instance_reducible]
def exactPairingOfAdjunction : ExactPairing G F where
  coevaluation' := homMk (F := 𝟙_ _) (G := G ⊗ F) adj.unit
  evaluation' := homMk (F := F ⊗ G) (G := 𝟙_ _) adj.counit
  coevaluation_evaluation' := by ext; simp
  evaluation_coevaluation' := by ext; simp

/-- The coevaluation of `exactPairingOfAdjunction adj` is the unit of `adj`. -/
@[simp] theorem exactPairingOfAdjunction_coevaluation_val :
    letI := exactPairingOfAdjunction adj
    (η_ G F).val = adj.unit := (rfl)

/-- The evaluation of `exactPairingOfAdjunction adj` is the counit of `adj`. -/
@[simp] theorem exactPairingOfAdjunction_evaluation_val :
    letI := exactPairingOfAdjunction adj
    (ε_ G F).val = adj.counit := (rfl)

end ExactPairing

section AdjunctionOfExactPairing

variable (G F : ModuleFunctor R C M M) [ExactPairing G F]

/-- An exact pairing of `G` with `F` in the monoidal category of module endofunctors is an
adjunction `F ⊣ G` of the underlying functors, with unit the coevaluation and counit the
evaluation. -/
def adjunctionOfExactPairing : F.toFunctor ⊣ G.toFunctor :=
  Adjunction.mkOfUnitCounit
    { unit := (η_ G F).val
      counit := (ε_ G F).val
      left_triangle := by
        have h := congrArg Subtype.val (ExactPairing.coevaluation_evaluation G F)
        simp only [comp_val, whiskerLeft_val, whiskerRight_val, associator_inv_val,
          rightUnitor_hom_val, leftUnitor_inv_val] at h
        exact h.trans (by ext; simp)
      right_triangle := by
        have h := congrArg Subtype.val (ExactPairing.evaluation_coevaluation G F)
        simp only [comp_val, whiskerLeft_val, whiskerRight_val, associator_hom_val,
          leftUnitor_hom_val, rightUnitor_inv_val] at h
        exact h.trans (by ext; simp) }

/-- The unit of `adjunctionOfExactPairing G F` is the coevaluation. -/
@[simp] theorem adjunctionOfExactPairing_unit :
    (adjunctionOfExactPairing G F).unit = (η_ G F).val := (rfl)

/-- The counit of `adjunctionOfExactPairing G F` is the evaluation. -/
@[simp] theorem adjunctionOfExactPairing_counit :
    (adjunctionOfExactPairing G F).counit = (ε_ G F).val := (rfl)

end AdjunctionOfExactPairing

section RightAdjoint

variable [RightRigidCategory C] (F : ModuleFunctor R C M N) {G : N ⥤ M} (adj : F.toFunctor ⊣ G)

/-- Over a right rigid category, the right adjoint of a module functor is a module functor, with the
lineators of `Adjunction.rightAdjointLeftLinear`. -/
@[expose] def rightAdjoint : ModuleFunctor R C N M where
  toFunctor := G
  isAdditive := adj.right_adjoint_additive
  isLinear := adj.right_adjoint_linear R
  leftLinear := adj.rightAdjointLeftLinear C

/-- The underlying functor of `F.rightAdjoint adj` is the given right adjoint. -/
@[simp] theorem rightAdjoint_toFunctor : (F.rightAdjoint adj).toFunctor = G := (rfl)

/-- The lax lineators of `F.rightAdjoint adj` are those of `Adjunction.rightAdjointLeftLinear`. -/
@[simp] theorem rightAdjoint_μₗ (c : C) (y : N) :
    Functor.LaxLeftLinear.μₗ (F.rightAdjoint adj).toFunctor c y =
      adj.homEquiv _ _ (Functor.OplaxLeftLinear.δₗ F.toFunctor c (G.obj y) ≫
        c ⊴ₗ adj.counit.app y) :=
  adj.rightAdjointLeftLinear_μₗ c y

/-- The oplax lineators of `F.rightAdjoint adj` are those of
`Adjunction.rightAdjointLeftLinear`. -/
@[simp] theorem rightAdjoint_δₗ (c : C) (y : N) :
    Functor.OplaxLeftLinear.δₗ (F.rightAdjoint adj).toFunctor c y =
      CategoryTheory.inv (adj.homEquiv _ _
        (Functor.OplaxLeftLinear.δₗ F.toFunctor c (G.obj y) ≫ c ⊴ₗ adj.counit.app y)) :=
  adj.rightAdjointLeftLinear_δₗ c y

/-- The unit of `adj` as a morphism of module functors `id ⟶ comp F (F.rightAdjoint adj)`. -/
def rightAdjointUnit : (id : ModuleFunctor R C M M) ⟶ comp F (F.rightAdjoint adj) :=
  ⟨adj.unit, by
    have h := adj.isLeftLinear_unit C
    rw [← adj.rightAdjointLeftLinear_toLaxLeftLinear] at h
    exact h⟩

/-- The counit of `adj` as a morphism of module functors `comp (F.rightAdjoint adj) F ⟶ id`. -/
def rightAdjointCounit : comp (F.rightAdjoint adj) F ⟶ (id : ModuleFunctor R C N N) :=
  ⟨adj.counit, by
    have h := adj.isLeftLinear_counit C
    rw [← adj.rightAdjointLeftLinear_toLaxLeftLinear] at h
    exact h⟩

/-- The underlying transformation of `F.rightAdjointUnit adj` is the unit of `adj`. -/
@[simp] theorem rightAdjointUnit_val : (F.rightAdjointUnit adj).val = adj.unit := (rfl)

/-- The underlying transformation of `F.rightAdjointCounit adj` is the counit of `adj`. -/
@[simp] theorem rightAdjointCounit_val : (F.rightAdjointCounit adj).val = adj.counit := (rfl)

end RightAdjoint

section LeftAdjoint

variable [LeftRigidCategory C] (G : ModuleFunctor R C N M) {F : M ⥤ N} (adj : F ⊣ G.toFunctor)

/-- Over a left rigid category, the left adjoint of a module functor is a module functor, with the
lineators of `Adjunction.leftAdjointLeftLinear`. -/
@[expose] def leftAdjoint : ModuleFunctor R C M N where
  toFunctor := F
  isAdditive := adj.left_adjoint_additive
  isLinear := adj.left_adjoint_linear R
  leftLinear := adj.leftAdjointLeftLinear C

/-- The underlying functor of `G.leftAdjoint adj` is the given left adjoint. -/
@[simp] theorem leftAdjoint_toFunctor : (G.leftAdjoint adj).toFunctor = F := (rfl)

/-- The lax lineators of `G.leftAdjoint adj` are the inverses of the mates `adj.linearityMate`. -/
@[simp] theorem leftAdjoint_μₗ (c : C) (x : M) :
    Functor.LaxLeftLinear.μₗ (G.leftAdjoint adj).toFunctor c x =
      CategoryTheory.inv (adj.linearityMate c x) :=
  adj.leftAdjointLeftLinear_μₗ c x

/-- The oplax lineators of `G.leftAdjoint adj` are the mates `adj.linearityMate`. -/
@[simp] theorem leftAdjoint_δₗ (c : C) (x : M) :
    Functor.OplaxLeftLinear.δₗ (G.leftAdjoint adj).toFunctor c x =
      adj.linearityMate c x :=
  adj.leftAdjointLeftLinear_δₗ c x

/-- The unit of `adj` as a morphism of module functors `id ⟶ comp (G.leftAdjoint adj) G`. -/
def leftAdjointUnit : (id : ModuleFunctor R C M M) ⟶ comp (G.leftAdjoint adj) G :=
  ⟨adj.unit, adj.isLeftLinear_unit_leftAdjoint C⟩

/-- The counit of `adj` as a morphism of module functors `comp G (G.leftAdjoint adj) ⟶ id`. -/
def leftAdjointCounit : comp G (G.leftAdjoint adj) ⟶ (id : ModuleFunctor R C N N) :=
  ⟨adj.counit, adj.isLeftLinear_counit_leftAdjoint C⟩

/-- The underlying transformation of `G.leftAdjointUnit adj` is the unit of `adj`. -/
@[simp] theorem leftAdjointUnit_val : (G.leftAdjointUnit adj).val = adj.unit := (rfl)

/-- The underlying transformation of `G.leftAdjointCounit adj` is the counit of `adj`. -/
@[simp] theorem leftAdjointCounit_val : (G.leftAdjointCounit adj).val = adj.counit := (rfl)

end LeftAdjoint

/-! ### Duals of module endofunctors -/

section Duals

/-- Over a right rigid category, a module endofunctor `F` with a right adjoint `G` is paired with
the module functor `F.rightAdjoint adj`: the right adjoint is a left dual of `F`. -/
@[instance_reducible]
def exactPairingRightAdjoint [RightRigidCategory C] (F : ModuleFunctor R C M M) {G : M ⥤ M}
    (adj : F.toFunctor ⊣ G) : ExactPairing (F.rightAdjoint adj) F :=
  exactPairingOfAdjunction (G := F.rightAdjoint adj) adj
    (hunit := (F.rightAdjointUnit adj).property) (hcounit := (F.rightAdjointCounit adj).property)

/-- The coevaluation of `F.exactPairingRightAdjoint adj` is the unit of `adj`. -/
@[simp] theorem exactPairingRightAdjoint_coevaluation_val [RightRigidCategory C]
    (F : ModuleFunctor R C M M) {G : M ⥤ M} (adj : F.toFunctor ⊣ G) :
    letI := F.exactPairingRightAdjoint adj
    (η_ (F.rightAdjoint adj) F).val = adj.unit := (rfl)

/-- The evaluation of `F.exactPairingRightAdjoint adj` is the counit of `adj`. -/
@[simp] theorem exactPairingRightAdjoint_evaluation_val [RightRigidCategory C]
    (F : ModuleFunctor R C M M) {G : M ⥤ M} (adj : F.toFunctor ⊣ G) :
    letI := F.exactPairingRightAdjoint adj
    (ε_ (F.rightAdjoint adj) F).val = adj.counit := (rfl)

/-- Over a left rigid category, a module endofunctor `G` with a left adjoint `F` is paired with
the module functor `G.leftAdjoint adj`: the left adjoint is a right dual of `G`. -/
@[instance_reducible]
def exactPairingLeftAdjoint [LeftRigidCategory C] (G : ModuleFunctor R C M M) {F : M ⥤ M}
    (adj : F ⊣ G.toFunctor) : ExactPairing G (G.leftAdjoint adj) :=
  exactPairingOfAdjunction (F := G.leftAdjoint adj) adj
    (hunit := (G.leftAdjointUnit adj).property) (hcounit := (G.leftAdjointCounit adj).property)

/-- The coevaluation of `G.exactPairingLeftAdjoint adj` is the unit of `adj`. -/
@[simp] theorem exactPairingLeftAdjoint_coevaluation_val [LeftRigidCategory C]
    (G : ModuleFunctor R C M M) {F : M ⥤ M} (adj : F ⊣ G.toFunctor) :
    letI := G.exactPairingLeftAdjoint adj
    (η_ G (G.leftAdjoint adj)).val = adj.unit := (rfl)

/-- The evaluation of `G.exactPairingLeftAdjoint adj` is the counit of `adj`. -/
@[simp] theorem exactPairingLeftAdjoint_evaluation_val [LeftRigidCategory C]
    (G : ModuleFunctor R C M M) {F : M ⥤ M} (adj : F ⊣ G.toFunctor) :
    letI := G.exactPairingLeftAdjoint adj
    (ε_ G (G.leftAdjoint adj)).val = adj.counit := (rfl)

/-- Over a right rigid category, a module endofunctor that is a left adjoint has a left dual, its
right adjoint. -/
instance hasLeftDual [RightRigidCategory C] (F : ModuleFunctor R C M M)
    [F.toFunctor.IsLeftAdjoint] : HasLeftDual F where
  leftDual := F.rightAdjoint (Adjunction.ofIsLeftAdjoint F.toFunctor)
  exact := exactPairingRightAdjoint F _

/-- Over a left rigid category, a module endofunctor that is a right adjoint has a right dual, its
left adjoint. -/
instance hasRightDual [LeftRigidCategory C] (G : ModuleFunctor R C M M)
    [G.toFunctor.IsRightAdjoint] : HasRightDual G where
  rightDual := G.leftAdjoint (Adjunction.ofIsRightAdjoint G.toFunctor)
  exact := exactPairingLeftAdjoint G _

/-- The left dual of a module endofunctor is its right adjoint module functor. -/
theorem leftDual_eq_rightAdjoint [RightRigidCategory C] (F : ModuleFunctor R C M M)
    [F.toFunctor.IsLeftAdjoint] :
    (ᘁF : ModuleFunctor R C M M) = F.rightAdjoint (Adjunction.ofIsLeftAdjoint F.toFunctor) := (rfl)

/-- The right dual of a module endofunctor is its left adjoint module functor. -/
theorem rightDual_eq_leftAdjoint [LeftRigidCategory C] (G : ModuleFunctor R C M M)
    [G.toFunctor.IsRightAdjoint] :
    (Gᘁ : ModuleFunctor R C M M) = G.leftAdjoint (Adjunction.ofIsRightAdjoint G.toFunctor) := (rfl)

/-- The left dual of a module endofunctor is its right adjoint. -/
@[simp] theorem leftDual_toFunctor [RightRigidCategory C] (F : ModuleFunctor R C M M)
    [F.toFunctor.IsLeftAdjoint] : (ᘁF : ModuleFunctor R C M M).toFunctor =
      F.toFunctor.rightAdjoint := (rfl)

/-- The right dual of a module endofunctor is its left adjoint. -/
@[simp] theorem rightDual_toFunctor [LeftRigidCategory C] (G : ModuleFunctor R C M M)
    [G.toFunctor.IsRightAdjoint] : (Gᘁ : ModuleFunctor R C M M).toFunctor =
      G.toFunctor.leftAdjoint := (rfl)

/-- The coevaluation of the left dual of `F` is the unit of `F ⊣ F.rightAdjoint`. -/
@[simp] theorem leftDual_coevaluation_val [RightRigidCategory C] (F : ModuleFunctor R C M M)
    [F.toFunctor.IsLeftAdjoint] :
    (η_ (ᘁF) F).val = (Adjunction.ofIsLeftAdjoint F.toFunctor).unit := (rfl)

/-- The evaluation of the left dual of `F` is the counit of `F ⊣ F.rightAdjoint`. -/
@[simp] theorem leftDual_evaluation_val [RightRigidCategory C] (F : ModuleFunctor R C M M)
    [F.toFunctor.IsLeftAdjoint] :
    (ε_ (ᘁF) F).val = (Adjunction.ofIsLeftAdjoint F.toFunctor).counit := (rfl)

/-- The coevaluation of the right dual of `G` is the unit of `G.leftAdjoint ⊣ G`. -/
@[simp] theorem rightDual_coevaluation_val [LeftRigidCategory C] (G : ModuleFunctor R C M M)
    [G.toFunctor.IsRightAdjoint] :
    (η_ G Gᘁ).val = (Adjunction.ofIsRightAdjoint G.toFunctor).unit := (rfl)

/-- The evaluation of the right dual of `G` is the counit of `G.leftAdjoint ⊣ G`. -/
@[simp] theorem rightDual_evaluation_val [LeftRigidCategory C] (G : ModuleFunctor R C M M)
    [G.toFunctor.IsRightAdjoint] :
    (ε_ G Gᘁ).val = (Adjunction.ofIsRightAdjoint G.toFunctor).counit := (rfl)

/-- The adjunction induced by the canonical left-dual pairing of `F` is
`Adjunction.ofIsLeftAdjoint F.toFunctor`. -/
@[simp] theorem adjunctionOfExactPairing_leftDual [RightRigidCategory C]
    (F : ModuleFunctor R C M M) [F.toFunctor.IsLeftAdjoint] :
    adjunctionOfExactPairing (ᘁF) F = Adjunction.ofIsLeftAdjoint F.toFunctor :=
  Adjunction.ext (leftDual_coevaluation_val F)

/-- The adjunction induced by the canonical right-dual pairing of `G` is
`Adjunction.ofIsRightAdjoint G.toFunctor`. -/
@[simp] theorem adjunctionOfExactPairing_rightDual [LeftRigidCategory C]
    (G : ModuleFunctor R C M M) [G.toFunctor.IsRightAdjoint] :
    adjunctionOfExactPairing G Gᘁ = Adjunction.ofIsRightAdjoint G.toFunctor :=
  Adjunction.ext (rightDual_coevaluation_val G)

/-- The left dual `ᘁf : ᘁF' ⟶ ᘁF` of a morphism of module endofunctors is the conjugate of `f`
along the adjunctions induced by the left-dual pairings. -/
@[simp] theorem leftAdjointMate_val {F F' : ModuleFunctor R C M M}
    [HasLeftDual F] [HasLeftDual F'] (f : F ⟶ F') :
    (ᘁf).val = conjugateEquiv (adjunctionOfExactPairing (ᘁF') F')
      (adjunctionOfExactPairing (ᘁF) F) f.val := by
  ext x
  simp only [leftAdjointMate, comp_val, NatTrans.comp_app, whiskerLeft_val, whiskerRight_val,
    leftUnitor_inv_val, rightUnitor_hom_val, associator_hom_val,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app,
    conjugateEquiv_apply_app, adjunctionOfExactPairing_unit, adjunctionOfExactPairing_counit]
  -- The unitor and associator components are identities at objects written with the tensor
  -- product of module functors, which agree with the composite-functor objects of the
  -- neighbouring maps only up to unfolding `ModuleFunctor.monoidalCategory`.
  erw [Category.id_comp, Category.id_comp, Category.comp_id]

/-- The right dual `fᘁ : G'ᘁ ⟶ Gᘁ` of a morphism of module endofunctors is the conjugate of `f`
along the adjunctions induced by the right-dual pairings. -/
@[simp] theorem rightAdjointMate_val {G G' : ModuleFunctor R C M M}
    [HasRightDual G] [HasRightDual G'] (f : G ⟶ G') :
    (fᘁ).val = (conjugateEquiv (adjunctionOfExactPairing G Gᘁ)
      (adjunctionOfExactPairing G' G'ᘁ)).symm f.val := by
  ext x
  simp only [rightAdjointMate, comp_val, NatTrans.comp_app, whiskerLeft_val, whiskerRight_val,
    rightUnitor_inv_val, leftUnitor_hom_val, associator_inv_val,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app,
    conjugateEquiv_symm_apply_app, adjunctionOfExactPairing_unit,
    adjunctionOfExactPairing_counit]
  -- As in `leftAdjointMate_val`, the identity components sit at objects written with the tensor
  -- product of module functors.
  erw [Category.id_comp, Category.id_comp, Category.comp_id]

/-- Over a left rigid category, module endofunctors form a right rigid category as soon as every
module endofunctor is a right adjoint. -/
instance rightRigidCategory [LeftRigidCategory C]
    [∀ G : ModuleFunctor R C M M, G.toFunctor.IsRightAdjoint] :
    RightRigidCategory (ModuleFunctor R C M M) where

/-- Over a right rigid category, module endofunctors form a left rigid category as soon as every
module endofunctor is a left adjoint. -/
instance leftRigidCategory [RightRigidCategory C]
    [∀ F : ModuleFunctor R C M M, F.toFunctor.IsLeftAdjoint] :
    LeftRigidCategory (ModuleFunctor R C M M) where

/-- Over a rigid category, module endofunctors form a rigid category as soon as every module
endofunctor has both adjoints. -/
instance rigidCategory [RigidCategory C]
    [∀ F : ModuleFunctor R C M M, F.toFunctor.IsLeftAdjoint]
    [∀ F : ModuleFunctor R C M M, F.toFunctor.IsRightAdjoint] :
    RigidCategory (ModuleFunctor R C M M) where

end Duals

end ModuleFunctor

end TauCeti
