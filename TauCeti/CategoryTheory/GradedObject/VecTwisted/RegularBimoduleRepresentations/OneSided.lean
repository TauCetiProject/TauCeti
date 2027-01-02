/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.RegularBimoduleRepresentations.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.OneSided

/-!
# One-sided regular graded modules

Left and right modules over the regular graded group algebra are reconstructed from their
neutral homogeneous component.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonObj
open CategoryTheory.GradedObject

universe u

namespace TauCeti.VecTwisted.RegularBimoduleRepresentations

variable (k G : Type u) [Field k] [Group G] [Finite G] [DecidableEq G]

section OneSidedRegularModules

variable {k G}

/-- A finite-dimensional vector space with the trivial `G`-action. -/
@[expose] def trivialFDRep (U : FGModuleCat k) : FDRep k G :=
  FDRep.of (Representation.trivial k G U)

omit [Finite G] [DecidableEq G] in
@[simp]
lemma trivialFDRep_rho_apply (U : FGModuleCat k) (g : G) (u : U) :
    (trivialFDRep (G := G) U).ρ g u = u :=
  rfl

/-- A linear map between finite-dimensional vector spaces as an intertwiner of their trivial
actions. -/
@[expose] def trivialFDRepMap {U V : FGModuleCat k} (f : U ⟶ V) :
    trivialFDRep (G := G) U ⟶ trivialFDRep (G := G) V :=
  FDRep.forget₂HomLinearEquiv _ _ <| (Rep.trivialFunctor k G).map f.hom

/-- The trivial-action embedding of finite-dimensional vector spaces into representations. -/
@[expose] def trivialFDRepFunctor : FGModuleCat k ⥤ FDRep k G where
  obj := trivialFDRep
  map := trivialFDRepMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A finite-dimensional vector space reconstructed as a left module over the regular graded
group algebra: it has one copy in every degree and every regular basis vector translates those
copies identically. -/
@[expose] def vectorToLeftRegularModule :
    FGModuleCat k ⥤ Mod (VecTwisted k G 1) (regularAlgebra k G).X :=
  trivialFDRepFunctor (k := k) (G := G) ⋙
    representationToBimodule (k := k) (G := G) ⋙
      Bimod.toLeftMod (regularAlgebra k G) (regularAlgebra k G)

lemma vectorToLeftRegularModule_smul_regularBasis (U : FGModuleCat k)
    (g h n : Additive G) (hgh : g + h = n)
    (u : U) :
    ((((vectorToLeftRegularModule (k := k) (G := G)).obj U).mod.smul.hom n).hom
      (tmul (regularAlgebra k G).X
        ((vectorToLeftRegularModule (k := k) (G := G)).obj U).X hgh
        (regularBasis k G g) u)) = u := by
  change ((representationActLeft (trivialFDRep (G := G) U)).hom n).hom
      (tmul (regularAlgebra k G).X (representationObject (trivialFDRep (G := G) U)) hgh
        (regularBasis k G g) u) = u
  simpa only [trivialFDRep_rho_apply] using
    (representationActLeft_hom_tmul_regularBasis (trivialFDRep (G := G) U)
      g h n hgh u)

@[simp]
lemma vectorToLeftRegularModule_map_hom_apply {U V : FGModuleCat k} (f : U ⟶ V)
    (g : Additive G) (x : U) :
    ((((vectorToLeftRegularModule (k := k) (G := G)).map f).hom.hom g).hom x) =
      f.hom.hom x :=
  rfl

/-- The neutral component of a left module over the regular graded group algebra. -/
@[expose] def leftRegularModuleNeutralObject
    (M : Mod (VecTwisted k G 1) (regularAlgebra k G).X) : FGModuleCat k :=
  letI : Module.Finite k (M.X.obj 0) := by
    have hM := M.X.property
    rw [objects_iff] at hM
    exact (hM.2 0).1
  FGModuleCat.of k (M.X.obj 0)

/-- Restriction of a left regular-module morphism to the neutral component. -/
@[expose] def leftRegularModuleNeutralMap
    {M N : Mod (VecTwisted k G 1) (regularAlgebra k G).X} (f : M ⟶ N) :
    leftRegularModuleNeutralObject M ⟶ leftRegularModuleNeutralObject N :=
  FGModuleCat.ofHom (f.hom.hom 0).hom

/-- Taking the neutral component of a left regular graded module, functorially. -/
@[expose] def leftRegularModuleToVector :
    Mod (VecTwisted k G 1) (regularAlgebra k G).X ⥤ FGModuleCat k where
  obj := leftRegularModuleNeutralObject
  map := leftRegularModuleNeutralMap
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma leftRegularModuleToVector_map
    {M N : Mod (VecTwisted k G 1) (regularAlgebra k G).X} (f : M ⟶ N) :
    (leftRegularModuleToVector (k := k) (G := G)).map f =
      leftRegularModuleNeutralMap f :=
  rfl

variable (M : Mod (VecTwisted k G 1) (regularAlgebra k G).X)

/-- Left translation in a one-sided regular module by the homogeneous basis vector `e_g`. -/
@[expose] def leftModTranslation {g h n : Additive G} (hgh : g + h = n) :
    M.X.obj h →ₗ[k] M.X.obj n :=
  (M.mod.smul.hom n).hom.comp <|
    tmul (regularAlgebra k G).X M.X hgh (regularBasis k G g)

@[simp]
lemma leftModTranslation_apply {g h n : Additive G} (hgh : g + h = n)
    (x : M.X.obj h) :
    leftModTranslation M hgh x =
      (M.mod.smul.hom n).hom
        (tmul (regularAlgebra k G).X M.X hgh (regularBasis k G g) x) :=
  rfl

/-- Successive left translations in a one-sided module multiply their regular basis labels. -/
lemma leftModTranslation_trans {g h i p q n : Additive G}
    (hgh : g + h = p) (hpi : p + i = n) (hhi : h + i = q) (hgq : g + q = n)
    (x : M.X.obj i) :
    leftModTranslation M hgq (leftModTranslation M hhi x) =
      leftModTranslation M hpi x := by
  subst p
  subst q
  have hp := congrArg
    (fun f ↦ (f.hom n).hom
      (tmul ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) M.X hpi
        (tmul (regularAlgebra k G).X (regularAlgebra k G).X rfl
          (regularBasis k G g) (regularBasis k G h)) x))
    M.mod.mul_smul
  simp only [comp_hom_hom_apply] at hp
  have hwμ := whiskerRight_hom_tmul μ[(regularAlgebra k G).X] M.X hpi
    (tmul (regularAlgebra k G).X (regularAlgebra k G).X rfl
      (regularBasis k G g) (regularBasis k G h)) x
  rewrite (config := { transparency := .default }) [hwμ] at hp
  rw [regularAlgebraMul_hom_tmul_regularBasis] at hp
  have ha := associator_hom_hom_tmul (regularAlgebra k G).X
    (regularAlgebra k G).X M.X rfl hpi rfl hgq
      (regularBasis k G g) (regularBasis k G h) x
  simp only [ObjectProperty.tensorObj_obj, regularAlgebra_obj, AddMonoidHom.id_apply] at ha
  rewrite (config := { transparency := .default }) [ha, map_smul, one_smul] at hp
  have hw := whiskerLeft_hom_tmul (regularAlgebra k G).X M.mod.smul hgq
    (regularBasis k G g)
      (tmul (regularAlgebra k G).X M.X rfl (regularBasis k G h) x)
  rewrite (config := { transparency := .default }) [hw] at hp
  simpa only [leftModTranslation_apply] using hp.symm

/-- Translation by `e_1` is the identity in a one-sided regular module. -/
lemma leftModTranslation_zero (i : Additive G) (x : M.X.obj i) :
    leftModTranslation M (zero_add i) x = x := by
  have hp := congrArg
    (fun f ↦ (f.hom i).hom
      (tmul (𝟙_ (VecTwisted k G 1)) M.X (zero_add i) (unitCoeff.symm 1) x))
    M.mod.one_smul
  simp only [comp_hom_hom_apply] at hp
  have hw := whiskerRight_hom_tmul η[(regularAlgebra k G).X] M.X (zero_add i)
    (unitCoeff.symm 1) x
  rewrite (config := { transparency := .default }) [hw] at hp
  rw [one_regularAlgebra_apply, LinearEquiv.apply_symm_apply, one_smul] at hp
  have hu := leftUnitor_hom_hom_tmul M.X (unitCoeff.symm 1) x
  rewrite (config := { transparency := .default }) [hu] at hp
  rw [LinearEquiv.apply_symm_apply, one_smul] at hp
  simpa only [leftModTranslation_apply] using hp

/-- The degree-zero translation identity is independent of the chosen proof of `0 + 0 = 0`. -/
lemma leftModTranslation_zero_zero (h : (0 : Additive G) + 0 = 0) (x : M.X.obj 0) :
    leftModTranslation M h x = x := by
  have hh : h = zero_add 0 := Subsingleton.elim _ _
  cases hh
  exact leftModTranslation_zero M 0 x

/-- A translation whose degree adds to zero is the degree-zero identity. -/
lemma leftModTranslation_to_zero {g : Additive G} (h : g + 0 = 0) (x : M.X.obj 0) :
    leftModTranslation M h x = x := by
  have hg : g = 0 := by simpa using h
  subst g
  exact leftModTranslation_zero_zero M h x

/-- Left translation identifies the neutral component of a one-sided regular module with every
homogeneous component; the inverse translates by `e_(g⁻¹)`. -/
@[expose] def leftModNeutralComponentEquiv (g : Additive G) :
    M.X.obj 0 ≃ₗ[k] M.X.obj g where
  toFun := leftModTranslation M (add_zero g)
  invFun := leftModTranslation M (neg_add_cancel g)
  left_inv x := by
    rw [leftModTranslation_trans M (neg_add_cancel g) (zero_add 0)
      (add_zero g) (neg_add_cancel g)]
    exact leftModTranslation_zero M 0 x
  right_inv x := by
    rw [leftModTranslation_trans M (add_neg_cancel g) (zero_add g)
      (neg_add_cancel g) (add_zero g)]
    exact leftModTranslation_zero M g x
  map_add' x y := map_add (leftModTranslation M (add_zero g)) x y
  map_smul' r x := map_smul (leftModTranslation M (add_zero g)) r x

/-- One-sided module morphisms commute with homogeneous left translation. -/
lemma leftModTranslation_natural
    {N : Mod (VecTwisted k G 1) (regularAlgebra k G).X} (f : M ⟶ N)
    {g h n : Additive G} (hgh : g + h = n) (x : M.X.obj h) :
    (f.hom.hom n).hom (leftModTranslation M hgh x) =
      leftModTranslation N hgh ((f.hom.hom h).hom x) := by
  have hact : M.mod.smul ≫ f.hom =
      (regularAlgebra k G).X ◁ f.hom ≫ N.mod.smul :=
    IsModHom.smul_hom
  have hf := congrArg
    (fun a ↦ (a.hom n).hom
      (tmul (regularAlgebra k G).X M.X hgh (regularBasis k G g) x))
    hact
  rw [comp_hom_hom_apply, comp_hom_hom_apply] at hf
  have hw := whiskerLeft_hom_tmul (regularAlgebra k G).X f.hom hgh
    (regularBasis k G g) x
  rewrite (config := { transparency := .default }) [hw] at hf
  simpa only [leftModTranslation_apply] using hf

/-- Degreewise left translation reconstructs a one-sided regular module from its neutral
component. -/
@[expose] def leftModReconstructionCarrierIso :
    ((vectorToLeftRegularModule (k := k) (G := G)).obj
      (leftRegularModuleNeutralObject M)).X ≅ M.X :=
  ObjectProperty.isoMk _ <| CategoryTheory.GradedObject.isoMk _ _ fun g ↦
    (leftModNeutralComponentEquiv M g).toModuleIso

@[simp]
lemma leftModReconstructionCarrierIso_hom_apply (g : Additive G) (x : M.X.obj 0) :
    ((leftModReconstructionCarrierIso M).hom.hom g).hom x =
      leftModTranslation M (add_zero g) x :=
  rfl

@[simp]
lemma leftModReconstructionCarrierIso_inv_apply (g : Additive G) (x : M.X.obj g) :
    ((leftModReconstructionCarrierIso M).inv.hom g).hom x =
      leftModTranslation M (neg_add_cancel g) x :=
  rfl

/-- Degreewise left translation intertwines the reconstructed and original left actions. -/
lemma leftModReconstructionCarrierIso_smul :
    ((vectorToLeftRegularModule (k := k) (G := G)).obj
        (leftRegularModuleNeutralObject M)).mod.smul ≫
        (leftModReconstructionCarrierIso M).hom =
      (regularAlgebra k G).X ◁ (leftModReconstructionCarrierIso M).hom ≫
        M.mod.smul := by
  refine tensor_hom_ext fun g h n hgh x u ↦ ?_
  change M.X.obj 0 at u
  rw [eq_regularCoefficient_smul_regularBasis k G g x]
  rw [comp_hom_hom_apply, comp_hom_hom_apply]
  rewrite (config := { transparency := .default })
    [map_smul, map_smul, vectorToLeftRegularModule_smul_regularBasis,
      map_smul, leftModReconstructionCarrierIso_hom_apply]
  have hw := whiskerLeft_hom_tmul (regularAlgebra k G).X
    (leftModReconstructionCarrierIso M).hom hgh (regularBasis k G g) u
  rewrite (config := { transparency := .default }) [map_smul, hw, map_smul]
  have hc := leftModReconstructionCarrierIso_hom_apply M h u
  rewrite (config := { transparency := .default }) [hc]
  simpa only [leftModTranslation_apply] using congrArg
    (fun z ↦ regularCoefficient k G g x • z)
    (leftModTranslation_trans M hgh (add_zero n) (add_zero h) hgh u).symm

/-- Reconstructing a one-sided left regular module from its neutral component recovers it. -/
def leftModReconstructionIso :
    (vectorToLeftRegularModule (k := k) (G := G)).obj
        (leftRegularModuleNeutralObject M) ≅ M :=
  Mod.mkIso (leftModReconstructionCarrierIso M)
    (leftModReconstructionCarrierIso_smul M)

/-- The left-module reconstruction carrier is natural in the original module. -/
lemma leftModReconstructionCarrierIso_natural_apply
    {N : Mod (VecTwisted k G 1) (regularAlgebra k G).X} (f : M ⟶ N)
    (g : Additive G) (x : M.X.obj 0) :
    ((leftModReconstructionCarrierIso N).hom.hom g).hom
        ((((vectorToLeftRegularModule (k := k) (G := G)).map
          (leftRegularModuleNeutralMap f)).hom.hom g).hom x) =
      (f.hom.hom g).hom (((leftModReconstructionCarrierIso M).hom.hom g).hom x) := by
  change leftModTranslation N (add_zero g) ((f.hom.hom 0).hom x) =
    (f.hom.hom g).hom (leftModTranslation M (add_zero g) x)
  exact (leftModTranslation_natural M f (add_zero g) x).symm

lemma leftModReconstructionCarrierIso_natural
    {N : Mod (VecTwisted k G 1) (regularAlgebra k G).X} (f : M ⟶ N) :
    ((vectorToLeftRegularModule (k := k) (G := G)).map
        (leftRegularModuleNeutralMap f)).hom ≫
        (leftModReconstructionCarrierIso N).hom =
      (leftModReconstructionCarrierIso M).hom ≫ f.hom := by
  refine ObjectProperty.hom_ext _ (CategoryTheory.GradedObject.hom_ext _ _ fun g ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  change M.X.obj 0 at x
  exact leftModReconstructionCarrierIso_natural_apply M f g x

/-- Reconstruction-after-neutral is naturally isomorphic to the identity on left regular
modules. -/
def leftModReconstructionNatIso :
    leftRegularModuleToVector (k := k) (G := G) ⋙
        vectorToLeftRegularModule (k := k) (G := G) ≅
      𝟭 (Mod (VecTwisted k G 1) (regularAlgebra k G).X) :=
  NatIso.ofComponents leftModReconstructionIso fun {X Y} f ↦ by
    apply Mod.hom_ext
    simp only [Functor.comp_map, Functor.id_map, leftModReconstructionIso, Mod.comp_hom',
        Mod.mkIso_hom_hom, leftRegularModuleToVector_map]
    refine ObjectProperty.hom_ext _ (CategoryTheory.GradedObject.hom_ext _ _ fun g ↦
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    change X.X.obj 0 at x
    exact leftModReconstructionCarrierIso_natural_apply X f g x

/-- Taking the neutral component of a reconstructed left regular module returns the original
finite-dimensional vector space. -/
def leftModNeutralReconstructionIso (U : FGModuleCat k) :
    leftRegularModuleNeutralObject
        ((vectorToLeftRegularModule (k := k) (G := G)).obj U) ≅ U :=
  Iso.refl _

/-- Neutral-after-reconstruction is naturally isomorphic to the identity on finite-dimensional
vector spaces. -/
def leftModNeutralReconstructionNatIso :
    vectorToLeftRegularModule (k := k) (G := G) ⋙
        leftRegularModuleToVector (k := k) (G := G) ≅
      𝟭 (FGModuleCat k) :=
  NatIso.ofComponents leftModNeutralReconstructionIso fun f ↦ by
    ext
    rfl

/-- Left modules over the regular graded group algebra are finite-dimensional vector spaces,
through their neutral component. -/
def leftRegularModuleEquivalence :
    Mod (VecTwisted k G 1) (regularAlgebra k G).X ≌ FGModuleCat k where
  functor := leftRegularModuleToVector
  inverse := vectorToLeftRegularModule
  unitIso := leftModReconstructionNatIso.symm
  counitIso := leftModNeutralReconstructionNatIso
  functor_unitIso_comp X := by
    ext x
    change ((leftModReconstructionIso X).inv.hom.hom 0).hom x = x
    change X.X.obj 0 at x
    rw [leftModReconstructionIso, Mod.mkIso_inv_hom,
      leftModReconstructionCarrierIso_inv_apply]
    change leftModTranslation X (neg_add_cancel 0) x = x
    exact leftModTranslation_to_zero X (neg_add_cancel 0) x

/-- A finite-dimensional vector space reconstructed as a right module over the regular graded
group algebra, encoded as a bimodule with trivial left algebra. -/
@[expose] def representationToRightRegularBimodule :
    FDRep k G ⥤
      Bimod (Mon.mk (𝟙_ (VecTwisted k G 1))) (regularAlgebra k G) where
  obj U :=
    let Q := (Bimod.ofRightMod (regularAlgebra k G)).obj
      ((Bimod.toRightMod (regularAlgebra k G) (regularAlgebra k G)).obj
        (representationBimodule U))
    { X := representationObject U
      actLeft := (λ_ (representationObject U)).hom
      one_actLeft := by simp
      left_assoc := Q.left_assoc
      actRight := representationActRight U
      actRight_one := representationActRight_one U
      right_assoc := representationActRight_assoc U
      middle_assoc := Q.middle_assoc }
  map f :=
    { hom := representationObjectMap f
      left_act_hom := (leftUnitor_naturality (representationObjectMap f)).symm
      right_act_hom := representationActRight_natural f }
  map_id U := by
    ext
    exact congrArg (fun q ↦ q.hom) (representationObjectMap_id U)
  map_comp f g := by
    ext
    exact congrArg (fun q ↦ q.hom) (representationObjectMap_comp f g)

/-- A finite-dimensional vector space as a right module over the regular graded group algebra,
through its trivial representation, encoded as a bimodule with trivial left algebra. -/
@[expose] def vectorToRightRegularBimodule :
    FGModuleCat k ⥤
      Bimod (Mon.mk (𝟙_ (VecTwisted k G 1))) (regularAlgebra k G) :=
  trivialFDRepFunctor (k := k) (G := G) ⋙
    representationToRightRegularBimodule (k := k) (G := G)

lemma vectorToRightRegularBimodule_rightAct_regularBasis (U : FGModuleCat k)
    (h g n : Additive G) (hgh : h + g = n)
    (u : U) :
    ((((vectorToRightRegularBimodule (k := k) (G := G)).obj U).actRight.hom n).hom
      (tmul ((vectorToRightRegularBimodule (k := k) (G := G)).obj U).X
        (regularAlgebra k G).X hgh u (regularBasis k G g))) = u := by
  change ((representationActRight (trivialFDRep (G := G) U)).hom n).hom
      (tmul (representationObject (trivialFDRep (G := G) U))
        (regularAlgebra k G).X hgh u (regularBasis k G g)) = u
  exact representationActRight_hom_tmul_regularBasis (trivialFDRep (G := G) U)
    h g n hgh u

@[simp]
lemma vectorToRightRegularBimodule_map_hom_apply {U V : FGModuleCat k} (f : U ⟶ V)
    (g : Additive G) (x : U) :
    ((((vectorToRightRegularBimodule (k := k) (G := G)).map f).hom.hom g).hom x) =
      f.hom.hom x :=
  rfl

/-- The neutral component of a right regular module, in its bimodule-over-the-trivial-algebra
encoding. -/
@[expose] def rightRegularBimoduleNeutralObject
    (P : Bimod (Mon.mk (𝟙_ (VecTwisted k G 1))) (regularAlgebra k G)) : FGModuleCat k :=
  letI : Module.Finite k (P.X.obj 0) := by
    have hP := P.X.property
    rw [objects_iff] at hP
    exact (hP.2 0).1
  FGModuleCat.of k (P.X.obj 0)

/-- Restriction of a right regular-module morphism to its neutral component. -/
@[expose] def rightRegularBimoduleNeutralMap
    {P Q : Bimod (Mon.mk (𝟙_ (VecTwisted k G 1))) (regularAlgebra k G)} (f : P ⟶ Q) :
    rightRegularBimoduleNeutralObject P ⟶ rightRegularBimoduleNeutralObject Q :=
  FGModuleCat.ofHom (f.hom.hom 0).hom

/-- Taking the neutral component of an encoded right regular module, functorially. -/
@[expose] def rightRegularBimoduleToVector :
    Bimod (Mon.mk (𝟙_ (VecTwisted k G 1))) (regularAlgebra k G) ⥤ FGModuleCat k where
  obj := rightRegularBimoduleNeutralObject
  map := rightRegularBimoduleNeutralMap
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma rightRegularBimoduleToVector_map
    {P Q : Bimod (Mon.mk (𝟙_ (VecTwisted k G 1))) (regularAlgebra k G)} (f : P ⟶ Q) :
    (rightRegularBimoduleToVector (k := k) (G := G)).map f =
      rightRegularBimoduleNeutralMap f :=
  rfl

variable (P : Bimod (Mon.mk (𝟙_ (VecTwisted k G 1))) (regularAlgebra k G))

/-- Right translation in a one-sided regular module by the homogeneous basis vector `e_g`. -/
@[expose] def rightBimodTranslation {h g n : Additive G} (hhg : h + g = n) :
    P.X.obj h →ₗ[k] P.X.obj n :=
  (P.actRight.hom n).hom.comp <| (tmul P.X (regularAlgebra k G).X hhg).flip
    (regularBasis k G g)

/-- Successive right translations in a one-sided module multiply their basis labels. -/
lemma rightBimodTranslation_trans {i g h p q n : Additive G}
    (hig : i + g = p) (hph : p + h = n) (hgh : g + h = q) (hiq : i + q = n)
    (x : P.X.obj i) :
    rightBimodTranslation P hph (rightBimodTranslation P hig x) =
      rightBimodTranslation P hiq x := by
  subst p
  subst q
  have hp := congrArg
    (fun f ↦ (f.hom n).hom
      (tmul P.X ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) hiq x
        (tmul (regularAlgebra k G).X (regularAlgebra k G).X rfl
          (regularBasis k G g) (regularBasis k G h))))
    P.right_assoc
  simp only [comp_hom_hom_apply] at hp
  have hwμ := whiskerLeft_hom_tmul P.X μ[(regularAlgebra k G).X] hiq x
    (tmul (regularAlgebra k G).X (regularAlgebra k G).X rfl
      (regularBasis k G g) (regularBasis k G h))
  rewrite (config := { transparency := .default }) [hwμ] at hp
  rw [regularAlgebraMul_hom_tmul_regularBasis] at hp
  have ha := associator_inv_hom_tmul P.X (regularAlgebra k G).X
    (regularAlgebra k G).X rfl hph rfl hiq x
      (regularBasis k G g) (regularBasis k G h)
  simp only [ObjectProperty.tensorObj_obj, regularAlgebra_obj, ObjectProperty.associator_def,
      ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, AddMonoidHom.id_apply] at ha
  rewrite (config := { transparency := .default }) [ha, map_smul, one_smul] at hp
  have hw := whiskerRight_hom_tmul P.actRight (regularAlgebra k G).X hph
    (tmul P.X (regularAlgebra k G).X rfl x (regularBasis k G g))
      (regularBasis k G h)
  rewrite (config := { transparency := .default }) [hw] at hp
  exact hp.symm

/-- Right translation by `e_1` is the identity in a one-sided regular module. -/
@[simp]
lemma rightBimodTranslation_zero (i : Additive G) (x : P.X.obj i) :
    rightBimodTranslation P (add_zero i) x = x := by
  have hp := congrArg
    (fun f ↦ (f.hom i).hom
      (tmul P.X (𝟙_ (VecTwisted k G 1)) (add_zero i) x (unitCoeff.symm 1)))
    P.actRight_one
  simp only [comp_hom_hom_apply] at hp
  have hw := whiskerLeft_hom_tmul P.X η[(regularAlgebra k G).X] (add_zero i) x
    (unitCoeff.symm 1)
  rewrite (config := { transparency := .default }) [hw] at hp
  rw [one_regularAlgebra_apply, LinearEquiv.apply_symm_apply, one_smul] at hp
  have hu := rightUnitor_hom_hom_tmul P.X x (unitCoeff.symm 1)
  rewrite (config := { transparency := .default }) [hu] at hp
  rw [LinearEquiv.apply_symm_apply, one_smul] at hp
  change (P.actRight.hom i).hom
    (tmul P.X (regularAlgebra k G).X (add_zero i) x (regularBasis k G 0)) = x
  exact hp

/-- The degree-zero right translation identity is independent of the proof of `0 + 0 = 0`. -/
lemma rightBimodTranslation_zero_zero (h : (0 : Additive G) + 0 = 0) (x : P.X.obj 0) :
    rightBimodTranslation P h x = x := by
  have hh : h = add_zero 0 := Subsingleton.elim _ _
  cases hh
  exact rightBimodTranslation_zero P 0 x

/-- A right translation from degree zero whose output degree is zero is the identity. -/
lemma rightBimodTranslation_to_zero {g : Additive G} (h : 0 + g = 0) (x : P.X.obj 0) :
    rightBimodTranslation P h x = x := by
  have hg : g = 0 := by simpa using h
  subst g
  exact rightBimodTranslation_zero_zero P h x

/-- Right translation identifies the neutral component with every homogeneous component. -/
@[expose] def rightBimodNeutralComponentEquiv (g : Additive G) :
    P.X.obj 0 ≃ₗ[k] P.X.obj g where
  toFun := rightBimodTranslation P (zero_add g)
  invFun := rightBimodTranslation P (add_neg_cancel g)
  left_inv x := by
    rw [rightBimodTranslation_trans P (zero_add g) (add_neg_cancel g)
      (add_neg_cancel g) (zero_add 0)]
    exact rightBimodTranslation_zero P 0 x
  right_inv x := by
    rw [rightBimodTranslation_trans P (add_neg_cancel g) (zero_add g)
      (neg_add_cancel g) (add_zero g)]
    exact rightBimodTranslation_zero P g x
  map_add' x y := map_add (rightBimodTranslation P (zero_add g)) x y
  map_smul' r x := map_smul (rightBimodTranslation P (zero_add g)) r x

/-- Morphisms of encoded right regular modules commute with homogeneous right translation. -/
lemma rightBimodTranslation_natural
    {Q : Bimod (Mon.mk (𝟙_ (VecTwisted k G 1))) (regularAlgebra k G)} (f : P ⟶ Q)
    {h g n : Additive G} (hhg : h + g = n) (x : P.X.obj h) :
    (f.hom.hom n).hom (rightBimodTranslation P hhg x) =
      rightBimodTranslation Q hhg ((f.hom.hom h).hom x) := by
  have hact : P.actRight ≫ f.hom =
      f.hom ▷ (regularAlgebra k G).X ≫ Q.actRight :=
    f.right_act_hom
  have hf := congrArg
    (fun a ↦ (a.hom n).hom
      (tmul P.X (regularAlgebra k G).X hhg x (regularBasis k G g)))
    hact
  rw [comp_hom_hom_apply, comp_hom_hom_apply] at hf
  have hw := whiskerRight_hom_tmul f.hom (regularAlgebra k G).X hhg x
    (regularBasis k G g)
  rewrite (config := { transparency := .default }) [hw] at hf
  exact hf

/-- Degreewise right translation reconstructs an encoded right regular module from its neutral
component. -/
@[expose] def rightBimodReconstructionCarrierIso :
    ((vectorToRightRegularBimodule (k := k) (G := G)).obj
      (rightRegularBimoduleNeutralObject P)).X ≅ P.X :=
  ObjectProperty.isoMk _ <| CategoryTheory.GradedObject.isoMk _ _ fun g ↦
    (rightBimodNeutralComponentEquiv P g).toModuleIso

@[simp]
lemma rightBimodReconstructionCarrierIso_hom_apply (g : Additive G) (x : P.X.obj 0) :
    ((rightBimodReconstructionCarrierIso P).hom.hom g).hom x =
      rightBimodTranslation P (zero_add g) x := by
  change (rightBimodNeutralComponentEquiv P g) x =
    rightBimodTranslation P (zero_add g) x
  rfl

@[simp]
lemma rightBimodReconstructionCarrierIso_inv_apply (g : Additive G) (x : P.X.obj g) :
    ((rightBimodReconstructionCarrierIso P).inv.hom g).hom x =
      rightBimodTranslation P (add_neg_cancel g) x :=
  rfl

lemma rightBimodReconstructionCarrierIso_right_act_explicit :
    representationActRight
          (trivialFDRep (G := G) (rightRegularBimoduleNeutralObject P)) ≫
        (rightBimodReconstructionCarrierIso P).hom =
      (rightBimodReconstructionCarrierIso P).hom ▷ (regularAlgebra k G).X ≫
        P.actRight := by
  refine tensorRegular_hom_ext k G fun h g n hgh u ↦ ?_
  change ((rightBimodReconstructionCarrierIso P).hom.hom n).hom
      (((representationActRight
        (trivialFDRep (G := G) (rightRegularBimoduleNeutralObject P))).hom n).hom
          (tmul (representationObject
            (trivialFDRep (G := G) (rightRegularBimoduleNeutralObject P)))
            (regularAlgebra k G).X hgh u (regularBasis k G g))) =
    (P.actRight.hom n).hom
      ((((rightBimodReconstructionCarrierIso P).hom ▷
        (regularAlgebra k G).X).hom n).hom
          (tmul (representationObject
            (trivialFDRep (G := G) (rightRegularBimoduleNeutralObject P)))
            (regularAlgebra k G).X hgh u (regularBasis k G g)))
  rw [representationActRight_hom_tmul_regularBasis]
  change P.X.obj 0 at u
  rw [rightBimodReconstructionCarrierIso_hom_apply]
  have hw := whiskerRight_hom_tmul (rightBimodReconstructionCarrierIso P).hom
    (regularAlgebra k G).X hgh u (regularBasis k G g)
  rewrite (config := { transparency := .default }) [hw]
  have hc := rightBimodReconstructionCarrierIso_hom_apply P h u
  rewrite (config := { transparency := .default }) [hc]
  exact (rightBimodTranslation_trans P (zero_add h) hgh hgh (zero_add n) u).symm

/-- Reconstructing an encoded right regular module from its neutral component recovers it. -/
def rightBimodReconstructionIso :
    (vectorToRightRegularBimodule (k := k) (G := G)).obj
        (rightRegularBimoduleNeutralObject P) ≅ P :=
  Bimod.isoOfIso (rightBimodReconstructionCarrierIso P) (by
    rw [Bimod.actLeft_eq_leftUnitor, Bimod.actLeft_eq_leftUnitor]
    exact (leftUnitor_naturality (rightBimodReconstructionCarrierIso P).hom).symm)
    (by
      change representationActRight
            (trivialFDRep (G := G) (rightRegularBimoduleNeutralObject P)) ≫
          (rightBimodReconstructionCarrierIso P).hom =
        (rightBimodReconstructionCarrierIso P).hom ▷ (regularAlgebra k G).X ≫
          P.actRight
      exact rightBimodReconstructionCarrierIso_right_act_explicit P)

/-- The right-module reconstruction carrier is natural in the original module. -/
lemma rightBimodReconstructionCarrierIso_natural_apply
    {Q : Bimod (Mon.mk (𝟙_ (VecTwisted k G 1))) (regularAlgebra k G)} (f : P ⟶ Q)
    (g : Additive G) (x : P.X.obj 0) :
    ((rightBimodReconstructionCarrierIso Q).hom.hom g).hom
        ((((vectorToRightRegularBimodule (k := k) (G := G)).map
          (rightRegularBimoduleNeutralMap f)).hom.hom g).hom x) =
      (f.hom.hom g).hom (((rightBimodReconstructionCarrierIso P).hom.hom g).hom x) := by
  change rightBimodTranslation Q (zero_add g) ((f.hom.hom 0).hom x) =
    (f.hom.hom g).hom (rightBimodTranslation P (zero_add g) x)
  exact (rightBimodTranslation_natural P f (zero_add g) x).symm

lemma rightBimodReconstructionCarrierIso_natural
    {Q : Bimod (Mon.mk (𝟙_ (VecTwisted k G 1))) (regularAlgebra k G)} (f : P ⟶ Q) :
    ((vectorToRightRegularBimodule (k := k) (G := G)).map
        (rightRegularBimoduleNeutralMap f)).hom ≫
        (rightBimodReconstructionCarrierIso Q).hom =
      (rightBimodReconstructionCarrierIso P).hom ≫ f.hom := by
  refine ObjectProperty.hom_ext _ (CategoryTheory.GradedObject.hom_ext _ _ fun g ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  change P.X.obj 0 at x
  exact rightBimodReconstructionCarrierIso_natural_apply P f g x

/-- Reconstruction-after-neutral is naturally isomorphic to the identity on encoded right
regular modules. -/
def rightBimodReconstructionNatIso :
    rightRegularBimoduleToVector (k := k) (G := G) ⋙
        vectorToRightRegularBimodule (k := k) (G := G) ≅
      𝟭 (Bimod (Mon.mk (𝟙_ (VecTwisted k G 1))) (regularAlgebra k G)) :=
  NatIso.ofComponents rightBimodReconstructionIso fun {X Y} f ↦ by
    apply Bimod.hom_ext
    simp only [Functor.comp_map, Functor.id_map, rightBimodReconstructionIso, Bimod.comp_hom',
        Bimod.isoOfIso_hom_hom, rightRegularBimoduleToVector_map]
    refine ObjectProperty.hom_ext _ (CategoryTheory.GradedObject.hom_ext _ _ fun g ↦
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    change X.X.obj 0 at x
    exact rightBimodReconstructionCarrierIso_natural_apply X f g x

/-- Neutral-after-reconstruction returns the original finite-dimensional vector space on the
right-module side. -/
def rightBimodNeutralReconstructionIso (U : FGModuleCat k) :
    rightRegularBimoduleNeutralObject
        ((vectorToRightRegularBimodule (k := k) (G := G)).obj U) ≅ U :=
  Iso.refl _

/-- Neutral-after-reconstruction is naturally the identity for encoded right regular modules. -/
def rightBimodNeutralReconstructionNatIso :
    vectorToRightRegularBimodule (k := k) (G := G) ⋙
        rightRegularBimoduleToVector (k := k) (G := G) ≅
      𝟭 (FGModuleCat k) :=
  NatIso.ofComponents rightBimodNeutralReconstructionIso fun f ↦ by
    ext
    rfl

/-- Encoded right modules over the regular graded group algebra are finite-dimensional vector
spaces through their neutral component. -/
def rightRegularBimoduleEquivalence :
    Bimod (Mon.mk (𝟙_ (VecTwisted k G 1))) (regularAlgebra k G) ≌ FGModuleCat k where
  functor := rightRegularBimoduleToVector
  inverse := vectorToRightRegularBimodule
  unitIso := rightBimodReconstructionNatIso.symm
  counitIso := rightBimodNeutralReconstructionNatIso
  functor_unitIso_comp X := by
    ext x
    change ((rightBimodReconstructionIso X).inv.hom.hom 0).hom x = x
    change X.X.obj 0 at x
    rw [rightBimodReconstructionIso, Bimod.isoOfIso_inv_hom,
      rightBimodReconstructionCarrierIso_inv_apply]
    change rightBimodTranslation X (add_neg_cancel 0) x = x
    exact rightBimodTranslation_to_zero X (add_neg_cancel 0) x

/-- Right modules over the regular graded group algebra are finite-dimensional vector spaces.
This uses the landed non-braided encoding of right modules as bimodules over the trivial left
algebra. -/
def rightRegularModuleEquivalence :
    Mod (VecTwisted k G 1)ᴹᵒᵖ
        (MonoidalOpposite.mop (regularAlgebra k G).X) ≌ FGModuleCat k :=
  (Bimod.rightModEquivalence (regularAlgebra k G)).symm.trans
    rightRegularBimoduleEquivalence

end OneSidedRegularModules

end TauCeti.VecTwisted.RegularBimoduleRepresentations
