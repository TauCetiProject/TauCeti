/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import TauCeti.AlgebraicGeometry.Stack.Morphisms.QuasiCompact
public import TauCeti.AlgebraicGeometry.Stack.Morphisms.SmoothLocal.Representable

/-!
# Morphisms of stacks of finite type

A morphism `f : X ⟶ Y` of algebraic stacks is *of finite type*, `FiniteTypeStack f`, if it is
quasi-compact (`QuasiCompactStack`) and locally of finite type, the second condition being tested on
smooth atlases (`SmoothLocal`). The morphism `f` need not be representable by algebraic spaces.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteTypeStack`: morphisms of stacks of finite type.
* `TauCeti.AlgebraicGeometry.finiteTypeStack_ofSchemeMap_iff`,
  `TauCeti.AlgebraicGeometry.finiteTypeStack_ofSheafMap_iff`: agreement with schemes and with
  algebraic spaces.
* `TauCeti.AlgebraicGeometry.finiteTypeStack_iff_representableProperty`: for a morphism
  representable by algebraic spaces, being of finite type is tested on its base changes to schemes.
* `TauCeti.AlgebraicGeometry.FiniteTypeStack.baseChange`,
  `TauCeti.AlgebraicGeometry.FiniteTypeStack.comp`: base change and composition.
* `TauCeti.AlgebraicGeometry.finiteTypeStack_snd_iff`: locality on the target, for smooth surjective
  morphisms representable by algebraic spaces.
* `TauCeti.AlgebraicGeometry.finiteTypeStack_iff_of_sourceEquiv`,
  `TauCeti.AlgebraicGeometry.finiteTypeStack_comp_iff_of_isEquivalence`: invariance under
  equivalence.

## References

* [Stacks Project, Definition 101.17.1](https://stacks.math.columbia.edu/tag/06FS)
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack
open StackInGroupoids (ofScheme ofSheaf ofSheafMap ofSchemeMap)

universe u

variable {X Y Z : SchPseudofunctor.{u}} {U V : Scheme.{u}}

/-- A morphism of algebraic stacks is *of finite type* if it is locally of finite type, tested on
smooth atlases, and quasi-compact. -/
structure FiniteTypeStack (f : X ⟶ Y) : Prop where
  /-- A morphism of finite type is locally of finite type. -/
  locallyOfFiniteType : SmoothLocal @LocallyOfFiniteType f
  /-- A morphism of finite type is quasi-compact. -/
  quasiCompact : QuasiCompactStack f

/-- Unfolds `FiniteTypeStack`. -/
theorem finiteTypeStack_iff {f : X ⟶ Y} :
    FiniteTypeStack f ↔ SmoothLocal @LocallyOfFiniteType f ∧ QuasiCompactStack f :=
  ⟨fun h ↦ ⟨h.locallyOfFiniteType, h.quasiCompact⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- **Agreement with schemes.** The morphism of stacks induced by a morphism of schemes `g` is of
finite type exactly when `g` is locally of finite type and quasi-compact. -/
@[simp]
theorem finiteTypeStack_ofSchemeMap_iff {g : U ⟶ V} :
    FiniteTypeStack (ofSchemeMap g) ↔ LocallyOfFiniteType g ∧ QuasiCompact g :=
  finiteTypeStack_iff.trans (and_congr (smoothLocal_ofSchemeMap_iff (P := @LocallyOfFiniteType))
    quasiCompactStack_ofSchemeMap_iff)

/-- **Agreement on representable morphisms.** Let `f : X ⟶ Y` be representable by algebraic spaces,
where `Y` has a smooth atlas. Then `f` is of finite type exactly when its base changes to schemes,
which are morphisms of algebraic spaces, are locally of finite type and quasi-compact. -/
theorem finiteTypeStack_iff_representableProperty {f : X ⟶ Y} (hf : IsRepresentableBySpaces f)
    (hY : ∃ (V : Scheme.{u}) (v : (ofScheme V).toSchPseudofunctor ⟶ Y), SmoothAtlas v) :
    FiniteTypeStack f ↔ RepresentableProperty
      (Spaces.LocallyOfFiniteTypeSpace ⊓ Spaces.QuasiCompactSpace) f := by
  rw [finiteTypeStack_iff, representableProperty_inf_iff, Spaces.locallyOfFiniteTypeSpace_def,
    smoothLocal_iff_representableProperty (P := @LocallyOfFiniteType) hf hY,
    quasiCompactStack_iff_representableProperty hf]

/-- **Agreement with algebraic spaces.** The morphism of stacks induced by a morphism `α` of
algebraic spaces is of finite type exactly when `α` is locally of finite type and quasi-compact. -/
theorem finiteTypeStack_ofSheafMap_iff {F G : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (hF : Spaces.IsAlgebraicSpace F.obj) (hG : Spaces.IsAlgebraicSpace G.obj) (α : F ⟶ G) :
    FiniteTypeStack (X := (ofSheaf F).toSchPseudofunctor) (Y := (ofSheaf G).toSchPseudofunctor)
      (ofSheafMap α) ↔
        Spaces.LocallyOfFiniteTypeSpace α.hom ∧ Spaces.QuasiCompactSpace α.hom := by
  rw [Spaces.locallyOfFiniteTypeSpace_def]
  exact finiteTypeStack_iff.trans (and_congr
    (smoothLocal_ofSheafMap_iff (P := @LocallyOfFiniteType) hF hG α)
    (quasiCompactStack_ofSheafMap_iff α))

/-- Being of finite type is invariant under equivalences of the source over the target. -/
theorem finiteTypeStack_iff_of_sourceEquiv {X' : SchPseudofunctor.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y}
    (κ : X' ⟶ X) (e : f' ≅ κ ≫ f) [∀ S, (κ.app S).toFunctor.IsEquivalence] :
    FiniteTypeStack f' ↔ FiniteTypeStack f :=
  finiteTypeStack_iff.trans <|
    (and_congr (smoothLocal_iff_of_sourceEquiv (P := @LocallyOfFiniteType) κ e)
      (quasiCompactStack_iff_of_sourceEquiv κ e)).trans finiteTypeStack_iff.symm

/-- Being of finite type is invariant under isomorphism of morphisms. -/
theorem finiteTypeStack_iff_of_iso {f f' : X ⟶ Y} (e : f ≅ f') :
    FiniteTypeStack f ↔ FiniteTypeStack f' :=
  finiteTypeStack_iff_of_sourceEquiv (𝟙 X) (e ≪≫ (λ_ f').symm)

/-- Being of finite type is invariant under equivalences of the target. -/
theorem finiteTypeStack_comp_iff_of_isEquivalence {f : X ⟶ Y} (ψ : Y ⟶ Z)
    [∀ S, (ψ.app S).toFunctor.IsEquivalence] : FiniteTypeStack (f ≫ ψ) ↔ FiniteTypeStack f :=
  finiteTypeStack_iff.trans <|
    (and_congr (smoothLocal_comp_iff_of_isEquivalence (P := @LocallyOfFiniteType) ψ)
      (quasiCompactStack_comp_iff_of_isEquivalence ψ)).trans finiteTypeStack_iff.symm

/-- **Locality on the target.** Let `b : Y' ⟶ Y` be representable by algebraic spaces, smooth and
surjective, for instance a smooth atlas. Then `f` is of finite type exactly when its base change
`X ×_Y Y' ⟶ Y'` is. -/
theorem finiteTypeStack_snd_iff {Y' : SchPseudofunctor.{u}} {b : Y' ⟶ Y}
    (hb : RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) b) (f : X ⟶ Y) :
    FiniteTypeStack (twoFiberProduct.snd.{u + 1, u} f b) ↔ FiniteTypeStack f :=
  finiteTypeStack_iff.trans <|
    (and_congr (smoothLocal_snd_iff (P := @LocallyOfFiniteType) hb f)
      (quasiCompactStack_snd_iff hb f)).trans finiteTypeStack_iff.symm

namespace FiniteTypeStack

variable {f : X ⟶ Y}

/-- A morphism whose components are equivalences, for instance an identity, is of finite type, if
its target has a smooth atlas. -/
theorem of_isEquivalence (f : X ⟶ Y) [∀ S, (f.app S).toFunctor.IsEquivalence]
    (hY : ∃ (V : Scheme.{u}) (v : (ofScheme V).toSchPseudofunctor ⟶ Y), SmoothAtlas v) :
    FiniteTypeStack f :=
  have : MorphismProperty.ContainsIdentities @LocallyOfFiniteType.{u} := ⟨fun _ ↦ inferInstance⟩
  ⟨.of_isEquivalence (P := @LocallyOfFiniteType) f hY, .of_isEquivalence f⟩

/-- **Base change**, as the second projection of a 2-fibre product. -/
theorem baseChange_snd (hf : FiniteTypeStack f) (g : Z ⟶ Y)
    (hZ : ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ Z), SmoothAtlas b) :
    FiniteTypeStack (twoFiberProduct.snd.{u + 1, u} f g) :=
  ⟨SmoothLocal.baseChange_snd (P := @LocallyOfFiniteType) hf.locallyOfFiniteType g hZ,
    hf.quasiCompact.baseChange_snd g⟩

/-- **Base change.** The base change of a morphism of finite type along a morphism from a stack with
a smooth atlas is of finite type. -/
theorem baseChange (hf : FiniteTypeStack f) (g : Z ⟶ Y)
    (hZ : ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ Z), SmoothAtlas b) :
    FiniteTypeStack (twoFiberProduct.fst.{u + 1, u} g f) :=
  ⟨SmoothLocal.baseChange (P := @LocallyOfFiniteType) hf.locallyOfFiniteType g hZ,
    hf.quasiCompact.baseChange g⟩

/-- **Composition.** The composite of two morphisms of finite type is of finite type. -/
theorem comp (hf : FiniteTypeStack f) {g : Y ⟶ Z} (hg : FiniteTypeStack g) :
    FiniteTypeStack (f ≫ g) :=
  ⟨SmoothLocal.comp (P := @LocallyOfFiniteType) hf.locallyOfFiniteType hg.locallyOfFiniteType,
    hf.quasiCompact.comp hg.quasiCompact hg.locallyOfFiniteType.exists_smoothAtlas_source
      hg.locallyOfFiniteType.exists_smoothAtlas_target⟩

end FiniteTypeStack

end TauCeti.AlgebraicGeometry
