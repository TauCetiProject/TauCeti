/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Inertia
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property

/-!
# Monomorphisms of stacks in groupoids

A morphism `f : X ⟶ Y` of stacks in groupoids is a *monomorphism* if it is representable by
algebraic spaces and its base change `T ×_Y X ⟶ T` along every morphism from a scheme is a
monomorphism of algebraic spaces (Stacks, Definition 100.8.1). This is the representable property
`RepresentableProperty` for the class of monomorphisms of presheaves on schemes.

The main result is the comparison with the categorical notion of
`TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseFullyFaithful`: a morphism is a
monomorphism exactly when it is representable by algebraic spaces and fully faithful on every
fibre, equivalently when it is representable by algebraic spaces and its relative diagonal
`X ⟶ X ×_Y X` is a fiberwise equivalence (Stacks, Lemma 100.8.4). This lets monomorphisms be
recognised on fibre categories, where for instance the morphism `h_T ⟶ BG` attached to a
nontrivial group `G` visibly fails to be one, while statements about monomorphisms of algebraic
spaces apply to their base changes.

Monomorphisms contain the fiberwise equivalences, are stable under base change and are injective on
point sets, the square of relative diagonals along a monomorphism is 2-cartesian, and a morphism
of schemes is a monomorphism of represented stacks exactly when it is a monomorphism of schemes.
The inertia of the source of a monomorphism is the base change of the inertia of its target, so a
monomorphism does not change automorphism groups of objects.

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsMonomorphism`: monomorphisms of stacks in
  groupoids.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isMonomorphism_iff`: a monomorphism is a
  morphism representable by algebraic spaces which is fiberwise fully faithful.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isMonomorphism_iff_isFiberwiseEquiv_diagonal`:
  a monomorphism is a morphism representable by algebraic spaces whose relative diagonal is a
  fiberwise equivalence.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.isMonomorphism_fst`: monomorphisms
  are stable under base change.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsMonomorphism.pointSetMap_injective`: a
  monomorphism is injective on point sets.
* `StackInGroupoids.Hom.IsMonomorphism.isFiberwiseEquiv_diagonalSquareLift`: for a monomorphism
  `f : X ⟶ X'` and any `g : X' ⟶ Y`, the square of relative diagonals of `f ≫ g` and `g` is
  2-cartesian.
* `StackInGroupoids.Hom.IsMonomorphism.isFiberwiseEquiv_inertia_toTwoFiberProduct`: for a
  monomorphism `f : X ⟶ Y`, the comparison `I_X ⟶ I_Y ×_Y X` of inertias is a fiberwise
  equivalence.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.isMonomorphism_ofSheafMap_yoneda_map_iff`: a
  morphism of schemes induces a monomorphism of represented stacks exactly when it is a
  monomorphism.
* `StackInGroupoids.isMonomorphism_ofSheafMap_yoneda_map_SpecMap_algebraMap`: the morphism
  `Spec S ⟶ Spec R` of a localization `S` of `R` induces a monomorphism of stacks.

## References

* [Stacks Project, Lemma 100.8.4](https://stacks.math.columbia.edu/tag/04ZZ)
* [Stacks Project, Lemma 100.8.5](https://stacks.math.columbia.edu/tag/0500)
* Stacks Project, Properties of Algebraic Stacks, Lemma 100.8.6
* Stacks Project, Morphisms of Stacks, Lemma 101.5.6
-/

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

namespace Hom

variable {X Y : StackInGroupoids.{u}}

/-- A morphism `f : X ⟶ Y` of stacks in groupoids is a *monomorphism* if it is representable by
algebraic spaces and its base change `T ×_Y X ⟶ T` along every morphism `h_T ⟶ Y` from a scheme
is a monomorphism of algebraic spaces (Stacks, Definition 100.8.1). -/
def IsMonomorphism (f : Hom X Y) : Prop :=
  RepresentableProperty (MorphismProperty.monomorphisms SchemePresheaf.{u}) f

lemma isMonomorphism_iff_representableProperty (f : Hom X Y) :
    f.IsMonomorphism ↔
      RepresentableProperty (MorphismProperty.monomorphisms SchemePresheaf.{u}) f :=
  Iff.rfl

/-- A morphism of stacks in groupoids is a monomorphism exactly when it is representable by
algebraic spaces and fiberwise fully faithful (Stacks, Lemma 100.8.4). -/
theorem isMonomorphism_iff (f : Hom X Y) :
    f.IsMonomorphism ↔ IsRepresentableBySpaces f ∧ f.IsFiberwiseFullyFaithful := by
  -- For a presentation `φ : F ⟶ T ×_Y X` with equivalence components and `φ ≫ fst` induced by
  -- `α : F ⟶ h_T`, the projection `fst` is fiberwise fully faithful iff `φ ≫ fst` is, iff `α`
  -- is a monomorphism.
  have key {T : Scheme.{u}} (y : (ofScheme T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      {F : Sheaf Scheme.fppfTopology.{u} (Type u)}
      (φ : (ofSheaf F).toSchPseudofunctor ⟶ Stack.twoFiberProduct.{u + 1, u} y f)
      (hφ : ∀ S, (φ.app S).toFunctor.IsEquivalence) (α : F ⟶ Scheme.fppfTopology.yoneda.obj T)
      (hα : φ ≫ Stack.twoFiberProduct.fst.{u + 1, u} y f = ofSheafMap α) :
      IsFiberwiseFullyFaithful (X := twoFiberProduct y f)
        (Stack.twoFiberProduct.fst.{u + 1, u} y f) ↔ Mono α.hom := by
    have h : IsFiberwiseFullyFaithful (X := ofSheaf F) (Y := ofScheme T)
        (φ ≫ Stack.twoFiberProduct.fst.{u + 1, u} y f) ↔ Mono α.hom := by
      rw [hα]
      exact (isFiberwiseFullyFaithful_ofSheafMap_iff α).trans
        (Functor.mono_map_iff_mono (sheafToPresheaf _ _) α).symm
    exact (IsFiberwiseEquiv.isFiberwiseFullyFaithful_vcomp_iff (X := ofSheaf F)
      (Y := twoFiberProduct y f) ((isFiberwiseEquiv_iff _).2 fun _ ↦ hφ _) _).symm.trans h
  refine ⟨fun hf ↦ ⟨hf.isRepresentableBySpaces,
      (isFiberwiseFullyFaithful_iff_forall_fst f).2 fun T y ↦ ?_⟩,
    fun ⟨hr, hf⟩ ↦ (representableProperty_iff _ f).2 ⟨hr, fun T y F φ α hφ hα ↦ ?_⟩⟩
  · obtain ⟨F, φ, α, -, hφ, hα, hP⟩ := (representableProperty_iff_forall_exists f).1 hf y
    exact (key y φ hφ α hα).2 hP
  · exact (key y φ hφ α hα).1 ((isFiberwiseFullyFaithful_iff_forall_fst f).1 hf y)

/-- A monomorphism of stacks in groupoids is representable by algebraic spaces. -/
lemma IsMonomorphism.isRepresentableBySpaces {f : Hom X Y} (hf : f.IsMonomorphism) :
    IsRepresentableBySpaces f :=
  RepresentableProperty.isRepresentableBySpaces hf

/-- A monomorphism of stacks in groupoids is fully faithful on every fibre. -/
lemma IsMonomorphism.isFiberwiseFullyFaithful {f : Hom X Y} (hf : f.IsMonomorphism) :
    f.IsFiberwiseFullyFaithful :=
  ((isMonomorphism_iff f).1 hf).2

/-- A monomorphism of stacks in groupoids is injective on point sets (Stacks, Lemma 100.8.5). -/
theorem IsMonomorphism.pointSetMap_injective {f : Hom X Y} (hf : f.IsMonomorphism) :
    Function.Injective (SchPseudofunctor.pointSetMap f) :=
  hf.isFiberwiseFullyFaithful.pointSetMap_injective

/-- **Inertia of a monomorphism.** For a monomorphism `f : X ⟶ Y` of stacks in groupoids, the
comparison morphism `I_X ⟶ I_Y ×_Y X` from the inertia of `X` to the base change of the inertia of
`Y` is a fiberwise equivalence (Stacks, Lemma 101.5.6). -/
theorem IsMonomorphism.isFiberwiseEquiv_inertia_toTwoFiberProduct {f : Hom X Y}
    (hf : f.IsMonomorphism) :
    IsFiberwiseEquiv (Y := twoFiberProduct (inertia.π Y) f) (inertia.toTwoFiberProduct f) :=
  hf.isFiberwiseFullyFaithful.isFiberwiseEquiv_inertia_toTwoFiberProduct

/-- **The square of diagonals along a monomorphism is 2-cartesian.** For a monomorphism
`f : X ⟶ X'` and any `g : X' ⟶ Y`, the square formed by the relative diagonals `X ⟶ X ×_Y X` and
`X' ⟶ X' ×_Y X'` is 2-cartesian: the induced morphism `X ⟶ X' ×_{X' ×_Y X'} (X ×_Y X)` is a
fiberwise equivalence (Stacks, Properties of Algebraic Stacks, Lemma 100.8.6). -/
theorem IsMonomorphism.isFiberwiseEquiv_diagonalSquareLift {X' : StackInGroupoids.{u}}
    {f : Hom X X'} (hf : f.IsMonomorphism) (g : Hom X' Y) :
    IsFiberwiseEquiv
      (Y := twoFiberProduct (X := X') (Y := twoFiberProduct (f ≫ g) (f ≫ g))
        (Z := twoFiberProduct g g) (Stack.twoFiberProduct.diagonal.{u + 1, u} g)
        (Stack.twoFiberProduct.mapBoth.{u + 1, u} f g))
      (Stack.twoFiberProduct.diagonalSquareLift.{u + 1, u} f g) :=
  hf.isFiberwiseFullyFaithful.isFiberwiseEquiv_diagonalSquareLift g

/-- A morphism of stacks in groupoids is a monomorphism exactly when it is representable by
algebraic spaces and its relative diagonal `X ⟶ X ×_Y X` is a fiberwise equivalence (Stacks,
Lemma 100.8.4). -/
theorem isMonomorphism_iff_isFiberwiseEquiv_diagonal (f : Hom X Y) :
    f.IsMonomorphism ↔ IsRepresentableBySpaces f ∧
      IsFiberwiseEquiv (Y := twoFiberProduct f f)
        (Stack.twoFiberProduct.diagonal.{u + 1, u} f) := by
  rw [isMonomorphism_iff, isFiberwiseFullyFaithful_iff_isFiberwiseEquiv_diagonal]

/-- A fiberwise equivalence of stacks in groupoids is a monomorphism. -/
lemma IsFiberwiseEquiv.isMonomorphism {f : Hom X Y} (hf : f.IsFiberwiseEquiv) :
    f.IsMonomorphism :=
  hf.representableProperty (MorphismProperty.isomorphisms_le_of_containsIdentities _)

/-- The identity of a stack in groupoids is a monomorphism. -/
@[simp]
lemma isMonomorphism_id (X : StackInGroupoids.{u}) :
    IsMonomorphism (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) :=
  (isFiberwiseEquiv_id X).isMonomorphism

end Hom

namespace twoFiberProduct

variable {X Y Z : StackInGroupoids.{u}} (f : Hom X Z) (g : Hom Y Z)

/-- **Base change of a monomorphism.** The first projection `X ×_Z Y ⟶ X` of the 2-fibre product
along a monomorphism `g` is a monomorphism. -/
theorem isMonomorphism_fst (hg : g.IsMonomorphism) :
    Hom.IsMonomorphism (X := twoFiberProduct f g) (Stack.twoFiberProduct.fst.{u + 1, u} f g) :=
  RepresentableProperty.baseChange hg f

end twoFiberProduct

/-- A morphism of schemes `t` induces a monomorphism of the represented stacks exactly when `t`
is a monomorphism of schemes. -/
theorem isMonomorphism_ofSheafMap_yoneda_map_iff {X Y : Scheme.{u}} (t : X ⟶ Y) :
    Hom.IsMonomorphism (ofSheafMap (Scheme.fppfTopology.yoneda.map t)) ↔ Mono t := by
  rw [Hom.isMonomorphism_iff, Hom.isFiberwiseFullyFaithful_ofSheafMap_iff,
    Functor.mono_map_iff_mono, and_iff_right_iff_imp]
  exact fun _ ↦ IsRepresentableBySpaces.ofScheme _

/-- The morphism `Spec S ⟶ Spec R` of a localization `S` of a commutative ring `R` induces a
monomorphism of stacks. -/
theorem isMonomorphism_ofSheafMap_yoneda_map_SpecMap_algebraMap {R : Type u} [CommRing R]
    (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S] :
    Hom.IsMonomorphism (ofSheafMap (Scheme.fppfTopology.yoneda.map
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))) := by
  have : Epi (CommRingCat.ofHom (algebraMap R S)) := IsLocalization.epi M S
  rw [isMonomorphism_ofSheafMap_yoneda_map_iff]
  -- By definition `Spec.map f` is the value at `f.op` of the functor `Scheme.Spec`, which preserves
  -- monomorphisms.
  exact inferInstanceAs (Mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap R S)).op))

end TauCeti.AlgebraicGeometry.StackInGroupoids
