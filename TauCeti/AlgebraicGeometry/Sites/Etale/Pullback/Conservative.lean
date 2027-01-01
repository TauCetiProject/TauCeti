/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint

/-!
# Inverse images along a jointly surjective family

For a jointly surjective family of morphisms of schemes `f i : Y i ⟶ X`, the inverse images
`(f i)^*` jointly reflect isomorphisms of sheaves on the small étale site. No condition on the
morphisms is needed, since isomorphisms are detected on stalks at geometric points, and every point
of `X` lies under a geometric point of some `Y i`. For instance, this applies to a closed subscheme
and its open complement.

The corresponding result for étale covering families, with values in an arbitrary category, is
`AlgebraicGeometry.Scheme.jointlyReflectIsomorphisms_smallEtalePullback`.

## Main declarations

* `AlgebraicGeometry.Scheme.jointlyReflectIsomorphisms_smallEtalePullback_of_jointly_surjective`:
  the general statement.
* `AlgebraicGeometry.Scheme.Hom.isIso_iff_isIso_smallEtalePullback_map`,
  `AlgebraicGeometry.Scheme.Hom.shortExact_iff_shortExact_map_smallEtalePullback`: for two
  morphisms, isomorphisms and short exact sequences are detected by the two inverse images.

## References

* The Stacks Project, Section 59.36, Inverse image (tag 03Q0).
-/

public section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

/-- **Inverse images along a jointly surjective family of morphisms jointly reflect isomorphisms**
of sheaves on the small étale site. -/
theorem jointlyReflectIsomorphisms_smallEtalePullback_of_jointly_surjective {X : Scheme.{u}}
    {ι : Type*} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X) (hf : ⋃ i, Set.range (f i) = .univ)
    (A : Type*) [Category* A] [∀ i, ((f i).smallEtalePushforward A).IsRightAdjoint]
    [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
    {FA : A → A → Type*} {CD : A → Type u}
    [∀ M N, FunLike (FA M N) (CD M) (CD N)] [ConcreteCategory.{u} A FA]
    [(CategoryTheory.forget A).ReflectsIsomorphisms]
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
    [(smallEtaleTopology X).HasSheafCompose (CategoryTheory.forget A)] :
    JointlyReflectIsomorphisms fun i ↦ (f i).smallEtalePullback A where
  isIso φ h := by
    let p (y : Σ i, Y i) := GeometricPoint.ofPoint y.2
    have hp : ⋃ y : Σ i, Y i, Set.range ((p y).hom ≫ f y.1) = .univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp (hf ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨⟨i, y⟩, default, by
        rw [Scheme.Hom.comp_apply, GeometricPoint.ofPoint_hom_apply]⟩
    have : ∀ Φ : (ObjectProperty.ofObj fun y : Σ i, Y i ↦
        pointSmallEtale ((p y).hom ≫ f y.1)).FullSubcategory, IsIso (Φ.obj.sheafFiber.map φ) := by
      rintro ⟨_, ⟨y⟩⟩
      have := h y.1
      exact (NatIso.isIso_map_iff ((f y.1).smallEtalePullbackCompSheafFiberIso A (p y).hom) φ).1
        (inferInstanceAs (IsIso ((pointSmallEtale (p y).hom).sheafFiber.map
          (((f y.1).smallEtalePullback A).map φ))))
    exact ((isConservative_pointSmallEtale _ hp).jointlyReflectIsomorphisms A).isIso φ

namespace Hom

section Pair

variable {U X Z : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X)

/-- The family consisting of `i` and `j`. -/
private noncomputable def pairFamily : ∀ b : Bool, (bif b then U else Z) ⟶ X
  | true => j
  | false => i

private theorem iUnion_range_pairFamily (hij : Set.range j ∪ Set.range i = .univ) :
    ⋃ b, Set.range (pairFamily j i b) = .univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  rcases hij.ge (Set.mem_univ x) with hx | hx
  · exact Set.mem_iUnion.mpr ⟨true, hx⟩
  · exact Set.mem_iUnion.mpr ⟨false, hx⟩

/-- If the images of `j` and `i` cover `X`, then a morphism of étale sheaves on `X` is an
isomorphism if and only if its inverse images along `j` and `i` are isomorphisms. -/
theorem isIso_iff_isIso_smallEtalePullback_map
    (hij : Set.range j ∪ Set.range i = .univ) {A : Type*} [Category* A]
    [(j.smallEtalePushforward A).IsRightAdjoint] [(i.smallEtalePushforward A).IsRightAdjoint]
    [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
    {FA : A → A → Type*} {CD : A → Type u}
    [∀ M N, FunLike (FA M N) (CD M) (CD N)] [ConcreteCategory.{u} A FA]
    [(CategoryTheory.forget A).ReflectsIsomorphisms]
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
    [(smallEtaleTopology X).HasSheafCompose (CategoryTheory.forget A)]
    {F G : Sheaf (smallEtaleTopology X) A} (φ : F ⟶ G) :
    IsIso φ ↔ IsIso ((j.smallEtalePullback A).map φ) ∧ IsIso ((i.smallEtalePullback A).map φ) :=
  have : ∀ b, ((pairFamily j i b).smallEtalePushforward A).IsRightAdjoint
    | true => ‹(j.smallEtalePushforward A).IsRightAdjoint›
    | false => ‹(i.smallEtalePushforward A).IsRightAdjoint›
  ((jointlyReflectIsomorphisms_smallEtalePullback_of_jointly_surjective (pairFamily j i)
    (iUnion_range_pairFamily j i hij) A).isIso_iff φ).trans (Bool.forall_bool.trans and_comm)

/-- If the images of `j` and `i` cover `X`, then a short complex of étale sheaves on `X` is short
exact if and only if its inverse images along `j` and `i` are short exact. -/
theorem shortExact_iff_shortExact_map_smallEtalePullback
    (hij : Set.range j ∪ Set.range i = .univ) {A : Type*} [Category.{u} A] [Abelian A]
    [IsGrothendieckAbelian.{u} A] {FA : A → A → Type*} {CD : A → Type u}
    [∀ M N, FunLike (FA M N) (CD M) (CD N)] [ConcreteCategory.{u} A FA]
    [(CategoryTheory.forget A).ReflectsIsomorphisms]
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
    [PreservesLimits (CategoryTheory.forget A)]
    [∀ S : Scheme.{u}, (smallEtaleTopology S).HasSheafCompose (CategoryTheory.forget A)]
    (T : ShortComplex (Sheaf (smallEtaleTopology X) A)) :
    T.ShortExact ↔ (T.map (j.smallEtalePullback A)).ShortExact ∧
      (T.map (i.smallEtalePullback A)).ShortExact :=
  ((jointlyReflectIsomorphisms_smallEtalePullback_of_jointly_surjective (pairFamily j i)
    (iUnion_range_pairFamily j i hij) A).shortExact_iff T).trans
      (Bool.forall_bool.trans and_comm)

end Pair

end Hom

end AlgebraicGeometry.Scheme
