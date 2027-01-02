/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Exact
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Exchange
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Stalk
public import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.GlobalSections

/-!
# Geometric points and derived étale base change

For a square over a geometric point, the derived exchange map compares the stalk of
the total direct image with derived global sections on the top scheme. For a cartesian
square this scheme is the geometric fibre. The comparison makes sense for arbitrary
complexes, even when it fails to be invertible.

The reduction to geometric fibres in proper base change (Stacks Project, §59.91)
uses two such comparisons at each geometric point of the new base, one for the
base-changed morphism and one for the original morphism.
-/

public noncomputable section

open CategoryTheory Functor Limits DerivedCategory TauCeti.AlgebraicGeometry.Scheme

universe u w₁ w₂ w₃ w₄ w₅ w₆ w₇

namespace AlgebraicGeometry.Scheme.Hom

variable {Λ : Type u} [Ring Λ]

section Sections

variable {X Y : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (ModuleCat.{u} Λ)]
  [PreservesFiniteColimits (Sheaf.Γ (smallEtaleTopology Y) (ModuleCat.{u} Λ))]

/-- When global sections on the target are exact, taking them after total direct
image computes derived global sections on the source. -/
def smallEtaleTotalDirectImageCompΓIso (p : X ⟶ Y) :
    p.smallEtaleTotalDirectImage Λ ⋙
        (Sheaf.Γ (smallEtaleTopology Y) (ModuleCat.{u} Λ)).mapDerivedCategory ≅
      (Sheaf.Γ (smallEtaleTopology X) (ModuleCat.{u} Λ)).rightDerivedFunctor :=
  ((p.smallEtalePushforward (ModuleCat.{u} Λ)).rightDerivedFunctorCompMapDerivedCategoryIso
    (Sheaf.Γ _ (ModuleCat.{u} Λ))).symm ≪≫
    NatIso.rightDerivedFunctor (p.smallEtalePushforwardCompΓIso (ModuleCat.{u} Λ))

/-- The comparison with derived sections is induced by exact postcomposition
and the ordinary identification of global sections of a direct image. -/
lemma smallEtaleTotalDirectImageCompΓIso_hom (p : X ⟶ Y) :
    (p.smallEtaleTotalDirectImageCompΓIso (Λ := Λ)).hom =
      ((p.smallEtalePushforward (ModuleCat.{u} Λ)).rightDerivedFunctorCompMapDerivedCategoryIso
        (Sheaf.Γ _ (ModuleCat.{u} Λ))).inv ≫
      (NatIso.rightDerivedFunctor (p.smallEtalePushforwardCompΓIso (ModuleCat.{u} Λ))).hom :=
  (rfl)

end Sections

section Point

variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology (Spec (.of Ω))) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (ModuleCat.{u} Λ)]

variable {Z : Scheme.{u}}
  [HasDerivedCategory.{w₅} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
  (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ Y) (p : Z ⟶ Spec (.of Ω)) (i : Z ⟶ X)
  (h : p ≫ s = i ≫ f)

/-- For a commutative square over a geometric point, compare the stalk of the total
direct image with derived sections of the inverse image on `Z`. Taking `Z` to be a
pullback gives the geometric fibre comparison, for any chosen pullback square. -/
def derivedGeometricFiberMap :
    f.smallEtaleTotalDirectImage Λ ⋙ (etaleStalk Λ s).mapDerivedCategory ⟶
      i.smallEtaleDerivedPullback Λ ⋙
        (Sheaf.Γ (smallEtaleTopology Z) (ModuleCat.{u} Λ)).rightDerivedFunctor :=
  whiskerLeft _ (s.derivedEtaleStalkIso (Λ := Λ)).hom ≫
    (associator _ _ _).inv ≫
    whiskerRight (f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) s p i h) _ ≫
    (associator _ _ _).hom ≫ whiskerLeft _ (p.smallEtaleTotalDirectImageCompΓIso (Λ := Λ)).hom

variable (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)))

/-- The comparison on a complex is the map on global sections of derived exchange,
transported along the stalk and direct-image identifications. -/
theorem derivedGeometricFiberMap_app :
    (f.derivedGeometricFiberMap (Λ := Λ) s p i h).app K =
      (s.derivedEtaleStalkIso (Λ := Λ)).hom.app ((f.smallEtaleTotalDirectImage Λ).obj K) ≫
        (Sheaf.Γ (smallEtaleTopology (Spec (.of Ω))) (ModuleCat.{u} Λ)).mapDerivedCategory.map
          ((f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) s p i h).app K) ≫
        (p.smallEtaleTotalDirectImageCompΓIso (Λ := Λ)).hom.app
          ((i.smallEtaleDerivedPullback Λ).obj K) := by
  simp [derivedGeometricFiberMap]

/-- Derived exchange over a geometric point is invertible on a complex exactly
when its comparison with derived global sections is invertible. -/
theorem isIso_derivedGeometricFiberMap_app_iff :
    IsIso ((f.derivedGeometricFiberMap (Λ := Λ) s p i h).app K) ↔
      IsIso ((f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) s p i h).app K) := by
  rw [derivedGeometricFiberMap_app, isIso_comp_left_iff, isIso_comp_right_iff]
  exact isIso_iff_of_reflects_iso _ _

end Point

section Reduction

variable {X Y X' Y' : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₇} (ModuleCat.{u} Λ)]
  (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
  (h : f' ≫ g = g' ≫ f)
  (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)))

/-- If the comparison over a geometric point of the new base is invertible for
the new direct image, the original exchange is invertible at that stalk precisely
when the comparison for the outer rectangle is invertible. -/
theorem isIso_etaleStalk_map_smallEtaleTotalDirectImageBaseChangeMap_app_iff
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] {Z : Scheme.{u}}
    [HasDerivedCategory.{w₅} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{w₆} (Sheaf (smallEtaleTopology (Spec (.of Ω))) (ModuleCat.{u} Λ))]
    (s : Spec (.of Ω) ⟶ Y') (p : Z ⟶ Spec (.of Ω)) (i : Z ⟶ X')
    (k : p ≫ s = i ≫ f')
    (hs : IsIso ((f'.derivedGeometricFiberMap (Λ := Λ) s p i k).app
      ((g'.smallEtaleDerivedPullback Λ).obj K))) :
    IsIso ((etaleStalk Λ s).mapDerivedCategory.map
      ((f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) g f' g' h).app K)) ↔
    IsIso ((f.derivedGeometricFiberMap (Λ := Λ) (s ≫ g) p (i ≫ g')
      (CommSq.vert_comp ⟨k⟩ ⟨h⟩).w).app K) := by
  rw [isIso_derivedGeometricFiberMap_app_iff] at hs ⊢
  rw [smallEtaleTotalDirectImageBaseChangeMap_paste f f' p g g' s i h k]
  simp only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vComp_app,
    isIso_comp_left_iff, isIso_comp_right_iff]
  rw [NatIso.isIso_map_iff (s.derivedEtaleStalkIso (Λ := Λ)), Functor.comp_map]
  exact isIso_iff_of_reflects_iso _ _

/-- Test derived exchange on a covering family of geometric points of the new base.
If the fibre comparison for the base-changed morphism holds there, it suffices to
check the comparison for the original morphism on the same fibres. For a cartesian
square the outer rectangles are again cartesian. -/
theorem isIso_smallEtaleTotalDirectImageBaseChangeMap_app_iff_of_geometricPoints
    {ι : Type*} {Ω : ι → Type u} [∀ a, Field (Ω a)] [∀ a, IsSepClosed (Ω a)]
    (s : ∀ a, Spec (.of (Ω a)) ⟶ Y') (hs : ⋃ a, Set.range (s a) = .univ)
    [∀ a, HasDerivedCategory.{w₅} (Sheaf (smallEtaleTopology (pullback (s a) f'))
      (ModuleCat.{u} Λ))]
    [∀ a, HasDerivedCategory.{w₆} (Sheaf (smallEtaleTopology (Spec (.of (Ω a))))
      (ModuleCat.{u} Λ))]
    (hf : ∀ a, IsIso ((f'.derivedGeometricFiberMap (Λ := Λ) (s a)
      (pullback.fst (s a) f') (pullback.snd (s a) f') pullback.condition).app
        ((g'.smallEtaleDerivedPullback Λ).obj K))) :
    IsIso ((f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) g f' g' h).app K) ↔
      ∀ a, IsIso ((f.derivedGeometricFiberMap (Λ := Λ) (s a ≫ g)
        (pullback.fst (s a) f') (pullback.snd (s a) f' ≫ g')
        ((IsPullback.of_hasPullback (s a) f').toCommSq.vert_comp ⟨h⟩).w).app K) := by
  have H := (jointlyReflectIsomorphisms_etaleStalk (Λ := Λ) s hs).mapDerivedCategory
  refine (H.isIso_iff _).trans ?_
  exact forall_congr' fun a ↦
    f.isIso_etaleStalk_map_smallEtaleTotalDirectImageBaseChangeMap_app_iff g f' g' h K
      (s a) _ _ pullback.condition (hf a)

end Reduction

end AlgebraicGeometry.Scheme.Hom
