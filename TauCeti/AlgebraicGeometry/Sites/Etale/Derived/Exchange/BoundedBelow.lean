/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Exchange.GeometricPoint
import TauCeti.Algebra.Homology.DerivedCategory.IsoLocus
import TauCeti.CategoryTheory.Adjunction.Mates.Shift
import TauCeti.CategoryTheory.Triangulated.TStructure.TExact

/-!
# Reduction of derived étale exchange to sheaves

For the base-change map and its geometric fibre form, it suffices to establish
the comparison on the cohomology sheaves of a bounded-below complex. The hypothesis
on each sheaf concerns the full derived comparison, including higher direct images.
In particular the torsion orders can vary with the degree in proper base change
(Stacks Project, §59.91).
-/

public section

open CategoryTheory DerivedCategory Functor

universe u w₁ w₂ w₃ w₄ w₅

namespace AlgebraicGeometry.Scheme.Hom

variable {Λ : Type u} [Ring Λ] {X Y Z : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
  (f : X ⟶ Y)

section Square

variable {S : Scheme.{u}}
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ))]
  (g : S ⟶ Y) (p : Z ⟶ S) (i : Z ⟶ X) (w : p ≫ g = i ≫ f)

/-- The derived exchange transformation respects cohomological shifts. -/
instance commShift_smallEtaleTotalDirectImageBaseChangeMap :
    NatTrans.CommShift (f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) g p i w) ℤ := by
  rw [smallEtaleTotalDirectImageBaseChangeMap_def, smallEtaleDerivedPullbackSquareIso_hom,
    TwoSquare.mapDerivedCategory_def]
  infer_instance

/-- Derived exchange on a bounded-below complex follows from derived exchange
on each of its cohomology sheaves in degree zero. -/
theorem isIso_smallEtaleTotalDirectImageBaseChangeMap_app_of_homology
    {K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))}
    (hK : TStructure.t.plus K)
    (h : ∀ n : ℤ, IsIso ((f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) g p i w).app
      ((singleFunctor _ 0).obj ((homologyFunctor _ n).obj K)))) :
    IsIso ((f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) g p i w).app K) := by
  have : (f.smallEtaleTotalDirectImage Λ ⋙ g.smallEtaleDerivedPullback Λ).LeftTExact
      TStructure.t TStructure.t :=
    (((f.smallEtaleDerivedAdjunction Λ).rightTExact_iff_leftTExact
      TStructure.t TStructure.t).mp inferInstance).comp
      (g.smallEtalePullback _).tExact_mapDerivedCategory.leftTExact
  have : (i.smallEtaleDerivedPullback Λ ⋙ p.smallEtaleTotalDirectImage Λ).LeftTExact
      TStructure.t TStructure.t :=
    (i.smallEtalePullback _).tExact_mapDerivedCategory.leftTExact.comp
      (((p.smallEtaleDerivedAdjunction Λ).rightTExact_iff_leftTExact
        TStructure.t TStructure.t).mp inferInstance)
  exact NatTrans.isIso_app_of_isIso_app_singleFunctor_homology _ hK h

end Square

/-- The comparison of a stalk with derived sections on the geometric fibre
reduces to the same comparison for the individual cohomology sheaves. -/
theorem isIso_derivedGeometricFiberMap_app_of_homology
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology (Spec (.of Ω))) (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{w₅} (ModuleCat.{u} Λ)]
    (s : Spec (.of Ω) ⟶ Y) (p : Z ⟶ Spec (.of Ω)) (i : Z ⟶ X) (w : p ≫ s = i ≫ f)
    {K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))}
    (hK : TStructure.t.plus K)
    (h : ∀ n : ℤ, IsIso ((f.derivedGeometricFiberMap (Λ := Λ) s p i w).app
      ((singleFunctor _ 0).obj ((homologyFunctor _ n).obj K)))) :
    IsIso ((f.derivedGeometricFiberMap (Λ := Λ) s p i w).app K) := by
  simp only [isIso_derivedGeometricFiberMap_app_iff] at h ⊢
  exact f.isIso_smallEtaleTotalDirectImageBaseChangeMap_app_of_homology s p i w hK h

end AlgebraicGeometry.Scheme.Hom
