/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.ExtensionByZero
public import TauCeti.CategoryTheory.Triangulated.Recollement.Triangle
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Conservative
import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Thickening
import TauCeti.CategoryTheory.Adjunction.IsZero

/-!
# Derived open–closed recollement and localization triangles on the small étale site

Let `X` be a scheme, `i : Z ⟶ X` a closed immersion, `j : U ⟶ X` a complementary étale
monomorphism (in particular an open immersion), and `Λ` an arbitrary ring (with no finiteness,
Noetherian, or invertibility assumptions).

On the unbounded derived categories `D(Z, Λ)`, `D(X, Λ)`, `D(U, Λ)` of étale sheaves of
`Λ`-modules:
* The exact direct image `i_*` induces a fully faithful triangulated functor
  `i.smallEtaleDerivedPushforward Λ : D(Z, Λ) ⥤ D(X, Λ)`, canonically isomorphic to the total
  direct image `Ri_*` (`i.smallEtaleTotalDirectImageIsoDerivedPushforward Λ`).
* The left-exact exceptional inverse image `i^!` admits a total right derived functor
  `i.smallEtaleDerivedUpperShriek Λ : D(X, Λ) ⥤ D(Z, Λ)`, right adjoint to `i_*`
  (`i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ`), and `i_* ∘ Ri^!` identifies with the
  total right derived functor of sections supported on `Z`
  (`i.smallEtaleDerivedSupportedSubsheafIso Λ`).
* Together with `j_! ⊣ j^* ⊣ Rj_*` and `i^* ⊣ i_* ⊣ Ri^!`, the homology criterion for support
  identifies the kernel of `j^*` with the essential image of `i_*`, yielding the derived
  open–closed recollement
  `j.smallEtaleDerivedRecollement Λ i hij : TauCeti.CategoryTheory.Recollement (i_*) (j^*)`.
* From the recollement we obtain both functorial distinguished localization triangles in `D(X, Λ)`
  with unique natural connecting morphisms:
  * `j_! j^* K ⟶ K ⟶ i_* i^* K ⟶ (j_! j^* K)⟦1⟧`
    (`j.smallEtaleOpenClosedTriangle Λ i hij`),
  * `i_* Ri^! K ⟶ K ⟶ Rj_* j^* K ⟶ (i_* Ri^! K)⟦1⟧`
    (`j.smallEtaleSupportTriangle Λ i hij`).

We also prove derived nested-support compatibility `R(i' ≫ i)^! ≅ Ri'^! ∘ Ri^!`, derived open
excision `Ri^! ≅ Ri'^! ∘ u^*`, thickening invariance (`Rt^! ≅ t^*` for a thickening `t`, and
canonical isomorphisms of both localization triangles for any two closed subschemes with the same
underlying closed subset, with no scheme morphism required between them), and the degenerate cases
`Z = ∅` and `U = ∅`.

## References

* A. A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982), §1.4.
* The Stacks Project, Sections 59.46 (tag 04E1) and 59.79 (tag 09XP).
* P. Deligne, *Cohomologie à supports propres*, SGA 4, Exposé XVII, §5.
-/

public noncomputable section

open CategoryTheory DerivedCategory Functor Limits Pretriangulated TauCeti.AlgebraicGeometry

universe u w₁ w₂ w₃ w₄

namespace AlgebraicGeometry.Scheme.Hom

variable {Λ : Type u} [Ring Λ]

section ClosedPushforward

variable {X Z : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  (i : Z ⟶ X) [IsClosedImmersion i] (Λ)

/-- **Derived direct image along a closed immersion** `i_* : D(Z, Λ) ⥤ D(X, Λ)`, acting termwise
on complexes of étale sheaves of `Λ`-modules. -/
abbrev smallEtaleDerivedPushforward :
    DerivedCategory (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ)) ⥤
      DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) :=
  (i.smallEtalePushforward (ModuleCat.{u} Λ)).mapDerivedCategory

/-- Identification of the total right derived functor `Ri_*` with the termwise derived direct image
`i_*` for a closed immersion `i`. -/
def smallEtaleTotalDirectImageIsoDerivedPushforward :
    i.smallEtaleTotalDirectImage Λ ≅ i.smallEtaleDerivedPushforward Λ :=
  (i.smallEtalePushforward (ModuleCat.{u} Λ)).rightDerivedFunctorIsoMapDerivedCategory

@[simp]
lemma smallEtaleTotalDirectImageIsoDerivedPushforward_hom :
    (i.smallEtaleTotalDirectImageIsoDerivedPushforward Λ).hom =
      (i.smallEtalePushforward (ModuleCat.{u} Λ)).rightDerivedFunctorIsoMapDerivedCategory.hom :=
  by rfl

@[simp]
lemma smallEtaleTotalDirectImageIsoDerivedPushforward_inv :
    (i.smallEtaleTotalDirectImageIsoDerivedPushforward Λ).inv =
      (i.smallEtalePushforward (ModuleCat.{u} Λ)).rightDerivedFunctorIsoMapDerivedCategory.inv :=
  by rfl

/-- **Derived adjunction `i^* ⊣ i_*`** for a closed immersion `i`, using the exact termwise
pushforward `i_*`. -/
abbrev smallEtaleDerivedPushforwardAdjunction :
    i.smallEtaleDerivedPullback Λ ⊣ i.smallEtaleDerivedPushforward Λ :=
  (i.smallEtaleAdjunction (ModuleCat.{u} Λ)).mapDerivedCategory

/-- **Derived direct image along a closed immersion is fully faithful.** -/
def fullyFaithfulSmallEtaleDerivedPushforward :
    (i.smallEtaleDerivedPushforward Λ).FullyFaithful :=
  (i.smallEtaleAdjunction (ModuleCat.{u} Λ)).fullyFaithfulMapDerivedCategory

instance full_smallEtaleDerivedPushforward :
    (i.smallEtaleDerivedPushforward Λ).Full :=
  (i.fullyFaithfulSmallEtaleDerivedPushforward Λ).full

instance faithful_smallEtaleDerivedPushforward :
    (i.smallEtaleDerivedPushforward Λ).Faithful :=
  (i.fullyFaithfulSmallEtaleDerivedPushforward Λ).faithful

/-- Cohomology sheaves of `i_* K`: `Hⁿ(i_* K) ≅ i_* Hⁿ(K)`. -/
def smallEtaleDerivedPushforwardCompHomologyIso (n : ℤ) :
    i.smallEtaleDerivedPushforward Λ ⋙
        homologyFunctor (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) n ≅
      homologyFunctor (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ)) n ⋙
        i.smallEtalePushforward (ModuleCat.{u} Λ) :=
  (i.smallEtalePushforward (ModuleCat.{u} Λ)).mapDerivedCategoryCompHomologyFunctorIso n

@[simp]
lemma smallEtaleDerivedPushforwardCompHomologyIso_hom (n : ℤ) :
    (i.smallEtaleDerivedPushforwardCompHomologyIso Λ n).hom =
      ((i.smallEtalePushforward (ModuleCat.{u} Λ)).mapDerivedCategoryCompHomologyFunctorIso
        n).hom := by rfl

@[simp]
lemma smallEtaleDerivedPushforwardCompHomologyIso_inv (n : ℤ) :
    (i.smallEtaleDerivedPushforwardCompHomologyIso Λ n).inv =
      ((i.smallEtalePushforward (ModuleCat.{u} Λ)).mapDerivedCategoryCompHomologyFunctorIso
        n).inv := by rfl

/-- If the images of a closed immersion `i : Z ⟶ X` and a morphism `j : U ⟶ X` are disjoint,
then `j^* i_* K = 0` on derived categories. -/
theorem isZero_smallEtaleDerivedPullback_smallEtaleDerivedPushforward_obj
    {U : Scheme.{u}} [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
    (j : U ⟶ X) (hij : Disjoint (Set.range i) (Set.range j))
    (K : DerivedCategory (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))) :
    IsZero ((j.smallEtaleDerivedPullback Λ).obj ((i.smallEtaleDerivedPushforward Λ).obj K)) := by
  rw [Functor.isZero_mapDerivedCategory_obj_iff]
  intro n
  exact (i.isZero_smallEtalePullback_smallEtalePushforward_obj_of_isClosedImmersion j hij
    ((homologyFunctor _ n).obj K)).of_iso
      ((j.smallEtalePullback (ModuleCat.{u} Λ)).mapIso
        ((i.smallEtaleDerivedPushforwardCompHomologyIso Λ n).app K))

end ClosedPushforward

section DerivedUpperShriek

variable {X Z : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  (i : Z ⟶ X) [IsClosedImmersion i] (Λ)

/-- **Derived exceptional inverse image** `Ri^! : D(X, Λ) ⥤ D(Z, Λ)` along a closed immersion `i`,
defined as the unbounded total right derived functor of abelian `i^!`. -/
abbrev smallEtaleDerivedUpperShriek :
    DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) ⥤
      DerivedCategory (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ)) :=
  (i.smallEtaleUpperShriek (ModuleCat.{u} Λ)).rightDerivedFunctor

/-- **Derived adjunction `i_* ⊣ Ri^!`** for a closed immersion `i`. In particular, the unit
`𝟭 ⟶ Ri^! ∘ i_*` is an isomorphism. -/
abbrev smallEtaleDerivedPushforwardUpperShriekAdjunction :
    i.smallEtaleDerivedPushforward Λ ⊣ i.smallEtaleDerivedUpperShriek Λ :=
  (i.smallEtalePushforwardUpperShriekAdjunction (ModuleCat.{u} Λ)).mapDerivedCategoryAdjunction

/-- The derived adjoint triple `i^* ⊣ i_* ⊣ Ri^!` for a closed immersion `i`. -/
@[expose, simps]
def smallEtaleDerivedAdjointTripleOfIsClosedImmersion :
    Adjunction.Triple (i.smallEtaleDerivedPullback Λ) (i.smallEtaleDerivedPushforward Λ)
      (i.smallEtaleDerivedUpperShriek Λ) where
  adj₁ := i.smallEtaleDerivedPushforwardAdjunction Λ
  adj₂ := i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ

/-- The total right derived functor `RΓ_Z` of sections supported on `Z` identifies canonically
with `i_* ∘ Ri^!`. -/
def smallEtaleDerivedSupportedSubsheafIso :
    (i.smallEtaleSupportedSubsheaf (ModuleCat.{u} Λ)).rightDerivedFunctor ≅
      i.smallEtaleDerivedUpperShriek Λ ⋙ i.smallEtaleDerivedPushforward Λ :=
  NatIso.rightDerivedFunctor (i.smallEtaleSupportedSubsheafIsoPushforwardUpperShriek
      (ModuleCat.{u} Λ)) ≪≫
    Functor.rightDerivedFunctorCompIsoOfAdjunction _ _
      (i.smallEtalePushforwardUpperShriekAdjunction (ModuleCat.{u} Λ)) ≪≫
    Functor.isoWhiskerLeft _ (i.smallEtaleTotalDirectImageIsoDerivedPushforward Λ)

/-- On the homotopy category, the composite `Γ_Z K ⟶ RΓ_Z K ≅ i_* Ri^! K ⟶ K` agrees with the
canonical inclusion `Γ_Z K ⟶ K`. -/
@[reassoc]
lemma comp_smallEtaleDerivedSupportedSubsheafIso_hom_app_comp_counit_app
    (K : CochainComplex (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) ℤ) :
    (i.smallEtaleSupportedSubsheaf (ModuleCat.{u} Λ)).rightDerivedFunctorUnith.app
          ((HomotopyCategory.quotient _ _).obj K) ≫
        (i.smallEtaleDerivedSupportedSubsheafIso Λ).hom.app
            (Qh.obj ((HomotopyCategory.quotient _ _).obj K)) ≫
          (i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app
            (Qh.obj ((HomotopyCategory.quotient _ _).obj K)) =
      Qh.map ((NatTrans.mapHomotopyCategory
        (i.smallEtaleSupportedSubsheafι (ModuleCat.{u} Λ)) (.up ℤ)).app
          ((HomotopyCategory.quotient _ _).obj K)) := by
  dsimp only [smallEtaleDerivedSupportedSubsheafIso,
    smallEtaleTotalDirectImageIsoDerivedPushforward,
    Iso.trans_hom, NatTrans.comp_app, whiskerLeft_app, isoWhiskerLeft_hom]
  simp only [Category.assoc]
  rw [NatIso.comp_rightDerivedFunctor_hom_app_assoc,
    Functor.rightDerivedFunctorCompIsoOfAdjunction_eq,
    Functor.comp_rightDerivedFunctorCompIso_hom_app_assoc]
  have hnat := (i.smallEtalePushforward
      (ModuleCat.{u} Λ)).rightDerivedFunctorIsoMapDerivedCategory.hom.naturality
    ((i.smallEtaleUpperShriek (ModuleCat.{u} Λ)).rightDerivedFunctorUnith.app
      ((HomotopyCategory.quotient _ _).obj K))
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [reassoc_of% hnat,
    Functor.comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app_assoc,
    Adjunction.mapDerivedCategoryAdjunction_counit_fac_app,
    Iso.inv_hom_id_app_assoc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  refine Qh.congr_map ?_
  rw [NatIso.mapHomotopyCategory_hom, NatTrans.mapHomotopyCategory_app_quotient_obj,
    NatTrans.mapHomotopyCategory_app_quotient_obj,
    Functor.mapHomotopyCategoryCompIso_inv_app_quotient_obj,
    Adjunction.mapHomotopyCategory_counit_app,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  refine (HomotopyCategory.quotient _ _).congr_map (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
  simp [-smallEtaleSupportedSubsheafIsoPushforwardUpperShriek_hom_app,
    smallEtalePushforwardUpperShriekAdjunction_counit]

/-- If the images of a closed immersion `i : Z ⟶ X` and a morphism `j : U ⟶ X` are disjoint,
then `Ri^! Rj_* K = 0` on derived categories. -/
theorem isZero_smallEtaleDerivedUpperShriek_smallEtaleTotalDirectImage_obj
    {U : Scheme.{u}} [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
    (j : U ⟶ X) (hij : Disjoint (Set.range i) (Set.range j))
    (K : DerivedCategory (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))) :
    IsZero ((i.smallEtaleDerivedUpperShriek Λ).obj ((j.smallEtaleTotalDirectImage Λ).obj K)) :=
  (j.smallEtaleDerivedAdjunction Λ).isZero_comp_right_obj
    (i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ)
    (i.isZero_smallEtaleDerivedPullback_smallEtaleDerivedPushforward_obj Λ j hij) K

end DerivedUpperShriek

section Recollement

variable {U X Z : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
  (Λ) (j : U ⟶ X) (i : Z ⟶ X) [IsClosedImmersion i]
  (hij : IsCompl (Set.range i) (Set.range j))

include hij

/-- On `D(X, Λ)`, a complex restricts to zero on `U` if and only if it lies in the essential image
of `i_* : D(Z, Λ) ⥤ D(X, Λ)`, for any morphism `j : U ⟶ X` complementary to the closed immersion
`i : Z ⟶ X`. -/
theorem isZero_smallEtaleDerivedPullback_obj_iff_mem_essImage
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    IsZero ((j.smallEtaleDerivedPullback Λ).obj K) ↔
      (i.smallEtaleDerivedPushforward Λ).essImage K := by
  rw [(j.smallEtalePullback (ModuleCat.{u} Λ)).isZero_mapDerivedCategory_obj_iff K,
    (i.smallEtaleAdjunction (ModuleCat.{u} Λ)).mem_essImage_mapDerivedCategory_right_iff K]
  refine forall_congr' fun n ↦ ?_
  let F := (homologyFunctor _ n).obj K
  rw [← Sheaf.isSupportedOn_iff_mem_essImage i F, Sheaf.isSupportedOn_iff i F,
    j.isIso_iff_isIso_smallEtalePullback_map i hij.symm.sup_eq_top]
  exact ⟨fun h ↦ ⟨h.isIso
      (i.isZero_smallEtalePullback_smallEtalePushforward_obj_of_isClosedImmersion
        j hij.disjoint _) _, inferInstance⟩,
    fun ⟨_, _⟩ ↦ (i.isZero_smallEtalePullback_smallEtalePushforward_obj_of_isClosedImmersion j
      hij.disjoint _).of_iso (asIso ((j.smallEtalePullback (ModuleCat.{u} Λ)).map
        ((i.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app F)))⟩

variable [Etale j] [Mono j]

/-- **The derived open–closed recollement** on `D(X, Λ)` for a complementary étale monomorphism
`j : U ⟶ X` and closed immersion `i : Z ⟶ X`. -/
@[expose, simps]
def smallEtaleDerivedRecollement :
    TauCeti.CategoryTheory.Recollement (i.smallEtaleDerivedPushforward Λ)
      (j.smallEtaleDerivedPullback Λ) where
  iL := i.smallEtaleDerivedPullback Λ
  iR := i.smallEtaleDerivedUpperShriek Λ
  jL := j.smallEtaleDerivedExtensionByZero Λ
  jR := j.smallEtaleTotalDirectImage Λ
  adjI := i.smallEtaleDerivedAdjointTripleOfIsClosedImmersion Λ
  adjJ := j.smallEtaleDerivedAdjointTripleOfEtaleMono Λ
  full_i := inferInstance
  faithful_i := inferInstance
  full_jR := inferInstance
  faithful_jR := inferInstance
  kernel_eq := by
    ext K
    exact j.isZero_smallEtaleDerivedPullback_obj_iff_mem_essImage Λ i hij K

/-- **The functorial open–closed localization triangle**
`j_! j^* K ⟶ K ⟶ i_* i^* K ⟶ (j_! j^* K)⟦1⟧` in `D(X, Λ)`. -/
abbrev smallEtaleOpenClosedTriangle :
    DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) ⥤
      Triangle (DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :=
  (j.smallEtaleDerivedRecollement Λ i hij).leftTriangle

/-- The open–closed localization triangle `j_! j^* K ⟶ K ⟶ i_* i^* K ⟶ (j_! j^* K)⟦1⟧` is
distinguished in `D(X, Λ)`. -/
theorem smallEtaleOpenClosedTriangle_distinguished
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    (j.smallEtaleOpenClosedTriangle Λ i hij).obj K ∈ distTriang _ :=
  (j.smallEtaleDerivedRecollement Λ i hij).leftTriangle_distinguished K

/-- **Uniqueness of the connecting morphism** `i_* i^* K ⟶ (j_! j^* K)⟦1⟧` of the open–closed
localization triangle. -/
theorem eq_smallEtaleOpenClosedTriangle_mor₃
    {K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))}
    {δ : (i.smallEtaleDerivedPushforward Λ).obj ((i.smallEtaleDerivedPullback Λ).obj K) ⟶
      ((j.smallEtaleDerivedExtensionByZero Λ).obj
        ((j.smallEtaleDerivedPullback Λ).obj K))⟦(1 : ℤ)⟧}
    (hδ : Triangle.mk ((j.smallEtaleDerivedExtensionByZeroAdjunction Λ).counit.app K)
      ((i.smallEtaleDerivedPushforwardAdjunction Λ).unit.app K) δ ∈ distTriang _) :
    δ = ((j.smallEtaleOpenClosedTriangle Λ i hij).obj K).mor₃ :=
  (j.smallEtaleDerivedRecollement Λ i hij).eq_leftδ_app hδ

/-- **The functorial support localization triangle**
`i_* Ri^! K ⟶ K ⟶ Rj_* j^* K ⟶ (i_* Ri^! K)⟦1⟧` in `D(X, Λ)`. -/
abbrev smallEtaleSupportTriangle :
    DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) ⥤
      Triangle (DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :=
  (j.smallEtaleDerivedRecollement Λ i hij).rightTriangle

/-- The support localization triangle `i_* Ri^! K ⟶ K ⟶ Rj_* j^* K ⟶ (i_* Ri^! K)⟦1⟧` is
distinguished in `D(X, Λ)`. -/
theorem smallEtaleSupportTriangle_distinguished
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    (j.smallEtaleSupportTriangle Λ i hij).obj K ∈ distTriang _ :=
  (j.smallEtaleDerivedRecollement Λ i hij).rightTriangle_distinguished K

/-- **Uniqueness of the connecting morphism** `Rj_* j^* K ⟶ (i_* Ri^! K)⟦1⟧` of the support
localization triangle. -/
theorem eq_smallEtaleSupportTriangle_mor₃
    {K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))}
    {δ : (j.smallEtaleTotalDirectImage Λ).obj ((j.smallEtaleDerivedPullback Λ).obj K) ⟶
      ((i.smallEtaleDerivedPushforward Λ).obj
        ((i.smallEtaleDerivedUpperShriek Λ).obj K))⟦(1 : ℤ)⟧}
    (hδ : Triangle.mk ((i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K)
      ((j.smallEtaleDerivedAdjunction Λ).unit.app K) δ ∈ distTriang _) :
    δ = ((j.smallEtaleSupportTriangle Λ i hij).obj K).mor₃ :=
  (j.smallEtaleDerivedRecollement Λ i hij).eq_rightδ_app hδ

end Recollement

section DerivedNestedSupports

variable {Z' Z X : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology Z') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  (Λ) (i' : Z' ⟶ Z) (i : Z ⟶ X) [IsClosedImmersion i'] [IsClosedImmersion i]

/-- Composition isomorphism `(i' ≫ i)_* ≅ i_* ∘ i'_*` for exact derived closed pushforwards. -/
def smallEtaleDerivedPushforwardComp :
    (i' ≫ i).smallEtaleDerivedPushforward Λ ≅
      i'.smallEtaleDerivedPushforward Λ ⋙ i.smallEtaleDerivedPushforward Λ :=
  NatIso.mapDerivedCategory (i'.smallEtalePushforwardComp i (ModuleCat.{u} Λ)) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

lemma smallEtaleDerivedPushforwardComp_hom :
    (i'.smallEtaleDerivedPushforwardComp Λ i).hom =
      NatTrans.mapDerivedCategory (i'.smallEtalePushforwardComp i (ModuleCat.{u} Λ)).hom ≫
        (Functor.mapDerivedCategoryCompIso (i'.smallEtalePushforward (ModuleCat.{u} Λ))
          (i.smallEtalePushforward (ModuleCat.{u} Λ))).inv := by
  simp [smallEtaleDerivedPushforwardComp]

lemma smallEtaleDerivedPushforwardComp_inv :
    (i'.smallEtaleDerivedPushforwardComp Λ i).inv =
      (Functor.mapDerivedCategoryCompIso (i'.smallEtalePushforward (ModuleCat.{u} Λ))
          (i.smallEtalePushforward (ModuleCat.{u} Λ))).hom ≫
        NatTrans.mapDerivedCategory (i'.smallEtalePushforwardComp i (ModuleCat.{u} Λ)).inv := by
  simp [smallEtaleDerivedPushforwardComp]

/-- **Derived nested-support compatibility**: for composable closed immersions `i' : Z' ⟶ Z` and
`i : Z ⟶ X`, `R(i' ≫ i)^! ≅ Ri'^! ∘ Ri^!`. -/
def smallEtaleDerivedUpperShriekComp :
    (i' ≫ i).smallEtaleDerivedUpperShriek Λ ≅
      i.smallEtaleDerivedUpperShriek Λ ⋙ i'.smallEtaleDerivedUpperShriek Λ :=
  ((i' ≫ i).smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).rightAdjointUniq
    (((i'.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).comp
      (i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ)).ofNatIsoLeft
      (i'.smallEtaleDerivedPushforwardComp Λ i).symm)

/-- The derived nested-support isomorphism `R(i' ≫ i)^! ≅ Ri'^! ∘ Ri^!` is compatible with the
counits `i_* Ri^! ⟶ 𝟭`. -/
@[reassoc]
lemma smallEtaleDerivedUpperShriekComp_hom_app_comp_counit_app
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    ((i' ≫ i).smallEtaleDerivedPushforward Λ).map
        ((i'.smallEtaleDerivedUpperShriekComp Λ i).hom.app K) ≫
      (i'.smallEtaleDerivedPushforwardComp Λ i).hom.app
        ((i'.smallEtaleDerivedUpperShriek Λ).obj ((i.smallEtaleDerivedUpperShriek Λ).obj K)) ≫
      (i.smallEtaleDerivedPushforward Λ).map
        ((i'.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app
          ((i.smallEtaleDerivedUpperShriek Λ).obj K)) ≫
      (i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K =
    ((i' ≫ i).smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K := by
  have h := Adjunction.rightAdjointUniq_hom_app_counit
    ((i' ≫ i).smallEtaleDerivedPushforwardUpperShriekAdjunction Λ)
    (((i'.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).comp
      (i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ)).ofNatIsoLeft
      (i'.smallEtaleDerivedPushforwardComp Λ i).symm) K
  simpa [smallEtaleDerivedUpperShriekComp, Category.assoc] using h

end DerivedNestedSupports

section DerivedExcision

variable {Z V X : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology V) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  (Λ) (i : Z ⟶ X) (u : V ⟶ X) (i' : Z ⟶ V) [IsClosedImmersion i] [IsOpenImmersion u]
  (h : i' ≫ u = i)

/-- **Derived open excision**: if a closed immersion `i : Z ⟶ X` factors as `i' ≫ u` through an
open immersion `u : V ⟶ X`, then `Ri^! ≅ Ri'^! ∘ u^*` on `D(X, Λ)`. -/
def smallEtaleDerivedUpperShriekExcisionIso :
    have : IsClosedImmersion (i' ≫ u) := h.symm ▸ ‹IsClosedImmersion i›
    have : IsClosedImmersion i' := IsClosedImmersion.of_comp i' u
    i.smallEtaleDerivedUpperShriek Λ ≅
      u.smallEtaleDerivedPullback Λ ⋙ i'.smallEtaleDerivedUpperShriek Λ := by
  have : IsClosedImmersion (i' ≫ u) := h.symm ▸ ‹IsClosedImmersion i›
  have : IsClosedImmersion i' := IsClosedImmersion.of_comp i' u
  let compIso : i'.smallEtaleDerivedPushforward Λ ⋙ u.smallEtaleDerivedExtensionByZero Λ ≅
      i.smallEtaleDerivedPushforward Λ :=
    Functor.mapDerivedCategoryCompIso _ _ ≪≫
      NatIso.mapDerivedCategory (i.smallEtalePushforwardCompExtensionByZeroIso u i'
        (ModuleCat.{u} Λ) h)
  exact (i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).rightAdjointUniq
    (((i'.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).comp
      (u.smallEtaleDerivedExtensionByZeroAdjunction Λ)).ofNatIsoLeft compIso)

/-- The derived open excision isomorphism `Ri^! ≅ Ri'^! ∘ u^*` is compatible with the counits
`i_* Ri^! ⟶ 𝟭`, `i'_* Ri'^! ⟶ 𝟭`, and `u_! u^* ⟶ 𝟭`. -/
@[reassoc]
lemma smallEtaleDerivedUpperShriekExcisionIso_hom_app_comp_counit_app
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    have : IsClosedImmersion (i' ≫ u) := h.symm ▸ ‹IsClosedImmersion i›
    have : IsClosedImmersion i' := IsClosedImmersion.of_comp i' u
    (i.smallEtaleDerivedPushforward Λ).map
        ((i.smallEtaleDerivedUpperShriekExcisionIso Λ u i' h).hom.app K) ≫
      (NatIso.mapDerivedCategory
          (i.smallEtalePushforwardCompExtensionByZeroIso u i' (ModuleCat.{u} Λ) h)).inv.app
        ((i'.smallEtaleDerivedUpperShriek Λ).obj ((u.smallEtaleDerivedPullback Λ).obj K)) ≫
      (Functor.mapDerivedCategoryCompIso (i'.smallEtalePushforward (ModuleCat.{u} Λ))
          (u.smallEtaleExtensionByZero (ModuleCat.{u} Λ))).inv.app
        ((i'.smallEtaleDerivedUpperShriek Λ).obj ((u.smallEtaleDerivedPullback Λ).obj K)) ≫
      (u.smallEtaleDerivedExtensionByZero Λ).map
        ((i'.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app
          ((u.smallEtaleDerivedPullback Λ).obj K)) ≫
      (u.smallEtaleDerivedExtensionByZeroAdjunction Λ).counit.app K =
    (i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K := by
  have : IsClosedImmersion (i' ≫ u) := h.symm ▸ ‹IsClosedImmersion i›
  have : IsClosedImmersion i' := IsClosedImmersion.of_comp i' u
  let compIso : i'.smallEtaleDerivedPushforward Λ ⋙ u.smallEtaleDerivedExtensionByZero Λ ≅
      i.smallEtaleDerivedPushforward Λ :=
    Functor.mapDerivedCategoryCompIso _ _ ≪≫
      NatIso.mapDerivedCategory (i.smallEtalePushforwardCompExtensionByZeroIso u i'
        (ModuleCat.{u} Λ) h)
  have hε := Adjunction.rightAdjointUniq_hom_app_counit
    (i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ)
    (((i'.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).comp
      (u.smallEtaleDerivedExtensionByZeroAdjunction Λ)).ofNatIsoLeft compIso) K
  simpa [smallEtaleDerivedUpperShriekExcisionIso, compIso, Category.assoc] using hε

end DerivedExcision

section ThickeningInvariance

variable {X : Scheme.{u}}
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))] (Λ)

/-- **Derived thickening invariance for `Ri^!`**: for a thickening `i : Z ⟶ X`, `Ri^! ≅ i^*`. -/
def smallEtaleDerivedUpperShriekIsoPullbackOfIsThickening {Z : Scheme.{u}}
    [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
    (i : Z ⟶ X) [IsThickening i] :
    i.smallEtaleDerivedUpperShriek Λ ≅ i.smallEtaleDerivedPullback Λ :=
  (i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).rightAdjointUniq
    ((i.smallEtaleDerivedPushforwardAdjunction Λ).toEquivalence.symm.toAdjunction)

/-- For a thickening `i : Z ⟶ X`, the derived thickening isomorphism `Ri^! K ≅ i^* K` is
characterized by `i_* Ri^! K ⟶ K ⟶ i_* i^* K` agreeing with `i_* (Ri^! K ≅ i^* K)`. -/
@[reassoc (attr := simp)]
lemma smallEtaleDerivedUpperShriekIsoPullbackOfIsThickening_counit_app_comp_unit_app
    {Z : Scheme.{u}}
    [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
    (i : Z ⟶ X) [IsThickening i]
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    (i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K ≫
        (i.smallEtaleDerivedPushforwardAdjunction Λ).unit.app K =
      (i.smallEtaleDerivedPushforward Λ).map
        ((i.smallEtaleDerivedUpperShriekIsoPullbackOfIsThickening Λ).hom.app K) := by
  let adj : i.smallEtaleDerivedPushforward Λ ⊣ i.smallEtaleDerivedPullback Λ :=
    (i.smallEtaleDerivedPushforwardAdjunction Λ).toEquivalence.symm.toAdjunction
  have h : (i.smallEtaleDerivedPushforward Λ).map
      ((i.smallEtaleDerivedUpperShriekIsoPullbackOfIsThickening Λ).hom.app K) ≫
      adj.counit.app K =
      (i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K :=
    Adjunction.rightAdjointUniq_hom_app_counit
      (i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ) adj K
  have hε : adj.counit.app K ≫ (i.smallEtaleDerivedPushforwardAdjunction Λ).unit.app K = 𝟙 _ :=
    IsIso.inv_hom_id _
  rw [← h, Category.assoc, hε]
  exact Category.comp_id _

section RangeEq

variable {Z₁ Z₂ : Scheme.{u}}
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Z₁) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Z₂) (ModuleCat.{u} Λ))]
  (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
  (hrange : Set.range i₁ = Set.range i₂)

include hrange

private lemma essImage_smallEtaleDerivedPushforward_eq_of_range_eq :
    (i₁.smallEtaleDerivedPushforward Λ).essImage =
      (i₂.smallEtaleDerivedPushforward Λ).essImage := by
  ext K
  rw [(i₁.smallEtaleAdjunction (ModuleCat.{u} Λ)).mem_essImage_mapDerivedCategory_right_iff K,
    (i₂.smallEtaleAdjunction (ModuleCat.{u} Λ)).mem_essImage_mapDerivedCategory_right_iff K]
  refine forall_congr' fun n ↦ ?_
  rw [← Sheaf.isSupportedOn_iff_mem_essImage, ← Sheaf.isSupportedOn_iff_mem_essImage,
    Sheaf.isSupportedOn_iff_isZero_smallEtalePullback i₁.closedComplOpens.ι i₁
      i₁.isCompl_range_closedComplOpens,
    Sheaf.isSupportedOn_iff_isZero_smallEtalePullback i₁.closedComplOpens.ι i₂
      (hrange ▸ i₁.isCompl_range_closedComplOpens)]

/-- **Topological invariance of the derived closed-restriction endofunctor**: if two closed
immersions `i₁ : Z₁ ⟶ X` and `i₂ : Z₂ ⟶ X` have the same underlying closed subset, then
`i₁_* i₁^*` and `i₂_* i₂^*` are canonically isomorphic under `𝟭`. -/
def smallEtaleDerivedClosedRestrictionIsoOfRangeEq :
    i₁.smallEtaleDerivedPullback Λ ⋙ i₁.smallEtaleDerivedPushforward Λ ≅
      i₂.smallEtaleDerivedPullback Λ ⋙ i₂.smallEtaleDerivedPushforward Λ :=
  Adjunction.reflectionIsoOfEssImageEq (i₁.smallEtaleDerivedPushforwardAdjunction Λ)
    (i₂.smallEtaleDerivedPushforwardAdjunction Λ)
    (essImage_smallEtaleDerivedPushforward_eq_of_range_eq Λ i₁ i₂ hrange)

@[reassoc (attr := simp)]
lemma unit_app_comp_smallEtaleDerivedClosedRestrictionIsoOfRangeEq_hom_app
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    (i₁.smallEtaleDerivedPushforwardAdjunction Λ).unit.app K ≫
        (smallEtaleDerivedClosedRestrictionIsoOfRangeEq Λ i₁ i₂ hrange).hom.app K =
      (i₂.smallEtaleDerivedPushforwardAdjunction Λ).unit.app K :=
  Adjunction.unit_app_comp_reflectionIsoOfEssImageEq_hom_app _ _ _ K

/-- **Topological invariance of the derived support functor**: if two closed immersions
`i₁ : Z₁ ⟶ X` and `i₂ : Z₂ ⟶ X` have the same underlying closed subset
`Set.range i₁ = Set.range i₂` (for instance `Spec (R / I)` and `Spec (R / I²)` inside `Spec R`),
their derived support functors `i₁_* Ri₁^!` and `i₂_* Ri₂^!` are canonically isomorphic over `𝟭`,
without requiring any scheme morphism between `Z₁` and `Z₂`. -/
def smallEtaleDerivedSupportIsoOfRangeEq :
    i₁.smallEtaleDerivedUpperShriek Λ ⋙ i₁.smallEtaleDerivedPushforward Λ ≅
      i₂.smallEtaleDerivedUpperShriek Λ ⋙ i₂.smallEtaleDerivedPushforward Λ :=
  Adjunction.coreflectionIsoOfEssImageEq
    (i₁.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ)
    (i₂.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ)
    (essImage_smallEtaleDerivedPushforward_eq_of_range_eq Λ i₁ i₂ hrange)

@[reassoc (attr := simp)]
lemma smallEtaleDerivedSupportIsoOfRangeEq_hom_app_comp_counit_app
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    (smallEtaleDerivedSupportIsoOfRangeEq Λ i₁ i₂ hrange).hom.app K ≫
        (i₂.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K =
      (i₁.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K :=
  Adjunction.coreflectionIsoOfEssImageEq_hom_app_comp_counit_app _ _ _ K

end RangeEq

section TriangleComparison

variable {U Z₁ Z₂ : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Z₁) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Z₂) (ModuleCat.{u} Λ))]
  (j : U ⟶ X) (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X)
  [Etale j] [Mono j] [IsClosedImmersion i₁] [IsClosedImmersion i₂]
  (hij₁ : IsCompl (Set.range i₁) (Set.range j))
  (hrange : Set.range i₁ = Set.range i₂)

private lemma smallEtaleDerivedRecollement_reflectionIso_eq :
    (j.smallEtaleDerivedRecollement Λ i₁ hij₁).reflectionIso
        (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) =
      smallEtaleDerivedClosedRestrictionIsoOfRangeEq Λ i₁ i₂ hrange :=
  Iso.ext (Adjunction.eq_reflectionIsoOfEssImageEq_hom _ _ _ _ (by
    ext K : 2
    exact (j.smallEtaleDerivedRecollement Λ i₁ hij₁).unit_app_comp_reflectionIso_hom_app
      (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) K))

private lemma smallEtaleDerivedRecollement_coreflectionIso_eq :
    (j.smallEtaleDerivedRecollement Λ i₁ hij₁).coreflectionIso
        (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) =
      smallEtaleDerivedSupportIsoOfRangeEq Λ i₁ i₂ hrange :=
  Iso.ext (Adjunction.eq_coreflectionIsoOfEssImageEq_hom _ _ _ _ (by
    ext K : 2
    exact (j.smallEtaleDerivedRecollement Λ i₁ hij₁).coreflectionIso_hom_app_comp_counit_app
      (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) K))

/-- **Topological invariance of the open–closed localization triangle**: two closed immersions
`i₁ : Z₁ ⟶ X` and `i₂ : Z₂ ⟶ X` with the same underlying closed subset yield naturally isomorphic
open–closed localization triangles in `D(X, Λ)`, fixing `j_! j^* K` and `K`. -/
def smallEtaleOpenClosedTriangleIsoOfRangeEq :
    j.smallEtaleOpenClosedTriangle Λ i₁ hij₁ ≅
      j.smallEtaleOpenClosedTriangle Λ i₂ (hrange ▸ hij₁) :=
  (j.smallEtaleDerivedRecollement Λ i₁ hij₁).leftTriangleIso
    (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁))

/-- **Topological invariance of the support localization triangle**: two closed immersions
`i₁ : Z₁ ⟶ X` and `i₂ : Z₂ ⟶ X` with the same underlying closed subset yield naturally isomorphic
support localization triangles in `D(X, Λ)`, fixing `K` and `Rj_* j^* K`. -/
def smallEtaleSupportTriangleIsoOfRangeEq :
    j.smallEtaleSupportTriangle Λ i₁ hij₁ ≅
      j.smallEtaleSupportTriangle Λ i₂ (hrange ▸ hij₁) :=
  (j.smallEtaleDerivedRecollement Λ i₁ hij₁).rightTriangleIso
    (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁))

variable (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)))

@[simp]
lemma smallEtaleOpenClosedTriangleIsoOfRangeEq_hom_app_hom₁ :
    ((j.smallEtaleOpenClosedTriangleIsoOfRangeEq Λ i₁ i₂ hij₁ hrange).hom.app K).hom₁ =
      𝟙 ((j.smallEtaleDerivedExtensionByZero Λ).obj ((j.smallEtaleDerivedPullback Λ).obj K)) :=
  ((j.smallEtaleDerivedRecollement Λ i₁ hij₁).leftTriangleIso_hom_app_hom₁
    (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) K).trans
    (congrArg (fun η ↦ η.app ((j.smallEtaleDerivedPullback Λ).obj K))
      (Adjunction.leftAdjointUniq_refl (j.smallEtaleDerivedExtensionByZeroAdjunction Λ)))

@[simp]
lemma smallEtaleOpenClosedTriangleIsoOfRangeEq_hom_app_hom₂ :
    ((j.smallEtaleOpenClosedTriangleIsoOfRangeEq Λ i₁ i₂ hij₁ hrange).hom.app K).hom₂ = 𝟙 K :=
  (j.smallEtaleDerivedRecollement Λ i₁ hij₁).leftTriangleIso_hom_app_hom₂
    (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) K

@[simp]
lemma smallEtaleOpenClosedTriangleIsoOfRangeEq_hom_app_hom₃ :
    ((j.smallEtaleOpenClosedTriangleIsoOfRangeEq Λ i₁ i₂ hij₁ hrange).hom.app K).hom₃ =
      (smallEtaleDerivedClosedRestrictionIsoOfRangeEq Λ i₁ i₂ hrange).hom.app K :=
  ((j.smallEtaleDerivedRecollement Λ i₁ hij₁).leftTriangleIso_hom_app_hom₃
    (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) K).trans
    (congrArg (fun e ↦ e.hom.app K)
      (j.smallEtaleDerivedRecollement_reflectionIso_eq Λ i₁ i₂ hij₁ hrange))

@[simp]
lemma smallEtaleOpenClosedTriangleIsoOfRangeEq_inv_app_hom₁ :
    ((j.smallEtaleOpenClosedTriangleIsoOfRangeEq Λ i₁ i₂ hij₁ hrange).inv.app K).hom₁ =
      𝟙 ((j.smallEtaleDerivedExtensionByZero Λ).obj ((j.smallEtaleDerivedPullback Λ).obj K)) := by
  have hinv : ((j.smallEtaleDerivedExtensionByZeroAdjunction Λ).leftAdjointUniq
      (j.smallEtaleDerivedExtensionByZeroAdjunction Λ)).inv = 𝟙 _ :=
    (Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) (Adjunction.leftAdjointUniq_refl
        (j.smallEtaleDerivedExtensionByZeroAdjunction Λ)).symm).trans (Iso.hom_inv_id _))
  exact ((j.smallEtaleDerivedRecollement Λ i₁ hij₁).leftTriangleIso_inv_app_hom₁
    (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) K).trans
    (congrArg (fun η ↦ η.app ((j.smallEtaleDerivedPullback Λ).obj K)) hinv)

@[simp]
lemma smallEtaleOpenClosedTriangleIsoOfRangeEq_inv_app_hom₂ :
    ((j.smallEtaleOpenClosedTriangleIsoOfRangeEq Λ i₁ i₂ hij₁ hrange).inv.app K).hom₂ = 𝟙 K :=
  (j.smallEtaleDerivedRecollement Λ i₁ hij₁).leftTriangleIso_inv_app_hom₂
    (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) K

@[simp]
lemma smallEtaleOpenClosedTriangleIsoOfRangeEq_inv_app_hom₃ :
    ((j.smallEtaleOpenClosedTriangleIsoOfRangeEq Λ i₁ i₂ hij₁ hrange).inv.app K).hom₃ =
      (smallEtaleDerivedClosedRestrictionIsoOfRangeEq Λ i₁ i₂ hrange).inv.app K :=
  ((j.smallEtaleDerivedRecollement Λ i₁ hij₁).leftTriangleIso_inv_app_hom₃
    (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) K).trans
    (congrArg (fun e ↦ e.inv.app K)
      (j.smallEtaleDerivedRecollement_reflectionIso_eq Λ i₁ i₂ hij₁ hrange))

@[simp]
lemma smallEtaleSupportTriangleIsoOfRangeEq_hom_app_hom₁ :
    ((j.smallEtaleSupportTriangleIsoOfRangeEq Λ i₁ i₂ hij₁ hrange).hom.app K).hom₁ =
      (smallEtaleDerivedSupportIsoOfRangeEq Λ i₁ i₂ hrange).hom.app K :=
  ((j.smallEtaleDerivedRecollement Λ i₁ hij₁).rightTriangleIso_hom_app_hom₁
    (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) K).trans
    (congrArg (fun e ↦ e.hom.app K)
      (j.smallEtaleDerivedRecollement_coreflectionIso_eq Λ i₁ i₂ hij₁ hrange))

@[simp]
lemma smallEtaleSupportTriangleIsoOfRangeEq_hom_app_hom₂ :
    ((j.smallEtaleSupportTriangleIsoOfRangeEq Λ i₁ i₂ hij₁ hrange).hom.app K).hom₂ = 𝟙 K :=
  (j.smallEtaleDerivedRecollement Λ i₁ hij₁).rightTriangleIso_hom_app_hom₂
    (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) K

@[simp]
lemma smallEtaleSupportTriangleIsoOfRangeEq_hom_app_hom₃ :
    ((j.smallEtaleSupportTriangleIsoOfRangeEq Λ i₁ i₂ hij₁ hrange).hom.app K).hom₃ =
      𝟙 ((j.smallEtaleTotalDirectImage Λ).obj ((j.smallEtaleDerivedPullback Λ).obj K)) :=
  ((j.smallEtaleDerivedRecollement Λ i₁ hij₁).rightTriangleIso_hom_app_hom₃
    (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) K).trans
    (congrArg (fun η ↦ η.app ((j.smallEtaleDerivedPullback Λ).obj K))
      (Adjunction.rightAdjointUniq_refl (j.smallEtaleDerivedAdjunction Λ)))

@[simp]
lemma smallEtaleSupportTriangleIsoOfRangeEq_inv_app_hom₁ :
    ((j.smallEtaleSupportTriangleIsoOfRangeEq Λ i₁ i₂ hij₁ hrange).inv.app K).hom₁ =
      (smallEtaleDerivedSupportIsoOfRangeEq Λ i₁ i₂ hrange).inv.app K :=
  ((j.smallEtaleDerivedRecollement Λ i₁ hij₁).rightTriangleIso_inv_app_hom₁
    (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) K).trans
    (congrArg (fun e ↦ e.inv.app K)
      (j.smallEtaleDerivedRecollement_coreflectionIso_eq Λ i₁ i₂ hij₁ hrange))

@[simp]
lemma smallEtaleSupportTriangleIsoOfRangeEq_inv_app_hom₂ :
    ((j.smallEtaleSupportTriangleIsoOfRangeEq Λ i₁ i₂ hij₁ hrange).inv.app K).hom₂ = 𝟙 K :=
  (j.smallEtaleDerivedRecollement Λ i₁ hij₁).rightTriangleIso_inv_app_hom₂
    (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) K

@[simp]
lemma smallEtaleSupportTriangleIsoOfRangeEq_inv_app_hom₃ :
    ((j.smallEtaleSupportTriangleIsoOfRangeEq Λ i₁ i₂ hij₁ hrange).inv.app K).hom₃ =
      𝟙 ((j.smallEtaleTotalDirectImage Λ).obj ((j.smallEtaleDerivedPullback Λ).obj K)) := by
  have hinv : ((j.smallEtaleDerivedAdjunction Λ).rightAdjointUniq
      (j.smallEtaleDerivedAdjunction Λ)).inv = 𝟙 _ :=
    (Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) (Adjunction.rightAdjointUniq_refl
        (j.smallEtaleDerivedAdjunction Λ)).symm).trans (Iso.hom_inv_id _))
  exact ((j.smallEtaleDerivedRecollement Λ i₁ hij₁).rightTriangleIso_inv_app_hom₃
    (j.smallEtaleDerivedRecollement Λ i₂ (hrange ▸ hij₁)) K).trans
    (congrArg (fun η ↦ η.app ((j.smallEtaleDerivedPullback Λ).obj K)) hinv)

end TriangleComparison

end ThickeningInvariance

section Degenerate

/-- Every object of the derived category of étale `Λ`-module sheaves on an empty scheme is zero. -/
theorem _root_.AlgebraicGeometry.Scheme.isZero_derivedCategory_smallEtale_of_isEmpty
    {S : Scheme.{u}} [IsEmpty S]
    [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ))]
    (K : DerivedCategory (Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ))) :
    IsZero K :=
  (isZero_iff_forall_isZero_homologyFunctor_obj K).2 fun n ↦
    isZero_sheaf_smallEtaleTopology_of_isEmpty ((homologyFunctor _ n).obj K)

variable {U X Z : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
  (Λ) (j : U ⟶ X) (i : Z ⟶ X) [Etale j] [Mono j] [IsClosedImmersion i]
  (hij : IsCompl (Set.range i) (Set.range j))

/-- When `Z = ∅`, the first map `j_! j^* K ⟶ K` of the open–closed localization triangle is an
isomorphism. -/
theorem isIso_smallEtaleOpenClosedTriangle_mor₁_of_isEmpty [IsEmpty Z]
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    IsIso (((j.smallEtaleOpenClosedTriangle Λ i hij).obj K).mor₁) :=
  ((j.smallEtaleOpenClosedTriangle Λ i hij).obj K).isZero₃_iff_isIso₁
    (j.smallEtaleOpenClosedTriangle_distinguished Λ i hij K) |>.1
      ((i.smallEtaleDerivedPushforward Λ).map_isZero
        (isZero_derivedCategory_smallEtale_of_isEmpty _))

/-- When `Z = ∅`, the second map `K ⟶ Rj_* j^* K` of the support localization triangle is an
isomorphism. -/
theorem isIso_smallEtaleSupportTriangle_mor₂_of_isEmpty [IsEmpty Z]
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    IsIso (((j.smallEtaleSupportTriangle Λ i hij).obj K).mor₂) :=
  ((j.smallEtaleSupportTriangle Λ i hij).obj K).isZero₁_iff_isIso₂
    (j.smallEtaleSupportTriangle_distinguished Λ i hij K) |>.1
      ((i.smallEtaleDerivedPushforward Λ).map_isZero
        (isZero_derivedCategory_smallEtale_of_isEmpty _))

/-- When `U = ∅`, the second map `K ⟶ i_* i^* K` of the open–closed localization triangle is an
isomorphism. -/
theorem isIso_smallEtaleOpenClosedTriangle_mor₂_of_isEmpty [IsEmpty U]
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    IsIso (((j.smallEtaleOpenClosedTriangle Λ i hij).obj K).mor₂) :=
  ((j.smallEtaleOpenClosedTriangle Λ i hij).obj K).isZero₁_iff_isIso₂
    (j.smallEtaleOpenClosedTriangle_distinguished Λ i hij K) |>.1
      ((j.smallEtaleDerivedExtensionByZero Λ).map_isZero
        (isZero_derivedCategory_smallEtale_of_isEmpty _))

/-- When `U = ∅`, the first map `i_* Ri^! K ⟶ K` of the support localization triangle is an
isomorphism. -/
theorem isIso_smallEtaleSupportTriangle_mor₁_of_isEmpty [IsEmpty U]
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    IsIso (((j.smallEtaleSupportTriangle Λ i hij).obj K).mor₁) :=
  ((j.smallEtaleSupportTriangle Λ i hij).obj K).isZero₃_iff_isIso₁
    (j.smallEtaleSupportTriangle_distinguished Λ i hij K) |>.1
      ((j.smallEtaleTotalDirectImage Λ).map_isZero
        (isZero_derivedCategory_smallEtale_of_isEmpty _))

end Degenerate

end AlgebraicGeometry.Scheme.Hom
