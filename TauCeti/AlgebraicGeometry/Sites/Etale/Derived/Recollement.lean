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
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.BaseChange
import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Sheaves
import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Thickening
import TauCeti.CategoryTheory.Adjunction.Unique

/-!
# Derived open–closed recollement and localization triangles on the small étale site

Let `X` be a scheme, `i : Z ⟶ X` a closed immersion, `j : U ⟶ X` a complementary open immersion,
and `Λ` an arbitrary ring (with no finiteness, Noetherian, or invertibility assumptions).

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
* Together with `j_! ⊣ j^* ⊣ Rj_*` and `i^* ⊣ i_* ⊣ Ri^!`, the degreewise open–closed short exact
  sequence constructs the derived open–closed recollement
  `j.smallEtaleDerivedRecollement Λ i hij : TauCeti.CategoryTheory.Recollement (i_*) (j^*)`.
* From the recollement we obtain both functorial distinguished localization triangles in `D(X, Λ)`
  with unique natural connecting morphisms:
  * `j_! j^* K ⟶ K ⟶ i_* i^* K ⟶ (j_! j^* K)⟦1⟧`
    (`j.smallEtaleOpenClosedTriangle Λ i hij`),
  * `i_* Ri^! K ⟶ K ⟶ Rj_* j^* K ⟶ (i_* Ri^! K)⟦1⟧`
    (`j.smallEtaleSupportTriangle Λ i hij`).

We also prove derived nested-support compatibility `R(i' ≫ i)^! ≅ Ri'^! ∘ Ri^!`, derived open
excision `Ri^! ≅ Ri'^! ∘ u^*`, thickening invariance (`Rt^! ≅ t^*` for a thickening `t`, and
canonical isomorphism of support triangles for any two closed subschemes with the same underlying
closed subset, with no scheme morphism required between them), and the degenerate cases `Z = ∅`
and `U = ∅`.

## References

* A. A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982), §1.4.
* The Stacks Project, Sections 59.46 (tag 04E1) and 59.79 (tag 03S9).
* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé XVII, §5.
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
on complexes because `i_*` is exact on small étale sheaves. -/
abbrev smallEtaleDerivedPushforward :
    DerivedCategory (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ)) ⥤
      DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) :=
  (i.smallEtalePushforward (ModuleCat.{u} Λ)).mapDerivedCategory

/-- Because `i_*` is exact, its total right derived functor `Ri_*` identifies with the termwise
derived direct image `i_*`. -/
def smallEtaleTotalDirectImageIsoDerivedPushforward :
    i.smallEtaleTotalDirectImage Λ ≅ i.smallEtaleDerivedPushforward Λ :=
  (i.smallEtalePushforward (ModuleCat.{u} Λ)).rightDerivedFunctorIsoMapDerivedCategory

/-- **Derived adjunction `i^* ⊣ i_*`** for a closed immersion `i`, using the exact termwise
pushforward `i_*`. -/
abbrev smallEtaleDerivedPushforwardAdjunction :
    i.smallEtaleDerivedPullback Λ ⊣ i.smallEtaleDerivedPushforward Λ :=
  (i.smallEtaleAdjunction (ModuleCat.{u} Λ)).mapDerivedCategory

/-- **Derived direct image along a closed immersion is fully faithful.** -/
def fullyFaithfulSmallEtaleDerivedPushforward :
    (i.smallEtaleDerivedPushforward Λ).FullyFaithful :=
  have := (i.fullyFaithfulSmallEtalePushforward (ModuleCat.{u} Λ)).full
  have := (i.fullyFaithfulSmallEtalePushforward (ModuleCat.{u} Λ)).faithful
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

/-- If the images of a closed immersion `i : Z ⟶ X` and a morphism `j : U ⟶ X` are disjoint,
then `j^* i_* K = 0` on derived categories. -/
theorem isZero_smallEtaleDerivedPullback_smallEtaleDerivedPushforward_obj
    {U : Scheme.{u}} [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
    (j : U ⟶ X) (hij : Disjoint (Set.range i) (Set.range j))
    (K : DerivedCategory (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))) :
    IsZero ((j.smallEtaleDerivedPullback Λ).obj ((i.smallEtaleDerivedPushforward Λ).obj K)) := by
  let V : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hsub : Set.range j ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact hij.symm.subset_compl_right
  let j' : U ⟶ V.toScheme := IsOpenImmersion.lift V.ι j hsub
  have hj' : j' ≫ V.ι = j := IsOpenImmersion.lift_fac V.ι j hsub
  have hcomp : j.smallEtalePullback (ModuleCat.{u} Λ) ≅
      V.ι.smallEtalePullback (ModuleCat.{u} Λ) ⋙ j'.smallEtalePullback (ModuleCat.{u} Λ) :=
    smallEtalePullbackCongr hj'.symm (ModuleCat.{u} Λ) ≪≫
      j'.smallEtalePullbackComp V.ι (ModuleCat.{u} Λ)
  have hdisj : Disjoint (Set.range i) (Set.range V.ι) := by
    rw [Scheme.Opens.range_ι]
    exact disjoint_compl_right
  rw [Functor.isZero_mapDerivedCategory_obj_iff]
  intro n
  exact ((j'.smallEtalePullback (ModuleCat.{u} Λ)).map_isZero
    (V.ι.isZero_smallEtalePullback_smallEtalePushforward_obj i hdisj
      ((homologyFunctor _ n).obj K))).of_iso
      ((j.smallEtalePullback (ModuleCat.{u} Λ)).mapIso
        ((i.smallEtaleDerivedPushforwardCompHomologyIso Λ n).app K) ≪≫ hcomp.app _)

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

/-- **Derived adjunction `i_* ⊣ Ri^!`** for a closed immersion `i`. -/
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

/-- The unit `K ⟶ Ri^! i_* K` is an isomorphism, because `i_*` is fully faithful on `D(Z, Λ)`. -/
instance isIso_smallEtaleDerivedPushforwardUpperShriekAdjunction_unit :
    IsIso (i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).unit :=
  inferInstance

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

/-- If the images of a closed immersion `i : Z ⟶ X` and a morphism `j : U ⟶ X` are disjoint,
then `Ri^! Rj_* K = 0` on derived categories. -/
theorem isZero_smallEtaleDerivedUpperShriek_smallEtaleTotalDirectImage_obj
    {U : Scheme.{u}} [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
    (j : U ⟶ X) (hij : Disjoint (Set.range i) (Set.range j))
    (K : DerivedCategory (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))) :
    IsZero ((i.smallEtaleDerivedUpperShriek Λ).obj ((j.smallEtaleTotalDirectImage Λ).obj K)) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).homEquiv _ _).symm.injective
  apply ((j.smallEtaleDerivedAdjunction Λ).homEquiv _ _).symm.injective
  exact (i.isZero_smallEtaleDerivedPullback_smallEtaleDerivedPushforward_obj Λ j hij _).eq_of_src
    _ _

end DerivedUpperShriek

section Recollement

variable {U X Z : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
  (Λ) (j : U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j] [IsClosedImmersion i]
  (hij : IsCompl (Set.range i) (Set.range j))

include hij in
/-- The degreewise open–closed short complex of a cochain complex `L` on `X`. -/
private def openClosedCochainShortComplex
    (L : CochainComplex (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) ℤ) :
    ShortComplex (CochainComplex (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) ℤ) where
  X₁ := ((j.smallEtalePullback (ModuleCat.{u} Λ) ⋙
    j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapHomologicalComplex (.up ℤ)).obj L
  X₂ := L
  X₃ := ((i.smallEtalePullback (ModuleCat.{u} Λ) ⋙
    i.smallEtalePushforward (ModuleCat.{u} Λ)).mapHomologicalComplex (.up ℤ)).obj L
  f :=
    { f n := (j.smallEtaleExtensionByZeroAdjunction (ModuleCat.{u} Λ)).counit.app (L.X n)
      comm' _ _ _ :=
        ((j.smallEtaleExtensionByZeroAdjunction (ModuleCat.{u} Λ)).counit.naturality _).symm }
  g :=
    { f n := (i.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app (L.X n)
      comm' _ _ _ := ((i.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.naturality _).symm }
  zero := HomologicalComplex.hom_ext _ _ fun n ↦
    j.smallEtaleExtensionByZeroAdjunction_counit_app_comp_smallEtaleAdjunction_unit_app
      i hij.disjoint (L.X n)

include hij in
/-- Every complex `K ∈ D(X, Λ)` sits in a distinguished triangle
`j_! j^* K ⟶ K ⟶ i_* (i^* K) ⟶ (j_! j^* K)⟦1⟧`, built from the degreewise open–closed short
exact sequence of complexes. -/
private theorem exists_openClosedTriangle
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    ∃ (z : DerivedCategory (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ)))
      (f : (j.smallEtaleDerivedExtensionByZero Λ).obj ((j.smallEtaleDerivedPullback Λ).obj K) ⟶ K)
      (g : K ⟶ (i.smallEtaleDerivedPushforward Λ).obj z)
      (δ : (i.smallEtaleDerivedPushforward Λ).obj z ⟶
        ((j.smallEtaleDerivedExtensionByZero Λ).obj
          ((j.smallEtaleDerivedPullback Λ).obj K))⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang _ := by
  have := Localization.essSurj (Q (C := Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)))
    (HomologicalComplex.quasiIso _ (.up ℤ))
  let L := Q.objPreimage K
  let S := j.openClosedCochainShortComplex Λ i hij L
  let eK : Q.obj S.X₂ ≅ K := Q.objObjPreimageIso K
  have hS : S.ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact S).2 fun n ↦
      j.shortExact_openClosedShortComplex i hij (L.X n)
  let e₁ : Q.obj S.X₁ ≅
      (j.smallEtaleDerivedExtensionByZero Λ).obj ((j.smallEtaleDerivedPullback Λ).obj K) :=
    ((j.smallEtalePullback (ModuleCat.{u} Λ) ⋙
      j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategoryFactors.app L).symm ≪≫
      ((Functor.mapDerivedCategoryCompIso (j.smallEtalePullback (ModuleCat.{u} Λ))
        (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ))).symm.app (Q.obj L)) ≪≫
      (j.smallEtaleDerivedExtensionByZero Λ).mapIso
        ((j.smallEtaleDerivedPullback Λ).mapIso eK)
  let e₃ : Q.obj S.X₃ ≅
      (i.smallEtaleDerivedPushforward Λ).obj ((i.smallEtaleDerivedPullback Λ).obj K) :=
    ((i.smallEtalePullback (ModuleCat.{u} Λ) ⋙
      i.smallEtalePushforward (ModuleCat.{u} Λ)).mapDerivedCategoryFactors.app L).symm ≪≫
      ((Functor.mapDerivedCategoryCompIso (i.smallEtalePullback (ModuleCat.{u} Λ))
        (i.smallEtalePushforward (ModuleCat.{u} Λ))).symm.app (Q.obj L)) ≪≫
      (i.smallEtaleDerivedPushforward Λ).mapIso
        ((i.smallEtaleDerivedPullback Λ).mapIso eK)
  refine ⟨(i.smallEtaleDerivedPullback Λ).obj K, e₁.inv ≫ Q.map S.f ≫ eK.hom,
    eK.inv ≫ Q.map S.g ≫ e₃.hom, e₃.inv ≫ triangleOfSESδ hS ≫ e₁.hom⟦(1 : ℤ)⟧', ?_⟩
  exact isomorphic_distinguished _ (triangleOfSES_distinguished hS) _
    (Triangle.isoMk _ _ e₁.symm eK.symm e₃.symm (by simp) (by simp) (by simp))

include hij

/-- On `D(X, Λ)`, a complex restricts to zero on `U` if and only if it lies in the essential image
of `i_* : D(Z, Λ) ⥤ D(X, Λ)`. -/
theorem isZero_smallEtaleDerivedPullback_iff_mem_essImage
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    IsZero ((j.smallEtaleDerivedPullback Λ).obj K) ↔
      (i.smallEtaleDerivedPushforward Λ).essImage K :=
  (TauCeti.CategoryTheory.Recollement.ofDistTriang
    (i.smallEtaleDerivedAdjointTripleOfIsClosedImmersion Λ)
    (j.smallEtaleDerivedAdjointTripleOfEtaleMono Λ)
    (i.isZero_smallEtaleDerivedPullback_smallEtaleDerivedPushforward_obj Λ j hij.disjoint)
    (j.exists_openClosedTriangle Λ i hij)).isZero_j_obj_iff K

/-- **The derived open–closed recollement** on `D(X, Λ)` for complementary open and closed
immersions `j : U ⟶ X` and `i : Z ⟶ X`. -/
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
    exact j.isZero_smallEtaleDerivedPullback_iff_mem_essImage Λ i hij K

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

/-- **Derived nested-support compatibility**: for composable closed immersions `i' : Z' ⟶ Z` and
`i : Z ⟶ X`, `R(i' ≫ i)^! ≅ Ri'^! ∘ Ri^!`. -/
def smallEtaleDerivedUpperShriekComp :
    (i' ≫ i).smallEtaleDerivedUpperShriek Λ ≅
      i.smallEtaleDerivedUpperShriek Λ ⋙ i'.smallEtaleDerivedUpperShriek Λ :=
  ((i' ≫ i).smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).rightAdjointUniq
    (((i'.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).comp
      (i.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ)).ofNatIsoLeft
      (i'.smallEtaleDerivedPushforwardComp Λ i).symm)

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

/-- On the homotopy category, `RΓ_Z ≅ i_* Ri^! ⟶ 𝟭` agrees with the inclusion `Γ_Z ⟶ 𝟭`. -/
private lemma comp_smallEtaleDerivedSupportedSubsheafIso_hom_app_comp_counit {Z : Scheme.{u}}
    [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
    (i : Z ⟶ X) [IsClosedImmersion i]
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

/-- **Topological invariance of the derived support functor**: if two closed immersions
`i₁ : Z₁ ⟶ X` and `i₂ : Z₂ ⟶ X` have the same underlying closed subset
`Set.range i₁ = Set.range i₂` (for instance `Spec (R / I)` and `Spec (R / I²)` inside `Spec R`),
their derived support functors `i₁_* Ri₁^!` and `i₂_* Ri₂^!` are canonically isomorphic over `𝟭`,
without requiring any scheme morphism between `Z₁` and `Z₂`. -/
def smallEtaleDerivedSupportIsoOfRangeEq {Z₁ Z₂ : Scheme.{u}}
    [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Z₁) (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Z₂) (ModuleCat.{u} Λ))]
    (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (hrange : Set.range i₁ = Set.range i₂) :
    i₁.smallEtaleDerivedUpperShriek Λ ⋙ i₁.smallEtaleDerivedPushforward Λ ≅
      i₂.smallEtaleDerivedUpperShriek Λ ⋙ i₂.smallEtaleDerivedPushforward Λ :=
  (i₁.smallEtaleDerivedSupportedSubsheafIso Λ).symm ≪≫
    NatIso.rightDerivedFunctor
      (smallEtaleSupportedSubsheafIsoOfRangeEq (ModuleCat.{u} Λ) i₁ i₂ hrange) ≪≫
    i₂.smallEtaleDerivedSupportedSubsheafIso Λ

@[reassoc (attr := simp)]
lemma smallEtaleDerivedSupportIsoOfRangeEq_hom_comp_counit {Z₁ Z₂ : Scheme.{u}}
    [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Z₁) (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Z₂) (ModuleCat.{u} Λ))]
    (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (hrange : Set.range i₁ = Set.range i₂)
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    (smallEtaleDerivedSupportIsoOfRangeEq Λ i₁ i₂ hrange).hom.app K ≫
        (i₂.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K =
      (i₁.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K := by
  let I := ((TauCeti.kInjectiveReplacement _).obj K).as
  have : CochainComplex.IsKInjective I := inferInstance
  let IQ := (HomotopyCategory.quotient _ (.up ℤ)).obj I
  have : CochainComplex.IsKInjective IQ.as := by rwa [HomotopyCategory.quotient_obj_as]
  let ε : Qh.obj IQ ≅ K := asIso ((TauCeti.kInjectiveReplacementAdjunction _).counit.app K)
  have hI : (smallEtaleDerivedSupportIsoOfRangeEq Λ i₁ i₂ hrange).hom.app (Qh.obj IQ) ≫
      (i₂.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app (Qh.obj IQ) =
      (i₁.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app (Qh.obj IQ) := by
    refine (cancel_epi ((i₁.smallEtaleSupportedSubsheaf
        (ModuleCat.{u} Λ)).rightDerivedFunctorUnith.app IQ ≫
      (i₁.smallEtaleDerivedSupportedSubsheafIso Λ).hom.app (Qh.obj IQ))).1 ?_
    rw [Category.assoc, Category.assoc,
      comp_smallEtaleDerivedSupportedSubsheafIso_hom_app_comp_counit]
    dsimp only [smallEtaleDerivedSupportIsoOfRangeEq, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_app_assoc, NatIso.comp_rightDerivedFunctor_hom_app_assoc,
      comp_smallEtaleDerivedSupportedSubsheafIso_hom_app_comp_counit,
      ← CategoryTheory.Functor.map_comp]
    refine Qh.congr_map ?_
    rw [NatIso.mapHomotopyCategory_hom, NatTrans.mapHomotopyCategory_app_quotient_obj,
      NatTrans.mapHomotopyCategory_app_quotient_obj, ← CategoryTheory.Functor.map_comp]
    refine (HomotopyCategory.quotient _ _).congr_map (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
    exact smallEtaleSupportedSubsheafIsoOfRangeEq_hom_comp_ι (ModuleCat.{u} Λ) i₁ i₂ hrange
      (I.X n)
  rw [← cancel_epi ((i₁.smallEtaleDerivedUpperShriek Λ ⋙
    i₁.smallEtaleDerivedPushforward Λ).map ε.hom)]
  have h₁ := (smallEtaleDerivedSupportIsoOfRangeEq Λ i₁ i₂ hrange).hom.naturality ε.hom
  have h₂ := (i₂.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.naturality ε.hom
  have h₃ := (i₁.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.naturality ε.hom
  dsimp only [Functor.id_map] at h₂ h₃
  rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc, hI, h₃]

private lemma smallEtaleSupportTriangleIsoOfRangeEq_comm₃ {U Z₁ Z₂ : Scheme.{u}}
    [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Z₁) (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Z₂) (ModuleCat.{u} Λ))]
    (j : U ⟶ X) (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X)
    [IsOpenImmersion j] [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (hij₁ : IsCompl (Set.range i₁) (Set.range j))
    (hrange : Set.range i₁ = Set.range i₂)
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    ((j.smallEtaleSupportTriangle Λ i₁ hij₁).obj K).mor₃ ≫
        ((smallEtaleDerivedSupportIsoOfRangeEq Λ i₁ i₂ hrange).hom.app K)⟦(1 : ℤ)⟧' =
      𝟙 _ ≫ ((j.smallEtaleSupportTriangle Λ i₂ (hrange ▸ hij₁)).obj K).mor₃ := by
  let eK : ((j.smallEtaleSupportTriangle Λ i₁ hij₁).obj K).obj₁ ≅
      ((j.smallEtaleSupportTriangle Λ i₂ (hrange ▸ hij₁)).obj K).obj₁ :=
    (smallEtaleDerivedSupportIsoOfRangeEq Λ i₁ i₂ hrange).app K
  let δ₁ : (j.smallEtaleTotalDirectImage Λ).obj ((j.smallEtaleDerivedPullback Λ).obj K) ⟶
      ((j.smallEtaleSupportTriangle Λ i₁ hij₁).obj K).obj₁⟦(1 : ℤ)⟧ :=
    ((j.smallEtaleSupportTriangle Λ i₁ hij₁).obj K).mor₃
  have hdist : Triangle.mk ((i₂.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K)
      ((j.smallEtaleDerivedAdjunction Λ).unit.app K) (δ₁ ≫ eK.hom⟦(1 : ℤ)⟧') ∈
      distTriang _ := by
    refine isomorphic_distinguished _ (j.smallEtaleSupportTriangle_distinguished Λ i₁ hij₁ K) _ ?_
    exact Triangle.isoMk _ _ eK.symm (Iso.refl K) (Iso.refl _)
      (by
        change (i₂.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K ≫ 𝟙 K =
          eK.inv ≫ (i₁.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K
        exact (Category.comp_id _).trans ((Iso.eq_inv_comp eK).2
          (smallEtaleDerivedSupportIsoOfRangeEq_hom_comp_counit Λ i₁ i₂ hrange K)))
      (by
        change (j.smallEtaleDerivedAdjunction Λ).unit.app K ≫ 𝟙 _ =
          𝟙 K ≫ (j.smallEtaleDerivedAdjunction Λ).unit.app K
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
      (by
        change (δ₁ ≫ eK.hom⟦(1 : ℤ)⟧') ≫ eK.inv⟦(1 : ℤ)⟧' = 𝟙 _ ≫ δ₁
        rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])
  exact (j.eq_smallEtaleSupportTriangle_mor₃ Λ i₂ (hrange ▸ hij₁) hdist).trans
    (Category.id_comp _).symm

/-- **Topological invariance of the support localization triangle**: two closed immersions
`i₁ : Z₁ ⟶ X` and `i₂ : Z₂ ⟶ X` with the same underlying closed subset yield naturally isomorphic
support localization triangles in `D(X, Λ)`, fixing `K` and `Rj_* j^* K`. -/
def smallEtaleSupportTriangleIsoOfRangeEq {U Z₁ Z₂ : Scheme.{u}}
    [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Z₁) (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Z₂) (ModuleCat.{u} Λ))]
    (j : U ⟶ X) (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X)
    [IsOpenImmersion j] [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (hij₁ : IsCompl (Set.range i₁) (Set.range j))
    (hrange : Set.range i₁ = Set.range i₂) :
    j.smallEtaleSupportTriangle Λ i₁ hij₁ ≅
      j.smallEtaleSupportTriangle Λ i₂ (hrange ▸ hij₁) := by
  let e := smallEtaleDerivedSupportIsoOfRangeEq Λ i₁ i₂ hrange
  refine NatIso.ofComponents (fun K ↦
    Triangle.isoMk _ _ (e.app K) (Iso.refl K) (Iso.refl _)
      (by
        change (i₁.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K ≫ 𝟙 K =
          e.hom.app K ≫ (i₂.smallEtaleDerivedPushforwardUpperShriekAdjunction Λ).counit.app K
        exact (Category.comp_id _).trans
          (smallEtaleDerivedSupportIsoOfRangeEq_hom_comp_counit Λ i₁ i₂ hrange K).symm)
      (by
        change (j.smallEtaleDerivedAdjunction Λ).unit.app K ≫ 𝟙 _ =
          𝟙 K ≫ (j.smallEtaleDerivedAdjunction Λ).unit.app K
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
      (smallEtaleSupportTriangleIsoOfRangeEq_comm₃ Λ j i₁ i₂ hij₁ hrange K))
    fun {K₁ K₂} f ↦ by
      ext
      · exact e.hom.naturality f
      · exact (Category.comp_id f).trans (Category.id_comp f).symm
      · exact (Category.comp_id _).trans (Category.id_comp _).symm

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
  (Λ) (j : U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j] [IsClosedImmersion i]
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
