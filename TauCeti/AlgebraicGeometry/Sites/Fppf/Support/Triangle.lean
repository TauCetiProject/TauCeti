/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.DerivedSections
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative.RightDerived

/-!
# The complex of fppf cohomology with supports

Let `T` be an `S`-scheme, `Z` a closed subset of `T`, and `Γ_Z(T, F)` the group of sections over `T`
of an abelian sheaf `F` on the big fppf site of `S` whose restriction to `T ∖ Z` vanishes. The
functor `Γ_Z(T, -)` has a bounded below right derived functor `RΓ_Z(T, -)`, which sits in a
distinguished triangle

`RΓ_Z(T, F) ⟶ RΓ(T, F) ⟶ RΓ(T ∖ Z, F) ⟶ RΓ_Z(T, F)⟦1⟧`,

natural in `F` and in the pair `(T, Z)`. For a sheaf `F` the cohomology of `RΓ_Z(T, F)` is the fppf
cohomology with supports `Hⁿ_Z(T, F)` of `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport`.

## Main declarations

* `AlgebraicGeometry.Scheme.fppfSectionsWithSupport T Z`: the functor `Γ_Z(T, -)`;
* `AlgebraicGeometry.Scheme.derivedFppfSectionsWithSupport T Z`: the functor `RΓ_Z(T, -)`;
* `AlgebraicGeometry.Scheme.derivedFppfSectionsWithSupportTriangle T Z`: the triangle, distinguished
  by `AlgebraicGeometry.Scheme.derivedFppfSectionsWithSupportTriangle_distinguished` and functorial
  in the pair by `AlgebraicGeometry.Scheme.derivedFppfSectionsWithSupportTriangleMap`;
* `AlgebraicGeometry.Scheme.derivedFppfSectionsWithSupportHomologyAddEquiv`: the isomorphism
  `Hⁿ(RΓ_Z(T, F)) ≃ Hⁿ_Z(T, F)`, natural in `F` and in the pair;
* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.rightDerivedAddEquiv`: `Hⁿ_Z(T, F)` is the
  classical right derived functor of `Γ_Z(T, -)`;
* `AlgebraicGeometry.Scheme.derivedFppfSectionsHomologyAddEquiv_mor₁` and
  `AlgebraicGeometry.Scheme.derivedFppfSectionsHomologyAddEquiv_mor₂`: on cohomology, the first two
  maps of the triangle are `Hⁿ_Z(T, F) ⟶ Hⁿ(T, F)` and the restriction `Hⁿ(T, F) ⟶ Hⁿ(T ∖ Z, F)`.

## References

* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
* [Stacks Project, Tag 0G6Y](https://stacks.math.columbia.edu/tag/0G6Y)
-/

public section

universe w₁ w₂ u

open CategoryTheory Limits Opposite TopologicalSpace Pretriangulated TauCeti TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme

noncomputable section

variable {S : Scheme.{u}} (T : Over S) (Z : Closeds T.left)

/-- The functor `Γ_Z(T, -)` sending an abelian fppf sheaf to the group of its sections over `T`
whose restriction to the complement of `Z` vanishes. -/
abbrev fppfSectionsWithSupport :
    Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
  sectionsVanishingAlong (fppfTopology.over S) (overOpensι T Z.compl)

/-- The complex `Γ_Z(T, -) ⟶ Γ(T, -) ⟶ Γ(T ∖ Z, -)` of functors on abelian fppf sheaves. -/
abbrev fppfSectionsWithSupportShortComplex :
    ShortComplex (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1}) :=
  sectionsVanishingAlongShortComplex (fppfTopology.over S) (overOpensι T Z.compl)

/-- For an injective abelian fppf sheaf `F`, the sequence
`0 ⟶ Γ_Z(T, F) ⟶ Γ(T, F) ⟶ Γ(T ∖ Z, F) ⟶ 0` is exact. -/
theorem shortExact_fppfSectionsWithSupportShortComplex
    (F : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}) (hF : Injective F) :
    ((fppfSectionsWithSupportShortComplex T Z).map
      ((CategoryTheory.evaluation _ _).obj F)).ShortExact :=
  (uliftFreeYonedaSheafSections.{u + 1}
    (fppfTopology.over S)).shortExact_sectionsVanishingAlongShortComplex _ F hF

section Map

variable {T} {T' : Over S} (f : T' ⟶ T) {Z} {Z' : Closeds T'.left}
  (hf : f.left ⁻¹' (Z : Set T.left) ⊆ Z')

/-- For a morphism `f : T' ⟶ T` with `f⁻¹ Z ⊆ Z'`, the restriction `Γ_Z(T, -) ⟶ Γ_{Z'}(T', -)` of
sections along `f`. -/
abbrev fppfSectionsWithSupportMap : fppfSectionsWithSupport T Z ⟶ fppfSectionsWithSupport T' Z' :=
  sectionsVanishingAlongMap (fppfTopology.over S) (overOpensι T' Z'.compl) (overOpensι T Z.compl)
    (overComplMap f hf) f (overComplMap_comp_overOpensι f hf).symm

end Map

section Derived

variable [HasDerivedCategory.{w₁} (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})]
  [HasDerivedCategory.{w₂} AddCommGrpCat.{u + 1}]

/-- **Derived fppf sections with supports** `RΓ_Z(T, -)`: the right derived functor of the functor
of sections over `T` whose restriction to the complement of `Z` vanishes. -/
abbrev derivedFppfSectionsWithSupport :
    DerivedCategory.Plus (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}) ⥤
      DerivedCategory.Plus AddCommGrpCat.{u + 1} :=
  (fppfSectionsWithSupport T Z).rightDerivedFunctorPlus

/-- The triangle `RΓ_Z(T, F) ⟶ RΓ(T, F) ⟶ RΓ(T ∖ Z, F) ⟶ RΓ_Z(T, F)⟦1⟧`, as a functor of `F` in the
bounded below derived category of abelian fppf sheaves. -/
abbrev derivedFppfSectionsWithSupportTriangle :
    DerivedCategory.Plus (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}) ⥤
      Triangle (DerivedCategory.Plus AddCommGrpCat.{u + 1}) :=
  (fppfSectionsWithSupportShortComplex T Z).rightDerivedFunctorPlusTriangle
    (shortExact_fppfSectionsWithSupportShortComplex T Z)

/-- **The triangle of cohomology with supports**
`RΓ_Z(T, F) ⟶ RΓ(T, F) ⟶ RΓ(T ∖ Z, F) ⟶ RΓ_Z(T, F)⟦1⟧` is distinguished. -/
theorem derivedFppfSectionsWithSupportTriangle_distinguished
    (F : DerivedCategory.Plus (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})) :
    (derivedFppfSectionsWithSupportTriangle T Z).obj F ∈
      distTriang (DerivedCategory.Plus AddCommGrpCat.{u + 1}) :=
  ShortComplex.rightDerivedFunctorPlusTriangle_distinguished _ _ F

variable {T} {T' : Over S} (f : T' ⟶ T) {Z} {Z' : Closeds T'.left}
  (hf : f.left ⁻¹' (Z : Set T.left) ⊆ Z')

/-- For a morphism `f : T' ⟶ T` with `f⁻¹ Z ⊆ Z'`, the morphism from the triangle of supports of
`(T, Z)` to that of `(T', Z')` given by restriction along `f`. -/
abbrev derivedFppfSectionsWithSupportTriangleMap :
    derivedFppfSectionsWithSupportTriangle.{w₁, w₂} T Z ⟶
      derivedFppfSectionsWithSupportTriangle T' Z' :=
  ShortComplex.rightDerivedFunctorPlusTriangleMap _ _
    (sectionsVanishingAlongShortComplexMap (fppfTopology.over S) (overOpensι T' Z'.compl)
      (overOpensι T Z.compl) (overComplMap f hf) f (overComplMap_comp_overOpensι f hf).symm)

/-- On `RΓ_Z(T, -)`, the morphism of triangles of supports is the right derived transformation of
the restriction of sections `Γ_Z(T, -) ⟶ Γ_{Z'}(T', -)`. -/
lemma derivedFppfSectionsWithSupportTriangleMap_app_hom₁
    (F : DerivedCategory.Plus (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})) :
    ((derivedFppfSectionsWithSupportTriangleMap.{w₁, w₂} f hf).app F).hom₁ =
      (NatTrans.rightDerivedFunctorPlus (fppfSectionsWithSupportMap f hf)).app F :=
  rfl

/-- The identity of a pair `(T, Z)` induces the identity of its triangle of supports. -/
@[simp]
lemma derivedFppfSectionsWithSupportTriangleMap_id (h : Over.Hom.left (𝟙 T) ⁻¹' (Z : Set _) ⊆ Z) :
    derivedFppfSectionsWithSupportTriangleMap.{w₁, w₂} (𝟙 T) h = 𝟙 _ := by
  simp only [derivedFppfSectionsWithSupportTriangleMap, overComplMap_id,
    sectionsVanishingAlongShortComplexMap_id, ShortComplex.rightDerivedFunctorPlusTriangleMap_id]

/-- The morphisms of triangles of supports given by restriction along morphisms of pairs compose. -/
@[reassoc]
lemma derivedFppfSectionsWithSupportTriangleMap_comp {T'' : Over S} (g : T'' ⟶ T')
    {Z'' : Closeds T''.left} (hg : g.left ⁻¹' (Z' : Set T'.left) ⊆ Z'') :
    derivedFppfSectionsWithSupportTriangleMap.{w₁, w₂} f hf ≫
        derivedFppfSectionsWithSupportTriangleMap g hg =
      derivedFppfSectionsWithSupportTriangleMap (g ≫ f)
        (by intro x hx; exact hg (hf (by simpa using hx))) := by
  simp only [derivedFppfSectionsWithSupportTriangleMap,
    ShortComplex.rightDerivedFunctorPlusTriangleMap_comp,
    sectionsVanishingAlongShortComplexMap_comp, overComplMap_comp_overComplMap]

end Derived

namespace fppfCohomologyWithSupport

variable (F : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})

/-- **Fppf cohomology with supports is a derived functor**: `Hⁿ_Z(T, F)` is the `n`-th right derived
functor of `Γ_Z(T, -)` at `F`. -/
def rightDerivedAddEquiv (n : ℕ) :
    fppfCohomologyWithSupport F T Z n ≃+ ((fppfSectionsWithSupport T Z).rightDerived n).obj F :=
  (uliftFreeYonedaSheafSections.{u + 1}
    (fppfTopology.over S)).relativeExtAddEquivRightDerived _ F n

/-- In degree zero, `rightDerivedAddEquiv` is the identification `H⁰_Z(T, F) = Γ_Z(T, F)` followed
by the canonical map to the zeroth right derived functor. -/
theorem rightDerivedAddEquiv_zero (x : fppfCohomologyWithSupport F T Z 0) :
    rightDerivedAddEquiv T Z F 0 x =
      (fppfSectionsWithSupport T Z).toRightDerivedZero.app F (zeroEquiv F T Z x) := by
  rw [zeroEquiv_apply]
  exact FreeSheafSections.relativeExtAddEquivRightDerived_zero _ _ F x

variable {F} in
/-- The identification of `Hⁿ_Z(T, -)` with a derived functor is natural in the sheaf. -/
theorem rightDerivedAddEquiv_map {G : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}} (φ : F ⟶ G)
    {n : ℕ} (x : fppfCohomologyWithSupport F T Z n) :
    rightDerivedAddEquiv T Z G n (map φ T Z n x) =
      ((fppfSectionsWithSupport T Z).rightDerived n).map φ (rightDerivedAddEquiv T Z F n x) := by
  rw [map_apply]
  exact FreeSheafSections.relativeExtAddEquivRightDerived_comp_mk₀ _ _ φ x

variable {F T Z} in
/-- The identification of `Hⁿ_Z(T, F)` with a derived functor carries restriction along a morphism
of pairs to the map derived from the restriction of sections. -/
theorem rightDerivedAddEquiv_restrict {T' : Over S} (f : T' ⟶ T) {Z' : Closeds T'.left}
    (hf : f.left ⁻¹' (Z : Set T.left) ⊆ Z') {n : ℕ} (x : fppfCohomologyWithSupport F T Z n) :
    rightDerivedAddEquiv T' Z' F n (restrict F f hf n x) =
      (NatTrans.rightDerived (fppfSectionsWithSupportMap f hf) n).app F
        (rightDerivedAddEquiv T Z F n x) := by
  rw [restrict_apply]
  exact FreeSheafSections.relativeExtAddEquivRightDerived_map _ _ _ _ _ _ F x

/-- Under the universal properties of `Γ_Z(T, -)` and `Γ(T, -)`, precomposition with the projection
`ℤ_T ⟶ ℤ_T / ℤ_{T ∖ Z}` is the inclusion of the sections with support in `Z`. -/
private lemma homEquiv_cokernel_π_comp {X : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}}
    (g : relativeCokernel (uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S))
      (overOpensι T Z.compl) ⟶ X) :
    (uliftFreeYonedaSheafCorepresentableBy.{u + 1} (fppfTopology.over S) T).homEquiv
        (cokernel.π _ ≫ g) =
      (sectionsVanishingAlongι (fppfTopology.over S) (overOpensι T Z.compl)).app X
        (((uliftFreeYonedaSheafSections.{u + 1}
          (fppfTopology.over S)).sectionsVanishingAlongCorepresentableBy _).homEquiv g) := by
  rw [uliftFreeYonedaSheafCorepresentableBy_homEquiv,
    FreeSheafSections.sectionsVanishingAlongCorepresentableBy_homEquiv_apply,
    ← uliftFreeYonedaSheafSections_equiv]
  exact ((uliftFreeYonedaSheafSections.{u + 1}
    (fppfTopology.over S)).coe_relativeHomEquiv_apply _ X g).symm

variable {F T Z} in
/-- The identifications of `Hⁿ_Z(T, F)` and `Hⁿ(T, F)` with derived functors carry forgetting the
supports to the map derived from the inclusion `Γ_Z(T, -) ⟶ Γ(T, -)`. -/
theorem rightDerivedAddEquiv_toFppfCohomology {n : ℕ} (x : fppfCohomologyWithSupport F T Z n) :
    fppfCohomology.rightDerivedAddEquiv T F n (toFppfCohomology F T Z n x) =
      (NatTrans.rightDerived (sectionsVanishingAlongι (fppfTopology.over S)
        (overOpensι T Z.compl)) n).app F (rightDerivedAddEquiv T Z F n x) := by
  rw [toFppfCohomology_apply, fppfCohomology.rightDerivedAddEquiv_def, rightDerivedAddEquiv,
    FreeSheafSections.relativeExtAddEquivRightDerived_def]
  exact (fppfSectionsWithSupport T Z).extAddEquivRightDerived_mk₀_comp _ _ _ _
    (homEquiv_cokernel_π_comp T Z) x

end fppfCohomologyWithSupport

section Homology

variable (F : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})
  [HasDerivedCategory.{w₁} (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})]
  [HasDerivedCategory.{w₂} AddCommGrpCat.{u + 1}]

/-- **The cohomology of `RΓ_Z(T, F)` is `Hⁿ_Z(T, F)`**, for an abelian fppf sheaf `F` placed in
degree zero. -/
def derivedFppfSectionsWithSupportHomologyAddEquiv (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).obj
        ((derivedFppfSectionsWithSupport T Z).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≃+
      fppfCohomologyWithSupport F T Z n :=
  (uliftFreeYonedaSheafSections.{u + 1} (fppfTopology.over S)).homologyAddEquivRelativeExt _ F n

/-- `derivedFppfSectionsWithSupportHomologyAddEquiv` is the identification of the cohomology of
`RΓ_Z(T, F)` with the classical right derived functor, followed by the inverse of
`rightDerivedAddEquiv`. -/
lemma fppfCohomologyWithSupport.rightDerivedAddEquiv_derivedFppfSectionsWithSupportHomologyAddEquiv
    (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).obj
      ((derivedFppfSectionsWithSupport T Z).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    rightDerivedAddEquiv T Z F n (derivedFppfSectionsWithSupportHomologyAddEquiv T Z F n x) =
      ((fppfSectionsWithSupport T Z).rightDerivedFunctorPlusHomologyIso n).hom.app F x :=
  FreeSheafSections.relativeExtAddEquivRightDerived_homologyAddEquivRelativeExt _ _ F n x

variable {F} in
/-- The identification of the cohomology of `RΓ_Z(T, F)` with `Hⁿ_Z(T, F)` is natural in the
sheaf. -/
theorem derivedFppfSectionsWithSupportHomologyAddEquiv_naturality
    {G : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}} (φ : F ⟶ G) (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).obj
      ((derivedFppfSectionsWithSupport T Z).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    derivedFppfSectionsWithSupportHomologyAddEquiv T Z G n
        ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).map
          ((derivedFppfSectionsWithSupport T Z).map
            ((DerivedCategory.Plus.singleFunctor _ 0).map φ)) x) =
      fppfCohomologyWithSupport.map φ T Z n
        (derivedFppfSectionsWithSupportHomologyAddEquiv T Z F n x) := by
  rw [fppfCohomologyWithSupport.map_apply]
  exact FreeSheafSections.homologyAddEquivRelativeExt_naturality _ _ φ n x

variable {F T Z} in
/-- The identification of the cohomology of `RΓ_Z(T, F)` with `Hⁿ_Z(T, F)` is natural in the pair:
the map derived from the restriction of sections along `f : T' ⟶ T` corresponds to the restriction
`Hⁿ_Z(T, F) ⟶ Hⁿ_{Z'}(T', F)`. By `derivedFppfSectionsWithSupportTriangleMap_app_hom₁`, that map is
the first component of `derivedFppfSectionsWithSupportTriangleMap`. -/
theorem derivedFppfSectionsWithSupportHomologyAddEquiv_restrict {T' : Over S} (f : T' ⟶ T)
    {Z' : Closeds T'.left} (hf : f.left ⁻¹' (Z : Set T.left) ⊆ Z') (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).obj
      ((derivedFppfSectionsWithSupport T Z).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    derivedFppfSectionsWithSupportHomologyAddEquiv T' Z' F n
        ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).map
          ((NatTrans.rightDerivedFunctorPlus (fppfSectionsWithSupportMap f hf)).app
            ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) x) =
      fppfCohomologyWithSupport.restrict F f hf n
        (derivedFppfSectionsWithSupportHomologyAddEquiv T Z F n x) := by
  rw [fppfCohomologyWithSupport.restrict_apply]
  exact FreeSheafSections.homologyAddEquivRelativeExt_map _ _ _ _ _ _ F n x

variable {F T Z} in
/-- On cohomology, the first map `RΓ_Z(T, F) ⟶ RΓ(T, F)` of the triangle of supports is the map
`Hⁿ_Z(T, F) ⟶ Hⁿ(T, F)` forgetting the supports. -/
theorem derivedFppfSectionsHomologyAddEquiv_mor₁ (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).obj
      ((derivedFppfSectionsWithSupport T Z).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    derivedFppfSectionsHomologyAddEquiv T F n
        ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).map
          ((derivedFppfSectionsWithSupportTriangle T Z).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj F)).mor₁ x) =
      fppfCohomologyWithSupport.toFppfCohomology F T Z n
        (derivedFppfSectionsWithSupportHomologyAddEquiv T Z F n x) := by
  rw [fppfCohomologyWithSupport.toFppfCohomology_apply, derivedFppfSectionsHomologyAddEquiv_def,
    derivedFppfSectionsWithSupportHomologyAddEquiv,
    FreeSheafSections.homologyAddEquivRelativeExt_def]
  exact (fppfSectionsWithSupport T Z).rightDerivedFunctorPlusHomologyAddEquivExt_naturality_functor
    _ _ _ _ (fppfCohomologyWithSupport.homEquiv_cokernel_π_comp T Z) F n x

variable {F T Z} in
/-- On cohomology, the second map `RΓ(T, F) ⟶ RΓ(T ∖ Z, F)` of the triangle of supports is the
restriction `Hⁿ(T, F) ⟶ Hⁿ(T ∖ Z, F)`. -/
theorem derivedFppfSectionsHomologyAddEquiv_mor₂ (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).obj
      ((derivedFppfSections T).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    derivedFppfSectionsHomologyAddEquiv (overOpens T Z.compl) F n
        ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).map
          ((derivedFppfSectionsWithSupportTriangle T Z).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj F)).mor₂ x) =
      fppfCohomology.restrict F (overOpensι T Z.compl) n
        (derivedFppfSectionsHomologyAddEquiv T F n x) :=
  derivedFppfSectionsHomologyAddEquiv_restrict (overOpensι T Z.compl) n x

end Homology

end

end AlgebraicGeometry.Scheme
