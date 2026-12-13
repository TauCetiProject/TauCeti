/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Colimit

/-!
# Čech hypercohomology of families refined by a system, and cofinal systems

Let `C` be a category with finite products and `E : J → FormalCoproduct C` a system of families
indexed by a preorder `J`, such that `E j` admits a morphism of families to `E i` whenever
`i ≤ j`. The Čech hypercohomology for the system,
`TauCeti.CategoryTheory.cechHypercohomology A E hE n`, is the colimit over `J` of the degree `n`
cohomologies of the total Čech complexes of the families `E j`.

A morphism of families `φ : U ⟶ V` induces a map on the cohomology of total Čech complexes,
natural in the presheaf of complexes (`cechTotalComplexHomologyMap`), and any two morphisms of
families induce the same map (`cechTotalComplexHomologyMap_eq`). Hence, when `J` is directed,
every family `U` refined by some member of the system has a canonical map `toCechHypercohomology`
from the cohomology of its total Čech complex to the Čech hypercohomology for the system, which
depends neither on the refining member nor on the refinement (`toCechHypercohomology_eq`) and is
natural in morphisms of families. If each of two directed systems refines the other, their Čech
hypercohomologies are canonically isomorphic (`cechHypercohomologyIso`), compatibly with these
maps. This is the hypercohomology form of `TauCeti.CategoryTheory.cechCohomologyIso`.

## Main definitions

* `TauCeti.CategoryTheory.toCechHypercohomology A E hE n U hU`: the map from the cohomology of the
  total Čech complex of a family refined by the system to the Čech hypercohomology for the system.
* `TauCeti.CategoryTheory.cechHypercohomologyComparison A E hE F hF n h`: the map between the Čech
  hypercohomologies for two systems when every member of the first is refined by one of the
  second.
* `TauCeti.CategoryTheory.cechHypercohomologyIso A E hE F hF n h h'`: the isomorphism for two
  mutually cofinal systems.

## Main results

* `TauCeti.CategoryTheory.toCechHypercohomology_eq`: `toCechHypercohomology` may be computed
  through any member of the system refining the family and any refinement.
* `TauCeti.CategoryTheory.cechTotalComplexHomologyMap_comp_toCechHypercohomology`:
  `toCechHypercohomology` is natural in morphisms of families.
* `TauCeti.CategoryTheory.toCechHypercohomology_comp_cechHypercohomologyComparison`: the
  comparison maps are compatible with `toCechHypercohomology`.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25 (tag 01FP), for total Čech complexes and the
  independence of the refinement maps on their cohomology, and §20.15 (tag 09UY) for the colimit
  over refinements.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w t t' v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] (A : Type u') [Category.{v'} A]
  [Preadditive A] [HasZeroObject A] [HasProducts.{w} A] [HasCoproducts.{0} A]
  [CategoryWithHomology A]
  {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i))
  {K : Type t'} [Preorder K] (F : K → FormalCoproduct.{w} C)
  (hF : ∀ ⦃i j : K⦄, i ≤ j → Nonempty (F j ⟶ F i)) (n : ℤ)

/-! ### Families refined by a system -/

variable [HasColimitsOfShape J A]

/-- For a family `U` refined by some member of the system `E`, the map from the degree `n`
cohomology of the total Čech complex of `U` to the Čech hypercohomology for the system, natural in
the presheaf of complexes: the map induced by a refinement of `U` by a member of the system,
followed by the structure map of that member. For a directed system it depends on neither choice
(`toCechHypercohomology_eq`). -/
def toCechHypercohomology (U : FormalCoproduct.{w} C) (hU : ∃ j, Nonempty (E j ⟶ U)) :
    cechTotalComplexFunctor U.obj ⋙ HomologicalComplex.homologyFunctor A _ n ⟶
      cechHypercohomology A E hE n :=
  cechTotalComplexHomologyMap A n hU.choose_spec.some ≫ cechHypercohomologyι E hE n hU.choose

variable [IsDirectedOrder J]

/-- `toCechHypercohomology` may be computed through any member of the system refining the family,
and any refinement. -/
theorem toCechHypercohomology_eq (U : FormalCoproduct.{w} C) (j : J) (φ : E j ⟶ U) :
    toCechHypercohomology A E hE n U ⟨j, ⟨φ⟩⟩ =
      cechTotalComplexHomologyMap A n φ ≫ cechHypercohomologyι E hE n j := by
  have hU : ∃ j, Nonempty (E j ⟶ U) := ⟨j, ⟨φ⟩⟩
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge hU.choose j
  -- both composites factor through the structure map at a common refinement `E k`, and the two
  -- refinements of `U` by `E k` induce the same map
  have hk : cechTotalComplexHomologyMap A n hU.choose_spec.some ≫
      cechTotalComplexHomologyMap A n (hE hik).some =
        cechTotalComplexHomologyMap A n φ ≫ cechTotalComplexHomologyMap A n (hE hjk).some := by
    rw [← cechTotalComplexHomologyMap_comp, ← cechTotalComplexHomologyMap_comp]
    exact cechTotalComplexHomologyMap_eq A n _ _
  rw [toCechHypercohomology,
    ← cechTotalComplexHomologyMap_comp_cechHypercohomologyι E hE n hik (hE hik).some,
    ← cechTotalComplexHomologyMap_comp_cechHypercohomologyι E hE n hjk (hE hjk).some,
    reassoc_of% hk]

/-- On a member of the system, `toCechHypercohomology` is the structure map. -/
@[simp]
theorem toCechHypercohomology_self (j : J) (hj : ∃ i, Nonempty (E i ⟶ E j)) :
    toCechHypercohomology A E hE n (E j) hj = cechHypercohomologyι E hE n j := by
  rw [toCechHypercohomology_eq A E hE n (E j) j (𝟙 _), cechTotalComplexHomologyMap_id]
  exact Category.id_comp _

/-- `toCechHypercohomology` is natural in morphisms of families. -/
@[reassoc (attr := simp)]
theorem cechTotalComplexHomologyMap_comp_toCechHypercohomology {U V : FormalCoproduct.{w} C}
    (φ : V ⟶ U) (hV : ∃ j, Nonempty (E j ⟶ V)) :
    cechTotalComplexHomologyMap A n φ ≫ toCechHypercohomology A E hE n V hV =
      toCechHypercohomology A E hE n U (hV.imp fun _ ⟨ψ⟩ ↦ ⟨ψ ≫ φ⟩) := by
  obtain ⟨j, ⟨ψ⟩⟩ := hV
  rw [toCechHypercohomology_eq A E hE n V j ψ, toCechHypercohomology_eq A E hE n U j (ψ ≫ φ),
    cechTotalComplexHomologyMap_comp]
  exact (Category.assoc _ _ _).symm

/-- The component at a presheaf of complexes `P` of
`cechTotalComplexHomologyMap_comp_toCechHypercohomology`: the map on the cohomology of total Čech
complexes of `P` induced by `φ`, followed by the structure map of `V`, is the structure map of
`U`. -/
@[reassoc]
theorem homologyMap_cechTotalComplexMap_comp_toCechHypercohomology_app
    {U V : FormalCoproduct.{w} C} (φ : V ⟶ U) (hV : ∃ j, Nonempty (E j ⟶ V))
    (P : Cᵒᵖ ⥤ CochainComplex A ℤ) :
    HomologicalComplex.homologyMap (cechTotalComplexMap P φ) n ≫
        (toCechHypercohomology A E hE n V hV).app P =
      (toCechHypercohomology A E hE n U (hV.imp fun _ ⟨ψ⟩ ↦ ⟨ψ ≫ φ⟩)).app P := by
  have hφ := NatTrans.congr_app
    (cechTotalComplexHomologyMap_comp_toCechHypercohomology A E hE n φ hV) P
  rw [NatTrans.comp_app, cechTotalComplexHomologyMap_app] at hφ
  exact hφ

/-! ### Comparison of mutually cofinal systems -/

variable [IsDirectedOrder K] [HasColimitsOfShape K A]

/-- If every member of the directed system `E` is refined by a member of the directed system `F`,
the map from the Čech hypercohomology for `E` to the Čech hypercohomology for `F` whose composite
with the structure map at `j` is `toCechHypercohomology` of the family `E j`. -/
def cechHypercohomologyComparison (h : ∀ j, ∃ k, Nonempty (F k ⟶ E j)) :
    cechHypercohomology A E hE n ⟶ cechHypercohomology A F hF n :=
  (isColimitCechHypercohomologyCocone A E hE n).desc
    { pt := cechHypercohomology A F hF n
      ι :=
        { app j := toCechHypercohomology A F hF n (E j) (h j)
          -- the transition maps are induced by refinements, along which
          -- `toCechHypercohomology` is natural
          naturality _ j f :=
            (congrArg (· ≫ toCechHypercohomology A F hF n (E j) (h j))
              (cechHypercohomologyDiagram_map A E hE n f (hE (leOfHom f)).some)).trans <|
                (cechTotalComplexHomologyMap_comp_toCechHypercohomology A F hF n _ (h j)).trans
                  (Category.comp_id _).symm } }

omit [IsDirectedOrder J] in
/-- The comparison map sends the structure map at `j` to `toCechHypercohomology` of the family
`E j`. -/
@[reassoc (attr := simp)]
theorem cechHypercohomologyι_comp_cechHypercohomologyComparison
    (h : ∀ j, ∃ k, Nonempty (F k ⟶ E j)) (j : J) :
    cechHypercohomologyι E hE n j ≫ cechHypercohomologyComparison A E hE F hF n h =
      toCechHypercohomology A F hF n (E j) (h j) :=
  (isColimitCechHypercohomologyCocone A E hE n).fac _ j

/-- The comparison map is compatible with `toCechHypercohomology` for every family refined by the
first system. -/
@[reassoc (attr := simp)]
theorem toCechHypercohomology_comp_cechHypercohomologyComparison
    (h : ∀ j, ∃ k, Nonempty (F k ⟶ E j)) (U : FormalCoproduct.{w} C)
    (hU : ∃ j, Nonempty (E j ⟶ U)) :
    toCechHypercohomology A E hE n U hU ≫ cechHypercohomologyComparison A E hE F hF n h =
      toCechHypercohomology A F hF n U
        (hU.elim fun j ⟨φ⟩ ↦ (h j).imp fun _ ⟨ψ⟩ ↦ ⟨ψ ≫ φ⟩) := by
  obtain ⟨j, ⟨φ⟩⟩ := hU
  rw [toCechHypercohomology_eq A E hE n U j φ, Category.assoc,
    cechHypercohomologyι_comp_cechHypercohomologyComparison,
    cechTotalComplexHomologyMap_comp_toCechHypercohomology]

/-- **Mutually cofinal systems of families have canonically isomorphic Čech hypercohomology.** If
every member of each of two directed systems of families is refined by a member of the other,
their Čech hypercohomologies are isomorphic, naturally in the presheaf of complexes and compatibly
with `toCechHypercohomology` (`toCechHypercohomology_comp_cechHypercohomologyComparison`). -/
def cechHypercohomologyIso (h : ∀ j, ∃ k, Nonempty (F k ⟶ E j))
    (h' : ∀ k, ∃ j, Nonempty (E j ⟶ F k)) :
    cechHypercohomology A E hE n ≅ cechHypercohomology A F hF n where
  hom := cechHypercohomologyComparison A E hE F hF n h
  inv := cechHypercohomologyComparison A F hF E hE n h'
  hom_inv_id := cechHypercohomology_hom_ext fun j ↦
    (cechHypercohomologyι_comp_cechHypercohomologyComparison_assoc A E hE F hF n h j _).trans <|
      (toCechHypercohomology_comp_cechHypercohomologyComparison A F hF E hE n h' (E j)
        (h j)).trans <|
        (toCechHypercohomology_self A E hE n j _).trans (Category.comp_id _).symm
  inv_hom_id := cechHypercohomology_hom_ext fun k ↦
    (cechHypercohomologyι_comp_cechHypercohomologyComparison_assoc A F hF E hE n h' k _).trans <|
      (toCechHypercohomology_comp_cechHypercohomologyComparison A E hE F hF n h (F k)
        (h' k)).trans <|
        (toCechHypercohomology_self A F hF n k _).trans (Category.comp_id _).symm

/-- The forward map of `cechHypercohomologyIso` is the comparison map. -/
@[simp]
theorem cechHypercohomologyIso_hom (h : ∀ j, ∃ k, Nonempty (F k ⟶ E j))
    (h' : ∀ k, ∃ j, Nonempty (E j ⟶ F k)) :
    (cechHypercohomologyIso A E hE F hF n h h').hom =
      cechHypercohomologyComparison A E hE F hF n h :=
  (rfl)

/-- The backward map of `cechHypercohomologyIso` is the comparison map in the other direction. -/
@[simp]
theorem cechHypercohomologyIso_inv (h : ∀ j, ∃ k, Nonempty (F k ⟶ E j))
    (h' : ∀ k, ∃ j, Nonempty (E j ⟶ F k)) :
    (cechHypercohomologyIso A E hE F hF n h h').inv =
      cechHypercohomologyComparison A F hF E hE n h' :=
  (rfl)

end TauCeti.CategoryTheory
