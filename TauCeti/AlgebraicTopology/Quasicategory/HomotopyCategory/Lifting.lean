/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Horn
import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Lifting edges and their classes along maps of simplicial sets

Let `p : X ⟶ S` be a map of simplicial sets. The class of an edge of `X` in the homotopy category
of `X` determines the class of its image under `p`, and conversely as far as the functor of homotopy
categories induced by `p` is full or faithful. Along an inner fibration to a quasicategory more is
true: an edge of `X` can be corrected within its homotopy class so that it lies strictly over any
edge of `S` homotopic to its image. This turns constructions up to homotopy into strict ones, for
instance when functors are extended along a monomorphism.

If `p` lifts edges with prescribed target, that is, if it has the right lifting property against
`Λ[1, 1] ⟶ Δ[1]`, then every morphism of homotopy categories into the image of an object `T` is the
image of a morphism into `T` whose source lies strictly over the given one. In particular the
functor from objects over `T` to objects over the image of `T` is essentially surjective. This
applies to Cartesian fibrations, and so to right fibrations. Dually, maps which lift edges with
prescribed source, for example coCartesian fibrations, lift morphisms with prescribed source.

## Main results

* `SSet.HomotopyCategory.exists_homMk_map_eq`, `SSet.HomotopyCategory.homMk_eq_of_homMk_map_eq`:
  fullness and faithfulness on homotopy categories, for edges.
* `SSet.InnerFibration.exists_map_eq_and_homMk_eq`: inner fibrations lift homotopies of edges.
* `SSet.HomotopyCategory.exists_map_eq_of_hasLiftingProperty_horn₁₁`,
  `SSet.HomotopyCategory.exists_map_eq_of_hasLiftingProperty_horn₁₀`: maps which lift edges with one
  prescribed endpoint lift morphisms of homotopy categories with that endpoint prescribed.
* `SSet.essSurj_overPost_mapHomotopyCategory`, `SSet.essSurj_underPost_mapHomotopyCategory`: the
  resulting essential surjectivity on objects over and under an object.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.3 and §2.3.1.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

namespace HomotopyCategory

/-- Edges whose images under `f` have the same class have the same class, if `f` is faithful on
homotopy categories. -/
lemma homMk_eq_of_homMk_map_eq {X Y : SSet.{u}} (f : X ⟶ Y) [(mapHomotopyCategory f).Faithful]
    {x y : X _⦋0⦌} {e e' : Edge x y} (h : homMk (e.map f) = homMk (e'.map f)) :
    homMk e = homMk e' :=
  (mapHomotopyCategory f).map_injective ((mapHomotopyCategory_map_homMk f e).trans
    (h.trans (mapHomotopyCategory_map_homMk f e').symm))

/-- If `f` is full on homotopy categories, then every edge between images of vertices under `f` has
the class of the image of an edge. -/
lemma exists_homMk_map_eq {X Y : SSet.{u}} [Quasicategory X] (f : X ⟶ Y)
    [(mapHomotopyCategory f).Full] {x y : X _⦋0⦌} (e : Edge (f.app _ x) (f.app _ y)) :
    ∃ d : Edge x y, homMk (d.map f) = homMk e := by
  obtain ⟨d, hd⟩ := (mapHomotopyCategory f).map_surjective (X := mk x) (Y := mk y) (homMk e)
  obtain ⟨d, rfl⟩ := homMk_surjective d
  exact ⟨d, (mapHomotopyCategory_map_homMk f d).symm.trans hd⟩

end HomotopyCategory

/-- **Correcting a lift within its homotopy class.** Let `p` be an inner fibration to a
quasicategory and `e` an edge whose image under `p` is homotopic to an edge `e'` with the same
endpoints. Then `e` is homotopic to an edge `f` lying strictly over `e'`. -/
lemma InnerFibration.exists_map_eq_and_homMk_eq {X S : SSet.{u}} [Quasicategory S] (p : X ⟶ S)
    [InnerFibration p] {x y : X _⦋0⦌} (e : Edge x y) (e' : Edge (p.app _ x) (p.app _ y))
    (h : HomotopyCategory.homMk (e.map p) = HomotopyCategory.homMk e') :
    ∃ f : Edge x y, f.map p = e' ∧ HomotopyCategory.homMk f = HomotopyCategory.homMk e := by
  obtain ⟨c⟩ := (HomotopyCategory.homMk_comp_homMk_eq_iff (e.map p) (.id _) e').1 (by
    rw [HomotopyCategory.homMk_id, Category.comp_id, h])
  obtain ⟨f, d, hd⟩ := InnerFibration.exists_compStruct p c.simplex e (.id y) (by simp)
    (by rw [c.d₀, ← Edge.map_id, Edge.map_edge])
  refine ⟨f, Edge.ext ?_, ?_⟩
  · rw [← c.d₁, ← hd, Edge.map_edge, ← d.d₁, δ_naturality_apply]
  · rw [← HomotopyCategory.homMk_comp_homMk d, HomotopyCategory.homMk_id, Category.comp_id]

/-! ### Lifting along maps which lift edges -/

variable {C D : SSet.{u}} (q : D ⟶ C)

open HomotopyCategory in
/-- If `q` lifts edges with prescribed target, for example if `q` is a Cartesian fibration, then it
lifts morphisms of homotopy categories with prescribed target: a morphism `f : a ⟶ b` is the image
of a morphism into any object `T` with image `b`. The image of the source of the lift is equal to
`a`, not only isomorphic to it. -/
lemma HomotopyCategory.exists_map_eq_of_hasLiftingProperty_horn₁₁
    [HasLiftingProperty Λ[1, 1].ι q] {a b : C.HomotopyCategory} (f : a ⟶ b) (T : D.HomotopyCategory)
    (hT : (mapHomotopyCategory q).obj T = b) :
    ∃ (W : D.HomotopyCategory) (hW : (mapHomotopyCategory q).obj W = a) (g : W ⟶ T),
      (mapHomotopyCategory q).map g = eqToHom hW ≫ f ≫ eqToHom hT.symm := by
  induction f using HomotopyCategory.hom_rec generalizing T with
  | @homMk x y e =>
    induction T with | mk t
    obtain rfl : q.app _ t = y := HomotopyCategory.objEquiv.symm.injective hT
    obtain ⟨g, hg, hqg⟩ := Edge.exists_edge_of_hasLiftingProperty_horn_one q (i := 1) (j := 0)
      (by decide) t e.edge e.tgt_eq
    let e' : Edge (D.δ 1 g) t := Edge.mk g rfl hg
    have he' : (e'.map q).edge = e.edge := hqg
    obtain rfl : q.app _ (D.δ 1 g) = x := by rw [← (e'.map q).src_eq, he', e.src_eq]
    obtain rfl : e'.map q = e := Edge.ext he'
    -- Both `eqToHom`s are identities, their sources and targets being equal by definition.
    refine ⟨.mk _, rfl, homMk e', ?_⟩
    rw [mapHomotopyCategory_map_homMk]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | comp f g hf hg =>
    obtain ⟨V, rfl, g', hg'⟩ := hg T hT
    obtain ⟨W, rfl, f', hf'⟩ := hf V rfl
    exact ⟨W, rfl, f' ≫ g', by simp [hf', hg']⟩

/-- If `q` lifts edges with prescribed target, for example if `q` is a Cartesian fibration, then it
lifts morphisms of homotopy categories with prescribed target, up to an isomorphism of the
source. -/
instance essSurj_overPost_mapHomotopyCategory [HasLiftingProperty Λ[1, 1].ι q]
    (T : D.HomotopyCategory) : (Over.post (X := T) (mapHomotopyCategory q)).EssSurj where
  mem_essImage Y := by
    obtain ⟨W, hW, g, hg⟩ :=
      HomotopyCategory.exists_map_eq_of_hasLiftingProperty_horn₁₁ q Y.hom T rfl
    exact ⟨Over.mk g, ⟨Over.isoMk (eqToIso hW) (by simpa using hg.symm)⟩⟩

/-- If `q` lifts edges with prescribed source, for example if `q` is a coCartesian fibration, then
it lifts morphisms of homotopy categories with prescribed source: a morphism `f : a ⟶ b` is the
image of a morphism out of any object `T` with image `a`. The image of the target of the lift is
equal to `b`, not only isomorphic to it. -/
lemma HomotopyCategory.exists_map_eq_of_hasLiftingProperty_horn₁₀
    [HasLiftingProperty Λ[1, 0].ι q] {a b : C.HomotopyCategory} (f : a ⟶ b) (T : D.HomotopyCategory)
    (hT : (mapHomotopyCategory q).obj T = a) :
    ∃ (W : D.HomotopyCategory) (hW : (mapHomotopyCategory q).obj W = b) (g : T ⟶ W),
      (mapHomotopyCategory q).map g = eqToHom hT ≫ f ≫ eqToHom hW.symm := by
  induction f using HomotopyCategory.hom_rec generalizing T with
  | @homMk x y e =>
    induction T with | mk t
    obtain rfl : q.app _ t = x := HomotopyCategory.objEquiv.symm.injective hT
    obtain ⟨g, hg, hqg⟩ := Edge.exists_edge_of_hasLiftingProperty_horn_one q (i := 0) (j := 1)
      (by decide) t e.edge e.src_eq
    let e' : Edge t (D.δ 0 g) := Edge.mk g hg rfl
    have he' : (e'.map q).edge = e.edge := hqg
    obtain rfl : q.app _ (D.δ 0 g) = y := by rw [← (e'.map q).tgt_eq, he', e.tgt_eq]
    obtain rfl : e'.map q = e := Edge.ext he'
    -- Both `eqToHom`s are identities, their sources and targets being equal by definition.
    refine ⟨.mk _, rfl, homMk e', ?_⟩
    rw [mapHomotopyCategory_map_homMk]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | comp f g hf hg =>
    obtain ⟨V, rfl, f', hf'⟩ := hf T hT
    obtain ⟨W, rfl, g', hg'⟩ := hg V rfl
    exact ⟨W, rfl, f' ≫ g', by simp [hf', hg']⟩

/-- If `q` lifts edges with prescribed source, for example if `q` is a coCartesian fibration, then
it lifts morphisms of homotopy categories with prescribed source, up to an isomorphism of the
target. -/
instance essSurj_underPost_mapHomotopyCategory [HasLiftingProperty Λ[1, 0].ι q]
    (T : D.HomotopyCategory) : (Under.post (X := T) (mapHomotopyCategory q)).EssSurj where
  mem_essImage Y := by
    obtain ⟨W, hW, g, hg⟩ :=
      HomotopyCategory.exists_map_eq_of_hasLiftingProperty_horn₁₀ q Y.hom T rfl
    exact ⟨Under.mk g, ⟨Under.isoMk (eqToIso hW) (by simp [hg])⟩⟩

end SSet
