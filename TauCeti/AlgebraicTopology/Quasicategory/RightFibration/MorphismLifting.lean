/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.RightFibration
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex

/-!
# Lifting morphisms of homotopy categories along maps which lift edges and right fibrations

Let `q : D ⟶ C` be a map of simplicial sets, and let `h(q)` be the functor
`SSet.mapHomotopyCategory q` between the homotopy categories.

* If `q` lifts edges with prescribed target, that is, if it has the right lifting property against
  `Λ[1, 1] ⟶ Δ[1]`, then every morphism `W ⟶ h(q) T` is the image of a morphism into `T` whose
  source lies strictly over `W`
  (`SSet.HomotopyCategory.exists_map_eq_of_hasLiftingProperty_horn₁₁`). In particular the functor
  from objects over `T` to objects over `h(q) T` is essentially surjective
  (`SSet.essSurj_overPost_mapHomotopyCategory`). This applies to Cartesian fibrations, and so to
  right fibrations.
* Suppose that `q` is a right fibration and `C` is a quasicategory, and let `e` be a vertex of `D`
  whose image is a terminal vertex of `C`. For two objects over the class of `e`, the morphisms
  between their images are the images of unique morphisms over `e`: the functor
  `Over.forget e ⋙ h(q)` is fully faithful
  (`SSet.RightFibration.full_overForget_comp_mapHomotopyCategory`,
  `SSet.RightFibration.faithful_overForget_comp_mapHomotopyCategory`). Indeed, the composite
  `D_{/e} ⟶ C_{/q(e)} ⟶ C` is a trivial fibration, and a morphism over `e` in the homotopy category
  of `D` lifts to an edge of `D_{/e}`.

The dual statements hold for maps which lift edges with prescribed source, for example coCartesian
fibrations, and for left fibrations and initial vertices, with objects under `T` and `e`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.1.2.5 and Section 1.2.12.
-/

public section

open CategoryTheory MorphismProperty Opposite Simplicial

universe u

namespace SSet

open HomotopyCategory

variable {C D : SSet.{u}} (q : D ⟶ C)

/-! ### Lifting along maps which lift edges -/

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
    obtain ⟨W, hW, g, hg⟩ := exists_map_eq_of_hasLiftingProperty_horn₁₁ q Y.hom T rfl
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
    obtain ⟨W, hW, g, hg⟩ := exists_map_eq_of_hasLiftingProperty_horn₁₀ q Y.hom T rfl
    exact ⟨Under.mk g, ⟨Under.isoMk (eqToIso hW) (by simp [hg])⟩⟩

/-! ### Full faithfulness over terminal and under initial vertices -/

variable [Quasicategory C]

/-- Every vertex is the value of a map out of a point. -/
private lemma exists_app_eq (e : D _⦋0⦌) :
    ∃ (p : Δ[0] ⟶ D) (k : Δ[0] _⦋0⦌), p.app _ k = e :=
  ⟨const e, yonedaEquiv (𝟙 _), by simp⟩

namespace RightFibration

variable {q} [RightFibration q] {p : Δ[0] ⟶ D} {k : Δ[0] _⦋0⦌}

/-- For a right fibration `q` and a vertex `p` of its source with terminal image, the functor of
homotopy categories induced by the composite `D_{/p} ⟶ D ⟶ C` is an equivalence. -/
private lemma isEquivalence_mapHomotopyCategory_π_comp
    (h : C.IsTerminalVertex (q.app _ (p.app _ k))) :
    (mapHomotopyCategory (slice.π p ≫ q)).IsEquivalence := by
  have := quasicategory_of_innerFibration q
  have hk : yonedaEquiv.symm k = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hp : 𝟙 Δ[0] ≫ p ≫ q = yonedaEquiv.symm (q.app _ (p.app _ k)) := by
    rw [← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, hk, Category.assoc]
  refine (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨slice p, slice.quasicategory _⟩) (Y := ⟨C, ‹_›⟩)
    (p := ObjectProperty.homMk (slice.π p ≫ q)) ?_).isEquivalence_mapHomotopyCategory
  rw [← slice.map_π _ _ hp]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (slice.rlp_map_of_rightFibration q p hp)
    ((isTerminalVertex_iff_rlp_monomorphisms_π _).1 h)

/-- Let `q` be a right fibration and `e` a vertex of its source with terminal image. Then `q`
lifts morphisms between the images of two objects over `e` to morphisms over `e`. -/
theorem full_overForget_comp_mapHomotopyCategory {e : D _⦋0⦌}
    (he : C.IsTerminalVertex (q.app _ e)) :
    (Over.forget (HomotopyCategory.mk e) ⋙ mapHomotopyCategory q).Full where
  map_surjective {X Y} g := by
    have := quasicategory_of_innerFibration q
    obtain ⟨p, k, rfl⟩ := exists_app_eq e
    obtain ⟨x, rfl⟩ := X.exists_eq_mk_homMk_slice_leg
    obtain ⟨x', rfl⟩ := Y.exists_eq_mk_homMk_slice_leg
    have := isEquivalence_mapHomotopyCategory_π_comp he
    obtain ⟨φ, hφ⟩ := (mapHomotopyCategory (slice.π p ≫ q)).map_surjective
      (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk x') g
    exact ⟨Over.homMk ((mapHomotopyCategory (slice.π p)).map φ)
      (slice.mapHomotopyCategory_map_comp_homMk_leg φ k),
      (mapHomotopyCategory_comp_map _ q φ).symm.trans hφ⟩

/-- Let `q` be a right fibration and `e` a vertex of its source with terminal image. Then two
morphisms over `e` with the same image under `q` are equal. -/
theorem faithful_overForget_comp_mapHomotopyCategory {e : D _⦋0⦌}
    (he : C.IsTerminalVertex (q.app _ e)) :
    (Over.forget (HomotopyCategory.mk e) ⋙ mapHomotopyCategory q).Faithful where
  map_injective {X Y} a a' h := by
    have := quasicategory_of_innerFibration q
    obtain ⟨p, k, rfl⟩ := exists_app_eq e
    obtain ⟨x, rfl⟩ := X.exists_eq_mk_homMk_slice_leg
    obtain ⟨x', rfl⟩ := Y.exists_eq_mk_homMk_slice_leg
    obtain ⟨φ, hφ⟩ := a.exists_map_slice_π_eq_left
    obtain ⟨φ', hφ'⟩ := a'.exists_map_slice_π_eq_left
    have := isEquivalence_mapHomotopyCategory_π_comp he
    have key : φ = φ' := (mapHomotopyCategory (slice.π p ≫ q)).map_injective <| by
      rw [mapHomotopyCategory_comp_map, mapHomotopyCategory_comp_map, hφ, hφ']
      exact h
    exact Over.OverMorphism.ext (by rw [← hφ, ← hφ', key])

end RightFibration

namespace LeftFibration

variable {q} [LeftFibration q] {p : Δ[0] ⟶ D} {k : Δ[0] _⦋0⦌}

/-- For a left fibration `q` and a vertex `p` of its source with initial image, the functor of
homotopy categories induced by the composite `D_{p/} ⟶ D ⟶ C` is an equivalence. -/
private lemma isEquivalence_mapHomotopyCategory_π_comp
    (h : C.IsInitialVertex (q.app _ (p.app _ k))) :
    (mapHomotopyCategory (coslice.π p ≫ q)).IsEquivalence := by
  have := quasicategory_of_innerFibration q
  have hk : yonedaEquiv.symm k = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hp : 𝟙 Δ[0] ≫ p ≫ q = yonedaEquiv.symm (q.app _ (p.app _ k)) := by
    rw [← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, hk, Category.assoc]
  refine (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨coslice p, coslice.quasicategory _⟩) (Y := ⟨C, ‹_›⟩)
    (p := ObjectProperty.homMk (coslice.π p ≫ q)) ?_).isEquivalence_mapHomotopyCategory
  rw [← coslice.map_π _ _ hp]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (coslice.rlp_map_of_leftFibration q p hp)
    ((isInitialVertex_iff_rlp_monomorphisms_π _).1 h)

/-- Let `q` be a left fibration and `e` a vertex of its source with initial image. Then `q` lifts
morphisms between the images of two objects under `e` to morphisms under `e`. -/
theorem full_underForget_comp_mapHomotopyCategory {e : D _⦋0⦌}
    (he : C.IsInitialVertex (q.app _ e)) :
    (Under.forget (HomotopyCategory.mk e) ⋙ mapHomotopyCategory q).Full where
  map_surjective {X Y} g := by
    have := quasicategory_of_innerFibration q
    obtain ⟨p, k, rfl⟩ := exists_app_eq e
    obtain ⟨x, rfl⟩ := X.exists_eq_mk_homMk_coslice_leg
    obtain ⟨x', rfl⟩ := Y.exists_eq_mk_homMk_coslice_leg
    have := isEquivalence_mapHomotopyCategory_π_comp he
    obtain ⟨φ, hφ⟩ := (mapHomotopyCategory (coslice.π p ≫ q)).map_surjective
      (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk x') g
    exact ⟨Under.homMk ((mapHomotopyCategory (coslice.π p)).map φ)
      (coslice.homMk_leg_comp_mapHomotopyCategory_map φ k),
      (mapHomotopyCategory_comp_map _ q φ).symm.trans hφ⟩

/-- Let `q` be a left fibration and `e` a vertex of its source with initial image. Then two
morphisms under `e` with the same image under `q` are equal. -/
theorem faithful_underForget_comp_mapHomotopyCategory {e : D _⦋0⦌}
    (he : C.IsInitialVertex (q.app _ e)) :
    (Under.forget (HomotopyCategory.mk e) ⋙ mapHomotopyCategory q).Faithful where
  map_injective {X Y} a a' h := by
    have := quasicategory_of_innerFibration q
    obtain ⟨p, k, rfl⟩ := exists_app_eq e
    obtain ⟨x, rfl⟩ := X.exists_eq_mk_homMk_coslice_leg
    obtain ⟨x', rfl⟩ := Y.exists_eq_mk_homMk_coslice_leg
    obtain ⟨φ, hφ⟩ := a.exists_map_coslice_π_eq_right
    obtain ⟨φ', hφ'⟩ := a'.exists_map_coslice_π_eq_right
    have := isEquivalence_mapHomotopyCategory_π_comp he
    have key : φ = φ' := (mapHomotopyCategory (coslice.π p ≫ q)).map_injective <| by
      rw [mapHomotopyCategory_comp_map, mapHomotopyCategory_comp_map, hφ, hφ']
      exact h
    exact Under.UnderMorphism.ext (by rw [← hφ, ← hφ', key])

end LeftFibration

end SSet
