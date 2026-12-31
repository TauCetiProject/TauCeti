/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex

/-!
# Lifting morphisms of homotopy categories along right fibrations

Let `q : D ⟶ C` be a right fibration to a quasicategory, let `h(q)` be the functor
`SSet.mapHomotopyCategory q` between the homotopy categories, and let `e` be a vertex of `D` whose
image is a terminal vertex of `C`. For two objects over the class of `e`, the morphisms between
their images are the images of unique morphisms over `e`: the functor `Over.forget e ⋙ h(q)` is
fully faithful (`SSet.RightFibration.full_overForget_comp_mapHomotopyCategory`,
`SSet.RightFibration.faithful_overForget_comp_mapHomotopyCategory`). Indeed, the composite
`D_{/e} ⟶ C_{/q(e)} ⟶ C` is a trivial fibration, and a morphism over `e` in the homotopy category
of `D` lifts to an edge of `D_{/e}`.

The dual statements hold for left fibrations and initial vertices, with objects under `e`. Morphisms
of homotopy categories with only one prescribed endpoint lift along every map which lifts edges,
see `SSet.HomotopyCategory.exists_map_eq_of_hasLiftingProperty_horn₁₁`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.1.2.5 and Section 1.2.12.
-/

public section

open CategoryTheory MorphismProperty Opposite Simplicial

universe u

namespace SSet

open HomotopyCategory

variable {C D : SSet.{u}} [Quasicategory C] {q : D ⟶ C}

namespace RightFibration

variable [RightFibration q] {p : Δ[0] ⟶ D} {k : Δ[0] _⦋0⦌}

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
    obtain ⟨p, k, rfl⟩ := exists_stdSimplex_zero_app_eq e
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
    obtain ⟨p, k, rfl⟩ := exists_stdSimplex_zero_app_eq e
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

variable [LeftFibration q] {p : Δ[0] ⟶ D} {k : Δ[0] _⦋0⦌}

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
    obtain ⟨p, k, rfl⟩ := exists_stdSimplex_zero_app_eq e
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
    obtain ⟨p, k, rfl⟩ := exists_stdSimplex_zero_app_eq e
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
