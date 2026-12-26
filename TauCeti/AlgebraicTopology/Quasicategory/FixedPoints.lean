/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LaxEqualizer.Equalizer
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square

/-!
# Fixed points of an endofunctor of a quasicategory

For an endofunctor `F : C ⟶ C`, its coalgebras form the lax equalizer
`homotopyEqualizer (𝟙 C) F`. The fixed points are the full subcategory spanned by the
coalgebras whose structure arrow is an equivalence. These are coherent fixed points: a
diagram of shape `P` in the fixed points specifies a diagram `a : P ⟶ C` and a natural
equivalence from `a` to `a ≫ F` in the functor quasicategory
(`homotopyEqualizer.equalizer.homEquiv`).

Applying `F` to the underlying diagram and its structure arrow defines the shifted
coalgebra functor. The structure maps assemble into a natural transformation to the shift
(`exists_homotopy_coalgebraShift`). On fixed points this gives a natural equivalence from
the identity to the shift (`fixedPoints.exists_isEquivalence_shift`).

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Definition II.5.1 and
  Construction II.5.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet

open homotopyEqualizer

variable {C P : SSet.{u}} (F : C ⟶ C)

/-- The fixed points of `F`, as a full subcategory of its coalgebras. -/
noncomputable abbrev fixedPoints : (homotopyEqualizer (𝟙 C) F).Subcomplex :=
  homotopyEqualizer.equalizer (𝟙 C) F

/-- The shifted coalgebra endofunctor sending `(x, α)` to `(F x, F α)`. -/
noncomputable def coalgebraShift :
    homotopyEqualizer (𝟙 C) F ⟶ homotopyEqualizer (𝟙 C) F :=
  homotopyEqualizer.map F F (by simp) rfl

@[reassoc (attr := simp)]
lemma coalgebraShift_parameter :
    coalgebraShift F ≫ parameter (𝟙 C) F = parameter (𝟙 C) F ≫ F :=
  map_parameter _ _ _ _

@[reassoc (attr := simp)]
lemma coalgebraShift_path :
    coalgebraShift F ≫ path (𝟙 C) F = path (𝟙 C) F ≫ (ihom Δ[1]).map F :=
  map_path _ _ _ _

/-- On objects, the shift takes the image under `F` of both the vertex and the edge. -/
@[simp]
lemma coalgebraShift_app_obj₀Equiv_symm (x : C _⦋0⦌) (e : Edge x (F.app _ x)) :
    (coalgebraShift F).app _ ((obj₀Equiv (𝟙 C) F).symm ⟨x, e⟩) =
      (obj₀Equiv (𝟙 C) F).symm ⟨F.app _ x, e.map F⟩ :=
  map_obj₀Equiv_symm (f := 𝟙 C) (g := F) (f' := 𝟙 C) (g' := F) x F F (by simp) rfl e

/-- The shift sends a family of coalgebras to its image under `F`. -/
lemma homEquiv_coalgebraShift (a : P ⟶ homotopyEqualizer (𝟙 C) F) :
    homEquiv (𝟙 C) F P (a ≫ coalgebraShift F) =
      (homEquiv (𝟙 C) F P a).map F F (by simp) rfl :=
  homEquiv_map F F _ _ a

/-- The shifted endofunctor restricted to fixed points. -/
noncomputable def fixedPoints.shift : (fixedPoints F : SSet) ⟶ fixedPoints F :=
  Subcomplex.lift ((fixedPoints F).ι ≫ coalgebraShift F)
    (by rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff]
        exact equalizer_le_preimage_map (𝟙 C) F F F (by simp) rfl)

@[reassoc (attr := simp)]
lemma fixedPoints.shift_ι :
    fixedPoints.shift F ≫ (fixedPoints F).ι = (fixedPoints F).ι ≫ coalgebraShift F :=
  Subcomplex.lift_ι _ _

section

open CartesianMonoidalCategory

variable [Quasicategory C]

/-- Two composable natural transformations give a square with the first transformation
on its two initial sides and the second on its two final sides, by gluing two copies of
the same composition triangle. -/
private lemma exists_shift_square {a b c : P ⟶ C} (H : Homotopy a b) (J : Homotopy b c) :
    ∃ T : Homotopy H.h J.h,
      (ι₀ : P ⟶ _) ▷ Δ[1] ≫ T.h = H.h ∧ (ι₁ : P ⟶ _) ▷ Δ[1] ≫ T.h = J.h := by
  let s := Edge.compStruct ((ihomEdgeEquiv _ _).symm H) ((ihomEdgeEquiv _ _).symm J)
  obtain ⟨τ, -, -, h₀, k₁, k₀, h₁⟩ := s.exists_square s
  rw [square.edgeFst_edge, ihomEdgeEquiv_symm_apply_edge] at h₀ h₁
  rw [square.edgeSnd_edge, ihomEdgeEquiv_symm_apply_edge] at k₀ k₁
  let S : Homotopy (curry H.h) (curry J.h) := Homotopy.mk' τ
    (yonedaEquiv.injective h₀) (yonedaEquiv.injective h₁)
  refine ⟨Homotopy.mk' S.uncurry.h (by rw [Homotopy.h₀, uncurry_curry])
    (by rw [Homotopy.h₁, uncurry_curry]), ?_, ?_⟩
  · have e : (ι₀ : P ⟶ _) ▷ Δ[1] ≫ (α_ P Δ[1] Δ[1]).hom =
        P ◁ lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) := by
      ext : 1 <;> [skip; ext : 1] <;> simp [ι₀, comp_const]
    rw [Homotopy.mk'_h, Homotopy.uncurry_h, Homotopy.mk'_h, ← Category.assoc, e,
      ← uncurry_natural_left, yonedaEquiv.injective k₀, uncurry_curry]
  · have e : (ι₁ : P ⟶ _) ▷ Δ[1] ≫ (α_ P Δ[1] Δ[1]).hom =
        P ◁ lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1]) := by
      ext : 1 <;> [skip; ext : 1] <;> simp [ι₁, comp_const]
    rw [Homotopy.mk'_h, Homotopy.uncurry_h, Homotopy.mk'_h, ← Category.assoc, e,
      ← uncurry_natural_left, yonedaEquiv.injective k₁, uncurry_curry]

/-- A diagram of coalgebras admits a natural transformation into its shift whose underlying
transformation is its structure map. -/
theorem exists_homotopy_coalgebraShift (a : P ⟶ homotopyEqualizer (𝟙 C) F) :
    ∃ H : Homotopy a (a ≫ coalgebraShift F),
      H.h ≫ parameter (𝟙 C) F = (homEquiv (𝟙 C) F P a).homotopy.h := by
  let K := (homEquiv (𝟙 C) F P a).homotopy
  obtain ⟨T, h₀, h₁⟩ := exists_shift_square K (K.postcomp F)
  let A : Family (𝟙 C) F (P ⊗ Δ[1]) :=
    ⟨K.h, Homotopy.mk' T.h (T.h₀.trans (Category.comp_id K.h).symm)
      (T.h₁.trans (Homotopy.postcomp_h K F))⟩
  let t := (homEquiv (𝟙 C) F _).symm A
  have e : homEquiv (𝟙 C) F _ t = A := Equiv.apply_symm_apply _ _
  refine ⟨Homotopy.mk' t ?_ ?_, homEquiv_symm_parameter _ _ _⟩
  · apply (homEquiv (𝟙 C) F P).injective
    rw [homEquiv_comp, e]
    apply Family.ext
    · rw [Family.precomp_value]
      exact K.h₀.trans (Category.comp_id _)
    · rw [Family.precomp_homotopy_h]
      exact h₀
  · apply (homEquiv (𝟙 C) F P).injective
    rw [homEquiv_comp, e, homEquiv_coalgebraShift]
    apply Family.ext
    · rw [Family.precomp_value, Family.map_value]
      exact K.h₁
    · rw [Family.precomp_homotopy_h, Family.map_homotopy_h]
      exact h₁.trans (Homotopy.postcomp_h K F)

/-- A diagram of coalgebras takes values in fixed points if and only if its
transformation to the shifted diagram, lifting the structure map, is invertible. -/
theorem range_le_fixedPoints_iff_isEquivalence {a : P ⟶ homotopyEqualizer (𝟙 C) F}
    (H : Homotopy a (a ≫ coalgebraShift F))
    (hH : H.h ≫ parameter (𝟙 C) F = (homEquiv (𝟙 C) F P a).homotopy.h) :
    Subcomplex.range a ≤ fixedPoints F ↔ ((ihomEdgeEquiv _ _).symm H).IsEquivalence := by
  let U := (ihom P).map (parameter (𝟙 C) F)
  rw [fixedPoints, equalizer.range_le_iff]
  refine Iff.trans (b := (((ihomEdgeEquiv _ _).symm H).map U).IsEquivalence) ?_
    ⟨(reflectsIsomorphisms_mapHomotopyCategory_iff U).1 inferInstance _, fun h ↦ h.map U⟩
  apply Edge.isEquivalence_iff_of_edge_eq
  rw [Edge.map_edge, ihomEdgeEquiv_symm_apply_edge, ihom_map_app_ihomEdgeEquiv_symm_edge, hH]

/-- The shift on the fixed points is naturally equivalent to the identity, via a
transformation whose underlying arrows are the given structure equivalences. -/
theorem fixedPoints.exists_isEquivalence_shift :
    ∃ H : Homotopy (𝟙 (fixedPoints F : SSet)) (fixedPoints.shift F),
      ((ihomEdgeEquiv _ _).symm H).IsEquivalence ∧
      H.h ≫ (fixedPoints F).ι ≫ parameter (𝟙 C) F =
        (homotopyEqualizer.homEquiv (𝟙 C) F _ (fixedPoints F).ι).homotopy.h := by
  obtain ⟨H, hH⟩ := exists_homotopy_coalgebraShift F (fixedPoints F).ι
  have hr : Subcomplex.range H.h ≤ fixedPoints F := by
    conv => rhs; rw [fixedPoints, equalizer.eq_fullEnhancedSubcategory]
    rw [range_cylinder_le_fullEnhancedSubcategory_iff, ← equalizer.eq_fullEnhancedSubcategory,
      H.h₀, H.h₁, ← shift_ι]
    exact ⟨(Subfunctor.range_ι _).le, (Subfunctor.range_comp_le _ _).trans
      (Subfunctor.range_ι _).le⟩
  let L : Homotopy (𝟙 (fixedPoints F : SSet)) (shift F) := Homotopy.mk' (Subcomplex.lift H.h hr)
    (by rw [← cancel_mono (fixedPoints F).ι, Category.assoc, Subcomplex.lift_ι, H.h₀,
          Category.id_comp])
    (by rw [← cancel_mono (fixedPoints F).ι, Category.assoc, Subcomplex.lift_ι, H.h₁, shift_ι])
  have hL : L.h ≫ (fixedPoints F).ι = H.h := Subcomplex.lift_ι H.h hr
  refine ⟨L, ?_, by rw [← Category.assoc, hL, hH]⟩
  have he := (range_le_fixedPoints_iff_isEquivalence F H hH).1 (Subfunctor.range_ι _).le
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  intro x
  apply (Edge.isEquivalence_map_iff_of_isFullyFaithful (fixedPoints F).ι _).1
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (he.map (evalAt x _))
  rw [Edge.map_edge, ihomEdgeEquiv_symm_map_evalAt_edge, ihomEdgeEquiv_symm_map_evalAt_edge,
    ← yonedaEquiv_comp, Category.assoc, hL]

end

end SSet
