/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.LaxEqualizer
public import TauCeti.AlgebraicTopology.Quasicategory.LaxEqualizerFiber
public import TauCeti.CategoryTheory.Subfunctor.Image
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square

/-!
# Fixed points of an endofunctor of a quasicategory

For an endofunctor `F : C ⟶ C`, its coalgebras form the lax equalizer
`homotopyEqualizer (𝟙 C) F`. The fixed points are the full subcategory spanned by the
coalgebras whose structure arrow is an equivalence. These are coherent fixed points: a
diagram of shape `P` in the fixed points specifies a diagram `a : P ⟶ C` and a natural
equivalence from `a` to `a ≫ F` in the functor quasicategory (`fixedPoints.homEquiv`).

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
noncomputable def fixedPoints : (homotopyEqualizer (𝟙 C) F).Subcomplex :=
  (isom C).preimage (path (𝟙 C) F)

namespace fixedPoints

/-- The defining condition on every simplex depends only on its vertices. -/
theorem eq_fullEnhancedSubcategory :
    fixedPoints F = (homotopyEqualizer (𝟙 C) F).fullEnhancedSubcategory fun x ↦
      (path (𝟙 C) F).app _ x ∈ (isom C).obj _ := by
  rw [fixedPoints, isom_def, preimage_fullEnhancedSubcategory]
  simp only [← isom_def, mem_isom_obj_zero_iff]

/-- A coalgebra lies in the fixed points exactly when its structure arrow is invertible. -/
theorem mem_obj_zero_iff (x : (homotopyEqualizer (𝟙 C) F) _⦋0⦌) :
    x ∈ (fixedPoints F).obj _ ↔
      (homotopyEqualizer.obj₀Equiv (𝟙 C) F x).2.IsEquivalence := by
  have h : stdSimplex.edge 1 0 1 (Fin.zero_le _) = yonedaEquiv (𝟙 Δ[1]) := by
    ext i
    fin_cases i <;> rfl
  rw [eq_fullEnhancedSubcategory, mem_fullEnhancedSubcategory_obj_zero_iff, mem_isom_obj_zero_iff]
  apply Edge.isEquivalence_iff_of_edge_eq
  rw [Edge.mk'_edge, h, ← yonedaEquiv_comp, Category.id_comp, obj₀Equiv_snd_edge]

/-- A fixed point consists of a vertex and an equivalence from it to its image. -/
noncomputable def obj₀Equiv :
    (fixedPoints F : SSet) _⦋0⦌ ≃
      {s : Σ x : C _⦋0⦌, Edge x (F.app _ x) // s.2.IsEquivalence} :=
  (homotopyEqualizer.obj₀Equiv (𝟙 C) F).subtypeEquiv (mem_obj_zero_iff F)

instance isFullyFaithful_ι : IsFullyFaithful (fixedPoints F).ι := by
  rw [eq_fullEnhancedSubcategory]
  infer_instance

instance quasicategory [Quasicategory C] : Quasicategory (fixedPoints F : SSet) := by
  rw [eq_fullEnhancedSubcategory]
  infer_instance

/-- If every edge of `C` is invertible, every coalgebra is a fixed point. -/
@[simp]
lemma eq_top_of_kanComplex [KanComplex C] : fixedPoints F = ⊤ := by
  rw [eq_fullEnhancedSubcategory]
  exact top_unique ((le_fullEnhancedSubcategory_iff _ _).2 fun _ _ ↦
    (mem_isom_obj_zero_iff _).2 (Edge.isEquivalence_of_kanComplex _))

variable [Quasicategory C]

/-- The forgetful functor to `C` detects equivalences of fixed points. -/
theorem isEquivalence_map_forget_iff {x y : (fixedPoints F : SSet) _⦋0⦌} (e : Edge x y) :
    (e.map ((fixedPoints F).ι ≫ parameter (𝟙 C) F)).IsEquivalence ↔ e.IsEquivalence := by
  rw [Edge.map_comp, isEquivalence_map_parameter_iff, Edge.isEquivalence_map_iff_of_isFullyFaithful]

/-- A diagram of coalgebras takes values in the fixed points exactly when its
structure transformation is an equivalence in the functor quasicategory. -/
theorem range_le_iff (a : P ⟶ homotopyEqualizer (𝟙 C) F) :
    Subcomplex.range a ≤ fixedPoints F ↔
      ((ihomEdgeEquiv _ _).symm
        (homotopyEqualizer.homEquiv (𝟙 C) F P a).homotopy).IsEquivalence := by
  rw [fixedPoints, ← Subcomplex.image_le_iff, ← Subcomplex.range_comp,
    ← Edge.isEquivalence_mk'_edge_iff, ihomEdgeEquiv_symm_apply_edge,
    homEquiv_apply_homotopy_h, ← ihomSwapEquiv_apply, ← range_ihomSwapEquiv_le_isom_iff,
    ← ihomSwapEquiv_symm, Equiv.symm_apply_apply]

/-- Diagrams in the fixed points correspond to families of coalgebras with invertible
structure transformation. The equivalence is natural in the parameter simplicial set. -/
noncomputable def homEquiv (P : SSet.{u}) :
    (P ⟶ fixedPoints F) ≃
      {a : Family (𝟙 C) F P // ((ihomEdgeEquiv _ _).symm a.homotopy).IsEquivalence} :=
  (Subfunctor.homEquiv P _).trans <|
    (homotopyEqualizer.homEquiv (𝟙 C) F P).subtypeEquiv (range_le_iff F)

@[simp]
lemma homEquiv_apply_val (a : P ⟶ fixedPoints F) :
    (homEquiv F P a).val =
      homotopyEqualizer.homEquiv (𝟙 C) F P (a ≫ (fixedPoints F).ι) :=
  congrArg (homotopyEqualizer.homEquiv (𝟙 C) F P) (Subfunctor.homEquiv_apply_coe a)

/-- Precomposition restricts both the diagram and its invertible structure transformation. -/
lemma homEquiv_comp {P' : SSet.{u}} (i : P' ⟶ P) (a : P ⟶ fixedPoints F) :
    (homEquiv F P' (i ≫ a)).val = (homEquiv F P a).val.precomp i := by
  rw [homEquiv_apply_val, Category.assoc, homotopyEqualizer.homEquiv_comp, homEquiv_apply_val]

end fixedPoints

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

/-- The shift preserves fixed points since postcomposition preserves equivalences. -/
lemma fixedPoints_le_preimage_coalgebraShift :
    fixedPoints F ≤ (fixedPoints F).preimage (coalgebraShift F) := by
  rw [fixedPoints, ← Subcomplex.preimage_comp, coalgebraShift_path,
    ← Subcomplex.image_le_iff, Subcomplex.image_eq_range, range_le_isom_iff]
  intro x
  have h := (mem_isom_obj_zero_iff _).1
    (show (path (𝟙 C) F).app _ x.val ∈ (isom C).obj _ from x.property)
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, ihomObj₀Equiv_ihom_map_app]
  exact (Edge.isEquivalence_mk'_edge_iff _).2 (h.map F)

/-- The shifted endofunctor restricted to fixed points. -/
noncomputable def fixedPoints.shift : (fixedPoints F : SSet) ⟶ fixedPoints F :=
  Subcomplex.lift ((fixedPoints F).ι ≫ coalgebraShift F)
    (by rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff]
        exact fixedPoints_le_preimage_coalgebraShift F)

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
transformation is its structure map. The two triangles of the coherence square can be taken
to be two copies of the same composition triangle in the functor quasicategory. -/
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
    rw [homEquiv_comp, e, coalgebraShift, homEquiv_map]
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
  rw [fixedPoints.range_le_iff]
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
    conv => rhs; rw [eq_fullEnhancedSubcategory]
    rw [range_cylinder_le_fullEnhancedSubcategory_iff, ← eq_fullEnhancedSubcategory,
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
