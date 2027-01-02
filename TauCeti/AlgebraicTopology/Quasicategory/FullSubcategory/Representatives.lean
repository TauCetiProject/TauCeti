/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Discrete

/-!
# Full subcategories meeting every equivalence class

A family of equivalences out of the values of a diagram extends to a natural
equivalence by lifting the family from the discrete simplicial set of vertices.
Applied to the identity, this constructs a quasi-inverse for a full subcategory
inclusion whenever the subcategory contains a representative of each object.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

universe u

namespace SSet

variable {K C : SSet.{u}} [C.Quasicategory]

private lemma mono_vertices (K : SSet.{u}) :
    Mono ((constHomEquiv (X := K) (K _⦋0⦌)).symm id) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y h
  have ht := congrArg (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op) h
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at ht
  exact (constHomEquiv_symm_app_zero _ (X := K) id x).symm.trans
    (ht.trans (constHomEquiv_symm_app_zero _ (X := K) id y))

/-- A map to a quasicategory can be replaced up to natural equivalence by a map
taking prescribed, equivalent values on every vertex. -/
theorem exists_isEquivalence_of_vertices (f : K ⟶ C) (v : K _⦋0⦌ → C _⦋0⦌)
    (h : ∀ k, ∃ e : Edge (f.app _ k) (v k), e.IsEquivalence) :
    ∃ g : K ⟶ C, (∀ k, g.app _ k = v k) ∧
      ∃ e : Edge ((ihomObj₀Equiv K C).symm f) ((ihomObj₀Equiv K C).symm g),
        e.IsEquivalence := by
  choose e he using h
  let i := (constHomEquiv (X := K) (K _⦋0⦌)).symm id
  let a := fun k ↦ (ihomObj₀Equiv Δ[1] C).symm (yonedaEquiv.symm (e k).edge)
  let t := (constHomEquiv (X := (ihom Δ[1]).obj C) (K _⦋0⦌)).symm a
  have ht : Subcomplex.range t ≤ isom C := by
    rw [range_le_isom_iff]
    intro k
    have h₁ : stdSimplex.edge 1 0 1 (Fin.zero_le _) = yonedaEquiv (𝟙 Δ[1]) := by
      ext j
      fin_cases j <;> rfl
    rw [show t.app _ k = a k from constHomEquiv_symm_app_zero _ _ _]
    unfold a
    rw [Equiv.apply_symm_apply, h₁, ← yonedaEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply, Edge.isEquivalence_mk'_edge_iff]
    exact he k
  have hi (k : K _⦋0⦌) : i.app _ k = k := constHomEquiv_symm_app_zero _ (X := K) id k
  have htk (k : K _⦋0⦌) : t.app _ k = a k := constHomEquiv_symm_app_zero _ _ k
  have := mono_vertices K
  have := isom.rlp_evalAt (C := C) 0 i (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq (Subcomplex.lift t ht) i
      ((isom C).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) C) f := ⟨by
    rw [← Category.assoc, Subcomplex.lift_ι]
    apply (constHomEquiv _).injective
    funext k
    simp only [constHomEquiv_apply, NatTrans.comp_app_apply, hi, htk, a,
      evalAt_app_ihomObj₀Equiv_symm,
      Edge.yonedaEquiv_symm_edge_app_zero]⟩
  let H := (ihomSwapEquiv K Δ[1] C).symm (sq.lift ≫ (isom C).ι)
  let g := sq.lift ≫ (isom C).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) C
  have hg : i ≫ g = t ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) C := by
    unfold g
    rw [← Category.assoc, sq.fac_left, ← Category.assoc, Subcomplex.lift_ι]
  have hH (j : Fin 2) : ihomObj₀Equiv K C (H.app _ (stdSimplex.obj₀Equiv.symm j)) =
      sq.lift ≫ (isom C).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm j) C := by
    rw [← ihomSwapEquiv_evalAt]
    unfold H
    rw [Equiv.apply_symm_apply, Category.assoc]
  refine ⟨g, fun k ↦ ?_, (Edge.mk' (yonedaEquiv H)).ofEq ?_ ?_, ?_⟩
  · have hk := congrFun (congrArg (constHomEquiv _) hg) k
    simpa only [constHomEquiv_apply, NatTrans.comp_app_apply, hi, htk, a,
      evalAt_app_ihomObj₀Equiv_symm,
      Edge.yonedaEquiv_symm_edge_app_one] using hk
  · rw [← (Edge.mk' (yonedaEquiv H)).yonedaEquiv_symm_edge_app_zero, Edge.mk'_edge,
      Equiv.symm_apply_apply]
    exact (Equiv.eq_symm_apply _).2 ((hH 0).trans sq.fac_right)
  · rw [← (Edge.mk' (yonedaEquiv H)).yonedaEquiv_symm_edge_app_one, Edge.mk'_edge,
      Equiv.symm_apply_apply]
    exact (Equiv.eq_symm_apply _).2 (hH 1)
  · rw [Edge.isEquivalence_ofEq_iff, ← range_ihomSwapEquiv_le_isom_iff]
    unfold H
    rw [Equiv.apply_symm_apply]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le

namespace QCat

/-- The inclusion of a full subquasicategory meeting every equivalence class is a
categorical equivalence. No closure of the predicate under equivalence is required. -/
theorem isCategoricalEquivalence_fullEnhancedSubcategory_ι (P : C _⦋0⦌ → Prop)
    (h : ∀ x : C _⦋0⦌, ∃ y, P y ∧ ∃ e : Edge x y, e.IsEquivalence) :
    IsCategoricalEquivalence (X := ⟨C.fullEnhancedSubcategory P, inferInstance⟩)
      (Y := ⟨C, inferInstance⟩) (ObjectProperty.homMk (C.fullEnhancedSubcategory P).ι) := by
  choose v hv he using h
  obtain ⟨g, hg, α, hα⟩ := exists_isEquivalence_of_vertices (𝟙 C) v he
  have hP : Subcomplex.range g ≤ C.fullEnhancedSubcategory P :=
    (range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦ (hg x).symm ▸ hv x
  let A : QCat.{u} := ⟨C.fullEnhancedSubcategory P, inferInstance⟩
  let B : QCat.{u} := ⟨C, inferInstance⟩
  let i : A ⟶ B := ObjectProperty.homMk (C.fullEnhancedSubcategory P).ι
  let r : B ⟶ A := ObjectProperty.homMk (Subcomplex.lift g hP)
  have hir : r ≫ i = ObjectProperty.homMk g := by
    ext1
    exact Subcomplex.lift_ι g hP
  obtain ⟨η⟩ : Nonempty (𝟙 B ≅ r ≫ i) := by
    rw [hir]
    exact nonempty_iso_of_isEquivalence (α := α) hα
  have h₀ : 𝟙 A ≫ i = i ≫ 𝟙 B := by ext1; rfl
  have h₁ : (i ≫ r) ≫ i = i ≫ r ≫ i := by ext1; rfl
  obtain ⟨ε⟩ := nonempty_iso_of_comp_fullEnhancedSubcategory_ι
    (eqToIso h₀ ≪≫ Bicategory.whiskerLeftIso i η ≪≫ eqToIso h₁.symm)
  exact (isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit ε η.symm, rfl⟩

end QCat

end SSet
