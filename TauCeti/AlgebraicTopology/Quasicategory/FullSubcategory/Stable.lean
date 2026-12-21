/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
public import TauCeti.AlgebraicTopology.Quasicategory.Stable

/-!
# Stable full subcategories

A full subcategory containing a zero vertex of a stable quasicategory and closed under ambient
pullbacks and pushouts is stable. Its pullback and pushout squares are precisely the ambient
pullback and pushout squares on diagrams in the full subcategory. It suffices that each cospan
and span admits one ambient limit or colimit with apex in the subcategory. For
equivalence-invariant predicates this condition is equivalent to closure under all ambient choices.

## References

* J. Lurie, *Higher Algebra*, Proposition 1.1.3.4.
-/

public section

open CategoryTheory Simplicial
open scoped MonoidalCategory

universe u

namespace SSet

variable {C : SSet.{u}} (P : C _⦋0⦌ → Prop)

namespace fullEnhancedSubcategory

/-- If an ambient pullback of the cospan of a square lies in the full subcategory, the square
is a pullback precisely when its image in the ambient quasicategory is a pullback. -/
theorem isPullbackSquare_comp_ι_iff [C.Quasicategory]
    (σ : Δ[1] ⊗ Δ[1] ⟶ (C.fullEnhancedSubcategory P : SSet))
    (h : ∃ c, slice.IsLimit (square.cospan σ ≫ (C.fullEnhancedSubcategory P).ι) c ∧
      P ((slice.π (square.cospan σ ≫ (C.fullEnhancedSubcategory P).ι)).app _ c)) :
    IsPullbackSquare (σ ≫ (C.fullEnhancedSubcategory P).ι) ↔ IsPullbackSquare σ := by
  obtain ⟨c, hc, hP⟩ := h
  have hb : square.cospan (σ ≫ (C.fullEnhancedSubcategory P).ι) =
      square.cospan σ ≫ (C.fullEnhancedSubcategory P).ι := by
    simp [square.cospan_def]
  rw [isPullbackSquare_iff_isLimit hb, isPullbackSquare_iff σ]
  have he : slice.objEquiv.symm ⟨square.coneIso.hom ≫ σ ≫ (C.fullEnhancedSubcategory P).ι,
      (square.cospan_def _).symm.trans hb⟩ =
      (slice.map (𝟙 _) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app _
        (square.cone σ) := by
    apply slice.objEquiv.injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, slice.objEquiv_map_app_coe, square.objEquiv_cone, join.map_id,
      Category.id_comp, Category.assoc]
  rw [he]
  exact slice.isLimit_map_fullEnhancedSubcategory_ι_iff P _ c hc hP _

/-- If an ambient pushout of the span of a square lies in the full subcategory, the square
is a pushout precisely when its image in the ambient quasicategory is a pushout. -/
theorem isPushoutSquare_comp_ι_iff [C.Quasicategory]
    (σ : Δ[1] ⊗ Δ[1] ⟶ (C.fullEnhancedSubcategory P : SSet))
    (h : ∃ c, coslice.IsColimit (square.span σ ≫ (C.fullEnhancedSubcategory P).ι) c ∧
      P ((coslice.π (square.span σ ≫ (C.fullEnhancedSubcategory P).ι)).app _ c)) :
    IsPushoutSquare (σ ≫ (C.fullEnhancedSubcategory P).ι) ↔ IsPushoutSquare σ := by
  obtain ⟨c, hc, hP⟩ := h
  have hb : square.span (σ ≫ (C.fullEnhancedSubcategory P).ι) =
      square.span σ ≫ (C.fullEnhancedSubcategory P).ι := by
    simp [square.span_def]
  rw [isPushoutSquare_iff_isColimit hb, isPushoutSquare_iff σ]
  have he : coslice.objEquiv.symm
      ⟨square.coconeIso.hom ≫ σ ≫ (C.fullEnhancedSubcategory P).ι,
      (square.span_def _).symm.trans hb⟩ =
      (coslice.map (𝟙 _) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app _
        (square.cocone σ) := by
    apply coslice.objEquiv.injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, coslice.objEquiv_map_app_coe, square.objEquiv_cocone, join.map_id,
      Category.id_comp, Category.assoc]
  rw [he]
  exact coslice.isColimit_map_fullEnhancedSubcategory_ι_iff P _ c hc hP _

/-- A full subcategory of a stable quasicategory is stable if it contains an ambient zero
vertex, an ambient pullback of every cospan in the subcategory, and an ambient pushout of every
span in the subcategory. -/
theorem isStable [C.Quasicategory] [C.IsStable]
    (h₀ : ∃ z, P z ∧ C.IsZeroVertex z)
    (hpull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ (C.fullEnhancedSubcategory P : SSet),
      ∃ c, slice.IsLimit (q ≫ (C.fullEnhancedSubcategory P).ι) c ∧
        P ((slice.π (q ≫ (C.fullEnhancedSubcategory P).ι)).app _ c))
    (hpush : ∀ q : (Λ[2, 0] : SSet.{u}) ⟶ (C.fullEnhancedSubcategory P : SSet),
      ∃ c, coslice.IsColimit (q ≫ (C.fullEnhancedSubcategory P).ι) c ∧
        P ((coslice.π (q ≫ (C.fullEnhancedSubcategory P).ι)).app _ c)) :
    (C.fullEnhancedSubcategory P : SSet).IsStable := by
  obtain ⟨z, hz, hz₀⟩ := h₀
  let z' := (verticesEquiv P).symm ⟨z, hz⟩
  have hz' : (C.fullEnhancedSubcategory P : SSet).IsZeroVertex z' :=
    isZeroVertex_of_app P z' (by simpa [z'] using hz₀)
  apply IsStable.of_exists_isLimit_of_exists_isColimit ((hasZeroVertex_iff).2 ⟨z', hz'⟩)
  · intro q
    obtain ⟨c, hc, hP⟩ := hpull q
    obtain ⟨d, hd, _⟩ := slice.exists_isLimit_map_fullEnhancedSubcategory_ι_eq P q c hc hP
    exact ⟨d, hd⟩
  · intro q
    obtain ⟨c, hc, hP⟩ := hpush q
    obtain ⟨d, hd, _⟩ := coslice.exists_isColimit_map_fullEnhancedSubcategory_ι_eq P q c hc hP
    exact ⟨d, hd⟩
  · intro σ
    rw [← isPullbackSquare_comp_ι_iff P σ (hpull _),
      ← isPushoutSquare_comp_ι_iff P σ (hpush _)]
    exact IsStable.isPullbackSquare_iff_isPushoutSquare _

/-- Closure under ambient pullbacks and pushouts, expressed for every limit cone and colimit
cocone with base diagram in the full subcategory, implies stability if the subcategory contains
an ambient zero vertex. In particular this applies to predicates invariant under equivalences
that are closed under pullbacks and pushouts up to equivalence. -/
theorem isStable_of_closedUnderPullbacks_pushouts [C.Quasicategory] [C.IsStable]
    (h₀ : ∃ z, P z ∧ C.IsZeroVertex z)
    (hpull : ∀ (q : (Λ[2, 2] : SSet.{u}) ⟶ (C.fullEnhancedSubcategory P : SSet)) c,
      slice.IsLimit (q ≫ (C.fullEnhancedSubcategory P).ι) c →
        P ((slice.π (q ≫ (C.fullEnhancedSubcategory P).ι)).app _ c))
    (hpush : ∀ (q : (Λ[2, 0] : SSet.{u}) ⟶ (C.fullEnhancedSubcategory P : SSet)) c,
      coslice.IsColimit (q ≫ (C.fullEnhancedSubcategory P).ι) c →
        P ((coslice.π (q ≫ (C.fullEnhancedSubcategory P).ι)).app _ c)) :
    (C.fullEnhancedSubcategory P : SSet).IsStable := by
  apply isStable P h₀
  · intro q
    obtain ⟨c, hc⟩ := IsStable.exists_isLimit (q ≫ (C.fullEnhancedSubcategory P).ι)
    exact ⟨c, hc, hpull q c hc⟩
  · intro q
    obtain ⟨c, hc⟩ := IsStable.exists_isColimit (q ≫ (C.fullEnhancedSubcategory P).ι)
    exact ⟨c, hc, hpush q c hc⟩

end fullEnhancedSubcategory

end SSet
