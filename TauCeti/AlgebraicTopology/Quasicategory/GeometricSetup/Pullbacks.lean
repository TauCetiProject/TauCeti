/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Cones
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Morphism
import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Square

/-!
# Pullbacks in the wide subcategory of a geometric setup

An ambient pullback of two admissible edges has admissible projections, so its whole
square lifts. Reflection of limits makes it a pullback in the wide subcategory.
Comparison of limit cones then proves preservation of all pullbacks by the inclusion.
-/

public section

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace SSet.IsGeometricSetup

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} (hE : IsGeometricSetup C E)

include hE

/-- A pullback square with both edges of its cospan admissible lies in the wide
subcategory. -/
lemma range_le_of_isPullbackSquare {s : Δ[1] ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    (hf : (square.edgeFst s 1).edge ∈ E) (hg : (square.edgeSnd s 1).edge ∈ E) :
    Subcomplex.range s ≤ wideSubcategory C E := by
  rw [prodStdSimplex₁.range_le_iff]
  simp only [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
    hE.mem_wideSubcategory_two_iff, ← square.edgeFst_zero_edge_eq_δ,
    ← square.edgeSnd_one_edge_eq_δ, ← square.edgeSnd_zero_edge_eq_δ,
    ← square.edgeFst_one_edge_eq_δ]
  exact ⟨⟨hE.edgeSnd_mem_of_isPullbackSquare hs hg, hf⟩, hE.mem_of_isPullbackSquare hs hf, hg⟩

/-- A cospan in the wide subcategory admits a square in that subcategory whose image
is a pullback square. -/
theorem exists_pullback_map_ι (q : (Λ[2, 2] : SSet.{u}) ⟶ (wideSubcategory C E : SSet)) :
    ∃ s : Δ[1] ⊗ Δ[1] ⟶ (wideSubcategory C E : SSet), square.cospan s = q ∧
      IsPullbackSquare (s ≫ (wideSubcategory C E).ι) := by
  have H (e : Δ[1] ⟶ Λ[2, 2]) : yonedaEquiv (e ≫ q ≫ (wideSubcategory C E).ι) ∈ E := by
    rw [← Category.assoc, yonedaEquiv_comp]
    exact (hE.mem_wideSubcategory_one_iff _).mp (yonedaEquiv (e ≫ q)).property
  obtain ⟨s, hq, hs⟩ := hE.exists_isPullbackSquare _ (H horn₂₂.ι₁₂)
  have hr : Subcomplex.range s ≤ wideSubcategory C E := by
    apply hE.range_le_of_isPullbackSquare hs
    · rw [square.edgeFst_edge, ← square.ι_zero_comp_cospan, hq]
      exact H _
    · rw [square.edgeSnd_edge, ← square.ι_one_comp_cospan, hq]
      exact H _
  refine ⟨Subcomplex.lift s hr, ?_, by rwa [Subcomplex.lift_ι]⟩
  apply (cancel_mono (wideSubcategory C E).ι).mp
  rw [square.cospan_def, Category.assoc, Category.assoc, Subcomplex.lift_ι,
    ← square.cospan_def, hq]

variable [Quasicategory C]

/-- The inclusion reflects pullback squares. -/
lemma isPullbackSquare_of_map_ι {s : Δ[1] ⊗ Δ[1] ⟶ (wideSubcategory C E : SSet)}
    (hs : IsPullbackSquare (s ≫ (wideSubcategory C E).ι)) : IsPullbackSquare s := by
  rw [isPullbackSquare_comp_iff_isLimit] at hs
  have : (Λ[2, 2] : SSet.{u}).Nonempty := nonempty_of_hom horn₂₂.ι₁₂
  exact (isPullbackSquare_iff _).2 (hE.isLimit_of_map _ hs)

/-- With all its edges admissible, the wide subcategory is a geometric setup. -/
theorem isGeometricSetup_wideSubcategory :
    IsGeometricSetup (wideSubcategory C E : SSet) Set.univ := by
  apply isGeometricSetup_univ_iff.mpr
  intro q
  obtain ⟨s, h, hs⟩ := hE.exists_pullback_map_ι q
  exact ⟨s, h, hE.isPullbackSquare_of_map_ι hs⟩

/-- The inclusion preserves and reflects pullback squares. -/
theorem isPullbackSquare_map_ι_iff (s : Δ[1] ⊗ Δ[1] ⟶ (wideSubcategory C E : SSet)) :
    IsPullbackSquare (s ≫ (wideSubcategory C E).ι) ↔ IsPullbackSquare s := by
  refine ⟨hE.isPullbackSquare_of_map_ι, fun hs ↦ ?_⟩
  obtain ⟨t, ht, h⟩ := hE.exists_pullback_map_ι (square.cospan s)
  let c := slice.objEquiv.symm ⟨square.coneIso.hom ≫ t, (square.cospan_def t).symm.trans ht⟩
  have hc : slice.IsLimit (square.cospan s) c :=
    (isPullbackSquare_iff_isLimit ht).1 (hE.isPullbackSquare_of_map_ι h)
  let f := slice.map (p := square.cospan s) (𝟙 _) (wideSubcategory C E).ι (Category.id_comp _)
  have hc' : slice.IsLimit (square.cospan s ≫ (wideSubcategory C E).ι) (f.app _ c) := by
    rw [isPullbackSquare_comp_iff_isLimit] at h
    apply h.of_val_eq
    unfold f c
    rw [slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, square.objEquiv_cone,
      Equiv.apply_symm_apply]
  obtain ⟨e⟩ := hc.nonempty_edge (square.cone s)
  rw [isPullbackSquare_comp_iff_isLimit]
  exact (hc'.isLimit_iff_isEquivalence_map_π (e.map f)).2
    ((((isPullbackSquare_iff s).1 hs).isEquivalence hc e).map f |>.map _)

/-- The inclusion of the full setup on admissible morphisms is a morphism of setups. -/
lemma isGeometricSetupHom_ι :
    IsGeometricSetupHom Set.univ E (wideSubcategory C E).ι where
  mapsTo _ _ := (hE.mem_wideSubcategory_one_iff _).mp (Subtype.property _)
  isPullbackSquare hs _ := (hE.isPullbackSquare_map_ι_iff _).mpr hs

end SSet.IsGeometricSetup

namespace SSet.IsGeometricSetupHom

/-- A morphism of geometric setups preserves pullbacks on their wide subcategories. -/
lemma wideSubcategory_map {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {E : Set (C _⦋1⦌)} {F : Set (D _⦋1⦌)} {f : C ⟶ D}
    (hf : IsGeometricSetupHom E F f) (hE : IsGeometricSetup C E) (hF : IsGeometricSetup D F) :
    IsGeometricSetupHom Set.univ Set.univ (wideSubcategory.map f hf.mapsTo) := by
  apply (isGeometricSetupHom_univ_iff _).mpr
  intro s hs
  apply hF.isPullbackSquare_of_map_ι
  rw [Category.assoc, wideSubcategory.map_ι]
  exact (hE.isGeometricSetupHom_ι.comp hf).isPullbackSquare hs (Set.mem_univ _)

end SSet.IsGeometricSetupHom
