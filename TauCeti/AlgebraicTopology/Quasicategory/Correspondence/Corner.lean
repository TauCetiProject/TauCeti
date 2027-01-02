/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.LimitRestriction
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization

/-!
# Computing a limit by an initial cospan

If a cospan includes into the indexing shape by a left anodyne extension,
restriction both computes the limit and permits the choice of any prescribed
pullback square. A geometric setup supplies the limit as soon as the
appropriate leg of this one cospan is admissible.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory

namespace SSet.slice
open SSet.modelCategoryQuillen

variable {C A : SSet.{u}} [Quasicategory C] {p : A ⟶ C}
  {j : (Λ[2, 2] : SSet.{u}) ⟶ A}

/-- A limit can be tested on a left anodyne cospan. -/
theorem isLimit_iff_isPullbackSquare (hj : leftAnodyneExtensions j)
    (c : (slice p) _⦋0⦌) (s : Δ[1] ⊗ Δ[1] ⟶ C)
    (h : join.map (𝟙 Δ[0]) j ≫ (objEquiv c).val = square.coneIso.hom ≫ s) :
    IsLimit p c ↔ IsPullbackSquare s := by
  have : Mono j := anodyneExtensions_le_monomorphisms _
    (leftAnodyneExtensions_le_anodyneExtensions _ hj)
  have e : square.cospan s = j ≫ p := by
    rw [square.cospan_def, ← h, join.inr_map_assoc, (objEquiv c).property]
  rw [SSet.isPullbackSquare_iff_isLimit e, isLimit_iff_of_rlp_map j (q := j ≫ p)
    (by simp) (rlp_map_of_leftAnodyneExtensions p hj)]
  apply iff_of_eq
  apply congrArg (IsLimit _)
  refine objEquiv.injective (Subtype.ext ?_)
  rw [objEquiv_map_app_coe, Equiv.apply_symm_apply, Category.comp_id, h]

/-- An arbitrary chosen pullback extends to a limit of the larger diagram
without changing any of the square. -/
theorem exists_isLimit_of_isPullbackSquare (hj : leftAnodyneExtensions j)
    {s : Δ[1] ⊗ Δ[1] ⟶ C} (e : square.cospan s = j ≫ p) (hs : IsPullbackSquare s) :
    ∃ c : (slice p) _⦋0⦌, IsLimit p c ∧
      join.map (𝟙 Δ[0]) j ≫ (objEquiv c).val = square.coneIso.hom ≫ s := by
  let d : (slice (j ≫ p)) _⦋0⦌ :=
    objEquiv.symm ⟨square.coneIso.hom ≫ s, (square.cospan_def s).symm.trans e⟩
  obtain ⟨c, hc⟩ := app_surjective_of_rlp_monomorphisms (rlp_map_of_leftAnodyneExtensions p hj)
    _ d
  have h : join.map (𝟙 Δ[0]) j ≫ (objEquiv c).val = square.coneIso.hom ≫ s := by
    have he := congrArg (fun x ↦ (objEquiv x).val) hc
    dsimp only [d] at he
    rw [objEquiv_map_app_coe, Equiv.apply_symm_apply, Category.comp_id] at he
    exact he
  exact ⟨c, (isLimit_iff_isPullbackSquare hj c s h).mpr hs, h⟩

/-- A limit whose initial cospan has admissible horizontal leg exists. -/
theorem exists_isLimit_of_initialCospan {E : Set (C _⦋1⦌)}
    (hE : IsGeometricSetup C E) (hj : leftAnodyneExtensions j)
    (h : yonedaEquiv (horn₂₂.ι₁₂ ≫ j ≫ p) ∈ E) :
    ∃ c : (slice p) _⦋0⦌, IsLimit p c := by
  obtain ⟨s, he, hs⟩ := hE.exists_isPullbackSquare (j ≫ p) h
  obtain ⟨c, hc, -⟩ := exists_isLimit_of_isPullbackSquare hj he hs
  exact ⟨c, hc⟩

end SSet.slice
