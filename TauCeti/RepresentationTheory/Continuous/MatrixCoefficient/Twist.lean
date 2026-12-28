/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.Quotient
public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Essential

/-!
# Positive twists of the compact-finite square-integrability test

For a real group the subgroup `Z` is the connected split centre and the measure
is Haar on the quotient. We ask whether twisting by a continuous positive
character can make the realization unitary and give square-integrable
coefficients of compact-finite vectors. The compact-finite vectors are the
same before and after twisting. The all-vector condition
`IsEssentiallySquareIntegrableMod` implies this test for every subgroup `K`.
-/

public noncomputable section

namespace ContRepresentation

open MeasureTheory

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] (π : ContRepresentation 𝕜 G V) (Z K : Subgroup G)
  [MeasurableSpace (G ⧸ Z)] (μ : Measure (G ⧸ Z))

/-- A continuous positive twist makes the representation unitary and its
compact-finite coefficients square-integrable modulo the given subgroup. -/
def HasSquareIntegrableTwist : Prop :=
  ∃ δ : G →ₜ* Units.posSubgroup ℝ,
    let σ := charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp
      ((Units.posSubgroup ℝ).subtype.comp δ.toMonoidHom)) π
    σ.IsUnitary ∧ ∃ χ : σ.HasUnitaryCentralCharacter Z, σ.HasLpKFiniteMatrixCoefficientsMod χ K μ 2

theorem hasSquareIntegrableTwist_iff :
    π.HasSquareIntegrableTwist Z K μ ↔
      ∃ δ : G →ₜ* Units.posSubgroup ℝ,
        let σ := charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp
          ((Units.posSubgroup ℝ).subtype.comp δ.toMonoidHom)) π
        σ.IsUnitary ∧ ∃ χ : σ.HasUnitaryCentralCharacter Z,
          σ.HasLpKFiniteMatrixCoefficientsMod χ K μ 2 :=
  Iff.rfl

variable {π Z K μ}

/-- A unitary realization with square-integrable compact-finite coefficients
can use the trivial twist. -/
theorem HasLpKFiniteMatrixCoefficientsMod.hasSquareIntegrableTwist
    {χ : π.HasUnitaryCentralCharacter Z}
    (h : π.HasLpKFiniteMatrixCoefficientsMod χ K μ 2) (hπ : π.IsUnitary) :
    π.HasSquareIntegrableTwist Z K μ := by
  refine ⟨1, ?_⟩
  have hδ : (Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp
      ((Units.posSubgroup ℝ).subtype.comp (1 : G →ₜ* Units.posSubgroup ℝ).toMonoidHom) = 1 := by
    ext
    simp
  rw [hδ, charTwist_one]
  exact ⟨hπ, χ, h⟩

/-- The same positive twist suffices for all exponents strictly above two. -/
theorem HasSquareIntegrableTwist.exists_tempered (h : π.HasSquareIntegrableTwist Z K μ) :
    ∃ δ : G →ₜ* Units.posSubgroup ℝ,
      let σ := charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp
        ((Units.posSubgroup ℝ).subtype.comp δ.toMonoidHom)) π
      σ.IsUnitary ∧ ∃ χ : σ.HasUnitaryCentralCharacter Z, σ.IsTempered χ K μ := by
  obtain ⟨δ, hu, χ, hs⟩ := h
  exact ⟨δ, hu, χ, hs.isTempered hu⟩

section Comparison

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {Z : Subgroup G}
  {μ : Measure (G ⧸ Z)} {σ : ContRepresentation 𝕜 G V}

/-- The positive twist for all vectors also works for the compact-finite test. -/
theorem IsEssentiallySquareIntegrableMod.hasSquareIntegrableTwist
    (h : σ.IsEssentiallySquareIntegrableMod Z μ) (K : Subgroup G) :
    σ.HasSquareIntegrableTwist Z K μ := by
  obtain ⟨δ, hd, hp, hu, hs⟩ := isEssentiallySquareIntegrableMod_iff.mp h
  exact ⟨⟨δ.codRestrict _ fun g ↦ (Units.mem_posSubgroup _).mpr (hp g), hd.subtype_mk _⟩, hu,
    hs.hasUnitaryCentralCharacter, hs.hasLpKFiniteMatrixCoefficientsMod_two K⟩

end Comparison

end ContRepresentation
