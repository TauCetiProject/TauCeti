/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.Quotient
public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Essential
import TauCeti.MeasureTheory.Function.Lp.SMulMeasure

/-!
# Positive twists of the compact-finite square-integrability test

For subgroups `Z` and `K` and a supplied measure on the quotient by `Z`, we
test whether a continuous positive twist is unitary and restricts to a unitary
character on `Z`. The absolute values of its coefficients for pairs of `K`-finite
vectors descend to the quotient and must be square-integrable there. Twists
preserve the set of `K`-finite vectors. For real reductive groups the usual
choices are the connected split centre, a maximal compact subgroup and Haar
measure on the quotient.

The definition, reduction to arbitrary twisting characters, twist invariance and
unitary case follow the corresponding arguments for `IsEssentiallySquareIntegrableMod`
in `TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Essential`.
Both tests use the same positive characters. At the trivial subgroup `K` every
vector is `K`-finite, so the two tests agree.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, Proc. Sympos. Pure
  Math. 55, Part 2 (1994), 393–410, §§1–2, pp. 395–401, on twists and the classification
  of tempered representations.
* K. Buzzard, *Representations of real reductive groups*, §§8–9, on the coefficient
  tests for square-integrability and temperedness before passage to the quotient.
-/

public noncomputable section

namespace ContRepresentation

open MeasureTheory

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] (π : ContRepresentation 𝕜 G V) (Z K : Subgroup G)
  [MeasurableSpace (G ⧸ Z)] (μ : Measure (G ⧸ Z))

/-- Some twist of `π` by a continuous positive character is unitary and restricts to
a unitary character on `Z`. The absolute values of its matrix coefficients of
`K`-finite vectors are square-integrable on `G ⧸ Z` for `μ`. This test makes
sense for arbitrary subgroups `Z` and `K`. -/
def IsEssentiallySquareIntegrableModOnKFinite : Prop :=
  ∃ δ : G →* ℝˣ, Continuous δ ∧ (∀ g, 0 < (δ g : ℝ)) ∧
    let σ := charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ) π
    σ.IsUnitary ∧ ∃ χ : σ.HasUnitaryCentralCharacter Z, σ.HasLpKFiniteMatrixCoefficientsMod χ K μ 2

theorem isEssentiallySquareIntegrableModOnKFinite_iff :
    π.IsEssentiallySquareIntegrableModOnKFinite Z K μ ↔
      ∃ δ : G →* ℝˣ, Continuous δ ∧ (∀ g, 0 < (δ g : ℝ)) ∧
        let σ := charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ) π
        σ.IsUnitary ∧ ∃ χ : σ.HasUnitaryCentralCharacter Z,
          σ.HasLpKFiniteMatrixCoefficientsMod χ K μ 2 :=
  Iff.rfl

variable {π Z K μ}

open scoped NNReal in
/-- Multiplying the quotient measure by a positive scalar preserves and reflects the
compact-finite twist test. -/
@[simp]
theorem isEssentiallySquareIntegrableModOnKFinite_smul_measure_nnreal_iff {c : ℝ≥0} (hc : c ≠ 0) :
    π.IsEssentiallySquareIntegrableModOnKFinite Z K (c • μ) ↔
      π.IsEssentiallySquareIntegrableModOnKFinite Z K μ := by
  simp only [isEssentiallySquareIntegrableModOnKFinite_iff, hasLpKFiniteMatrixCoefficientsMod_iff,
    memLp_smul_measure_nnreal_iff hc]

/-- The compact-finite test holds exactly when twisting by some continuous character
produces a unitary action with a unitary character on `Z` and square-integrable `K`-finite
coefficients modulo `Z`. The twisting character need not have positive real values. -/
theorem isEssentiallySquareIntegrableModOnKFinite_iff_exists_charTwist :
    π.IsEssentiallySquareIntegrableModOnKFinite Z K μ ↔
      ∃ χ : G →* 𝕜ˣ, Continuous χ ∧ (charTwist χ π).IsUnitary ∧
        ∃ ψ : (charTwist χ π).HasUnitaryCentralCharacter Z,
          (charTwist χ π).HasLpKFiniteMatrixCoefficientsMod ψ K μ 2 := by
  refine exists_pos_charTwist_iff (fun σ ↦ ∃ ψ : σ.HasUnitaryCentralCharacter Z,
    σ.HasLpKFiniteMatrixCoefficientsMod ψ K μ 2) ?_
  rintro σ u hn ⟨ψ, h⟩
  exact ⟨ψ.charTwist hn, (hasLpKFiniteMatrixCoefficientsMod_charTwist_iff hn 2).mpr h⟩

/-- Twisting by any continuous character preserves and reflects the compact-finite test. -/
@[simp]
theorem isEssentiallySquareIntegrableModOnKFinite_charTwist_iff {χ : G →* 𝕜ˣ} (hχ : Continuous χ) :
    (charTwist χ π).IsEssentiallySquareIntegrableModOnKFinite Z K μ ↔
      π.IsEssentiallySquareIntegrableModOnKFinite Z K μ := by
  simp only [isEssentiallySquareIntegrableModOnKFinite_iff_exists_charTwist]
  exact π.exists_charTwist_charTwist_iff (fun σ ↦ σ.IsUnitary ∧
    ∃ ψ : σ.HasUnitaryCentralCharacter Z, σ.HasLpKFiniteMatrixCoefficientsMod ψ K μ 2) hχ

/-- A unitary representation with square-integrable `K`-finite coefficients modulo
`Z` satisfies the compact-finite twist test. -/
theorem HasLpKFiniteMatrixCoefficientsMod.isEssentiallySquareIntegrableModOnKFinite
    {χ : π.HasUnitaryCentralCharacter Z}
    (h : π.HasLpKFiniteMatrixCoefficientsMod χ K μ 2) (hπ : π.IsUnitary) :
    π.IsEssentiallySquareIntegrableModOnKFinite Z K μ := by
  refine isEssentiallySquareIntegrableModOnKFinite_iff_exists_charTwist.mpr
    ⟨1, continuous_const, ?_⟩
  rw [charTwist_one]
  exact ⟨hπ, χ, h⟩

/-- For a unitary representation the compact-finite twist test is equivalent to
`Z` acting through a unitary character and the original `K`-finite coefficients being
square-integrable modulo `Z`. -/
theorem IsUnitary.isEssentiallySquareIntegrableModOnKFinite_iff (hπ : π.IsUnitary) :
    π.IsEssentiallySquareIntegrableModOnKFinite Z K μ ↔
      ∃ χ : π.HasUnitaryCentralCharacter Z, π.HasLpKFiniteMatrixCoefficientsMod χ K μ 2 := by
  constructor
  · rintro ⟨δ, -, hδ, hu, h⟩
    rwa [hπ.charTwist_eq_self_of_pos hδ hu] at h
  · rintro ⟨χ, h⟩
    exact h.isEssentiallySquareIntegrableModOnKFinite hπ

/-- The compact-finite test is invariant under isometric equivalence of realizations. -/
theorem Equiv.isEssentiallySquareIntegrableModOnKFinite_iff_of_norm_map
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    {σ : ContRepresentation 𝕜 G W} (e : π.Equiv σ) (he : ∀ v, ‖e v‖ = ‖v‖) :
    π.IsEssentiallySquareIntegrableModOnKFinite Z K μ ↔
      σ.IsEssentiallySquareIntegrableModOnKFinite Z K μ := by
  simp only [isEssentiallySquareIntegrableModOnKFinite_iff_exists_charTwist]
  refine exists_congr fun χ ↦ and_congr_right fun _ ↦ ?_
  let t := e.charTwist χ
  have ht (v : V) : ‖t v‖ = ‖v‖ := by simpa [t] using he v
  refine and_congr (t.isUnitary_iff_of_norm_map ht) ⟨?_, ?_⟩
  · rintro ⟨ψ, h⟩
    refine ⟨ψ.of_surjective t.toContIntertwiningMap (by
      rw [Equiv.coe_toContIntertwiningMap]
      exact EquivLike.surjective t), ?_⟩
    exact (t.hasLpKFiniteMatrixCoefficientsMod_iff_of_norm_map ht 2).mp h
  · rintro ⟨ψ, h⟩
    refine ⟨ψ.of_surjective t.symm.toContIntertwiningMap (by
      rw [Equiv.coe_toContIntertwiningMap]
      exact EquivLike.surjective t.symm), ?_⟩
    exact (t.hasLpKFiniteMatrixCoefficientsMod_iff_of_norm_map ht 2).mpr h

/-- A representation satisfying the compact-finite test has a continuous positive
twist that is unitary and tempered modulo `Z` relative to `K` and `μ`. -/
theorem IsEssentiallySquareIntegrableModOnKFinite.exists_charTwist_isTempered
    (h : π.IsEssentiallySquareIntegrableModOnKFinite Z K μ) :
    ∃ δ : G →* ℝˣ, Continuous δ ∧ (∀ g, 0 < (δ g : ℝ)) ∧
      let σ := charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ) π
      σ.IsUnitary ∧ ∃ χ : σ.HasUnitaryCentralCharacter Z, σ.IsTempered χ K μ := by
  obtain ⟨δ, hd, hp, hu, χ, hs⟩ := h
  exact ⟨δ, hd, hp, hu, χ, hs.isTempered hu⟩

/-- Passing to a larger subgroup decreases the set of vectors to be tested. -/
theorem IsEssentiallySquareIntegrableModOnKFinite.mono {L : Subgroup G}
    (h : π.IsEssentiallySquareIntegrableModOnKFinite Z K μ) (hKL : K ≤ L) :
    π.IsEssentiallySquareIntegrableModOnKFinite Z L μ := by
  obtain ⟨δ, hd, hp, hu, χ, hs⟩ := h
  refine ⟨δ, hd, hp, hu, χ, ?_⟩
  rw [hasLpKFiniteMatrixCoefficientsMod_iff] at hs ⊢
  exact fun v w hv hw ↦ hs v w (hv.mono hKL) (hw.mono hKL)

section Comparison

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {Z : Subgroup G}
  {μ : Measure (G ⧸ Z)} {σ : ContRepresentation 𝕜 G V}

/-- An essentially square-integrable representation modulo `Z` satisfies the
compact-finite twist test for every subgroup `K`. -/
theorem IsEssentiallySquareIntegrableMod.isEssentiallySquareIntegrableModOnKFinite
    (h : σ.IsEssentiallySquareIntegrableMod Z μ) (K : Subgroup G) :
    σ.IsEssentiallySquareIntegrableModOnKFinite Z K μ := by
  obtain ⟨δ, hd, hp, hu, hs⟩ := isEssentiallySquareIntegrableMod_iff.mp h
  exact ⟨δ, hd, hp, hu, hs.hasUnitaryCentralCharacter, hs.hasLpKFiniteMatrixCoefficientsMod_two K⟩

/-- At the trivial subgroup the coefficient test runs over every pair of vectors. -/
@[simp]
theorem isEssentiallySquareIntegrableModOnKFinite_bot_iff :
    σ.IsEssentiallySquareIntegrableModOnKFinite Z ⊥ μ ↔ σ.IsEssentiallySquareIntegrableMod Z μ := by
  refine ⟨?_, fun h ↦ h.isEssentiallySquareIntegrableModOnKFinite ⊥⟩
  rintro ⟨δ, hd, hp, hu, χ, hs⟩
  have hfin (τ : ContRepresentation 𝕜 G V) (v : V) : τ.IsKFinite ⊥ v := by
    rw [isKFinite_iff]
    exact FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  rw [hasLpKFiniteMatrixCoefficientsMod_iff] at hs
  exact isEssentiallySquareIntegrableMod_iff.mpr
    ⟨δ, hd, hp, hu, χ, fun v w ↦ hs v w (hfin _ v) (hfin _ w)⟩

end Comparison

end ContRepresentation
