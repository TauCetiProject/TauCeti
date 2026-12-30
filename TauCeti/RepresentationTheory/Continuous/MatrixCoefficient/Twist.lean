/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.Quotient
public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Essential
import TauCeti.MeasureTheory.Function.Lp.SMulMeasure
import TauCeti.RepresentationTheory.Continuous.Unitary.UnitarilyEquivalent

/-!
# Positive twists of the compact-finite square-integrability test

For a real group the subgroup `Z` is the connected split centre and the measure
is Haar on the quotient. We ask whether twisting by a continuous positive
character can make the realization unitary, with a unitary character on `Z`
and square-integrable coefficients of compact-finite vectors. The compact-finite
vectors coincide before and after twisting. The all-vector condition
`IsEssentiallySquareIntegrableMod` implies this test for every subgroup `K`.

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
def HasSquareIntegrableKFiniteTwistMod : Prop :=
  ∃ δ : G →ₜ* Units.posSubgroup ℝ,
    let σ := charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp
      ((Units.posSubgroup ℝ).subtype.comp δ.toMonoidHom)) π
    σ.IsUnitary ∧ ∃ χ : σ.HasUnitaryCentralCharacter Z, σ.HasLpKFiniteMatrixCoefficientsMod χ K μ 2

theorem hasSquareIntegrableKFiniteTwistMod_iff :
    π.HasSquareIntegrableKFiniteTwistMod Z K μ ↔
      ∃ δ : G →ₜ* Units.posSubgroup ℝ,
        let σ := charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp
          ((Units.posSubgroup ℝ).subtype.comp δ.toMonoidHom)) π
        σ.IsUnitary ∧ ∃ χ : σ.HasUnitaryCentralCharacter Z,
          σ.HasLpKFiniteMatrixCoefficientsMod χ K μ 2 :=
  Iff.rfl

variable {π Z K μ}

open scoped NNReal in
/-- Multiplying the quotient measure by a positive scalar preserves and reflects the
compact-finite twist test. -/
theorem hasSquareIntegrableKFiniteTwistMod_smul_measure_nnreal_iff {c : ℝ≥0} (hc : c ≠ 0) :
    π.HasSquareIntegrableKFiniteTwistMod Z K (c • μ) ↔
      π.HasSquareIntegrableKFiniteTwistMod Z K μ := by
  simp only [hasSquareIntegrableKFiniteTwistMod_iff, hasLpKFiniteMatrixCoefficientsMod_iff,
    memLp_smul_measure_nnreal_iff hc]

/-- The compact-finite test holds exactly when twisting by some continuous character
produces a unitary action with a unitary character on `Z` and square-integrable `K`-finite
coefficients modulo `Z`. The twisting character need not have positive real values. -/
theorem hasSquareIntegrableKFiniteTwistMod_iff_exists_charTwist :
    π.HasSquareIntegrableKFiniteTwistMod Z K μ ↔
      ∃ χ : G →* 𝕜ˣ, Continuous χ ∧ (charTwist χ π).IsUnitary ∧
        ∃ ψ : (charTwist χ π).HasUnitaryCentralCharacter Z,
          (charTwist χ π).HasLpKFiniteMatrixCoefficientsMod ψ K μ 2 := by
  constructor
  · rintro ⟨δ, hu, ψ, hs⟩
    have hd : Continuous ((Units.posSubgroup ℝ).subtype.comp δ.toMonoidHom) :=
      continuous_subtypeVal.comp δ.continuous
    exact ⟨_, (Units.continuous_map (RCLike.continuous_ofReal (K := 𝕜))).comp hd, hu, ψ, hs⟩
  · rintro ⟨χ, hχ, hu, ψ, hs⟩
    obtain ⟨δ, hd, hp, u, hnorm, htwist⟩ := π.exists_pos_charTwist_eq hχ
    let δ₀ : G →ₜ* Units.posSubgroup ℝ :=
      ⟨δ.codRestrict _ fun g ↦ (Units.mem_posSubgroup _).mpr (hp g), hd.subtype_mk _⟩
    have hδ₀ : (Units.posSubgroup ℝ).subtype.comp δ₀.toMonoidHom = δ :=
      MonoidHom.ext fun _ ↦ rfl
    refine ⟨δ₀, ?_⟩
    rw [hδ₀, htwist]
    exact ⟨hu.charTwist hnorm, ψ.charTwist hnorm,
      (hasLpKFiniteMatrixCoefficientsMod_charTwist_iff hnorm 2).mpr hs⟩

/-- Twisting by any continuous character preserves and reflects the compact-finite test. -/
theorem hasSquareIntegrableKFiniteTwistMod_charTwist_iff {χ : G →* 𝕜ˣ} (hχ : Continuous χ) :
    (charTwist χ π).HasSquareIntegrableKFiniteTwistMod Z K μ ↔
      π.HasSquareIntegrableKFiniteTwistMod Z K μ := by
  simp only [hasSquareIntegrableKFiniteTwistMod_iff_exists_charTwist]
  constructor
  · rintro ⟨ψ, hψ, h⟩
    exact ⟨ψ * χ, hψ.mul hχ, by rwa [← charTwist_charTwist]⟩
  · rintro ⟨ψ, hψ, h⟩
    exact ⟨ψ * χ⁻¹, hψ.mul hχ.inv, by rwa [← charTwist_charTwist, charTwist_inv_charTwist]⟩

/-- A unitary representation with square-integrable `K`-finite coefficients modulo
`Z` satisfies the compact-finite twist test. -/
theorem HasLpKFiniteMatrixCoefficientsMod.hasSquareIntegrableKFiniteTwistMod
    {χ : π.HasUnitaryCentralCharacter Z}
    (h : π.HasLpKFiniteMatrixCoefficientsMod χ K μ 2) (hπ : π.IsUnitary) :
    π.HasSquareIntegrableKFiniteTwistMod Z K μ := by
  refine ⟨1, ?_⟩
  have hδ : (Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp
      ((Units.posSubgroup ℝ).subtype.comp (1 : G →ₜ* Units.posSubgroup ℝ).toMonoidHom) = 1 := by
    ext
    simp
  rw [hδ, charTwist_one]
  exact ⟨hπ, χ, h⟩

/-- For a unitary representation the compact-finite twist test is equivalent to
`Z` acting through a unitary character and the original `K`-finite coefficients being
square-integrable modulo `Z`. -/
theorem IsUnitary.hasSquareIntegrableKFiniteTwistMod_iff (hπ : π.IsUnitary) :
    π.HasSquareIntegrableKFiniteTwistMod Z K μ ↔
      ∃ χ : π.HasUnitaryCentralCharacter Z, π.HasLpKFiniteMatrixCoefficientsMod χ K μ 2 := by
  constructor
  · rintro ⟨δ, hu, h⟩
    let d := (Units.posSubgroup ℝ).subtype.comp δ.toMonoidHom
    let c := Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)
    suffices he : ContRepresentation.charTwist (c.comp d) π = π from
      (congrArg (fun σ : ContRepresentation 𝕜 G V ↦
        ∃ χ : σ.HasUnitaryCentralCharacter Z, σ.HasLpKFiniteMatrixCoefficientsMod χ K μ 2) he).mp h
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact DFunLike.ext _ _ fun _ ↦ ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
    have hd : d = 1 := eq_of_isUnitary_charTwist (π := π)
      (fun g ↦ (Units.mem_posSubgroup _).mp (δ g).property) (fun g ↦ by simp) hu (by
        simpa [charTwist_one] using hπ)
    rw [hd, MonoidHom.comp_one, charTwist_one]
  · rintro ⟨χ, h⟩
    exact h.hasSquareIntegrableKFiniteTwistMod hπ

/-- The compact-finite test is invariant under isometric equivalence of realizations. -/
theorem Equiv.hasSquareIntegrableKFiniteTwistMod_iff_of_norm_map
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    {σ : ContRepresentation 𝕜 G W} (e : π.Equiv σ) (he : ∀ v, ‖e v‖ = ‖v‖) :
    π.HasSquareIntegrableKFiniteTwistMod Z K μ ↔ σ.HasSquareIntegrableKFiniteTwistMod Z K μ := by
  simp only [hasSquareIntegrableKFiniteTwistMod_iff_exists_charTwist]
  refine exists_congr fun χ ↦ and_congr_right fun _ ↦ ?_
  let t := e.charTwist χ
  have ht (v : V) : ‖t v‖ = ‖v‖ := by simpa [t] using he v
  have hu : (ContRepresentation.charTwist χ π).UnitarilyEquivalent
      (ContRepresentation.charTwist χ σ) :=
    unitarilyEquivalent_iff.mpr ⟨⟨t.toContinuousLinearEquiv.toLinearEquiv, ht⟩,
      t.toContIntertwiningMap.isIntertwining⟩
  refine and_congr hu.isUnitary_iff ⟨?_, ?_⟩
  · rintro ⟨ψ, h⟩
    refine ⟨ψ.of_surjective t.toContIntertwiningMap (EquivLike.surjective t), ?_⟩
    exact (t.hasLpKFiniteMatrixCoefficientsMod_iff_of_norm_map ht 2).mp h
  · rintro ⟨ψ, h⟩
    refine ⟨ψ.of_surjective t.symm.toContIntertwiningMap (EquivLike.surjective t.symm), ?_⟩
    exact (t.hasLpKFiniteMatrixCoefficientsMod_iff_of_norm_map ht 2).mpr h

/-- A representation satisfying the compact-finite test has a continuous positive
twist that is unitary and tempered modulo `Z` relative to `K` and `μ`. -/
theorem HasSquareIntegrableKFiniteTwistMod.exists_charTwist_isTempered
    (h : π.HasSquareIntegrableKFiniteTwistMod Z K μ) :
    ∃ δ : G →ₜ* Units.posSubgroup ℝ,
      let σ := charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp
        ((Units.posSubgroup ℝ).subtype.comp δ.toMonoidHom)) π
      σ.IsUnitary ∧ ∃ χ : σ.HasUnitaryCentralCharacter Z, σ.IsTempered χ K μ := by
  obtain ⟨δ, hu, χ, hs⟩ := h
  exact ⟨δ, hu, χ, hs.isTempered hu⟩

section Comparison

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {Z : Subgroup G}
  {μ : Measure (G ⧸ Z)} {σ : ContRepresentation 𝕜 G V}

/-- An essentially square-integrable representation modulo `Z` satisfies the
compact-finite twist test for every subgroup `K`. -/
theorem IsEssentiallySquareIntegrableMod.hasSquareIntegrableKFiniteTwistMod
    (h : σ.IsEssentiallySquareIntegrableMod Z μ) (K : Subgroup G) :
    σ.HasSquareIntegrableKFiniteTwistMod Z K μ := by
  obtain ⟨δ, hd, hp, hu, hs⟩ := isEssentiallySquareIntegrableMod_iff.mp h
  let δ' : G →ₜ* Units.posSubgroup ℝ :=
    ⟨δ.codRestrict _ fun g ↦ (Units.mem_posSubgroup _).mpr (hp g), hd.subtype_mk _⟩
  have hδ' : (Units.posSubgroup ℝ).subtype.comp δ'.toMonoidHom = δ :=
    MonoidHom.ext fun _ ↦ rfl
  refine ⟨δ', ?_⟩
  rw [hδ']
  exact ⟨hu, hs.hasUnitaryCentralCharacter, hs.hasLpKFiniteMatrixCoefficientsMod_two K⟩

end Comparison

end ContRepresentation
