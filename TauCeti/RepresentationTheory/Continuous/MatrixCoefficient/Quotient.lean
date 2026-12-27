/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.RepresentationTheory.Continuous.Char.Twist
public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Basic
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Integrability of matrix coefficients modulo a subgroup

When a subgroup `Z` acts by a unitary character, the norm of a matrix
coefficient is a function on `G ⧸ Z`. This gives the square-integrability and
temperedness tests for the compact-finite coefficients of a given realization.
For a real reductive group, take `K` maximal compact, `Z` the connected real
split centre and `μ` a Haar measure on the quotient.

For a unitary representation the coefficients are bounded. Consequently
square-integrability implies temperedness, even when the quotient has infinite
measure. Square-integrability on compact-finite vectors means
`HasLpKFiniteMatrixCoefficientsMod` at exponent two. It follows from
`IsSquareIntegrableMod`, which tests all vectors. Twisting by a unitary character
preserves both the integrability and temperedness tests. Both tests pass to subrepresentations
along norm-preserving intertwiners.

## References

* K. Buzzard, *Representations of real reductive groups*, §§8–9, for the integrability tests
  before passing to the quotient by the split centre.
* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, Proc. Sympos. Pure
  Math. 55, Part 2 (1994), 393–410, §§1–2, pp. 395–401, for the role of tempered
  representations in the archimedean classification.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ContRepresentation

section Coefficients

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} {Z : Subgroup G}

variable (π) (χ : π.HasUnitaryCentralCharacter Z)
  (K : Subgroup G) [MeasurableSpace (G ⧸ Z)] (μ : Measure (G ⧸ Z))

/-- All matrix coefficients of pairs of `K`-finite vectors are in `Lᵖ` modulo `Z`. -/
def HasLpKFiniteMatrixCoefficientsMod (p : ℝ≥0∞) : Prop :=
  ∀ v w, π.IsKFinite K v → π.IsKFinite K w → MemLp (χ.normCoeffMod v w) p μ

theorem hasLpKFiniteMatrixCoefficientsMod_iff (p : ℝ≥0∞) :
    π.HasLpKFiniteMatrixCoefficientsMod χ K μ p ↔
      ∀ v w, π.IsKFinite K v → π.IsKFinite K w → MemLp (χ.normCoeffMod v w) p μ :=
  Iff.rfl

/-- The representation `π` is **tempered** modulo `Z` relative to `K` and `μ` when the absolute
values of the matrix coefficients of all pairs of `K`-finite vectors belong to `L^(2+ε)(G ⧸ Z, μ)`
for every real `ε > 0`. This definition does not require `π` to be unitary. -/
def IsTempered : Prop :=
  ∀ ε : ℝ, 0 < ε → π.HasLpKFiniteMatrixCoefficientsMod χ K μ (ENNReal.ofReal (2 + ε))

theorem isTempered_iff :
    π.IsTempered χ K μ ↔
      ∀ ε : ℝ, 0 < ε → π.HasLpKFiniteMatrixCoefficientsMod χ K μ (ENNReal.ofReal (2 + ε)) :=
  Iff.rfl

variable {π χ K μ}

/-- For a unitary action, integrability of the `K`-finite coefficients modulo `Z` at a positive
exponent implies integrability at every larger exponent, including infinity. -/
theorem HasLpKFiniteMatrixCoefficientsMod.mono_exponent {p q : ℝ≥0∞}
    (h : π.HasLpKFiniteMatrixCoefficientsMod χ K μ p) (hπ : π.IsUnitary)
    (hp : p ≠ 0) (hpq : p ≤ q) :
    π.HasLpKFiniteMatrixCoefficientsMod χ K μ q := by
  intro v w hv hw
  have hf := h v w hv hw
  refine hf.of_le_of_le (memLp_top_of_bound hf.aestronglyMeasurable (‖v‖ * ‖w‖)
    (.of_forall fun x ↦ ?_)) hp hpq le_top
  rw [Real.norm_of_nonneg (χ.normCoeffMod_nonneg v w x)]
  exact χ.normCoeffMod_le hπ v w x

/-- For a unitary representation, square-integrability of the `K`-finite coefficients modulo `Z`
implies temperedness. The quotient may have infinite measure. -/
theorem HasLpKFiniteMatrixCoefficientsMod.isTempered
    (h : π.HasLpKFiniteMatrixCoefficientsMod χ K μ 2)
    (hπ : π.IsUnitary) : π.IsTempered χ K μ := by
  intro ε hε
  apply HasLpKFiniteMatrixCoefficientsMod.mono_exponent h hπ two_ne_zero
  rw [← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε.le)

/-- A unitary character twist preserves integrability for every exponent. -/
theorem hasLpKFiniteMatrixCoefficientsMod_charTwist_iff {δ : G →* 𝕜ˣ}
    (hδ : ∀ g, ‖(δ g : 𝕜)‖ = 1) {χ' : (charTwist δ π).HasUnitaryCentralCharacter Z}
    (p : ℝ≥0∞) :
    (charTwist δ π).HasLpKFiniteMatrixCoefficientsMod χ' K μ p ↔
      π.HasLpKFiniteMatrixCoefficientsMod χ K μ p := by
  simp only [hasLpKFiniteMatrixCoefficientsMod_iff, isKFinite_charTwist_iff,
    χ.normCoeffMod_charTwist hδ]

/-- The temperedness test is invariant under unitary character twists. -/
theorem isTempered_charTwist_iff {δ : G →* 𝕜ˣ} (hδ : ∀ g, ‖(δ g : 𝕜)‖ = 1)
    {χ' : (charTwist δ π).HasUnitaryCentralCharacter Z} :
    (charTwist δ π).IsTempered χ' K μ ↔ π.IsTempered χ K μ := by
  rw [isTempered_iff, isTempered_iff]
  exact forall_congr' fun ε ↦ forall_congr' fun _ ↦
    hasLpKFiniteMatrixCoefficientsMod_charTwist_iff hδ _

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  {σ : ContRepresentation 𝕜 G W} {ψ : σ.HasUnitaryCentralCharacter Z}

/-- Integrability of compact-finite coefficients descends along an isometric
intertwiner. Its image need not be the entire target. -/
theorem HasLpKFiniteMatrixCoefficientsMod.of_norm_map {p : ℝ≥0∞}
    (h : σ.HasLpKFiniteMatrixCoefficientsMod ψ K μ p)
    (T : ContIntertwiningMap π σ) (hT : ∀ v, ‖T v‖ = ‖v‖) :
    π.HasLpKFiniteMatrixCoefficientsMod χ K μ p := by
  intro v w hv hw
  rw [← χ.normCoeffMod_map_map T hT ψ]
  exact h _ _ (hv.map T) (hw.map T)

/-- An isometric subrepresentation of a tempered representation is tempered
for the same subgroup and quotient measure. -/
theorem IsTempered.of_norm_map (h : σ.IsTempered ψ K μ)
    (T : ContIntertwiningMap π σ) (hT : ∀ v, ‖T v‖ = ‖v‖) :
    π.IsTempered χ K μ :=
  fun ε hε ↦ (h ε hε).of_norm_map T hT

/-- An isometric equivalence preserves integrability of the `K`-finite coefficients
on the quotient for all exponents, including the endpoints. -/
theorem Equiv.hasLpKFiniteMatrixCoefficientsMod_iff_of_norm_map (e : π.Equiv σ)
    (he : ∀ v, ‖e v‖ = ‖v‖) (p : ℝ≥0∞) :
    π.HasLpKFiniteMatrixCoefficientsMod χ K μ p ↔ σ.HasLpKFiniteMatrixCoefficientsMod ψ K μ p :=
  ⟨fun h ↦ h.of_norm_map e.symm.toContIntertwiningMap fun v ↦ by
      rw [e.symm.coe_toContIntertwiningMap, ← he, e.apply_symm_apply],
    fun h ↦ h.of_norm_map e.toContIntertwiningMap he⟩

/-- An isometric equivalence preserves the temperedness test. -/
theorem Equiv.isTempered_iff_of_norm_map (e : π.Equiv σ) (he : ∀ v, ‖e v‖ = ‖v‖) :
    π.IsTempered χ K μ ↔ σ.IsTempered ψ K μ :=
  ⟨fun h ↦ h.of_norm_map e.symm.toContIntertwiningMap fun v ↦ by
      rw [e.symm.coe_toContIntertwiningMap, ← he, e.apply_symm_apply],
    fun h ↦ h.of_norm_map e.toContIntertwiningMap he⟩

end Coefficients

section Comparison

variable {G : Type*} [Group G] [MeasurableSpace G] {Z K : Subgroup G} {μ : Measure (G ⧸ Z)}

/-- If all coefficients are square-integrable modulo `Z`, so are the `K`-finite ones. -/
theorem IsSquareIntegrableMod.hasLpKFiniteMatrixCoefficientsMod_two {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V}
    (h : π.IsSquareIntegrableMod Z μ) (K : Subgroup G) :
    π.HasLpKFiniteMatrixCoefficientsMod h.hasUnitaryCentralCharacter K μ 2 :=
  fun v w _ _ ↦ h.memLp v w

end Comparison

end ContRepresentation
