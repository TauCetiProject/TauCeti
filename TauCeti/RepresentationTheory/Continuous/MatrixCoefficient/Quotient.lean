/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.RepresentationTheory.Continuous.KFinite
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
`HasLpMatrixCoefficients` at exponent two. It follows from
`IsSquareIntegrableMod`, which tests all vectors.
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
def HasLpMatrixCoefficients (p : ℝ≥0∞) : Prop :=
  ∀ v w, π.IsKFinite K v → π.IsKFinite K w → MemLp (χ.normCoeffMod v w) p μ

theorem hasLpMatrixCoefficients_iff (p : ℝ≥0∞) :
    π.HasLpMatrixCoefficients χ K μ p ↔
      ∀ v w, π.IsKFinite K v → π.IsKFinite K w → MemLp (χ.normCoeffMod v w) p μ :=
  Iff.rfl

/-- The temperedness test on the quotient, for every real exponent strictly above two. -/
def IsTempered : Prop :=
  ∀ ε : ℝ, 0 < ε → π.HasLpMatrixCoefficients χ K μ (ENNReal.ofReal (2 + ε))

theorem isTempered_iff :
    π.IsTempered χ K μ ↔
      ∀ ε : ℝ, 0 < ε → π.HasLpMatrixCoefficients χ K μ (ENNReal.ofReal (2 + ε)) :=
  Iff.rfl

variable {π χ K μ}

/-- For a unitary action, integrability of the `K`-finite coefficients modulo `Z` at a positive
exponent implies integrability at every larger exponent, including infinity. -/
theorem HasLpMatrixCoefficients.mono_exponent {p q : ℝ≥0∞}
    (h : π.HasLpMatrixCoefficients χ K μ p) (hπ : π.IsUnitary) (hp : p ≠ 0) (hpq : p ≤ q) :
    π.HasLpMatrixCoefficients χ K μ q := by
  intro v w hv hw
  have hf := h v w hv hw
  refine hf.of_le_of_le (memLp_top_of_bound hf.aestronglyMeasurable (‖v‖ * ‖w‖)
    (.of_forall fun x ↦ ?_)) hp hpq le_top
  rw [Real.norm_of_nonneg (χ.normCoeffMod_nonneg v w x)]
  exact χ.normCoeffMod_le hπ v w x

/-- For a unitary representation, square-integrability of the `K`-finite coefficients modulo `Z`
implies temperedness. The quotient may have infinite measure. -/
theorem HasLpMatrixCoefficients.isTempered (h : π.HasLpMatrixCoefficients χ K μ 2)
    (hπ : π.IsUnitary) : π.IsTempered χ K μ := by
  intro ε hε
  apply HasLpMatrixCoefficients.mono_exponent h hπ two_ne_zero
  rw [← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε.le)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  {σ : ContRepresentation 𝕜 G W} {ψ : σ.HasUnitaryCentralCharacter Z}

/-- An isometric equivalence preserves integrability of the `K`-finite coefficients
on the quotient for all exponents, including the endpoints. -/
theorem Equiv.hasLpMatrixCoefficients_iff_of_norm_map (e : π.Equiv σ)
    (he : ∀ v, ‖e v‖ = ‖v‖) (p : ℝ≥0∞) :
    π.HasLpMatrixCoefficients χ K μ p ↔ σ.HasLpMatrixCoefficients ψ K μ p := by
  let T := e.toContIntertwiningMap
  let f := (T.restrict K.subtype).toIntertwiningMap
  have hsurj : Function.Surjective T := EquivLike.surjective e
  have hf (v : V) : σ.IsKFinite K (T v) ↔ π.IsKFinite K v :=
    ⟨Representation.IsGFinite.of_injective f (EquivLike.injective e),
      Representation.IsGFinite.map f⟩
  simp only [hasLpMatrixCoefficients_iff]
  conv_rhs => rw [hsurj.forall]
  refine forall_congr' fun v ↦ ?_
  conv_rhs => rw [hsurj.forall]
  exact forall_congr' fun w ↦ by rw [hf, hf, χ.normCoeffMod_map_map T he ψ]

/-- An isometric equivalence preserves the temperedness test. -/
theorem Equiv.isTempered_iff_of_norm_map (e : π.Equiv σ) (he : ∀ v, ‖e v‖ = ‖v‖) :
    π.IsTempered χ K μ ↔ σ.IsTempered ψ K μ := by
  rw [isTempered_iff, isTempered_iff]
  exact forall_congr' fun ε ↦ forall_congr' fun _ ↦
    e.hasLpMatrixCoefficients_iff_of_norm_map he _

end Coefficients

section Comparison

variable {G : Type*} [Group G] [MeasurableSpace G] {Z K : Subgroup G} {μ : Measure (G ⧸ Z)}

/-- If all coefficients are square-integrable modulo `Z`, so are the `K`-finite ones. -/
theorem IsSquareIntegrableMod.hasLpMatrixCoefficients_two {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V}
    (h : π.IsSquareIntegrableMod Z μ) (K : Subgroup G) :
    π.HasLpMatrixCoefficients h.hasUnitaryCentralCharacter K μ 2 :=
  fun v w _ _ ↦ h.memLp v w

end Comparison

end ContRepresentation
