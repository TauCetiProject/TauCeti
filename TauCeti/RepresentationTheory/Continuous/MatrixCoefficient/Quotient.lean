/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.RepresentationTheory.Automorphic.CentralCharacter.Quotient
public import TauCeti.RepresentationTheory.Continuous.KFinite
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Integrability of matrix coefficients modulo a subgroup

When a subgroup `Z` acts by a unitary character, the norm of a matrix
coefficient is a function on `G ⧸ Z`. This gives the square-integrability and
temperedness tests for the compact-finite coefficients of a given realization.
For a real reductive group, take `K` maximal compact, `Z` the connected real
split centre and `μ` a Haar measure on the quotient.

For a unitary representation the coefficients are bounded. Consequently
square-integrability implies temperedness, even when the quotient has infinite
measure.
-/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace ContRepresentation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} {Z : Subgroup G}

/-- A character of norm one through which `Z` acts on the representation.
In applications `Z` is central. Only scalar action is needed for descent. -/
structure UnitaryCentralCharacter (π : ContRepresentation 𝕜 G V) (Z : Subgroup G) where
  /-- The character on the subgroup. -/
  character : Z →* 𝕜ˣ
  /-- Its values have norm one. -/
  norm_eq_one : ∀ z, ‖(character z : 𝕜)‖ = 1
  /-- Each element of the subgroup acts by the corresponding scalar. -/
  apply : ∀ z : Z, ∀ v, π (z : G) v = (character z : 𝕜) • v

namespace UnitaryCentralCharacter

variable (χ : π.UnitaryCentralCharacter Z)

/-- With the translated vector in the linear slot, the coefficient transforms
by the given character under right multiplication. -/
theorem hasCentralCharacter_inner (v w : V) :
    TauCeti.HasCentralCharacter Z χ.character (fun g ↦ ⟪w, π g v⟫_𝕜) := by
  rw [TauCeti.hasCentralCharacter_iff]
  intro z g
  have h : π (g * z) v = π g (π z v) := by simp [map_mul]
  rw [h, χ.apply, map_smul, inner_smul_right]

/-- Absolute value of a matrix coefficient on the quotient. -/
noncomputable def normMatrixCoeff (v w : V) : G ⧸ Z → ℝ :=
  (χ.hasCentralCharacter_inner v w).normQuotient χ.norm_eq_one

@[simp]
theorem normMatrixCoeff_mk (v w : V) (g : G) :
    χ.normMatrixCoeff v w g = ‖⟪π g v, w⟫_𝕜‖ := by
  rw [normMatrixCoeff, TauCeti.HasCentralCharacter.normQuotient_mk, norm_inner_symm]

/-- Continuity of the orbit of the translated vector suffices. -/
theorem continuous_normMatrixCoeff [TopologicalSpace G] {v : V}
    (hv : Continuous fun g ↦ π g v) (w : V) :
    Continuous (χ.normMatrixCoeff v w) := by
  apply (QuotientGroup.isQuotientMap_mk Z).continuous_iff.mpr
  simpa only [Function.comp_def, normMatrixCoeff_mk] using (hv.inner continuous_const).norm

theorem norm_normMatrixCoeff_le (hπ : π.IsUnitary) (v w : V) (q : G ⧸ Z) :
    ‖χ.normMatrixCoeff v w q‖ ≤ ‖v‖ * ‖w‖ := by
  induction q using QuotientGroup.induction_on with
  | _ g =>
    rw [normMatrixCoeff_mk, norm_norm]
    exact hπ.norm_inner_map_le g v w

variable (K : Subgroup G) [MeasurableSpace (G ⧸ Z)] (μ : Measure (G ⧸ Z))

/-- All matrix coefficients of pairs of `K`-finite vectors are in `Lᵖ` modulo `Z`. -/
@[expose] def HasLpMatrixCoefficients (p : ℝ≥0∞) : Prop :=
  ∀ v w, π.IsKFinite K v → π.IsKFinite K w → MemLp (χ.normMatrixCoeff v w) p μ

/-- Square-integrability of the `K`-finite coefficients in the given realization. -/
@[expose] def IsSquareIntegrable : Prop :=
  χ.HasLpMatrixCoefficients K μ 2

/-- The temperedness test on the quotient, for every exponent strictly above two. -/
@[expose] def IsTempered : Prop :=
  ∀ ε : ℝ, 0 < ε → χ.HasLpMatrixCoefficients K μ (ENNReal.ofReal (2 + ε))

variable {χ K μ}

/-- A bounded square-integrable coefficient lies in every `L^{2+ε}`. -/
theorem IsSquareIntegrable.isTempered (h : χ.IsSquareIntegrable K μ)
    (hπ : π.IsUnitary) : χ.IsTempered K μ := by
  intro ε hε v w hv hw
  let f := χ.normMatrixCoeff v w
  have hf : MemLp f 2 μ := h v w hv hw
  have hpos : 0 < 2 + ε := by positivity
  refine (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hpos.le]
  have hs := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  rw [ENNReal.toReal_ofNat] at hs
  refine (hs.mul_const ((‖v‖ * ‖w‖) ^ ε)).mono_nonneg
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_ ?_
  · exact Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  · refine Filter.Eventually.of_forall fun q ↦ ?_
    rw [Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) hε.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (χ.norm_normMatrixCoeff_le hπ v w q) hε.le)
      (Real.rpow_nonneg (norm_nonneg _) _)

section Equivalence

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  {σ : ContRepresentation 𝕜 G W} (ψ : σ.UnitaryCentralCharacter Z)
  (e : V ≃ₗᵢ[𝕜] W) (he : ∀ g v, e (π g v) = σ g (e v))

omit [MeasurableSpace (G ⧸ Z)] in
include he in
/-- The norm on the quotient is independent of the unitary realization
and of the witnesses for the scalar action. -/
theorem normMatrixCoeff_congr (v w : V) :
    ψ.normMatrixCoeff (e v) (e w) = χ.normMatrixCoeff v w := by
  ext q
  induction q using QuotientGroup.induction_on with
  | _ g => rw [normMatrixCoeff_mk, normMatrixCoeff_mk, ← he, e.inner_map_map]

include he in
/-- A unitary equivalence preserves the quotient integrability conditions
for all exponents, including the endpoints. -/
theorem hasLpMatrixCoefficients_congr (p : ℝ≥0∞) :
    ψ.HasLpMatrixCoefficients K μ p ↔ χ.HasLpMatrixCoefficients K μ p := by
  let f : Representation.IntertwiningMap (π.restrict K.subtype).toRepresentation
      (σ.restrict K.subtype).toRepresentation :=
    ⟨e.toLinearEquiv.toLinearMap, fun g ↦ LinearMap.ext (he g)⟩
  have hf (v : V) : σ.IsKFinite K (e v) ↔ π.IsKFinite K v :=
    ⟨Representation.IsGFinite.of_injective f e.injective, Representation.IsGFinite.map f⟩
  unfold HasLpMatrixCoefficients
  rw [e.surjective.forall]
  refine forall_congr' fun v ↦ ?_
  rw [e.surjective.forall]
  exact forall_congr' fun w ↦ by rw [hf, hf, normMatrixCoeff_congr (χ := χ) ψ e he]

end Equivalence

end UnitaryCentralCharacter

end ContRepresentation
