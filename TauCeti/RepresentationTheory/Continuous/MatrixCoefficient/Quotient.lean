/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.RepresentationTheory.Automorphic.CentralCharacter.Quotient
public import TauCeti.RepresentationTheory.Continuous.KFinite
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.RepresentationTheory.Continuous.Basic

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

/-- If the orbit map of `v` is continuous, the absolute value of the coefficient
of `v, w` is continuous on `G ⧸ Z`. -/
theorem continuous_normMatrixCoeff [TopologicalSpace G] {v : V}
    (hv : Continuous fun g ↦ π g v) (w : V) :
    Continuous (χ.normMatrixCoeff v w) := by
  apply (QuotientGroup.isQuotientMap_mk Z).continuous_iff.mpr
  simpa only [Function.comp_def, normMatrixCoeff_mk] using (hv.inner continuous_const).norm

/-- For a unitary representation the absolute value of the coefficient of `v, w` on
`G ⧸ Z` is bounded by `‖v‖ * ‖w‖`. -/
theorem norm_normMatrixCoeff_le (hπ : π.IsUnitary) (v w : V) (q : G ⧸ Z) :
    ‖χ.normMatrixCoeff v w q‖ ≤ ‖v‖ * ‖w‖ := by
  induction q using QuotientGroup.induction_on with
  | _ g =>
    rw [normMatrixCoeff_mk, norm_norm]
    exact hπ.norm_inner_map_le g v w

end UnitaryCentralCharacter

open UnitaryCentralCharacter

variable (π) (χ : π.UnitaryCentralCharacter Z)
  (K : Subgroup G) [MeasurableSpace (G ⧸ Z)] (μ : Measure (G ⧸ Z))

/-- All matrix coefficients of pairs of `K`-finite vectors are in `Lᵖ` modulo `Z`. -/
def HasLpMatrixCoefficients (p : ℝ≥0∞) : Prop :=
  ∀ v w, π.IsKFinite K v → π.IsKFinite K w → MemLp (χ.normMatrixCoeff v w) p μ

theorem hasLpMatrixCoefficients_iff (p : ℝ≥0∞) :
    π.HasLpMatrixCoefficients χ K μ p ↔
      ∀ v w, π.IsKFinite K v → π.IsKFinite K w → MemLp (χ.normMatrixCoeff v w) p μ :=
  Iff.rfl

/-- Square-integrability of the `K`-finite coefficients in the given realization. -/
def IsSquareIntegrable : Prop :=
  π.HasLpMatrixCoefficients χ K μ 2

theorem isSquareIntegrable_iff :
    π.IsSquareIntegrable χ K μ ↔ π.HasLpMatrixCoefficients χ K μ 2 :=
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
  exact hf.of_le_of_le (memLp_top_of_bound hf.aestronglyMeasurable (‖v‖ * ‖w‖)
    (.of_forall (χ.norm_normMatrixCoeff_le hπ v w))) hp hpq le_top

/-- For a unitary representation, square-integrability of the `K`-finite coefficients modulo `Z`
implies temperedness. The quotient may have infinite measure. -/
theorem IsSquareIntegrable.isTempered (h : π.IsSquareIntegrable χ K μ)
    (hπ : π.IsUnitary) : π.IsTempered χ K μ := by
  intro ε hε
  apply HasLpMatrixCoefficients.mono_exponent h hπ two_ne_zero
  rw [← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε.le)

section Equivalence

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  {σ : ContRepresentation 𝕜 G W} (ψ : σ.UnitaryCentralCharacter Z)
  (e : V ≃ₗᵢ[𝕜] W) (he : ∀ g v, e (π g v) = σ g (e v))

omit [MeasurableSpace (G ⧸ Z)] in
include he in
/-- An isometric intertwiner preserves the absolute value of the coefficient on `G ⧸ Z`
for any witnesses of the scalar actions. -/
theorem UnitaryCentralCharacter.normMatrixCoeff_congr (v w : V) :
    ψ.normMatrixCoeff (e v) (e w) = χ.normMatrixCoeff v w := by
  ext q
  induction q using QuotientGroup.induction_on with
  | _ g => rw [normMatrixCoeff_mk, normMatrixCoeff_mk, ← he, e.inner_map_map]

include he in
/-- A unitary equivalence preserves the quotient integrability conditions
for all exponents, including the endpoints. -/
theorem hasLpMatrixCoefficients_congr (p : ℝ≥0∞) :
    σ.HasLpMatrixCoefficients ψ K μ p ↔ π.HasLpMatrixCoefficients χ K μ p := by
  let f : Representation.IntertwiningMap (π.restrict K.subtype).toRepresentation
      (σ.restrict K.subtype).toRepresentation :=
    ⟨e.toLinearEquiv.toLinearMap, fun g ↦ LinearMap.ext fun v ↦ by
      simpa only [LinearMap.comp_apply, toRepresentation_apply, restrict_apply_apply,
        Subgroup.coe_subtype, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv]
        using he g v⟩
  have hf (v : V) : σ.IsKFinite K (e v) ↔ π.IsKFinite K v :=
    ⟨Representation.IsGFinite.of_injective f e.injective, Representation.IsGFinite.map f⟩
  unfold HasLpMatrixCoefficients
  rw [e.surjective.forall]
  refine forall_congr' fun v ↦ ?_
  rw [e.surjective.forall]
  exact forall_congr' fun w ↦ by rw [hf, hf, normMatrixCoeff_congr (χ := χ) ψ e he]

include he in
/-- Isometrically equivalent realizations have the same square-integrability test modulo `Z`. -/
theorem isSquareIntegrable_congr :
    σ.IsSquareIntegrable ψ K μ ↔ π.IsSquareIntegrable χ K μ :=
  hasLpMatrixCoefficients_congr ψ e he 2

include he in
/-- Isometrically equivalent realizations have the same temperedness test modulo `Z`. -/
theorem isTempered_congr :
    σ.IsTempered ψ K μ ↔ π.IsTempered χ K μ := by
  simp only [isTempered_iff, hasLpMatrixCoefficients_congr (χ := χ) ψ e he]

end Equivalence

end ContRepresentation
