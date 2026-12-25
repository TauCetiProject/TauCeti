/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Ambient
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Euclidean

/-!
# Ambient stability of totally geodesic maps into Euclidean space

When the second fundamental form of `f : M → F` vanishes and `F` is a Euclidean space, the
stability inequality reads `0 ≤ ∫ |∇ζ|²`, so `f` is stable for every measure
(`TauCeti.isAmbientStable_of_immersionSecondFundamentalFormAt_eq_zero`). In particular affine
maps are stable (`TauCeti.isAmbientStable_affine`, and
`TauCeti.isAmbientStable_continuousLinearMap` and `TauCeti.isAmbientStable_linearIsometry` for
linear maps and linear isometric embeddings), and so is the restriction of a linear map to
any open set (`TauCeti.isAmbientStable_continuousLinearMap_comp_subtypeVal`).

The strict stability inequality for a test `ζ` follows from a weighted Hardy inequality for the
same test. If `l ∫ w⁻² ζ² ≤ ∫ |∇ζ|²`, then
`κ ∫ (|∇ζ|² + w⁻² ζ²) ≤ ∫ |∇ζ|²` with `κ = l / (1 + l)`
(`TauCeti.ambientTest_strictStability_of_mul_weightMass_le`). This is stated for one test at a time,
since a Hardy inequality may hold only for tests vanishing on the singular set.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold MeasureTheory TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal TauCeti

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [MeasurableSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : M → F} {μ : Measure M}

local notation "∇₀" => leviCivitaConnection 𝓘(ℝ, F) F

/-- A map into a Euclidean space with vanishing second fundamental form is stable, for every
measure on its source. -/
theorem isAmbientStable_of_immersionSecondFundamentalFormAt_eq_zero
    (hB : ∀ x, immersionSecondFundamentalFormAt (I := I) ∇₀ f x = 0) :
    IsAmbientStable (I := I) ∇₀ f μ := by
  rw [isAmbientStable_def]
  intro ζ _
  rw [ambientTestSecondFundamentalEnergy_eq_zero ∇₀ hB, ambientTestDirichletSubRicci_euclidean,
    EReal.coe_ennreal_zero]
  exact EReal.coe_nonneg.2 (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Strict stability inequality from a Hardy inequality.** Let `f` be a map into a Euclidean
space with vanishing second fundamental form. If a test `ζ` with integrable squared gradient
satisfies `l ∫ w⁻² ζ² ≤ ∫ |∇ζ|²`, then it satisfies the strict stability inequality with constant
`l / (1 + l)`. -/
theorem ambientTest_strictStability_of_mul_weightMass_le
    (hB : ∀ x, immersionSecondFundamentalFormAt (I := I) ∇₀ f x = 0) {ζ : F → ℝ}
    (hG : Integrable (fun x ↦ ‖mgradient I (ζ ∘ f) x‖ ^ 2) μ) {w : C(F, ℝ≥0)} {l : ℝ≥0}
    (h : l * ambientTestWeightMass f μ w ζ ≤
      ENNReal.ofReal (∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ)) :
    ((ambientTestSecondFundamentalEnergy (I := I) ∇₀ f μ ζ +
        ((l / (1 + l) : ℝ≥0) : ℝ≥0∞) * ambientTestWeightedEnergy I f μ w ζ : ℝ≥0∞) : EReal) ≤
      (ambientTestDirichletSubRicci (I := I) ∇₀ f μ ζ : EReal) := by
  have hD : 0 ≤ ∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [ambientTestSecondFundamentalEnergy_eq_zero ∇₀ hB, ambientTestDirichletSubRicci_euclidean,
    zero_add, ambientTestWeightedEnergy_eq_ofReal_integral_add_weightMass hG]
  beta_reduce
  generalize ∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ = d at hD h ⊢
  have hd : ((ENNReal.ofReal d : ℝ≥0∞) : EReal) = (d : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hD]
  rw [← hd, EReal.coe_ennreal_le_coe_ennreal_iff]
  generalize ENNReal.ofReal d = D at h ⊢
  generalize ambientTestWeightMass f μ w ζ = W at h ⊢
  have h1 : l / (1 + l) = (1 + l)⁻¹ * l := div_eq_inv_mul _ _
  have h2 : l / (1 + l) + (1 + l)⁻¹ = 1 := by field_simp; ring
  calc ((l / (1 + l) : ℝ≥0) : ℝ≥0∞) * (D + W)
      = ((l / (1 + l) : ℝ≥0) : ℝ≥0∞) * D + (((1 + l)⁻¹ : ℝ≥0) : ℝ≥0∞) * (l * W) := by
        rw [mul_add, ← mul_assoc, ← ENNReal.coe_mul, ← h1]
    _ ≤ ((l / (1 + l) : ℝ≥0) : ℝ≥0∞) * D + (((1 + l)⁻¹ : ℝ≥0) : ℝ≥0∞) * D := by gcongr
    _ = D := by rw [← add_mul, ← ENNReal.coe_add, h2, ENNReal.coe_one, one_mul]

section Affine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E}

/-- An affine map between Euclidean spaces is stable, for every measure on its source. In
particular every affine subspace is stable. -/
theorem isAmbientStable_affine (p : F) (L : E →L[ℝ] F) :
    IsAmbientStable (I := 𝓘(ℝ, E)) ∇₀ (fun x ↦ p + L x) μ :=
  isAmbientStable_of_immersionSecondFundamentalFormAt_eq_zero
    (immersionSecondFundamentalFormAt_affine p L)

/-- A linear map between Euclidean spaces is stable, for every measure on its source. -/
theorem isAmbientStable_continuousLinearMap (L : E →L[ℝ] F) :
    IsAmbientStable (I := 𝓘(ℝ, E)) ∇₀ L μ :=
  isAmbientStable_of_immersionSecondFundamentalFormAt_eq_zero
    (immersionSecondFundamentalFormAt_continuousLinearMap L)

/-- A linear isometric embedding of Euclidean spaces is stable, for every measure on its source. In
particular every linear subspace is stable. -/
theorem isAmbientStable_linearIsometry (L : E →ₗᵢ[ℝ] F) :
    IsAmbientStable (I := 𝓘(ℝ, E)) ∇₀ L μ :=
  isAmbientStable_of_immersionSecondFundamentalFormAt_eq_zero
    (immersionSecondFundamentalFormAt_linearIsometry L)

/-- The restriction of a linear map between Euclidean spaces to an open set is stable, for every
measure on the open set. In particular every open subset of a linear subspace is stable. -/
theorem isAmbientStable_continuousLinearMap_comp_subtypeVal (L : E →L[ℝ] F)
    (U : TopologicalSpace.Opens E) {μ : Measure U} :
    IsAmbientStable (I := 𝓘(ℝ, E)) ∇₀ (L ∘ (Subtype.val : U → E)) μ :=
  isAmbientStable_of_immersionSecondFundamentalFormAt_eq_zero
    (immersionSecondFundamentalFormAt_continuousLinearMap_comp_subtypeVal L U)

end Affine

end TauCeti
