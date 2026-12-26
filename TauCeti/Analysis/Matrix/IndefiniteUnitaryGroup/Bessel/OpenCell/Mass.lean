/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.System
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Tube
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.Frame.Chart

/-!
# The mass of a Bessel function on a tube

For the full function `W` of a Bessel system with Haar measure `μ` on `G`, and a measurable set
`A ⊆ G` of elements of norm at most `R` whose slices along `U⁰` have measure at most `K`, the
integral of `‖W‖²` over `A` is at most `K (2 R²) ^ (2 n²) |I|`, `n = ϱ + 1`. On a tube of size
`T` (`TauCeti.IsBesselTube`) the slices have measure at most `3 μ⁰(Ω)`.

## References

* Adapted from `New.BesselSystem.lintegral_indicator_mul_enorm_sq_le` and
  `New.BesselSystem.lintegral_indicator_mul_enorm_sq_le_of_isTube` in
  `src/New/Spanning/Bessel/OpenCellBound.lean` of the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC).
-/

public section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "G" => unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))
local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [MeasurableSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]

namespace BesselSystem

variable {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  {b : ℝ} {f : ℕ} (X : BesselSystem ϱ 1 μ μq b f)

/-- **The mass of `‖W‖²` on a set of bounded norm.** Let `μ` be a Haar measure on `G` and `μq` the
measure of `U \ G` it induces. If the elements of a measurable set `A` have norm at most `R` and,
for every `y`, the `u ∈ U⁰` with `u y ∈ A` have measure at most `K`, then
`∫_A ‖W‖² dμ ≤ K (2 R²) ^ (2 n²) |I|` for the full function `W` of a Bessel system,
`n = ϱ + 1`. -/
theorem lintegral_indicator_mul_eNorm_sq_le [μ.IsHaarMeasure]
    (hμq : μq = μ.cosetMeasure (besselUVolume ϱ κ 1) (besselU ϱ (middleGram 1)).subtype)
    {A : Set G} (hA : MeasurableSet A) {R : ℝ} (hA_norm : ∀ y ∈ A, ‖mat(y)‖ ≤ R) {K : ℝ≥0∞}
    (h_fiber : ∀ y : G, ∫⁻ u : besselU0 ϱ (middleGram (κ := κ) 1),
      A.indicator 1 ((u : G) * y) ∂besselU0Volume ϱ κ 1 ≤ K) :
    ∫⁻ y, A.indicator 1 y * ‖X.full y‖ₑ ^ 2 ∂μ ≤
      K * ENNReal.ofReal ((2 * (R * R)) ^ (2 * (ϱ + 1) ^ 2)) * Fintype.card X.Index := by
  have hW := X.isCutPair.isBesselFunction
  have hR (y : G) (hy : A.indicator (1 : G → ℝ≥0∞) y ≠ 0) (u : G)
      (hsy : A.indicator (1 : G → ℝ≥0∞) (u * y) ≠ 0) (a c : Fin (ϱ + 1)) :
      ‖mat(u) (besselFrame a) (besselFrame c)‖ ≤ R * R := by
    have hu : mat(u) = mat(u * y) * mat(y⁻¹) := by simp
    refine (norm_apply_le_l2_opNorm _ _ _).trans ?_
    rw [hu]
    refine (l2_opNorm_mul _ _).trans (mul_le_mul (hA_norm _ (Set.mem_of_indicator_ne_zero hsy))
      ?_ (norm_nonneg _) ((norm_nonneg _).trans (hA_norm _ (Set.mem_of_indicator_ne_zero hsy))))
    rw [InvMemClass.coe_inv, norm_val_inv_of_mem_unitaryGroupOf
      splitGram_middleGram_one_mem_unitary y.property]
    exact hA_norm y (Set.mem_of_indicator_ne_zero hy)
  have h_inv (u : G) (hu : u ∈ besselU ϱ (middleGram (κ := κ) 1)) (y : G) :
      ‖X.full (u * y)‖ₑ ^ 2 = ‖X.full y‖ₑ ^ 2 := by
    rw [hW.apply_mul_of_mem_besselU u hu, eNorm_smul, ← ofReal_norm (besselAddChar _),
      norm_besselAddChar, ENNReal.ofReal_one, one_mul]
  have h := lintegral_mul_le_cosetMeasure_besselU_of_norm_frame_le (star_one ℂ) μ
    (measurable_one.indicator hA) (X.full.continuous.measurable.eNorm.pow_const 2) h_inv
    h_fiber fun y hy u _ hsy ↦ hR y hy u hsy
  rwa [← hμq, X.isCutPair.lintegral_sq_eq, finrank_euclideanSpace] at h

/-- **The mass of `‖W‖²` on a tube.** If `A` is a tube of size `T` with base `Ω`
(`TauCeti.IsBesselTube`) and its elements have norm at most `R`, then
`∫_A ‖W‖² dμ ≤ 3 μ⁰(Ω) (2 R²) ^ (2 n²) |I|` for the full function `W` of a Bessel system,
`n = ϱ + 1`. -/
theorem lintegral_indicator_mul_eNorm_sq_le_of_isBesselTube [μ.IsHaarMeasure]
    (hμq : μq = μ.cosetMeasure (besselUVolume ϱ κ 1) (besselU ϱ (middleGram 1)).subtype)
    {T R : ℝ} {A : Set G} {Ω : Set (besselU0 ϱ (middleGram (κ := κ) 1))}
    (h_tube : IsBesselTube ϱ κ T A Ω) (hA_norm : ∀ y ∈ A, ‖mat(y)‖ ≤ R) :
    ∫⁻ y, A.indicator 1 y * ‖X.full y‖ₑ ^ 2 ∂μ ≤
      3 * besselU0Volume ϱ κ 1 Ω * ENNReal.ofReal ((2 * (R * R)) ^ (2 * (ϱ + 1) ^ 2)) *
        Fintype.card X.Index := by
  refine X.lintegral_indicator_mul_eNorm_sq_le hμq h_tube.isCompact.measurableSet hA_norm
    fun y ↦ ?_
  have hmeas : MeasurableSet {u : besselU0 ϱ (middleGram (κ := κ) 1) | u.val * y ∈ A} :=
    h_tube.isCompact.measurableSet.preimage
      (continuous_subtypeVal.mul continuous_const :
        Continuous fun u : besselU0 ϱ (middleGram (κ := κ) 1) ↦ u.val * y).measurable
  calc ∫⁻ u : besselU0 ϱ (middleGram (κ := κ) 1), A.indicator 1 (u.val * y)
        ∂besselU0Volume ϱ κ 1
      = ∫⁻ u, {u : besselU0 ϱ (middleGram (κ := κ) 1) | u.val * y ∈ A}.indicator 1 u
          ∂besselU0Volume ϱ κ 1 :=
        lintegral_congr fun u ↦ by classical simp only [Set.indicator_apply, Set.mem_ofPred_eq,
          Pi.one_apply]
    _ = besselU0Volume ϱ κ 1 {u | u.val * y ∈ A} := lintegral_indicator_one hmeas
    _ ≤ 3 * besselU0Volume ϱ κ 1 Ω := h_tube.measure_slice_le y

end BesselSystem

end TauCeti
