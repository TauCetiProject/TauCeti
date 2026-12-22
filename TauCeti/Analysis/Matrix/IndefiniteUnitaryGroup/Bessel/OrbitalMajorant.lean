/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
public import TauCeti.MeasureTheory.Group.DecayMajorant
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.MeasureTheory.Group.OrbitalMajorant

/-!
# Normalized inverse-norm majorants for Bessel averages

For an average centered at `x`, conjugate the integrating subgroup by `x⁻¹` to apply the
uniform right-invariant norm-ball bound. Unfolding the orbital majorant eliminates the subgroup
integral in its total mass. A bound for the conjugated unit ball in terms of the squared
`L²` norm of the average then controls the majorant after normalization to a prescribed energy.

This is the norm-ball normalization in `New.exists_isDecayMajorant_besselAverage` in
`New/Spanning/Bessel/CutTailBound.lean` of [lsernau/grh-lean][short-proof]. The exponent and
matrix-dimension constant here come from the inverse-power bound in `NormBall`.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/CutTailBound.lean
-/

public section

open MeasureTheory Module
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Matrix.unitaryGroupOf

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n 𝕜}

/-- Normalize a field whose weighted norm is bounded by an orbital inverse-norm kernel.
The kernel is `C * ‖g‖ ^ (-p)` in operator norm. The measure `μq` unfolds along `j` with
right-invariant orbit measure `ν` to the left-invariant measure `μ`. If the unit ball of the
subgroup conjugated by `x⁻¹` has positive mass at most `B` times the original energy, the
normalized field has a bounded invariant majorant. The product of its bound and its integral
is at most `C * K * B * N` times the ambient kernel integral. Here `N` is the new energy,
`K = 3^d * p / (p - 2d)`, and `d` is the real matrix dimension. -/
theorem exists_normalized_orbital_norm_majorant {S E : Type*} [Group S] [MeasurableSpace S]
    [MeasurableMul S] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (unitaryGroupOf J)] [BorelSpace (unitaryGroupOf J)]
    {μq μ : Measure (unitaryGroupOf J)} [μ.IsMulLeftInvariant] {ν : Measure S}
    [SFinite ν] [ν.IsMulRightInvariant] {j : S →* unitaryGroupOf J}
    (hunfold : MeasurePreserving (fun a : unitaryGroupOf J × S ↦ j a.2 * a.1) (μq.prod ν) μ)
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (x : unitaryGroupOf J) {p : ℝ}
    (hp : 2 * finrank ℝ (Matrix n n 𝕜) < p)
    {W : unitaryGroupOf J → E} {w : unitaryGroupOf J → ℝ≥0∞} {B : ℝ≥0} (C N : ℝ≥0)
    (hfinite : (∫⁻ y, ‖W y‖ₑ ^ 2 ∂μq) ≠ ∞)
    (hpos : ν {s | ‖((x⁻¹ * j s * x).val : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ 0)
    (hball : ν {s | ‖((x⁻¹ * j s * x).val : Matrix n n 𝕜) - 1‖ ≤ 1} ≤
      B * ∫⁻ y, ‖W y‖ₑ ^ 2 ∂μq)
    (hdecay : ∀ y, w y * ‖W y‖ₑ ≤
      ∫⁻ s, C * ENNReal.ofReal (‖((x⁻¹ * (j s * y)).val : Matrix n n 𝕜)‖ ^ (-p)) ∂ν) :
    ∃ (c : ℝ) (A : unitaryGroupOf J → ℝ≥0∞) (a : ℝ≥0∞), (∫⁻ y, ‖c • W y‖ₑ ^ 2 ∂μq) = N ∧
      TauCeti.IsDecayMajorant j μq w
        (C * ENNReal.ofReal (3 ^ finrank ℝ (Matrix n n 𝕜) * p /
            (p - 2 * finrank ℝ (Matrix n n 𝕜))) * B * N *
          ∫⁻ g, C * ENNReal.ofReal (‖(g.val : Matrix n n 𝕜)‖ ^ (-p)) ∂μ)
        (fun _ : Unit ↦ c • W) A a := by
  let d := finrank ℝ (Matrix n n 𝕜)
  let K : ℝ := 3 ^ d * p / (p - 2 * d)
  let F (g : unitaryGroupOf J) := ENNReal.ofReal (‖(g.val : Matrix n n 𝕜)‖ ^ (-p))
  let φ (g : unitaryGroupOf J) := (C : ℝ≥0∞) * F (x⁻¹ * g)
  have hnorm : Continuous fun g : unitaryGroupOf J ↦ ‖(g.val : Matrix n n 𝕜)‖ :=
    (Units.continuous_val.comp continuous_subtypeVal).norm
  have hF : Measurable F := (hnorm.measurable.pow_const (-p)).ennreal_ofReal
  let : MeasurableMul (unitaryGroupOf J) :=
    ⟨fun g ↦ (continuous_const.mul (continuous_id' (X := unitaryGroupOf J))).measurable,
      fun g ↦ (continuous_id.mul (continuous_const (y := g))).measurable⟩
  have hφ : Measurable φ := measurable_const.mul (hF.comp (measurable_const_mul x⁻¹))
  let j' : S →* unitaryGroupOf J := (MulAut.conj x⁻¹).toMonoidHom.comp j
  have hj' (s : S) (y : unitaryGroupOf J) : j' s * (x⁻¹ * y) = x⁻¹ * (j s * y) := by
    simp [j', mul_assoc]
  have hbound (y : unitaryGroupOf J) : (∫⁻ s, φ (j s * y) ∂ν) ≤
      (C * K.toNNReal * B : ℝ≥0) * ∫⁻ z, ‖W z‖ₑ ^ 2 ∂μq := by
    have horbit : (∫⁻ s, F (j' s * (x⁻¹ * y)) ∂ν) ≤
        ENNReal.ofReal K * ν {s | ‖((x⁻¹ * j s * x).val : Matrix n n 𝕜) - 1‖ ≤ 1} := by
      simpa [j', F, K, d] using
        lintegral_norm_mul_rpow_neg_le_of_isMulRightInvariant ν hJ j' (x⁻¹ * y) hp
    simp only [φ, lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.coe_mul,
      ENNReal.ofNNReal_toNNReal, mul_assoc]
    apply mul_le_mul_right _ _
    rw [lintegral_congr fun s ↦ congrArg F (hj' s y).symm]
    exact horbit.trans (mul_le_mul_right hball _)
  have hne : (∫⁻ y, ‖W y‖ₑ ^ 2 ∂μq) ≠ 0 := by
    intro h
    exact hpos (nonpos_iff_eq_zero.mp (by simpa only [h, mul_zero] using hball))
  obtain ⟨c, A, a, hn, hD⟩ :=
    hunfold.exists_smul_lintegral_orbital_majorant hφ N hne hfinite hdecay hbound
  refine ⟨c, A, a, hn, { hD with bound_mul_lintegral_le := ?_ }⟩
  have hcharge := hD.bound_mul_lintegral_le
  have hleft : (∫⁻ g, φ g ∂μ) = ∫⁻ g, C * F g ∂μ :=
    lintegral_mul_left_eq_self (fun g ↦ C * F g) x⁻¹
  simpa only [hleft, ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal, K, d, F] using hcharge

end Matrix.unitaryGroupOf
