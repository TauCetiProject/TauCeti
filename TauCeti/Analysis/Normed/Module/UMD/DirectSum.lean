/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.DirectSum

/-!
# Optimal UMD constants of ℓᵖ direct sums

At the matching finite exponent, an ℓᵖ direct sum admits a cube bound precisely when every
coordinate space admits that same bound. Consequently its optimal constant is the supremum
of the coordinate constants. The index set is arbitrary, including the empty set, and the
supremum may be infinite. No completeness assumption on the coordinate spaces is required.

These identities allow uniform component estimates to pass to an infinite direct sum and
allow a family of unbounded component constants to obstruct unconditionality of the sum.
The scalar phases are those of `CubeBound`, so the statements apply to both real signs and
complex phases.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 291–294.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 ι : Type*} [NormedField 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- At the matching finite exponent, a constant is admissible on an arbitrary ℓᵖ direct sum
exactly when it is admissible on each coordinate space. -/
@[simp]
theorem cubeBound_lp_iff (hp : p ≠ ∞) {C : ℝ≥0} :
    CubeBound 𝕜 (lp E p) p C ↔ ∀ i, CubeBound 𝕜 (E i) p C := by
  classical
  constructor
  · intro h i
    let T : E i →ₗᵢ[𝕜] lp E p :=
      { toLinearMap := lp.lsingle p i
        norm_map' := lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) i }
    exact h.of_linearIsometry T
  · intro h
    rw [cubeBound_iff]
    intro n v c hc
    have hr : 0 < p.toReal := ENNReal.toReal_pos
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    have hcoord (w : (k : ℕ) → (Fin k → Bool) → lp E p) (i : ι) :
        (fun a ↦ paleyWalshCube (0 : lp E p) w n a i) =
          paleyWalshCube 0 (fun k a ↦ w k a i) n := by
      funext a
      simpa only [map_zero, lp.evalₗ_apply] using
        map_paleyWalshCube (lp.evalₗ (𝕜 := 𝕜) E p i) 0 w n a
    rw [← ENNReal.rpow_le_rpow_iff hr, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      eLpNorm_lp_rpow_eq_tsum hp, eLpNorm_lp_rpow_eq_tsum hp,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hr.le, hcoord, hcoord]
    simpa only [lp.coeFn_smul, Pi.smul_apply] using
      ENNReal.rpow_le_rpow (cubeBound_iff.mp (h i) n (fun k a ↦ v k a i) c hc) hr.le

/-- The optimal cube constant of an arbitrary ℓᵖ direct sum, at the matching finite exponent,
is the supremum of its coordinate constants. This includes infinite constants and empty
index sets. -/
@[simp]
theorem beta_lp (hp : p ≠ ∞) : beta 𝕜 (lp E p) p = ⨆ i, beta 𝕜 (E i) p := by
  refine le_antisymm ?_ (le_beta_iff.mpr fun C h ↦ ?_)
  · by_cases htop : (⨆ i, beta 𝕜 (E i) p) = ∞
    · simp [htop]
    have hbound : CubeBound 𝕜 (lp E p) p (⨆ i, beta 𝕜 (E i) p).toNNReal := by
      apply (cubeBound_lp_iff hp).mpr
      intro i
      apply cubeBound_iff_beta_le.mpr
      rw [ENNReal.coe_toNNReal htop]
      exact le_iSup (fun i ↦ beta 𝕜 (E i) p) i
    simpa only [ENNReal.coe_toNNReal htop] using hbound.beta_le
  · exact iSup_le fun i ↦ ((cubeBound_lp_iff hp).mp h i).beta_le

end TauCeti.UMD
