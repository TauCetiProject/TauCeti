/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.DirectSum
public import TauCeti.Analysis.Normed.Module.UMD.Hilbert
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import Mathlib.Analysis.Normed.Lp.LpEquiv

/-!
# Upper UMD bounds for finite supremum-norm products

At a finite exponent `p ≥ 1`, common cube bounds on the coordinate spaces give a cube
bound on their supremum-norm product with loss at most `N ^ (1 / p.toReal)`, where `N`
is the number of coordinates. The estimate follows by changing the fibre norm to the
matching ℓᵖ norm and applying the direct-sum theorem. It includes the empty product and
zero coordinate spaces, and requires no completeness.

For real or complex scalar coordinates and `p > 1`, the sharp scalar Hilbert bound gives
`βₚ(ℓ∞ᴺ) ≤ N ^ (1 / p) * (max p (Real.conjExponent p) - 1)`.
Together with the lower estimates in `TauCeti.Analysis.Normed.Module.UMD.NonUMD`, this
provides quantitative bounds on the growth of finite-dimensional UMD constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 4.2.19, pp. 294–296.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 ι : Type*} [NormedField 𝕜] [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Common coordinate cube bounds give a bound for the finite supremum-norm product,
with loss at most the number of coordinates to the power `1 / p.toReal`. The exponent
is finite; the index type may be empty. -/
theorem CubeBound.pi {C : ℝ≥0} (h : ∀ i, CubeBound 𝕜 (E i) p C) (hp : p ≠ ∞) :
    CubeBound 𝕜 (∀ i, E i) p (C * (Fintype.card ι : ℝ≥0) ^ (1 / p.toReal)) := by
  -- Mathlib's lpPiLpₗᵢ requires NontriviallyNormedField; here 𝕜 is any NormedField.
  -- Addition and scalar multiplication are pointwise on both wrappers, so their laws are rfl.
  let T : (∀ i, E i) →ₗ[𝕜] lp E p :=
    { toFun x := Equiv.lpPiLp.symm (WithLp.toLp p x)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hnorm (x : ∀ i, E i) : ‖T x‖ = ‖WithLp.toLp p x‖ := by
    rw [← equiv_lpPiLp_norm]
    exact congrArg norm (Equiv.apply_symm_apply Equiv.lpPiLp (WithLp.toLp p x))
  have hlo (x : ∀ i, E i) : ‖x‖ ≤ 1 * ‖T x‖ := by
    rw [one_mul, hnorm]
    exact PiLp.norm_ofLp_le (WithLp.toLp p x)
  have hhi (x : ∀ i, E i) :
      ‖T x‖ ≤ ((Fintype.card ι : ℝ≥0) ^ (1 / p.toReal)) * ‖x‖ := by
    rw [hnorm]
    simpa only [ENNReal.toReal_top, div_zero, sub_zero, PiLp.norm_toLp,
      NNReal.coe_rpow, NNReal.coe_natCast] using
      PiLp.norm_toLp_ofLp_le_card_rpow_mul_norm (WithLp.toLp ∞ x)
        (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' le_top (fun i ↦ norm_nonneg (x i))
  simpa only [one_mul] using
    ((cubeBound_lp_iff hp).2 h).of_norm_bounds
      (A := 1) (B := (Fintype.card ι : ℝ≥0) ^ (1 / p.toReal)) T hlo hhi

/-- The optimal cube constant of a finite supremum-norm product is at most
`N ^ (1 / p.toReal)` times the largest coordinate constant, at the matching finite
exponent. Infinite coordinate constants and the empty product are included. -/
theorem beta_pi_le_card_rpow_mul (hp : p ≠ ∞) :
    beta 𝕜 (∀ i, E i) p ≤
      (Fintype.card ι : ℝ≥0∞) ^ (1 / p.toReal) * ⨆ i, beta 𝕜 (E i) p := by
  by_cases hi : IsEmpty ι
  · simp [beta_of_indiscreteTopology]
  have : Nonempty ι := not_isEmpty_iff.mp hi
  have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  by_cases ht : (⨆ i, beta 𝕜 (E i) p) = ∞
  · simp [ht, (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hcard) (by simp)).ne']
  have hbound : ∀ i, CubeBound 𝕜 (E i) p (⨆ i, beta 𝕜 (E i) p).toNNReal := by
    intro i
    apply cubeBound_iff_beta_le.2
    rw [ENNReal.coe_toNNReal ht]
    exact le_iSup (fun i ↦ beta 𝕜 (E i) p) i
  have hb := (CubeBound.pi hbound hp).beta_le
  simpa only [ENNReal.coe_mul,
    ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.2 ENNReal.toReal_nonneg),
    ENNReal.coe_natCast, ENNReal.coe_toNNReal ht, mul_comm] using hb

/-- The dimension-dependent upper bound for the UMD constant of a finite real or
complex scalar supremum-norm space, at every real exponent `p > 1`. -/
theorem beta_pi_scalar_le {𝕜 : Type*} [RCLike 𝕜] (ι : Type*) [Fintype ι]
    {p : ℝ} (hp : 1 < p) :
    beta 𝕜 (ι → 𝕜) (.ofReal p) ≤
      (Fintype.card ι : ℝ≥0∞) ^ (1 / p) *
        .ofReal (max p (Real.conjExponent p) - 1) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  calc
    _ ≤ (Fintype.card ι : ℝ≥0∞) ^ (1 / (ENNReal.ofReal p).toReal) *
        ⨆ _ : ι, beta 𝕜 𝕜 (.ofReal p) := beta_pi_le_card_rpow_mul ENNReal.ofReal_ne_top
    _ ≤ _ := by
      rw [ENNReal.toReal_ofReal (zero_lt_one.trans hp).le]
      gcongr
      exact iSup_le fun _ ↦ beta_hilbert_le hp

end TauCeti.UMD
