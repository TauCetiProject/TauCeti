/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.UMD
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Projection

/-!
# Unconditional Banach-valued Haar expansions

A finite UMD cube bound implies unconditional convergence of the Bochner Haar expansion
on the unit interval. The constant component is retained. This permits bounded rearrangements
of cancellative Haar components, such as Haar shifts, to be constructed by summing their
finite approximations.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti.unitInterval

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

/-- Ordered Haar projection sums, including the mean component, are contractive
in Bochner `Lᵖ` for `p ≥ 1`. -/
theorem norm_haarProjectionFamily_partialSum_range_le
    (f : Lp E p (volume : Measure I)) (n : ℕ) :
    ‖(haarProjectionFamily 𝕜 E p).partialSum (Finset.range n) f‖ ≤ ‖f‖ := by
  have hb := eLpNorm_sum_range_haarFun_smul_haarCoeff_le Fact.out (Lp.memLp f) n
  rw [← eLpNorm_congr_ae
    (haarProjectionFamily_partialSum_ae_eq (𝕜 := 𝕜) (Finset.range n) f)] at hb
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hb

/-- A UMD cube bound controls every finite Haar projection sum, including the mean component,
in Bochner `Lᵖ`, for finite `p ≥ 1`. -/
theorem _root_.TauCeti.UMD.CubeBound.norm_haarProjectionFamily_partialSum_le
    (hC : UMD.CubeBound 𝕜 E p C) (hp : p ≠ ∞)
    (f : Lp E p (volume : Measure I)) (s : Finset ℕ) :
    ‖(haarProjectionFamily 𝕜 E p).partialSum s f‖ ≤ C * ‖f‖ := by
  have hb := hC.eLpNorm_sum_haarFun_smul_smul_haarCoeff_le Fact.out hp
    (Lp.memLp f) s (fun _ ↦ 1) (by simp)
  simp only [one_smul] at hb
  rw [← eLpNorm_congr_ae (haarProjectionFamily_partialSum_ae_eq (𝕜 := 𝕜) s f)] at hb
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (by finiteness) hb

/-- A UMD cube bound gives unconditional convergence of the entire Bochner Haar expansion,
including its mean, at every finite exponent `p ≥ 1`. -/
theorem _root_.TauCeti.UMD.CubeBound.hasSum_haarProjection
    (hC : UMD.CubeBound 𝕜 E p C) (hp : p ≠ ∞)
    (f : Lp E p (volume : Measure I)) :
    HasSum (fun n ↦ haarProjection 𝕜 E p n f) f := by
  classical
  simp only [← haarProjectionFamily_component (𝕜 := 𝕜)]
  apply ProjectionFamily.Unconditional.hasSum (D := haarProjectionFamily 𝕜 E p) (x := f)
  apply (haarProjectionFamily 𝕜 E p).unconditional_of_dense_of_bound
    (dense_haarProjectionFamily_finiteSumsOfRanges hp) (C := C)
  intro s
  exact ((haarProjectionFamily 𝕜 E p).partialSum s).opNorm_le_bound (by positivity)
    fun g ↦ hC.norm_haarProjectionFamily_partialSum_le hp g s

end TauCeti.unitInterval
