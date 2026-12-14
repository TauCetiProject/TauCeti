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

/-- A UMD cube bound controls every finite cancellative Haar projection sum of a mean-zero
input in Bochner `Lᵖ`, for finite `p ≥ 1`. -/
theorem _root_.TauCeti.UMD.CubeBound.norm_haarProjectionFamily_partialSum_le
    (hC : UMD.CubeBound 𝕜 E p C) (hp : p ≠ ∞)
    (f : Lp E p (volume : Measure I)) (hf : ∫ x, f x = 0)
    (s : Finset ℕ) (hs : 0 ∉ s) :
    ‖(haarProjectionFamily 𝕜 E p).partialSum s f‖ ≤ C * ‖f‖ := by
  have hb := hC.eLpNorm_sum_haarFun_smul_smul_haarCoeff_le Fact.out hp
    (Lp.memLp f) hf s hs (fun _ ↦ 1) (by simp)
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
    (dense_haarProjectionFamily_finiteSumsOfRanges hp) (C := 1 + 2 * C)
  intro s
  apply ((haarProjectionFamily 𝕜 E p).partialSum s).opNorm_le_bound (by positivity)
  intro g
  let P := haarProjection 𝕜 E p 0
  have hP : ‖P‖ ≤ 1 := by
    simp only [P, haarProjection_zero]
    exact TauCeti.MeasureTheory.norm_condExpLp_le 𝕜 _ p volume
  have hPg : ‖P g‖ ≤ ‖g‖ := by simpa using P.le_of_opNorm_le hP g
  have hz : ∫ x, (g - P g) x = 0 := by
    apply (haarProjection_zero_eq_zero_iff (𝕜 := 𝕜) _).mp
    simp [P, map_sub]
  have he : (haarProjectionFamily 𝕜 E p).partialSum (s.erase 0) (g - P g) =
      (haarProjectionFamily 𝕜 E p).partialSum (s.erase 0) g := by
    rw [map_sub, sub_eq_self]
    simpa only [P, haarProjectionFamily_component, Finset.notMem_erase, ite_false] using
      (haarProjectionFamily 𝕜 E p).partialSum_component (s.erase 0) 0 g
  have hb := hC.norm_haarProjectionFamily_partialSum_le hp (g - P g) hz
    (s.erase 0) (by simp)
  rw [he] at hb
  have hsplit : (haarProjectionFamily 𝕜 E p).partialSum s g =
      (if 0 ∈ s then P g else 0) +
        (haarProjectionFamily 𝕜 E p).partialSum (s.erase 0) g := by
    rw [ProjectionFamily.partialSum_apply, ProjectionFamily.partialSum_apply]
    by_cases hs : 0 ∈ s
    · simpa only [hs, ite_true, haarProjectionFamily_component] using
        (Finset.add_sum_erase s (fun n ↦ haarProjection 𝕜 E p n g) hs).symm
    · simp [hs]
  rw [hsplit]
  have hfirst : ‖if 0 ∈ s then P g else 0‖ ≤ ‖g‖ := by
    split_ifs
    · exact hPg
    · simp
  calc
    _ ≤ ‖g‖ + C * ‖g - P g‖ := (norm_add_le _ _).trans (add_le_add hfirst hb)
    _ ≤ ‖g‖ + C * (‖g‖ + ‖g‖) := by gcongr; exact (norm_sub_le _ _).trans (by gcongr)
    _ = (1 + 2 * C) * ‖g‖ := by ring

end TauCeti.unitInterval
