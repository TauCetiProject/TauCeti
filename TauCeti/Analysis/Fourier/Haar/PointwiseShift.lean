/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Shift
public import TauCeti.Analysis.Fourier.Haar.BlockShift
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Reflexive
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Reflexive
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Trim
import TauCeti.Probability.Martingale.Convergence.RadonNikodym

/-!
# Almost everywhere convergence of Petermichl shifts

The ordered partial sums of the Petermichl shift are a martingale for the dyadic
filtration sampled at twice the Haar index. For mean-zero Bochner inputs, finite upper
and lower randomized martingale bounds therefore give almost everywhere convergence
of these sums. The limit has the same product bound as the finite shifts. Complex
Banach spaces are treated as real spaces, and all randomizations use real signs.

This gives a pointwise realization of the Haar shift on the unit interval, before
transferring shifts to translated and dilated intervals on the line. No separability
of the Banach fibre is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (Petermichl's shift).
-/

public noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti.unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompleteSpace E]

/-- Finite upper and lower real-sign randomized martingale bounds give almost everywhere
convergence of the Petermichl shift of every mean-zero Bochner `Lᵖ` input, with the
product bound on its limit. This holds for every finite exponent at least one. -/
theorem exists_ae_tendsto_petermichlPartialSum_haarCoeff {p : ℝ≥0∞} {A B : ℝ≥0}
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : I → E} (hf : MemLp f p)
    (hmean : ∫ x, f x = 0) :
    ∃ g : I → E, MemLp g p ∧ eLpNorm g p volume ≤ (A * B : ℝ≥0) * eLpNorm f p volume ∧
      ∀ᵐ x, Tendsto (fun N ↦ petermichlPartialSum (fun n ↦ haarCoeff f (n + 1)) N x)
        atTop (𝓝 (g x)) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hR : @HasRNPWith I (⨆ n, petermichlFiltration n) E _ _
      (volume.trim (iSup_le petermichlFiltration.le)) :=
    (hasRNPWith_of_surjective_inclusionInDoubleDual
      (hB.surjective_inclusionInDoubleDual (𝕜 := ℝ) hp_top) (volume : Measure I)).trim
        (iSup_le petermichlFiltration.le)
  have hbound (N : ℕ) :
      eLpNorm (petermichlPartialSum (fun n ↦ haarCoeff f (n + 1)) N) p volume ≤
        (A * B : ℝ≥0) * eLpNorm f p volume := by
    -- Petermichl's generator is the depth-one block generator with alternating signs.
    have hg (n : ℕ) (x : I) : haarBlockGenerator 1 (fun j ↦ (-1 : ℝ) ^ j) n x =
        haarFun (2 * (n + 1)) x - haarFun (2 * (n + 1) + 1) x := by
      rw [haarBlockGenerator_one_depth]
      simp [pow_succ, pow_mul, sub_eq_add_neg]
    simpa only [petermichlPartialSum_def, ← Fin.sum_univ_eq_sum_range, hg] using
      eLpNorm_sum_haarBlockGenerator_smul_haarCoeff_le (r := 1) (a := fun j ↦ (-1 : ℝ) ^ j)
        (fun j _ ↦ by simp) hA hB hp hp_top hf hmean N
  have htop : (A * B : ℝ≥0) * eLpNorm f p volume ≠ ∞ := by finiteness
  have hm := martingale_petermichlPartialSum (fun n ↦ haarCoeff f (n + 1))
  obtain ⟨g, -, hg, hlim⟩ :=
    hm.exists_ae_tendsto_of_hasRNPWith_of_eLpNorm_le hR hp hbound htop
  refine ⟨g, ?_, hg, hlim⟩
  exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    (hg.trans_lt (lt_top_iff_ne_top.mpr htop))

end TauCeti.unitInterval
