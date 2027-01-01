/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Characteristic numbers depend continuously on the curvature

Let `χ_f(A) = ∫_Ω f(F ∧ ⋯ ∧ F)` be the characteristic number of a potential `A` with weak curvature
`F` in dimension `d = 2k` (`TauCeti.CompactMatrixStructureGroup.characteristicNumber`). For two
potentials with curvatures `F` and `F'` in `L^{d/2} = L^k`,

`|χ_f(A) - χ_f(A')| ≤ C_f (‖F‖ + ‖F'‖)ᵏ⁻¹ ‖F - F'‖`

with `L^k` norms, so `χ_f` is Lipschitz on sets of potentials whose curvatures are bounded in
`L^{d/2}`. Here `C_f = (2k)! / 2ᵏ ‖f‖ k`
(`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.abs_characteristicNumber_sub_le`). In
particular `χ_f(A)` is the limit of `χ_f(Aᵢ)` if the curvatures converge in `L^{d/2}`
(`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.tendsto_characteristicNumber`); the potentials
themselves do not have to converge.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

namespace CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] {k : ℕ}
  {μ : Measure E} {Ω : Opens E} {e : OrthonormalBasis (Fin (2 * k)) ℝ E}
  {f : S.NormedLieAlgebra [×k]→L[ℝ] ℝ} {A A' : E → E →L[ℝ] S.NormedLieAlgebra}
  {F F' : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

variable [BorelSpace E]

/-- **The characteristic number is locally Lipschitz in the critical norm of the curvature**, with a
Lipschitz constant that is uniform on sets of bounded critical norm: for potentials `A` and `A'`
with curvatures `F` and `F'` in `L^k = L^{d/2}`,
`|χ_f(A) - χ_f(A')| ≤ (2k)! / 2ᵏ ‖f‖ k (‖F‖ + ‖F'‖)ᵏ⁻¹ ‖F - F'‖`. -/
theorem HasCurvatureOn.abs_characteristicNumber_sub_le (h : S.HasCurvatureOn Ω A F μ)
    (h' : S.HasCurvatureOn Ω A' F' μ) (hF : MemLp F k (μ.restrict Ω))
    (hF' : MemLp F' k (μ.restrict Ω)) :
    |S.characteristicNumber Ω e f A μ - S.characteristicNumber Ω e f A' μ| ≤
      (2 * k).factorial / 2 ^ k * ‖f‖ * k *
        ((lpNorm F k (μ.restrict Ω) + lpNorm F' k (μ.restrict Ω)) ^ (k - 1) *
          lpNorm (F - F') k (μ.restrict Ω)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [h.characteristicNumber_eq, h'.characteristicNumber_eq,
      ContinuousMultilinearMap.bilinearWedgePow_zero_apply]
  have hint := MemLp.integrable_norm_add_norm_pow_mul_norm_sub (f := F) (g := F') hF hF' hk
  have hle := MemLp.integral_norm_add_norm_pow_mul_norm_sub_le (f := F) (g := F') hF hF' hk
  rw [h.characteristicNumber_eq, h'.characteristicNumber_eq,
    ← integral_sub (h.integrableOn_bilinearWedgePow hF hk e f)
      (h'.integrableOn_bilinearWedgePow hF' hk e f), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hint.const_mul ((2 * k).factorial / 2 ^ k * ‖f‖ * k))
    (.of_forall fun x => ?_)).trans ?_
  · exact f.norm_bilinearWedgePow_apply_sub_le (F x) (F' x) fun i => (e.norm_eq_one i).le
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- **Continuity of characteristic numbers**: if the curvatures `Fᵢ` of the potentials `Aᵢ` converge
in `L^k = L^{d/2}` to the curvature `F` of `A`, then `χ_f(Aᵢ) → χ_f(A)`. -/
theorem HasCurvatureOn.tendsto_characteristicNumber {ι : Type*} {l : Filter ι}
    {a : ι → E → E →L[ℝ] S.NormedLieAlgebra} {G : ι → E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
    (h : S.HasCurvatureOn Ω A F μ) (hG : ∀ᶠ i in l, S.HasCurvatureOn Ω (a i) (G i) μ)
    (hF : MemLp F k (μ.restrict Ω))
    (hlim : Tendsto (fun i => eLpNorm (G i - F) k (μ.restrict Ω)) l (𝓝 0)) :
    Tendsto (fun i => S.characteristicNumber Ω e f (a i) μ) l
      (𝓝 (S.characteristicNumber Ω e f A μ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine tendsto_nhds_of_eventually_eq (hG.mono fun i hi => ?_)
    simp [h.characteristicNumber_eq, hi.characteristicNumber_eq,
      ContinuousMultilinearMap.bilinearWedgePow_zero_apply]
  have hk1 : (1 : ℝ≥0∞) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  set N := lpNorm F k (μ.restrict Ω)
  have hlim' : Tendsto (fun i => lpNorm (G i - F) k (μ.restrict Ω)) l (𝓝 0) := by
    simp only [← toReal_eLpNorm]
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  have hbound : Tendsto (fun i => (2 * k).factorial / 2 ^ k * ‖f‖ * k *
      ((N + lpNorm (G i - F) k (μ.restrict Ω) + N) ^ (k - 1) *
        lpNorm (G i - F) k (μ.restrict Ω))) l (𝓝 0) := by
    simpa using ((((hlim'.const_add N).add_const N).pow (k - 1)).mul hlim').const_mul
      ((2 * k).factorial / 2 ^ k * ‖f‖ * k)
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hbound)
  filter_upwards [hG, hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hi hfin
  have hGi : MemLp (G i) k (μ.restrict Ω) := (memLp_sub_iff_memLp_left (f := G i) (g := F) hF).1
    ((memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast hk)).2 hfin)
  have hle := lpNorm_le_lpNorm_add_lpNorm_sub' (f := G i) hF hk1
  rw [Real.dist_eq]
  refine (hi.abs_characteristicNumber_sub_le h hGi hF).trans ?_
  have hN : 0 ≤ N := lpNorm_nonneg
  have hGn : 0 ≤ lpNorm (G i) k (μ.restrict Ω) := lpNorm_nonneg
  have hsub : 0 ≤ lpNorm (G i - F) k (μ.restrict Ω) := lpNorm_nonneg
  gcongr

end CompactMatrixStructureGroup

end TauCeti
