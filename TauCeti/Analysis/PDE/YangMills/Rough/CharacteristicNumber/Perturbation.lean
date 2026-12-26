/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.NormPow
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Characteristic numbers depend continuously on the curvature

Let `χ_f(A) = ∫_Ω f(F ∧ ⋯ ∧ F)` be the characteristic number of a potential `A` with weak curvature
`F` in dimension `d = 2k` (`TauCeti.CompactMatrixStructureGroup.characteristicNumber`). For two
potentials with curvatures `F` and `F'` in `L^{d/2} = L^k`,

`|χ_f(A) - χ_f(A')| ≤ C_f (‖F‖ + ‖F'‖)ᵏ⁻¹ ‖F - F'‖`

with `L^k` norms, where `C_f = (2k)! / 2ᵏ ‖f‖ k`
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

omit [MeasurableSpace E] in
/-- **The pointwise difference of two characteristic densities**, evaluated on an orthonormal
basis: `|f(T ∧ ⋯ ∧ T) - f(T' ∧ ⋯ ∧ T')| ≤ (2k)! / 2ᵏ ‖f‖ k (‖T‖ + ‖T'‖)ᵏ⁻¹ ‖T - T'‖`. -/
theorem abs_bilinearWedgePow_apply_sub_le (e : OrthonormalBasis (Fin (2 * k)) ℝ E)
    (f : S.NormedLieAlgebra [×k]→L[ℝ] ℝ) (T T' : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) :
    |f.bilinearWedgePow T e - f.bilinearWedgePow T' e| ≤
      (2 * k).factorial / 2 ^ k * ‖f‖ * k * ((‖T‖ + ‖T'‖) ^ (k - 1) * ‖T - T'‖) := by
  have h := (f.bilinearWedgePow T - f.bilinearWedgePow T').le_opNorm e
  simp only [e.norm_eq_one, Finset.prod_const_one, mul_one, Real.norm_eq_abs,
    _root_.sub_apply] at h
  refine (h.trans (f.norm_bilinearWedgePow_sub_le T T')).trans ?_
  have hmax : max ‖T‖ ‖T'‖ ≤ ‖T‖ + ‖T'‖ := max_le_add_of_nonneg (norm_nonneg T) (norm_nonneg T')
  rw [mul_assoc _ (k : ℝ), mul_assoc (k : ℝ)]
  gcongr

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- **The characteristic number is Lipschitz in the critical norm of the curvature**: for potentials
`A` and `A'` with curvatures `F` and `F'` in `L^k = L^{d/2}`,
`|χ_f(A) - χ_f(A')| ≤ (2k)! / 2ᵏ ‖f‖ k (‖F‖ + ‖F'‖)ᵏ⁻¹ ‖F - F'‖`. -/
theorem HasCurvatureOn.abs_characteristicNumber_sub_le (h : S.HasCurvatureOn Ω A F μ)
    (h' : S.HasCurvatureOn Ω A' F' μ) (hF : MemLp F k (μ.restrict Ω))
    (hF' : MemLp F' k (μ.restrict Ω)) (hk : k ≠ 0) :
    |S.characteristicNumber Ω e f A μ - S.characteristicNumber Ω e f A' μ| ≤
      (2 * k).factorial / 2 ^ k * ‖f‖ * k *
        ((lpNorm F k (μ.restrict Ω) + lpNorm F' k (μ.restrict Ω)) ^ (k - 1) *
          lpNorm (F - F') k (μ.restrict Ω)) := by
  have hint := MemLp.integrable_add_norm_pow_mul_norm_sub (f := F) (g := F') hF hF' hk
  have hle := MemLp.integral_add_norm_pow_mul_norm_sub_le (f := F) (g := F') hF hF' hk
  rw [h.characteristicNumber_eq, h'.characteristicNumber_eq,
    ← integral_sub (h.integrableOn_bilinearWedgePow hF hk e f)
      (h'.integrableOn_bilinearWedgePow hF' hk e f), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hint.const_mul ((2 * k).factorial / 2 ^ k * ‖f‖ * k))
    (.of_forall fun x => ?_)).trans ?_
  · exact abs_bilinearWedgePow_apply_sub_le e f (F x) (F' x)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- **Continuity of characteristic numbers**: if the curvatures `Fᵢ` of the potentials `Aᵢ` converge
in `L^k = L^{d/2}` to the curvature `F` of `A`, then `χ_f(Aᵢ) → χ_f(A)`. -/
theorem HasCurvatureOn.tendsto_characteristicNumber {ι : Type*} {l : Filter ι}
    {a : ι → E → E →L[ℝ] S.NormedLieAlgebra} {G : ι → E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
    (h : S.HasCurvatureOn Ω A F μ) (hG : ∀ᶠ i in l, S.HasCurvatureOn Ω (a i) (G i) μ)
    (hF : MemLp F k (μ.restrict Ω)) (hk : k ≠ 0)
    (hlim : Tendsto (fun i => eLpNorm (G i - F) k (μ.restrict Ω)) l (𝓝 0)) :
    Tendsto (fun i => S.characteristicNumber Ω e f (a i) μ) l
      (𝓝 (S.characteristicNumber Ω e f A μ)) := by
  have hk1 : (1 : ℝ≥0∞) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  set N := lpNorm F k (μ.restrict Ω)
  have hlim' : Tendsto (fun i => lpNorm (G i - F) k (μ.restrict Ω)) l (𝓝 0) := by
    simpa [Function.comp_def, toReal_eLpNorm] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  rw [tendsto_iff_dist_tendsto_zero]
  have hbound : Tendsto (fun i => (2 * k).factorial / 2 ^ k * ‖f‖ * k *
      ((N + lpNorm (G i - F) k (μ.restrict Ω) + N) ^ (k - 1) *
        lpNorm (G i - F) k (μ.restrict Ω))) l (𝓝 0) := by
    simpa using ((((hlim'.const_add N).add_const N).pow (k - 1)).mul hlim').const_mul
      ((2 * k).factorial / 2 ^ k * ‖f‖ * k)
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hbound
  filter_upwards [hG, hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hi hfin
  have hGi : MemLp (G i) k (μ.restrict Ω) := (memLp_sub_iff_memLp_left hF).1
    ((memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast hk)).2 hfin)
  have hle := lpNorm_le_lpNorm_add_lpNorm_sub' (f := G i) hF hk1
  rw [Real.dist_eq]
  refine (hi.abs_characteristicNumber_sub_le h hGi hF hk).trans ?_
  gcongr

end CompactMatrixStructureGroup

end TauCeti
