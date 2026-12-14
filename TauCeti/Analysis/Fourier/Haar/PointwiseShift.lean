/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Shift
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

/-- The first `N` Petermichl terms, with `c n` the coefficient of the parent Haar
function numbered `n + 1`. The constant Haar function has no shifted term. -/
def petermichlPartialSum (c : ℕ → E) (N : ℕ) (x : I) : E :=
  ∑ n ∈ Finset.range N,
    (haarFun (2 * (n + 1)) x - haarFun (2 * (n + 1) + 1) x) • c n

/-- The finite-sum formula for a Petermichl partial sum. -/
theorem petermichlPartialSum_def (c : ℕ → E) (N : ℕ) :
    petermichlPartialSum c N = fun x ↦ ∑ n ∈ Finset.range N,
      (haarFun (2 * (n + 1)) x - haarFun (2 * (n + 1) + 1) x) • c n := (rfl)

/-- The empty Petermichl sum vanishes. -/
@[simp]
theorem petermichlPartialSum_zero (c : ℕ → E) : petermichlPartialSum c 0 = 0 := by
  ext x
  simp [petermichlPartialSum_def]

/-- Zero coefficients give the zero Petermichl sum. -/
@[simp]
theorem petermichlPartialSum_zero_left (N : ℕ) :
    petermichlPartialSum (0 : ℕ → E) N = 0 := by
  ext x
  simp [petermichlPartialSum_def]

/-- Successive Petermichl partial sums differ by one shifted Haar term. -/
theorem petermichlPartialSum_succ (c : ℕ → E) (N : ℕ) (x : I) :
    petermichlPartialSum c (N + 1) x = petermichlPartialSum c N x +
      (haarFun (2 * (N + 1)) x - haarFun (2 * (N + 1) + 1) x) • c N := by
  simp only [petermichlPartialSum_def, Finset.sum_range_succ]

variable [CompleteSpace E]

/-- Ordered Petermichl sums with arbitrary Banach-valued coefficients form a martingale.
At time `N`, all children of the first `N` parent Haar functions have been revealed. -/
theorem martingale_petermichlPartialSum (c : ℕ → E) :
    Martingale (petermichlPartialSum c)
      (dyadicFiltration.comp (τ := fun n : ℕ ↦ 2 * (n + 1))
        ((monotone_id.add_const 1).const_mul (by norm_num : (0 : ℕ) ≤ 2))) volume := by
  have hi (n : ℕ) : Integrable
      (fun x ↦ (haarFun (2 * (n + 1)) x - haarFun (2 * (n + 1) + 1) x) • c n) :=
    (((memLp_haarFun 1 _).integrable le_rfl).sub
      ((memLp_haarFun 1 _).integrable le_rfl)).smul_const _
  have hsum (N : ℕ) : Integrable (petermichlPartialSum c N) := by
    rw [petermichlPartialSum_def]
    exact integrable_finsetSum _ fun n _ ↦ hi n
  apply martingale_of_setIntegral_eq_succ
  · intro N
    rw [petermichlPartialSum_def]
    apply Finset.stronglyMeasurable_fun_sum
    intro n hn
    have hn' := Finset.mem_range.mp hn
    have hm (k : ℕ) (hk : k + 1 ≤ 2 * (N + 1)) :
        Measurable[dyadicFiltration (2 * (N + 1))] (haarFun k) :=
      (measurable_haarFun_dyadicFiltration k).mono (dyadicFiltration.mono hk) le_rfl
    exact (((hm (2 * (n + 1)) (by omega)).sub
      (hm (2 * (n + 1) + 1) (by omega))).stronglyMeasurable.mono
        (Filtration.comp_apply dyadicFiltration
          ((monotone_id.add_const 1).const_mul (by norm_num : (0 : ℕ) ≤ 2)) N).ge).smul_const (c n)
  · intro N
    exact hsum N
  · intro N A hA
    simp only [Filtration.measurableSet_comp_iff] at hA
    simp only [petermichlPartialSum_succ]
    rw [integral_add (hsum N).integrableOn
      (hi N).integrableOn, integral_smul_const,
      integral_sub ((memLp_haarFun 1 _).integrable le_rfl).integrableOn
        ((memLp_haarFun 1 _).integrable le_rfl).integrableOn,
      setIntegral_haarFun_eq_zero (by omega) le_rfl hA,
      setIntegral_haarFun_eq_zero (by omega) (by omega) hA]
    simp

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
  let F := dyadicFiltration.comp (τ := fun n : ℕ ↦ 2 * (n + 1))
    ((monotone_id.add_const 1).const_mul (by norm_num : (0 : ℕ) ≤ 2))
  have hR : @HasRNPWith I (⨆ n, F n) E _ _ (volume.trim (iSup_le F.le)) :=
    (hasRNPWith_of_surjective_inclusionInDoubleDual
      (hB.surjective_inclusionInDoubleDual (𝕜 := ℝ) hp_top) (volume : Measure I)).trim
        (iSup_le F.le)
  have hbound (N : ℕ) :
      eLpNorm (petermichlPartialSum (fun n ↦ haarCoeff f (n + 1)) N) p volume ≤
        (A * B : ℝ≥0) * eLpNorm f p volume := by
    simpa only [petermichlPartialSum_def, ← Fin.sum_univ_eq_sum_range] using
      eLpNorm_sum_haarFun_two_mul_sub_haarFun_two_mul_add_one_smul_haarCoeff_le
        hA hB hp hp_top hf hmean N
  have htop : (A * B : ℝ≥0∞) * eLpNorm f p volume ≠ ∞ := by finiteness
  have hm := martingale_petermichlPartialSum (fun n ↦ haarCoeff f (n + 1))
  obtain ⟨g, -, hg, hlim⟩ :=
    hm.exists_ae_tendsto_of_hasRNPWith_of_eLpNorm_le hR hp hbound htop
  refine ⟨g, ?_, hg, hlim⟩
  exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    (hg.trans_lt (lt_top_iff_ne_top.mpr htop))

end TauCeti.unitInterval
