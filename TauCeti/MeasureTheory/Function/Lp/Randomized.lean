/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
public import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Testing finite randomized operator estimates on a dense set

For finitely many bounded operators into a Bochner space, an estimate of their randomly
weighted sum can be tested on a dense set of inputs. The random coefficients need only
belong to the same scalar `Lᵖ` space; independence and probability normalization are
unnecessary. The output is measured on the product of space and the random parameter.

Finite synthesis into the iterated Bochner space makes this a closed norm inequality.
This permits Fourier-core estimates to be extended without choosing pointwise convergent
representatives of approximating inputs.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {ι Ω α E Y D 𝕜 : Type*} [Fintype ι]
  [MeasurableSpace Ω] [MeasurableSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {μ : Measure α} {ν : Measure Ω} [SFinite μ] [SFinite ν]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A finite randomized estimate for bounded operators into `Lᵖ` extends from any dense
range, with the same constant. This includes exponent infinity and incomplete fibres. -/
theorem eLpNorm_sum_smul_apply_le_of_denseRange
    (T : ι → E →L[𝕜] Lp Y p μ) {r : ι → Ω → 𝕜}
    (hr : ∀ i, MemLp (r i) p ν) {e : D → E} (he : DenseRange e) {C : ℝ≥0}
    (h : ∀ a, eLpNorm (fun z : α × Ω ↦ ∑ i, r i z.2 • T i (e a) z.1)
      p (μ.prod ν) ≤ C * ‖e a‖ₑ) (f : E) :
    eLpNorm (fun z : α × Ω ↦ ∑ i, r i z.2 • T i f z.1) p (μ.prod ν) ≤
      C * ‖f‖ₑ := by
  let S (x : E) := synthesisLp hr (fun i ↦ T i x)
  have hS : Continuous S :=
    (continuous_synthesisLp hr).comp (continuous_pi fun i ↦ (T i).continuous)
  have hnorm (x : E) : ‖S x‖ₑ =
      eLpNorm (fun z : α × Ω ↦ ∑ i, r i z.2 • T i x z.1) p (μ.prod ν) := by
    have hm : AEStronglyMeasurable
        (fun z : α × Ω ↦ ∑ i, r i z.2 • T i x z.1) (μ.prod ν) :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (hr i).aestronglyMeasurable.comp_snd.smul (Lp.aestronglyMeasurable (T i x)).comp_fst
    rw [eLpNorm_prod_eq_eLpNorm_eLpNorm_left hm, Lp.eNorm_def,
      ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable (S x))]
    apply eLpNorm_congr_ae
    filter_upwards [coeFn_synthesisLp hr (fun i ↦ T i x)] with ω hω
    rw [hω]
    exact Lp.eNorm_sum_smul_eq_eLpNorm (fun i ↦ T i x) Finset.univ (fun i ↦ r i ω)
  have hreal (x : E) : ‖S x‖ₑ ≤ C * ‖x‖ₑ ↔ ‖S x‖ ≤ C * ‖x‖ := by
    simp only [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (norm_nonneg x))]
  rw [← hnorm, hreal]
  refine he.induction_on f (isClosed_le hS.norm (continuous_const.mul continuous_norm)) ?_
  intro a
  exact (hreal (e a)).mp ((hnorm (e a)).symm ▸ h a)

end TauCeti
