/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.SobolevInequality
public import TauCeti.Analysis.Sobolev.Embedding
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
import TauCeti.Analysis.Sobolev.GraphStep.Density
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The Sobolev embedding of vector-valued `W^{1,p}`

Let `E` be a real inner product space of finite dimension `d` with its Lebesgue measure, and let
`F` be a real Hilbert space. The space `W^{1,p}(E; F)` is the weak-derivative graph
`TauCeti.WeakDerivStep` over `Lᵖ(E; F)`. For `1 ≤ p` and `1/p⋆ + 1/d = 1/p` with `p⋆ < ∞`, this file
proves the Gagliardo–Nirenberg–Sobolev inequality

`‖u‖_{p⋆} ≤ C(d, p) ‖Du‖_p`, `C(d, p) = TauCeti.sobolevConst d p`,

on `W^{1,p}(E; F)`, and bundles the embedding into `L^{p⋆}(E; F)`. The constant does not depend on
`F`, whose dimension may be infinite. In dimension three this gives `H¹ ⊂ L⁶` for vector fields,
with a bound by the gradient alone.

The inequality holds for smooth compactly supported fields, which are dense in `W^{1,p}(E; F)`
(`TauCeti.WeakDerivStep.induction_on_contDiff_hasCompactSupport`), and the set where it holds is
closed. The scalar case on domains is in `TauCeti.Analysis.Sobolev.Embedding` and
`TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding`.

## Main declarations

* `TauCeti.WeakDerivStep.eLpNorm_prev_le_sobolevConst_mul_enorm_weakFDeriv`: the inequality.
* `TauCeti.WeakDerivStep.sobolevEmbeddingTopL`: the embedding, with its representative, its bound
  by the weak derivative, and its injectivity.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.6.1, Theorem 1.
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open Filter MeasureTheory Module TopologicalSpace
open scoped ENNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The Gagliardo–Nirenberg–Sobolev inequality on `W^{1,p}(E; F)`**, for a real Hilbert space `F`.
If `1 ≤ p` and the Sobolev conjugate `p⋆ < ∞` satisfies `1/p⋆ + 1/d = 1/p`, where `d` is the
dimension of `E`, then `‖u‖_{p⋆} ≤ C(d, p) ‖Du‖_p` with `C(d, p) = TauCeti.sobolevConst d p`. -/
theorem eLpNorm_prev_le_sobolevConst_mul_enorm_weakFDeriv (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p ((volume : Measure E).restrict (⊤ : Opens E))))) :
    eLpNorm ⇑(prev _ u) pstar volume ≤ sobolevConst (finrank ℝ E) p.toReal * ‖weakFDeriv _ u‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  rw [← eLpNorm_restrict_coe_opens_top]
  refine induction_on_contDiff_hasCompactSupport hp (P := fun u ↦ eLpNorm ⇑(prev _ u) pstar
    (volume.restrict (⊤ : Opens E)) ≤ sobolevConst (finrank ℝ E) p.toReal * ‖weakFDeriv _ u‖ₑ) u
    ?_ ?_
  · -- Convergence in `W^{1,p}` implies convergence in measure, along which `‖·‖_{p⋆}` is lower
    -- semicontinuous.
    refine IsSeqClosed.isClosed fun v u hv hvu ↦ ?_
    have hD : Tendsto (fun n ↦ (sobolevConst (finrank ℝ E) p.toReal : ℝ≥0∞) *
        ‖weakFDeriv _ (v n)‖ₑ) atTop
        (𝓝 (sobolevConst (finrank ℝ E) p.toReal * ‖weakFDeriv _ u‖ₑ)) :=
      ENNReal.Tendsto.const_mul
        ((continuous_eNorm.tendsto _).comp (tendsto_iff_prev_weakFDeriv.1 hvu).2)
        (.inr ENNReal.coe_ne_top)
    refine le_of_forall_gt_imp_ge_of_dense fun K hK ↦ eLpNorm_le_of_tendstoInMeasure
      ((hD.eventually_le_const hK).mono fun n hn ↦ (hv n).trans hn)
      (tendstoInMeasure_of_tendsto_Lp (tendsto_iff_prev_weakFDeriv.1 hvu).1)
      fun n ↦ Lp.aestronglyMeasurable _
  · intro v φ hφ hφc hv
    have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    have hD : ⇑(weakFDeriv _ v) =ᵐ[volume.restrict (⊤ : Opens E)] fderiv ℝ φ :=
      ((hasWeakFDerivOn_base_prev _ v).congr_ae hv).ae_eq hφ₁.contDiffOn.hasWeakFDerivOn_fderiv
    have hreal := toReal_inv_add_inv_eq_inv hp0 hexp
    have h := eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv (p := p.toNNReal)
      (p' := pstar.toNNReal) hφ₁ hφc
      (by rw [← ENNReal.coe_le_coe, ENNReal.coe_one, ENNReal.coe_toNNReal hp]; exact Fact.out)
      (Nat.pos_of_ne_zero (ne_zero_of_inv_add_inv_eq_inv hp0 hexp))
      (by rw [NNReal.coe_inv, ENNReal.coe_toNNReal_eq_toReal, ENNReal.coe_toNNReal_eq_toReal]
          linarith)
    rw [ENNReal.coe_toNNReal hpstar, ENNReal.coe_toNNReal hp,
      ENNReal.coe_toNNReal_eq_toReal] at h
    rwa [eLpNorm_congr_ae hv, Lp.eNorm_def, eLpNorm_congr_ae hD, eLpNorm_restrict_coe_opens_top,
      eLpNorm_restrict_coe_opens_top]

/-- An element of `W^{1,p}(E; F)` is in `L^{p⋆}`. -/
theorem memLp_prev_of_inv_add_inv_eq_inv (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p ((volume : Measure E).restrict (⊤ : Opens E))))) :
    MemLp ⇑(prev _ u) pstar volume := by
  have hps : pstar ≠ 0 := ENNReal.inv_ne_top.1 (ne_top_of_le_ne_top
    (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne')
    (le_self_add.trans_eq hexp))
  exact (memLp_iff_eLpNorm_of_ne_zero hps).2 <|
    (eLpNorm_prev_le_sobolevConst_mul_enorm_weakFDeriv hpstar hexp u).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)

/-- The Gagliardo–Nirenberg–Sobolev inequality for the class in `L^{p⋆}`. -/
private theorem norm_toLp_prev_le (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖(memLp_prev_of_inv_add_inv_eq_inv hpstar hexp u).toLp _‖ ≤
      sobolevConst (finrank ℝ E) p.toReal * ‖weakFDeriv _ u‖ := by
  rw [Lp.norm_toLp]
  simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top)
    (eLpNorm_prev_le_sobolevConst_mul_enorm_weakFDeriv hpstar hexp u)

variable [Fact (1 ≤ pstar)]

/-- **The Sobolev embedding `W^{1,p}(E; F) → L^{p⋆}(E; F)`** on the whole space, for a real Hilbert
space `F`, `1 ≤ p` and `1/p⋆ + 1/d = 1/p` with `p⋆ < ∞`, where `d` is the dimension of `E`. It does
not change the field (`TauCeti.WeakDerivStep.coeFn_sobolevEmbeddingTopL`), and it is bounded by the
weak derivative alone (`TauCeti.WeakDerivStep.norm_sobolevEmbeddingTopL_apply_le`). For real-valued
functions this is `TauCeti.W1p.sobolevEmbeddingTopL`. -/
def sobolevEmbeddingTopL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
      Lp F pstar (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun u := (memLp_prev_of_inv_add_inv_eq_inv hpstar hexp u).toLp _
      map_add' u v := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Measure.ae_le_ae_restrict_coe_opens_top ?_)
        rw [prev_add]
        exact Lp.coeFn_add _ _
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Measure.ae_le_ae_restrict_coe_opens_top ?_)
        rw [prev_smul]
        exact Lp.coeFn_smul _ _ }
    (sobolevConst (finrank ℝ E) p.toReal) fun u ↦
      (norm_toLp_prev_le hpstar hexp u).trans (by gcongr; exact norm_weakFDeriv_le _ u)

/-- The Sobolev embedding does not change the field. -/
theorem coeFn_sobolevEmbeddingTopL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ⇑(sobolevEmbeddingTopL hpstar hexp u) =ᵐ[volume] ⇑(prev _ u) :=
  (memLp_prev_of_inv_add_inv_eq_inv hpstar hexp u).coeFn_toLp

/-- **The Gagliardo–Nirenberg–Sobolev inequality** for the Sobolev embedding:
`‖u‖_{p⋆} ≤ C(d, p) ‖Du‖_p` with `C(d, p) = TauCeti.sobolevConst d p`. -/
theorem norm_sobolevEmbeddingTopL_apply_le (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖sobolevEmbeddingTopL hpstar hexp u‖ ≤
      sobolevConst (finrank ℝ E) p.toReal * ‖weakFDeriv _ u‖ :=
  norm_toLp_prev_le hpstar hexp u

/-- The Sobolev embedding is injective. -/
theorem sobolevEmbeddingTopL_injective (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    Function.Injective (sobolevEmbeddingTopL (E := E) (F := F) hpstar hexp) := fun u v h ↦ by
  refine ext (Lp.ext ?_)
  rw [Measure.ae_restrict_coe_opens_top]
  exact (coeFn_sobolevEmbeddingTopL hpstar hexp u).symm.trans
    (h ▸ coeFn_sobolevEmbeddingTopL hpstar hexp v)

end TauCeti.WeakDerivStep
