/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
public import TauCeti.Analysis.Sobolev.Homogeneous
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Restrict
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Real fields with a finite homogeneous Sobolev seminorm of order one

Let `E` be a finite-dimensional real inner product space and `F` a real Hilbert space. The
homogeneous seminorm `|f|_{\dot H^1}` of a real field `f ∈ L²(E; F)` is that of its
complexification, with values in `WithLp 2 (Complexification F)`
(`MeasureTheory.Lp.eHomogeneousSobolevNorm`). It is defined on the Fourier side, whereas the space
`H¹(E; F)` is the weak-derivative graph `TauCeti.WeakDerivStep`.

If `|f|_{\dot H^1}` is finite, then `f` has a weak derivative in `L²`, and its `L²` norm, with
pointwise operator norms, is at most `|f|_{\dot H^1}`
(`TauCeti.WeakDerivStep.exists_topBaseL_eq_and_enorm_weakFDeriv_le`). Estimates proved on the
Fourier side, such as those for the heat flow, thus give elements of `H¹(E; F)` with bounds on the
weak derivative.
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open MeasureTheory TemperedDistribution TopologicalSpace
open scoped ENNReal LineDeriv SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

omit [CompleteSpace F] in
/-- The square of the `L²` norm of a weak derivative `D` is at most the sum of the squared `L²`
norms of functions `dᵢ` that dominate its values on an orthonormal basis. -/
private theorem eLpNorm_sq_le_sum_enorm_sq {ι G : Type*} [Fintype ι] [NormedAddCommGroup G]
    (b : OrthonormalBasis ι ℝ E) {D : E → E →L[ℝ] F} (hD : MemLp D 2 volume)
    {d : ι → Lp G 2 (volume : Measure E)} (hd : ∀ x i, ‖D x (b i)‖ ≤ ‖d i x‖) :
    eLpNorm D 2 volume ^ 2 ≤ ∑ i, ‖d i‖ₑ ^ 2 := by
  rw [eLpNorm_two_sq_eq_lintegral hD.aestronglyMeasurable]
  simp_rw [Lp.eNorm_def, fun i ↦ eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable (d i))]
  rw [← lintegral_finsetSum' _ fun i _ ↦ by fun_prop]
  refine lintegral_mono fun x ↦ ?_
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
  refine ENNReal.ofReal_le_ofReal
    (((D x).opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis b).trans ?_)
  gcongr with i
  exact hd x i

/-- **Real fields with finite `\dot H^1` seminorm are in `H¹`.** Let `f ∈ L²(E; F)`, where `F` is a
real Hilbert space, and suppose that the seminorm `|f|_{\dot H^1}` of the complexification of `f` is
finite. Then `f` is the field of an element of `H¹(E; F)`. The `L²` norm of its weak derivative,
with pointwise operator norms, is at most `|f|_{\dot H^1}`. -/
theorem exists_topBaseL_eq_and_enorm_weakFDeriv_le {f : Lp F 2 (volume : Measure E)}
    (hf : Lp.eHomogeneousSobolevNorm
      ((WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 volume f) 1 ≠ ∞) :
    ∃ u : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
      topBaseL _ u = f ∧ ‖weakFDeriv _ u‖ₑ ≤ Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 volume f) 1 := by
  set J := WithLp.complexificationOfRealₗᵢ F
  set g : Lp (WithLp 2 (Complexification F)) 2 (volume : Measure E) := J.compLpₗᵢ 2 volume f
  let b := stdOrthonormalBasis ℝ E
  -- The real part of a vector in the complexification.
  let re : WithLp 2 (Complexification F) →L[ℝ] F := WithLp.fstL 2 ℝ F F ∘L
    (WithLp.complexificationEquivProd (X := F)).toLinearIsometry.toContinuousLinearMap
  have hre (z) : ‖re z‖ ≤ ‖z‖ := by
    rw [← (WithLp.complexificationEquivProd (X := F)).norm_map z]
    exact WithLp.norm_fst_le F _
  -- The derivatives of the complexification are in `L²`.
  have hg := (Lp.eHomogeneousSobolevNorm_ne_top_iff_memSobolev zero_le_one g).1 hf
  have hd (i) : ∃ d : Lp (WithLp 2 (Complexification F)) 2 (volume : Measure E),
      ∂_{b i} (g : 𝓢'(E, WithLp 2 (Complexification F))) = d := by
    have h := hg.lineDerivOp (m := b i)
    rw [sub_self, memSobolev_zero_iff] at h
    exact h
  choose d hd using hd
  -- Their real parts assemble into the weak derivative of `f`.
  have hr (i) : MemLp (fun x ↦ re (d i x)) 2 volume := (re).comp_memLp' (Lp.memLp (d i))
  set D : E → E →L[ℝ] F :=
    fun x ↦ ∑ i, (innerSL ℝ (b i)).smulRight (re (d i x))
  have hDb (x : E) (j) : D x (b j) = re (d j x) := by
    simp [D, b.inner_eq_ite]
  have hD : MemLp D 2 volume := by
    refine memLp_finsetSum _ (f := fun i x ↦ (innerSL ℝ (b i)).smulRight (re (d i x))) fun i _ ↦
      (hr i).of_le_mul (c := ‖b i‖) ?_ (.of_forall fun x ↦ ?_)
    · exact (by fun_prop : Continuous fun v : F ↦ (innerSL ℝ (b i)).smulRight v)
        |>.comp_aestronglyMeasurable (hr i).aestronglyMeasurable
    · rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  have hfD : HasWeakFDerivOn volume ⊤ f D := by
    refine b.toBasis.hasWeakFDerivOn_of_forall
      (((Lp.memLp f).locallyIntegrable one_le_two).locallyIntegrableOn _) fun i ↦ ?_
    refine (((hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq (hd i)).clm_comp
      (re)).congr_ae ?_).congr_ae_deriv (.of_forall fun x ↦ ?_)
    · filter_upwards [ae_restrict_of_ae (J.coeFn_compLpₗᵢ (p := 2) (μ := volume) f)] with x hx
      rw [hx]
      simp [re, J]
    · simp only [b.coe_toBasis, hDb]
  refine ⟨ofMemLp (memLp_restrict_coe_opens_top.2 (Lp.memLp f))
    (memLp_restrict_coe_opens_top.2 hD) hfD, Lp.ext ?_, ?_⟩
  · rw [coeFn_topBaseL, prev_ofMemLp, ContinuousLinearMap.id_apply]
    exact (MemLp.coeFn_toLp _).filter_mono Measure.ae_le_ae_restrict_coe_opens_top
  · rw [weakFDeriv_ofMemLp, Lp.eNorm_toLp, eLpNorm_restrict_coe_opens_top,
      ← ENNReal.pow_le_pow_left_iff two_ne_zero, Lp.eHomogeneousSobolevNorm_one_sq b g hd]
    exact eLpNorm_sq_le_sum_enorm_sq b hD fun x i ↦ by rw [hDb]; exact hre _

end TauCeti.WeakDerivStep
