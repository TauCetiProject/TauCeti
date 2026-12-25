/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Feichtinger.Window
public import TauCeti.Analysis.Fourier.STFT.Feichtinger.Shift
import TauCeti.MeasureTheory.Function.L1Space.RepresentableOperator
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Synthesis and density in Feichtinger's algebra

An L¹ weight can be integrated against the shift orbit of any window in the algebra.
For a nonzero window and the analysis coefficients of a signal, the resulting integral
reconstructs that signal after division by the squared L² norm of the window.
Consequently every nonzero window has shifts with dense linear span.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "S₀" => FeichtingerAlgebra E
local notation "A" => Lp ℂ 1 (volume : Measure (E × E))

/-- The coefficient map into L¹ for a window in Feichtinger's algebra. -/
def analysisL1 (g : S₀) : S₀ →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (integrable_stft_toL2 g f).toL1 _
      map_add' := fun f h ↦ by
        rw [← Integrable.toL1_add]
        apply (Integrable.toL1_eq_toL1_iff _ _ _ _).2
        simp [stft_add_right, Filter.EventuallyEq]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← Integrable.toL1_smul']
        apply (Integrable.toL1_eq_toL1_iff _ _ _ _).2
        simp [Filter.EventuallyEq] }
    ‖g‖ fun f ↦ (L1.norm_of_fun_eq_integral_norm (integrable_stft_toL2 g f)).trans_le
      (integral_norm_stft_le g f)

/-- The L¹ coefficient agrees almost everywhere with the pointwise STFT. -/
theorem coeFn_analysisL1 (g f : S₀) :
    ⇑(analysisL1 g f) =ᵐ[volume] stft g.toL2 f.toL2 :=
  (integrable_stft_toL2 g f).coeFn_toL1

/-- The algebra norm of the window bounds the operator norm of analysis into L¹. -/
theorem norm_analysisL1_le (g : S₀) : ‖analysisL1 g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

@[simp] theorem analysisL1_zero : analysisL1 (0 : S₀) = 0 := by
  apply norm_le_zero_iff.mp
  simpa using norm_analysisL1_le (0 : S₀)

theorem analysisL1_add (g h : S₀) : analysisL1 (g + h) = analysisL1 g + analysisL1 h := by
  ext1 f
  rw [FunLike.coe_add, Pi.add_apply]
  apply Lp.ext
  filter_upwards [coeFn_analysisL1 (g + h) f, Lp.coeFn_add (analysisL1 g f) (analysisL1 h f),
    coeFn_analysisL1 g f, coeFn_analysisL1 h f] with z h₁ h₂ h₃ h₄
  simp only [h₁, h₂, Pi.add_apply, h₃, h₄, toL2_add, stft_add_left]

/-- Analysis is conjugate-linear in its window. -/
@[simp] theorem analysisL1_smul (c : ℂ) (g : S₀) :
    analysisL1 (c • g) = conj c • analysisL1 g := by
  ext1 f
  rw [FunLike.coe_smul, Pi.smul_apply]
  apply Lp.ext
  filter_upwards [coeFn_analysisL1 (c • g) f, Lp.coeFn_smul (conj c) (analysisL1 g f),
    coeFn_analysisL1 g f] with z h₁ h₂ h₃
  simp only [h₁, h₂, Pi.smul_apply, h₃, toL2_smul, stft_smul_left, smul_eq_mul]

@[simp] theorem analysisL1_unitGaussian (f : S₀) : analysisL1 (unitGaussian E) f = toL1 f := by
  apply Lp.ext
  exact (coeFn_analysisL1 _ _).trans (by rw [toL2_unitGaussian]; exact (coeFn_toL1 f).symm)

/-- Synthesis of L¹ weights by integration in Feichtinger's algebra. -/
def synthesis (g : S₀) : A →L[ℂ] S₀ := representableOperatorMap ℂ ((memLp_shift g).toLp _)

/-- Synthesis has exactly the norm of its window, since its representing density
has that norm everywhere. -/
@[simp] theorem norm_synthesis (g : S₀) : ‖synthesis g‖ = ‖g‖ := by
  rw [synthesis, norm_representableOperatorMap_of_mem_linftySigma
    (by rw [linftySigma_eq_top]; exact Submodule.mem_top), Lp.norm_toLp,
    ← eLpNorm_norm _ (memLp_shift g).aestronglyMeasurable]
  simp_rw [LinearIsometry.norm_map]
  rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const _ (NeZero.ne _)]
  simp

@[simp] theorem synthesis_zero : synthesis (0 : S₀) = 0 := norm_eq_zero.mp (by simp)

/-- Synthesis integrates weighted shifts in the norm of the algebra. -/
theorem synthesis_apply (g : S₀) (a : A) :
    synthesis g a = ∫ z, a z • shift z g :=
  representableOperatorMap_toLp (memLp_shift g) a

/-- The weighted shift orbit is integrable in the Feichtinger norm. -/
theorem integrable_smul_shift (a : A) (g : S₀) : Integrable fun z ↦ a z • shift z g :=
  (L1.integrable_coeFn a).smul_of_top_left (memLp_shift g)

theorem synthesis_add (g h : S₀) : synthesis (g + h) = synthesis g + synthesis h := by
  ext1 a
  simp only [FunLike.coe_add, Pi.add_apply, synthesis_apply, map_add, smul_add,
    integral_add (integrable_smul_shift a g) (integrable_smul_shift a h)]

@[simp] theorem synthesis_smul (c : ℂ) (g : S₀) : synthesis (c • g) = c • synthesis g := by
  ext1 a
  simp only [FunLike.coe_smul, Pi.smul_apply, synthesis_apply, map_smul,
    smul_comm _ c, integral_smul]

/-- On L¹ ∩ L² weights the synthesized signal agrees with L² adjoint synthesis. -/
theorem toL2_synthesis (g : S₀) {a : A} {F : Lp ℂ 2 (volume : Measure (E × E))}
    (ha : ⇑a =ᵐ[volume] ⇑F) :
    (synthesis g a).toL2 = (analysis g.toL2).adjoint F := by
  rw [synthesis_apply, ← toL2CLM_apply,
    ← toL2CLM.integral_comp_comm (integrable_smul_shift a g)]
  simp only [map_smul, toL2CLM_apply, toL2_shift]
  exact integral_smul_shift_eq_adjoint_analysis _ (L1.integrable_coeFn a) ha.symm

/-- Analysis with `g` followed by synthesis with `h` scales the signal by `⟪g, h⟫`,
conjugate-linear in the analysis window. -/
theorem synthesis_analysisL1 (g h f : S₀) :
    synthesis h (analysisL1 g f) = ⟪g.toL2, h.toL2⟫_ℂ • f := by
  apply toL2_injective
  rw [toL2_synthesis h ((coeFn_analysisL1 g f).trans (coeFn_analysis _ _).symm),
    adjoint_analysis_analysis, toL2_smul]

@[simp] theorem synthesis_analysisL1_self (g f : S₀) :
    synthesis g (analysisL1 g f) = (‖g.toL2‖ ^ 2 : ℂ) • f := by
  rw [synthesis_analysisL1, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]

/-- Gaussian synthesis is a left inverse of the isometric coefficient map. -/
@[simp] theorem synthesis_unitGaussian_toL1 (f : S₀) :
    synthesis (unitGaussian E) (toL1 f) = f := by
  rw [← analysisL1_unitGaussian, synthesis_analysisL1_self]
  simp

/-- Strong reconstruction from any nonzero analysis window, in the algebra norm. -/
theorem eq_inv_smul_integral_stft_smul_shift {g : S₀} (hg : g ≠ 0) (f : S₀) :
    f = (‖g.toL2‖ ^ 2 : ℂ)⁻¹ • (∫ z, stft g.toL2 f.toL2 z • shift z g) := by
  have hn : g.toL2 ≠ 0 := mt toL2_eq_zero.mp hg
  have he : synthesis g (analysisL1 g f) = ∫ z, stft g.toL2 f.toL2 z • shift z g := by
    rw [synthesis_apply]
    exact integral_congr_ae ((coeFn_analysisL1 g f).mono fun z hz ↦ congrArg (· • shift z g) hz)
  rw [← he, synthesis_analysisL1_self, inv_smul_smul₀ (by simp [hn])]

/-- The shifts of any nonzero element have dense linear span in the algebra norm. -/
theorem dense_span_range_shift (g : S₀) (hg : g ≠ 0) :
    Dense (↑(Submodule.span ℂ (Set.range fun z ↦ shift z g)) : Set S₀) := by
  intro f
  rw [← Submodule.topologicalClosure_coe, SetLike.mem_coe,
    eq_inv_smul_integral_stft_smul_shift hg f]
  exact Submodule.smul_mem _ _ (integral_smul_mem_topologicalClosure_span
    (μ := volume) (stft g.toL2 f.toL2) (fun z ↦ shift z g) id)

end TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra
