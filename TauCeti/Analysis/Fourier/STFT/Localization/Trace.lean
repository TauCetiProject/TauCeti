/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Localization.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.RankOne
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
import TauCeti.Analysis.OperatorIdeal.Family.Composition
import TauCeti.MeasureTheory.Function.L1Space.RepresentableOperator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Trace-class localization with integrable masks

For an L¹ mask, integrate the shifted rank-one operator with output window `h`
and test window `g` in the trace norm. Its trace is the mask integral times
`⟪g, h⟫`. The weak formula identifies this construction with the compression
when the mask is also essentially bounded.

See Luef–Skrettingland, *Convolutions for localization operators*, Theorem 5.1
and Proposition 5.2, pp. 16–17. For equal unit windows see Abreu–Gröchenig–Romero,
*Harmonic analysis in phase space and finite Weyl-Heisenberg ensembles*, (2.16).
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped InnerProductSpace ComplexConjugate ENNReal ComplexOrder

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

open OperatorIdealFamily

local notation "S" => OperatorGauge.Carrier (operatorGauge (traceClass ℂ) H H)
local notation "M" => Lp ℂ 1 (volume : Measure (E × E))

/-- The rank-one operator at a phase point in the trace-class norm. -/
def localizationAtom (g h : H) (z : E × E) : S :=
  traceClassRankOne ℂ (shift z h) (shift z g)

theorem localizationAtom_def (g h : H) (z : E × E) :
    localizationAtom g h z = traceClassRankOne ℂ (shift z h) (shift z g) := (rfl)

@[simp] theorem toContinuousLinearMap_localizationAtom (g h : H) (z : E × E) :
    (localizationAtom g h z).toContinuousLinearMap =
      InnerProductSpace.rankOne ℂ (shift z h) (shift z g) := by
  rw [localizationAtom, toContinuousLinearMap_traceClassRankOne]

@[simp] theorem norm_localizationAtom (g h : H) (z : E × E) :
    ‖localizationAtom g h z‖ = ‖h‖ * ‖g‖ := by
  simp [localizationAtom]

/-- Strong continuity of each shifted window gives trace-norm continuity. -/
theorem continuous_localizationAtom (g h : H) : Continuous (localizationAtom g h) := by
  have hr := (traceClassRankOne ℂ (E := H) (F := H)).flip.continuous.comp (continuous_shift g)
  unfold localizationAtom
  simpa only [Function.comp_apply, ContinuousLinearMap.flip_apply] using
    hr.clm_apply (continuous_shift h)

theorem memLp_top_localizationAtom (g h : H) : MemLp (localizationAtom g h) ∞ :=
  memLp_top_of_bound (continuous_localizationAtom g h).aestronglyMeasurable (‖h‖ * ‖g‖)
    (Filter.Eventually.of_forall fun z ↦ (norm_localizationAtom g h z).le)

/-- Absolute convergence of the rank-one integral in trace norm. -/
theorem integrable_smul_localizationAtom {m : E × E → ℂ} (hm : Integrable m) (g h : H) :
    Integrable (fun z ↦ m z • localizationAtom g h z) :=
  hm.smul_of_top_left (memLp_top_localizationAtom g h)

/-- Localization as a bounded linear map from L¹ masks into the trace class. -/
def localizationL1 (g h : H) : M →L[ℂ] S :=
  representableOperatorMap ℂ ((memLp_top_localizationAtom g h).toLp _)

/-- Any representative of the mask gives the same trace-norm integral. -/
theorem localizationL1_eq_integral (g h : H) (m : M) {a : E × E → ℂ} (ha : ⇑m =ᵐ[volume] a) :
    localizationL1 g h m = ∫ z, a z • localizationAtom g h z := by
  rw [localizationL1, representableOperatorMap_apply]
  apply integral_congr_ae
  filter_upwards [ha, (memLp_top_localizationAtom g h).coeFn_toLp] with z hz hr
  simp [hz, hr]

theorem localizationL1_apply (g h : H) (m : M) :
    localizationL1 g h m = ∫ z, m z • localizationAtom g h z :=
  localizationL1_eq_integral g h m (.refl _ _)

/-- The trace norm is bounded by the L¹ norm times the two window norms. -/
theorem norm_localizationL1_le (g h : H) (m : M) :
    ‖localizationL1 g h m‖ ≤ ‖m‖ * ‖g‖ * ‖h‖ := by
  rw [localizationL1_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul, norm_localizationAtom, integral_mul_const, L1.norm_eq_integral_norm]
  exact le_of_eq (by ring)

@[simp] theorem localizationL1_zero_left (h : H) : localizationL1 0 h = 0 := by
  ext m : 1
  exact norm_le_zero_iff.mp ((norm_localizationL1_le 0 h m).trans (by simp))

@[simp] theorem localizationL1_zero_right (g : H) : localizationL1 g 0 = 0 := by
  ext m : 1
  exact norm_le_zero_iff.mp ((norm_localizationL1_le g 0 m).trans (by simp))

/-- Pairing an integrable mask with a bounded operator through the trace integrates its
matrix coefficients between the shifted analysis and synthesis windows. -/
theorem trace_comp_localizationL1 (g h : H) (m : M) (T : H →L[ℂ] H) :
    (T ∘L (localizationL1 g h m).toContinuousLinearMap).trace =
      ∫ z, m z * ⟪shift z g, T (shift z h)⟫_ℂ := by
  let L : S →L[ℂ] ℂ := traceClassTraceCLM ℂ H ∘L (traceClass ℂ).compLeft T
  have hL (A : S) : L A = (T ∘L A.toContinuousLinearMap).trace := by simp [L]
  rw [← hL, localizationL1_apply, ← L.integral_comp_comm
    (integrable_smul_localizationAtom (L1.integrable_coeFn m) g h)]
  simp_rw [map_smul]
  simp only [hL, toContinuousLinearMap_localizationAtom, InnerProductSpace.comp_rankOne,
    ContinuousLinearMap.trace_rankOne, smul_eq_mul]

/-- The trace only sees the pairing of the two windows and the integral of the mask. -/
@[simp] theorem trace_localizationL1 (g h : H) (m : M) :
    (localizationL1 g h m).toContinuousLinearMap.trace = ⟪g, h⟫_ℂ * ∫ z, m z := by
  simpa [← ContinuousLinearMap.mul_def, integral_const_mul, mul_comm] using
    trace_comp_localizationL1 g h m 1

/-- The trace-class integral has the same weak formula as bounded-mask localization. -/
theorem isLocalization_localizationL1 (g h : H) (m : M) :
    IsLocalization g h m (localizationL1 g h m).toContinuousLinearMap := by
  rw [isLocalization_iff]
  intro k f
  let entry : S →L[ℂ] ℂ := (innerSL ℂ k) ∘L (ContinuousLinearMap.apply ℂ H f) ∘L
    OperatorGauge.Carrier.toContinuousLinearMapL _
  have he (T : S) : entry T = ⟪k, T.toContinuousLinearMap f⟫_ℂ := by simp [entry]
  rw [← he, localizationL1_apply, ← entry.integral_comp_comm
    (integrable_smul_localizationAtom (L1.integrable_coeFn m) g h)]
  simp_rw [map_smul, he]
  simp only [toContinuousLinearMap_localizationAtom,
    InnerProductSpace.rankOne_apply, inner_smul_right, stft_apply, inner_conj_symm,
    smul_eq_mul, mul_assoc]

/-- Agreement in bounded operators on the intersection of the two mask spaces. -/
theorem localizationL1_eq_localization (g h : H) (m : M)
    (n : Lp ℂ ∞ (volume : Measure (E × E))) (hmn : ⇑m =ᵐ[volume] ⇑n) :
    (localizationL1 g h m).toContinuousLinearMap = localization g h n :=
  ((isLocalization_localizationL1 g h m).congr hmn).unique (isLocalization_localization g h n)

end TauCeti.TimeFrequencyAnalysis
