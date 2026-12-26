/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Measure.Trim
import TauCeti.Analysis.Normed.Algebra.RealField

/-!
# The bilinear integral pairing on scalar test functions

We integrate the product of two test functions. The pairing is bilinear even over the
complex numbers. It is jointly continuous, as seen by factoring both arguments through
`L²`. For a translation-invariant measure the transpose of a directional derivative is
its negative. In particular a repeated directional derivative is symmetric.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped Distributions LineDeriv ENat

attribute [local instance] NormedAlgebra.Real.completeSpace

namespace TestFunction

/-- A real test function can act by multiplication on scalar-valued integrands.
The new test is the postcomposition of the real one by `r ↦ r • 1`. -/
theorem exists_mul_eq_smul {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing R] [NormedAlgebra ℝ R] {Ω : Opens E} {n : ℕ∞} (g : 𝓓^{n}(Ω, ℝ)) :
    ∃ f : 𝓓^{n}(Ω, R), ∀ (x : E) (a : R), f x * a = g x • a := by
  refine ⟨postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (1 : R)) g, fun x a ↦ ?_⟩
  rw [postcompCLM_apply, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_mul_assoc, one_mul]

variable {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {Ω : Opens E} (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

private theorem exists_bilinearPairing :
    ∃ B : 𝓓(Ω, 𝕜) →L[𝕜] 𝓓(Ω, 𝕜) →L[𝕜] 𝕜, (∀ φ ψ, B φ ψ = ∫ x, φ x * ψ x ∂μ) ∧
      Continuous fun p : 𝓓(Ω, 𝕜) × 𝓓(Ω, 𝕜) ↦ B p.1 p.2 := by
  -- Restriction to Borel sets preserves integrals of continuous compactly supported functions.
  have hm := OpensMeasurableSpace.borel_le (X := E)
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts (μ.trim hm) :=
    IsFiniteMeasureOnCompacts.trim hm fun _ hK ↦ hK.measurableSet
  let L : 𝓓(Ω, 𝕜) →L[𝕜] Lp 𝕜 2 (μ.trim hm) →L[𝕜] 𝕜 :=
    lpPairingCLM (ContinuousLinearMap.mul 𝕜 𝕜) 2 (μ.trim hm)
  let i := ambientToLp 𝕜 2 (μ.trim hm) (Ω := Ω) (F := 𝕜) (n := ⊤)
  refine ⟨i.precomp 𝕜 ∘L L, ?_, (L.continuous.comp continuous_fst).clm_apply
    (i.continuous.comp continuous_snd)⟩
  intro φ ψ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply]
  dsimp only [L, i]
  rw [lpPairingCLM_apply]
  refine Eq.trans ?_ (integral_trim (μ := μ) hm
    ((φ.continuous.mul ψ.continuous).stronglyMeasurable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right)).symm
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ambientToLp (𝕜 := 𝕜) (p := 2) (ν := μ.trim hm) ψ] with x hx
  rw [ContinuousLinearMap.mul_apply', hx, Pi.mul_apply]

/-- The pairing `(φ, ψ) ↦ ∫ φ ψ`. Neither factor is conjugated. -/
def bilinearPairing : 𝓓(Ω, 𝕜) →L[𝕜] 𝓓(Ω, 𝕜) →L[𝕜] 𝕜 :=
  (exists_bilinearPairing μ).choose

theorem bilinearPairing_apply (φ ψ : 𝓓(Ω, 𝕜)) :
    bilinearPairing μ φ ψ = ∫ x, φ x * ψ x ∂μ :=
  (exists_bilinearPairing μ).choose_spec.1 φ ψ

theorem bilinearPairing_comm (φ ψ : 𝓓(Ω, 𝕜)) :
    bilinearPairing μ φ ψ = bilinearPairing μ ψ φ := by
  simp only [bilinearPairing_apply, mul_comm (φ _)]

/-- Joint continuity in the test function topology. -/
theorem continuous_bilinearPairing :
    Continuous (fun p : 𝓓(Ω, 𝕜) × 𝓓(Ω, 𝕜) ↦ bilinearPairing μ p.1 p.2) :=
  (exists_bilinearPairing μ).choose_spec.2

/-- Nondegeneracy of the bilinear pairing. Real test functions suffice even when
the scalar field is complex. -/
theorem bilinearPairing_injective [μ.IsOpenPosMeasure] :
    Function.Injective (bilinearPairing μ (Ω := Ω) (𝕜 := 𝕜)) := by
  intro φ ψ h
  refine ext_of_forall_integral_smul_eq (μ := μ) fun g hg hc hs ↦ ?_
  obtain ⟨f, hf⟩ := exists_mul_eq_smul (R := 𝕜) (Ω := Ω) (n := ⊤) ⟨g, hg, hc, hs⟩
  have he := DFunLike.congr_fun h f
  rw [bilinearPairing_comm, bilinearPairing_comm μ ψ, bilinearPairing_apply,
    bilinearPairing_apply] at he
  simpa only [hf, TestFunction.coe_mk] using he

variable [μ.IsAddLeftInvariant]

/-- Integration by parts for the bilinear pairing. -/
theorem bilinearPairing_lineDerivOp_right (φ ψ : 𝓓(Ω, 𝕜)) (v : E) :
    bilinearPairing μ φ (∂_{v} ψ) = -bilinearPairing μ (∂_{v} φ) ψ := by
  have he : (∫ x, ∂_{v} (smulLeftCLM Ω 𝕜 ⊤ φ ψ) x ∂μ) = 0 := by
    simpa only [lineDerivOp_apply] using
      (smulLeftCLM Ω 𝕜 ⊤ φ ψ).integral_lineDeriv_eq_zero (μ := μ) le_top v
  simp_rw [lineDerivOp_smulLeftCLM_apply φ.contDiff,
    ← lineDerivOp_apply_eq_fderiv, smul_eq_mul] at he
  rw [integral_add (integrable_mul _ _) (integrable_mul _ _)] at he
  rw [bilinearPairing_apply, bilinearPairing_apply]
  exact eq_neg_of_add_eq_zero_left he

/-- The second derivative in a constant direction is symmetric in the integral pairing. -/
theorem bilinearPairing_lineDerivOp_twice (φ ψ : 𝓓(Ω, 𝕜)) (v : E) :
    bilinearPairing μ φ (∂_{v} (∂_{v} ψ)) = bilinearPairing μ (∂_{v} (∂_{v} φ)) ψ := by
  rw [bilinearPairing_lineDerivOp_right, bilinearPairing_lineDerivOp_right, neg_neg]

end TestFunction
