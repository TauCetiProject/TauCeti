/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Function.Lp.ScalarEvaluation
import TauCeti.MeasureTheory.Function.Holder

/-!
# Dunford integration against scalar Lᵖ multipliers

For conjugate exponents `p` and `q`, a function `f : S → X` whose scalar tests lie in `Lᵖ(μ)`
defines a bounded operator `TauCeti.dunfordLpCLM` from scalar `L^q(μ)` to the bidual of `X`.
Its value at `φ` is the functional `x' ↦ ∫ s, φ s * x' (f s) ∂μ`, characterized by
`TauCeti.dunfordLpCLM_apply`, or by `TauCeti.dunfordLpCLM_toLp` at the class of a function.
The estimate `TauCeti.norm_dunfordLpCLM_apply_le` bounds its values by the norm of the
scalar-evaluation operator times `‖φ‖`.

This construction includes the endpoint `p = 1`, `q = ∞` and does not assume that `X` is
complete or that the bidual values are represented by vectors of `X`.
-/

public section

noncomputable section

open MeasureTheory NormedSpace
open scoped ENNReal

namespace TauCeti

variable {S 𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {mS : MeasurableSpace S} {μ : Measure S} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- The functional `x' ↦ ∫ φ * x' ∘ f` on `X*`, as an element of the bidual depending continuously
on `φ ∈ L^q(μ)`: the pairing of `φ` with the scalar-evaluation operator of `f`. -/
def dunfordLpCLM (f : S → X) (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) :
    Lp 𝕜 q μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
  ContinuousLinearMap.precomp 𝕜 (scalarEvalLp f (.id 𝕜 _) hfp) ∘L
    (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ q p

private theorem dunfordLpCLM_apply_eq_lpPairing (f : S → X)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) (φ : Lp 𝕜 q μ)
    (x' : StrongDual 𝕜 X) :
    dunfordLpCLM f hfp φ x' =
      (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ q p φ (scalarEvalLp f (.id 𝕜 _) hfp x') := by
  simp only [dunfordLpCLM, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.precomp_apply]

/-- The scalar pairing of the Dunford integration operator is the integral against the scalar
test. -/
@[simp]
theorem dunfordLpCLM_apply (f : S → X)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) (φ : Lp 𝕜 q μ)
    (x' : StrongDual 𝕜 X) : dunfordLpCLM f hfp φ x' = ∫ s, φ s * x' (f s) ∂μ := by
  rw [dunfordLpCLM_apply_eq_lpPairing, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scalarEvalLp (ι := .id 𝕜 _) (hf := hfp) x'] with s hs
  rw [ContinuousLinearMap.mul_apply', hs, ContinuousLinearMap.id_apply]

/-- The functional of the class of a function `φ ∈ L^q(μ)` is `x' ↦ ∫ φ * x' ∘ f`, computed with
`φ` itself. -/
theorem dunfordLpCLM_toLp (f : S → X)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) {φ : S → 𝕜} (hφ : MemLp φ q μ)
    (x' : StrongDual 𝕜 X) : dunfordLpCLM f hfp (hφ.toLp φ) x' = ∫ s, φ s * x' (f s) ∂μ := by
  rw [dunfordLpCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with s hs
  rw [hs]

/-- Hölder's inequality for the bidual functional of `φ`: its norm is at most `‖T_f‖ ‖φ‖_q`. -/
theorem norm_dunfordLpCLM_apply_le (f : S → X)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) (φ : Lp 𝕜 q μ) :
    ‖dunfordLpCLM f hfp φ‖ ≤ ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X)) hfp‖ * ‖φ‖ := by
  set T := scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X)) hfp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x' ↦ ?_
  rw [dunfordLpCLM_apply_eq_lpPairing]
  calc _ ≤ ‖ContinuousLinearMap.mul 𝕜 𝕜‖ * ‖φ‖ * ‖T x'‖ :=
        (ContinuousLinearMap.mul 𝕜 𝕜).norm_lpPairing_apply_apply_le φ (T x')
    _ ≤ 1 * ‖φ‖ * (‖T‖ * ‖x'‖) := by
      gcongr
      exacts [ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜, T.le_opNorm x']
    _ = ‖T‖ * ‖φ‖ * ‖x'‖ := by ring

end TauCeti
