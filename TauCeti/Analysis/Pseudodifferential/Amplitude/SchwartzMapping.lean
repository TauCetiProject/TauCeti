/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Schwartz
public import TauCeti.Analysis.Pseudodifferential.Amplitude.LeftSymbol
public import TauCeti.Analysis.Pseudodifferential.Amplitude.ProperSupport

/-!
# Mapping properties of properly supported amplitudes on Schwartz and test functions

Combining smoothness for input-proper amplitudes
(`TauCeti.Amplitude.HasProperInputSupport.contDiff_quantizeAmplitudeValue`) with compact support
preservation for output-proper amplitudes
(`TauCeti.Amplitude.HasProperOutputSupport.hasCompactSupport_quantizeAmplitudeValue`), properly
supported amplitudes act linearly on test functions `𝓓(ℝⁿ, V) →ₗ[ℂ] 𝓓(ℝⁿ, W)`
(`TauCeti.Amplitude.HasProperSupport.quantizeTestFunction`) and preserve compactly supported
Schwartz functions unconditionally on the target normed spaces.

## Main declarations

* `TauCeti.Amplitude.HasProperSupport.quantizeTestFunction`,
  `TauCeti.Amplitude.HasProperSupport.quantizeTestFunction_apply`.
* `TauCeti.Amplitude.HasProperSupport.exists_schwartzMap_quantizeAmplitudeValue`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, pp. 68–72.
* M. E. Taylor, *Pseudodifferential Operators*, Princeton University Press, 1981, Chapter II,
  §§1–2.
-/

public section

noncomputable section

open TopologicalSpace
open scoped Distributions SchwartzMap

namespace TauCeti

namespace Amplitude

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-- **Properly supported amplitudes act linearly on test functions.** Unconditional on completeness
of `V` and `W`: if `a` is properly supported, quantization sends `C_c^∞(ℝⁿ, V)` linearly to
`C_c^∞(ℝⁿ, W)`, allowing direct composition on the canonical test-function space without spatial
cutoffs. -/
def HasProperSupport.quantizeTestFunction {a : Amplitude n V W m} (ha : a.HasProperSupport) :
    𝓓((⊤ : Opens (CoordinateSpace n)), V) →ₗ[ℂ] 𝓓((⊤ : Opens (CoordinateSpace n)), W) where
  toFun u :=
    let su := TestFunction.toSchwartzMapCLM ℂ u
    let hsupp := ha.hasProperOutputSupport.hasCompactSupport_quantizeAmplitudeValue
      (TestFunction.hasCompactSupport_toSchwartzMapCLM u)
    let hsmooth := ha.hasProperInputSupport.contDiff_quantizeAmplitudeValue su
    ⟨quantizeAmplitudeValue a.coefficient su, hsmooth, hsupp, Set.subset_univ _⟩
  map_add' u v := TestFunction.ext fun x ↦
    (congrArg (fun s ↦ quantizeAmplitudeValue a.coefficient s x) (map_add _ u v)).trans
      (ha.hasProperInputSupport.quantizeAmplitudeValue_add_right _ _ x)
  map_smul' c u := TestFunction.ext fun x ↦
    (congrArg (fun s ↦ quantizeAmplitudeValue a.coefficient s x) (map_smul _ c u)).trans
      (quantizeAmplitudeValue_smul_right _ c _ x)

/-- Pointwise evaluation of a properly supported amplitude acting on test functions. -/
@[simp]
theorem HasProperSupport.quantizeTestFunction_apply {a : Amplitude n V W m}
    (ha : a.HasProperSupport) (u : 𝓓((⊤ : Opens (CoordinateSpace n)), V))
    (x : CoordinateSpace n) :
    ha.quantizeTestFunction u x =
      quantizeAmplitudeValue a.coefficient (TestFunction.toSchwartzMapCLM ℂ u) x :=
  (rfl)

/-- **Properly supported amplitudes preserve `C_c^∞` inside Schwartz space.** Unconditional on
completeness of `V` and `W`: if `a` is properly supported and `u : 𝓢(ℝⁿ, V)` has compact support,
then `Op(a) u` is the underlying function of a compactly supported Schwartz map `v : 𝓢(ℝⁿ, W)`, so
properly supported amplitude operators can be composed directly without spatial cutoffs. -/
theorem HasProperSupport.exists_schwartzMap_quantizeAmplitudeValue
    {a : Amplitude n V W m} (ha : a.HasProperSupport) {u : 𝓢(CoordinateSpace n, V)}
    (hu : HasCompactSupport (u : CoordinateSpace n → V)) :
    ∃ v : 𝓢(CoordinateSpace n, W),
      (v : CoordinateSpace n → W) = quantizeAmplitudeValue a.coefficient u ∧
      HasCompactSupport (v : CoordinateSpace n → W) := by
  let hsupp := ha.hasProperOutputSupport.hasCompactSupport_quantizeAmplitudeValue hu
  let hsmooth := ha.hasProperInputSupport.contDiff_quantizeAmplitudeValue u
  exact ⟨hsupp.toSchwartzMap hsmooth, funext (HasCompactSupport.toSchwartzMap_toFun _ _),
    by rwa [funext (HasCompactSupport.toSchwartzMap_toFun _ _)]⟩

end Amplitude

end TauCeti
