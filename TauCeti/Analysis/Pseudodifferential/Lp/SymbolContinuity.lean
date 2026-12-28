/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Lp.BesselPotentialSpace
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.Uniform
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Pseudodifferential.Quantization.Uniform
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Operators on `H^{s,p}` depend continuously on the uniform symbol

Let `V` and `W` be complex Hilbert spaces and `1 < p < ∞`. A uniform symbol `a` of order `m`
quantizes to a bounded operator `Op(a) : H^{s,p}(ℝⁿ; V) → H^{s - m,p}(ℝⁿ; W)` for every real `s`
(`TauCeti.Symbol.quantizeUniformBesselPotentialSpace`). This file shows that this operator depends
continuously on `a`, in operator norm, for the Fréchet topology of the uniform symbols. In other
words, the operator norm is bounded by a constant times finitely many of the best constants
`p_{α,β}(a)` in the estimates `‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C ⟨ξ⟩^(m - |β|)`. For `m = s = 0` and `p = 2`
such a bound is the Calderón–Vaillancourt estimate
`TauCeti.Symbol.exists_forall_eLpNorm_quantizeSchwartzValue_le`, which moreover says which
derivatives of the symbol suffice and does not use the decay of its frequency derivatives.

For symbols with compact spatial support and finite-dimensional fibres the corresponding estimate is
`TauCeti.Symbol.exists_norm_quantizeUniformBesselPotentialSpace_le_seminorm`, with a constant
depending on the support. Here the symbols need not have compact spatial support and the fibres may
be infinite-dimensional.

The proof uses the closed graph theorem: `Op(a)` is determined by its values on Schwartz functions,
and these depend continuously on `a`.

## Main results

* `TauCeti.UniformSymbol.quantizeBesselPotentialSpaceCLM`: the map `a ↦ Op(a)` as a continuous
  linear map from the uniform symbols of order `m` to the bounded operators
  `H^{s,p} → H^{s - m,p}`.
* `TauCeti.UniformSymbol.exists_norm_quantizeUniformBesselPotentialSpace_le`: the operator norm is
  bounded by finitely many seminorms of the symbol.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorems 18.1.11 and
  18.1.13.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II, §1.
-/

public section

noncomputable section

open scoped ENNReal SchwartzMap BesselPotentialSpace

namespace TauCeti

namespace UniformSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {m : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (n V W m) in
/-- **Operators on `H^{s,p}` are continuous in the symbol.** For complex Hilbert spaces `V`, `W`,
`1 < p < ∞` and real `s`, the map `a ↦ Op(a)` from the uniform symbols of order `m` to the bounded
operators `H^{s,p}(ℝⁿ; V) → H^{s - m,p}(ℝⁿ; W)`, as a continuous linear map. -/
def quantizeBesselPotentialSpaceCLM (s : ℝ) (hp : 1 < p) (hp_top : p ≠ ∞) :
    UniformSymbol n V W m →L[ℂ]
      H^{s, p}(CoordinateSpace n, V) →L[ℂ] H^{s - m, p}(CoordinateSpace n, W) :=
  let L : UniformSymbol n V W m →ₗ[ℂ]
      H^{s, p}(CoordinateSpace n, V) →L[ℂ] H^{s - m, p}(CoordinateSpace n, W) :=
    { toFun a := a.toSymbol.quantizeUniformBesselPotentialSpace a.isUniform s p
      map_add' a b := (a.isUniform.hasBesselPotentialSpaceExtension hp hp_top)
        |>.quantizeUniformBesselPotentialSpace_add
          (b.isUniform.hasBesselPotentialSpaceExtension hp hp_top) s hp_top
      map_smul' c a := (a.isUniform.hasBesselPotentialSpaceExtension hp hp_top)
        |>.quantizeUniformBesselPotentialSpace_smul c s hp_top }
  { toLinearMap := L
    cont := L.continuous_of_injective_comp_eq
      (g := fun T (u : 𝓢(CoordinateSpace n, V)) ↦ T (SchwartzMap.toBesselPotentialSpaceCLM s p u))
      (continuous_pi fun u ↦ (SchwartzMap.toBesselPotentialSpaceCLM (s - m) p).continuous.comp
        (continuous_quantizeUniformCLM_apply u))
      (continuous_pi fun _ ↦ continuous_eval_const _)
      (fun _ _ h ↦ BesselPotentialSpace.continuousLinearMap_ext hp_top (congrFun h))
      fun a ↦ funext fun u ↦
        Symbol.quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM a.isUniform s hp
          hp_top u }

@[simp]
theorem quantizeBesselPotentialSpaceCLM_apply (s : ℝ) (hp : 1 < p) (hp_top : p ≠ ∞)
    (a : UniformSymbol n V W m) :
    quantizeBesselPotentialSpaceCLM n V W m s hp hp_top a =
      a.toSymbol.quantizeUniformBesselPotentialSpace a.isUniform s p := (rfl)

/-- **Finite-seminorm bound on `H^{s,p}`.** For complex Hilbert spaces `V`, `W`, `1 < p < ∞` and
real `s`, the operator norm of `Op(a) : H^{s,p} → H^{s - m,p}` is at most a constant times finitely
many of the uniform seminorms of `a`, for all uniform symbols `a` of order `m`. -/
theorem exists_norm_quantizeUniformBesselPotentialSpace_le (s : ℝ) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ (t : Finset (List (Fin n) × List (Fin n))) (C : NNReal), ∀ a : UniformSymbol n V W m,
      ‖a.toSymbol.quantizeUniformBesselPotentialSpace a.isUniform s p‖ ≤
        C * t.sup (seminormFamily n V W m) a := by
  let L := quantizeBesselPotentialSpaceCLM n V W m s hp hp_top
  obtain ⟨t, C, -, h⟩ := Seminorm.bound_of_continuous withSeminorms
    ((normSeminorm ℂ _).comp L.toLinearMap) L.continuous.norm
  refine ⟨t, C, fun a ↦ ?_⟩
  simpa only [L, Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe,
    quantizeBesselPotentialSpaceCLM_apply, smul_apply, NNReal.smul_def, smul_eq_mul]
    using h a

end UniformSymbol

end TauCeti
