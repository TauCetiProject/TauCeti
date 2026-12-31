/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.Uniform
import TauCeti.Analysis.Distribution.SchwartzSpace.Complete
import TauCeti.Analysis.LocallyConvex.Barrelled.Basic
import TauCeti.Analysis.LocallyConvex.Multilinear
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Pseudodifferential.Quantization.Continuity
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Quantization of uniform symbols is continuous in the symbol

A uniform symbol `a` of order `m` quantizes to a continuous operator `Op(a)` on Schwartz space
(`TauCeti.Symbol.quantizeUniformCLM`). This file shows that `Op(a)` depends continuously on `a` for
the Fréchet topology of the uniform symbols (`TauCeti.UniformSymbol`): the bilinear map
`(a, u) ↦ Op(a) u` is jointly continuous, so every Schwartz seminorm of `Op(a) u` is at most a
constant times finitely many seminorms of `a` and finitely many seminorms of `u`.

The value `Op(a) u (x)` depends continuously on `a` for each `u` and `x`, so `a ↦ Op(a) u` is
continuous into Schwartz space by the closed graph theorem. The Banach–Steinhaus theorem then gives
joint continuity.

## Main results

* `TauCeti.UniformSymbol.quantizeCLM`: the map `a ↦ Op(a)` as a continuous linear map from the
  uniform symbols to the continuous operators on Schwartz space.
* `TauCeti.UniformSymbol.continuous_quantizeUniformCLM`: joint continuity of `(a, u) ↦ Op(a) u`.
* `TauCeti.UniformSymbol.exists_seminorm_quantizeUniformCLM_le`: the seminorm estimate.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.6.
-/

public section

noncomputable section

open scoped SchwartzMap

namespace TauCeti

namespace UniformSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-- For a fixed Schwartz function `u` and a fixed point `x`, the value `Op(a) u (x)` is a continuous
function of the uniform symbol `a`. -/
theorem continuous_quantizeSchwartzValue_apply (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    Continuous fun a : UniformSymbol n V W m ↦ quantizeSchwartzValue a.toSymbol.coefficient u x :=
  (Symbol.continuous_quantizeSchwartzValue_apply u x).comp continuous_toSymbol

variable (n V W m) in
/-- The quantization `a ↦ Op(a)`, as a linear map from the uniform symbols to the continuous
operators on Schwartz space. -/
private def quantizeLinearMap :
    UniformSymbol n V W m →ₗ[ℂ] 𝓢(CoordinateSpace n, V) →L[ℂ] 𝓢(CoordinateSpace n, W) where
  toFun a := a.toSymbol.quantizeUniformCLM a.isUniform
  map_add' a b := Symbol.quantizeUniformCLM_add a.isUniform b.isUniform
  map_smul' c a := Symbol.quantizeUniformCLM_smul a.isUniform c

private theorem quantizeLinearMap_apply (a : UniformSymbol n V W m) :
    quantizeLinearMap n V W m a = a.toSymbol.quantizeUniformCLM a.isUniform := (rfl)

variable (n V W m) in
/-- The quantization `(a, u) ↦ Op(a) u`, as a bilinear map. -/
private def quantizeBilinearMap :
    UniformSymbol n V W m →ₗ[ℂ] 𝓢(CoordinateSpace n, V) →ₗ[ℂ] 𝓢(CoordinateSpace n, W) :=
  ContinuousLinearMap.coeLM ℂ ∘ₗ quantizeLinearMap n V W m

private theorem quantizeBilinearMap_apply (a : UniformSymbol n V W m)
    (u : 𝓢(CoordinateSpace n, V)) :
    quantizeBilinearMap n V W m a u = a.toSymbol.quantizeUniformCLM a.isUniform u := (rfl)

/-- For a fixed Schwartz function `u`, the Schwartz function `Op(a) u` depends continuously on the
uniform symbol `a`. -/
theorem continuous_quantizeUniformCLM_apply (u : 𝓢(CoordinateSpace n, V)) :
    Continuous fun a : UniformSymbol n V W m ↦ a.toSymbol.quantizeUniformCLM a.isUniform u := by
  by_cases hW : CompleteSpace W
  · have h : Continuous ((quantizeBilinearMap n V W m).flip u) :=
      LinearMap.continuous_of_injective_comp_eq _
        (g := fun v : 𝓢(CoordinateSpace n, W) ↦ (v : CoordinateSpace n → W))
        (continuous_pi (continuous_quantizeSchwartzValue_apply u))
        (continuous_pi fun x ↦ ((BoundedContinuousFunction.evalCLM ℂ x).comp
          (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (CoordinateSpace n) W)).continuous)
        DFunLike.coe_injective fun a ↦ funext fun x ↦ by
          rw [LinearMap.flip_apply, quantizeBilinearMap_apply, Symbol.quantizeUniformCLM_apply]
    exact h.congr fun a ↦ by rw [LinearMap.flip_apply, quantizeBilinearMap_apply]
  · simpa only [Symbol.quantizeUniformCLM_of_not_completeSpace hW] using continuous_const

variable (n V W m) in
/-- **The quantization is continuous in the symbol.** The map `a ↦ Op(a)` from the uniform symbols
of order `m` to the continuous operators on Schwartz space, with the topology of uniform convergence
on bounded sets, as a continuous linear map. -/
def quantizeCLM :
    UniformSymbol n V W m →L[ℂ] 𝓢(CoordinateSpace n, V) →L[ℂ] 𝓢(CoordinateSpace n, W) where
  toLinearMap := quantizeLinearMap n V W m
  cont := by
    by_cases hW : CompleteSpace W
    · have := (schwartz_withSeminorms ℂ (CoordinateSpace n) W).toPolynormableSpace
      exact (quantizeLinearMap n V W m).continuous_of_barrelledSpace fun u ↦
        (continuous_quantizeUniformCLM_apply u).congr fun a ↦ by rw [quantizeLinearMap_apply]
    · exact continuous_const.congr fun a ↦ ((quantizeLinearMap_apply a).trans
        (Symbol.quantizeUniformCLM_of_not_completeSpace hW a.isUniform)).symm

@[simp]
theorem quantizeCLM_apply (a : UniformSymbol n V W m) :
    quantizeCLM n V W m a = a.toSymbol.quantizeUniformCLM a.isUniform := (rfl)

/-- The quantization of a uniform symbol does not change when its order is raised. -/
theorem quantizeCLM_inclusion {m' : ℝ} (h : m ≤ m') (a : UniformSymbol n V W m) :
    quantizeCLM n V W m' (inclusion h a) = quantizeCLM n V W m a := by
  simpa only [quantizeCLM_apply, toSymbol_inclusion] using
    Symbol.quantizeUniformCLM_inclusion a.isUniform h

/-- **Joint continuity of the quantization.** The Schwartz function `Op(a) u` depends continuously
on the pair of the uniform symbol `a` and the Schwartz function `u`. -/
theorem continuous_quantizeUniformCLM :
    Continuous fun z : UniformSymbol n V W m × 𝓢(CoordinateSpace n, V) ↦
      z.1.toSymbol.quantizeUniformCLM z.1.isUniform z.2 := by
  by_cases hW : CompleteSpace W
  · have := (schwartz_withSeminorms ℂ (CoordinateSpace n) W).toPolynormableSpace
    simpa only [quantizeBilinearMap_apply] using
      (quantizeBilinearMap n V W m).continuous_uncurry_of_barrelledSpace
        (fun u ↦ by simpa only [quantizeBilinearMap_apply] using
          continuous_quantizeUniformCLM_apply u)
        fun a ↦ (a.toSymbol.quantizeUniformCLM a.isUniform).continuous.congr fun u ↦
          (quantizeBilinearMap_apply a u).symm
  · simpa only [Symbol.quantizeUniformCLM_of_not_completeSpace hW, zero_apply] using
      continuous_const

/-- **The seminorm estimate of the quantization.** Every Schwartz seminorm of `Op(a) u` is at most a
constant times finitely many seminorms of the uniform symbol `a` and finitely many Schwartz
seminorms of `u`, uniformly in `a` and `u`. -/
theorem exists_seminorm_quantizeUniformCLM_le (k l : ℕ) :
    ∃ (s : Finset (List (Fin n) × List (Fin n))) (t : Finset (ℕ × ℕ)) (C : NNReal),
      ∀ (a : UniformSymbol n V W m) (u : 𝓢(CoordinateSpace n, V)),
        SchwartzMap.seminorm ℂ k l (a.toSymbol.quantizeUniformCLM a.isUniform u) ≤
          C * s.sup (seminormFamily n V W m) a *
            t.sup (schwartzSeminormFamily ℂ (CoordinateSpace n) V) u := by
  simpa only [quantizeBilinearMap_apply] using exists_bilinearMap_seminorm_bound _ _ withSeminorms
    (schwartz_withSeminorms ℂ _ _) (SchwartzMap.seminorm ℂ k l)
    (SchwartzMap.continuous_seminorm k l) (quantizeBilinearMap n V W m)
    (by simpa only [quantizeBilinearMap_apply] using continuous_quantizeUniformCLM)

end UniformSymbol

end TauCeti
