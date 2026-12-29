/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Quantization
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Topology
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.Uniform
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.Pseudodifferential.Quantization.Continuity
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Complete
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.Complete
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Automatic continuity of linear maps into spaces of symbols

For a complete `W`, the symbols of order `m` with values in `V →L[ℂ] W` form a Fréchet space, and
so do the classical symbols and the uniform symbols. By the closed graph theorem, a linear map `L`
from a Fréchet space `A`, or more generally a complete metrizable topological vector space, into any
of them is continuous as soon as it is continuous for a weaker Hausdorff topology of the target. Two
such topologies are used here:

* pointwise convergence of the coefficients: `L` is continuous if `t ↦ (L t)(x, ξ)` is continuous
  for all `x` and `ξ`;
* pointwise convergence of the quantized operators: `L` is continuous if `t ↦ (Op(L t) u)(x)` is
  continuous for all compactly supported Schwartz functions `u` and all `x`. This topology is
  Hausdorff because a symbol is determined by its quantization
  (`TauCeti.Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq`).

The conclusion is much stronger than the hypothesis: every seminorm of `L t`, and for classical
symbols every seminorm of its homogeneous terms and of its remainders, is bounded by a continuous
seminorm of `t`. For uniform symbols these seminorms are suprema over all positions. So an operation
on symbols which is defined through the quantized operators, by the existence of a symbol of the
resulting operator, satisfies seminorm estimates automatically.

## Main results

* `TauCeti.Symbol.continuous_of_forall_continuous_coefficient`,
  `TauCeti.Symbol.continuous_of_forall_continuous_quantizeSchwartzValue`: automatic continuity of
  linear maps into the symbols of order `m`.
* `TauCeti.Symbol.clmOfCoefficient`: the continuous linear map to the symbols of order `m` with
  given coefficients, when these are symbols of order `m` depending linearly and pointwise
  continuously on the parameter.
* `TauCeti.ClassicalSymbol.continuous_of_forall_continuous_coefficient`,
  `TauCeti.ClassicalSymbol.continuous_of_forall_continuous_quantizeSchwartzValue`: automatic
  continuity of linear maps into the classical symbols of order `m`.
* `TauCeti.UniformSymbol.continuous_of_forall_continuous_coefficient`,
  `TauCeti.UniformSymbol.continuous_of_forall_continuous_quantizeSchwartzValue`: automatic
  continuity of linear maps into the uniform symbols of order `m`.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorem 2.15.
-/

public section

open Topology
open TopologicalSpace (Compacts)
open scoped SchwartzMap

namespace TauCeti

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  {A : Type*} [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [CompleteSpace A] [(𝓝 (0 : A)).IsCountablyGenerated] [T0Space A]
  [ContinuousSMul ℂ A]

namespace Symbol

/-- **Automatic continuity for symbols.** A linear map `L` from a Fréchet space, or more generally a
complete metrizable topological vector space, to the symbols of order `m` is continuous as soon as
every value `(L t)(x, ξ)` of the coefficient depends continuously on `t`. -/
theorem continuous_of_forall_continuous_coefficient (L : A →ₗ[ℂ] Symbol n V W m)
    (hL : ∀ p, Continuous fun t ↦ (L t).coefficient p) : Continuous L :=
  L.continuous_of_injective_comp_eq (continuous_pi hL) (continuous_pi continuous_coefficient_apply)
    coefficient_injective fun _ ↦ rfl

/-- **Automatic continuity for symbols, through the quantized operators.** A linear map `L` from a
Fréchet space, or more generally a complete metrizable topological vector space, to the symbols of
order `m` is continuous as soon as `t ↦ (Op(L t) u)(x)` is continuous for every compactly supported
Schwartz function `u` and every point `x`. -/
theorem continuous_of_forall_continuous_quantizeSchwartzValue [CompleteSpace V]
    (L : A →ₗ[ℂ] Symbol n V W m)
    (hL : ∀ u : 𝓢(CoordinateSpace n, V), HasCompactSupport u → ∀ x,
      Continuous fun t ↦ quantizeSchwartzValue (L t).coefficient u x) : Continuous L :=
  L.continuous_of_injective_comp_eq
    (g := fun b (u : {u : 𝓢(CoordinateSpace n, V) // HasCompactSupport u}) ↦
      quantizeSchwartzValue b.coefficient u)
    (continuous_pi fun u ↦ continuous_pi (hL u u.property))
    (continuous_pi fun u ↦ continuous_pi (continuous_quantizeSchwartzValue_apply u.val))
    (fun _ _ h ↦ Symbol.ext <| coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u hu ↦
      congrFun h ⟨u, hu⟩)
    fun _ ↦ rfl

/-- The coefficients of the symbols of order `m`, as a linear map. -/
private def coefficientLinearMap :
    Symbol n V W m →ₗ[ℂ] CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W where
  toFun := coefficient
  map_add' := coefficient_add
  map_smul' := coefficient_smul

omit [CompleteSpace W] in
private theorem coefficientLinearMap_apply (b : Symbol n V W m) :
    coefficientLinearMap b = b.coefficient :=
  rfl

omit [CompleteSpace W] in
private theorem coefficientLinearMap_injective :
    Function.Injective (coefficientLinearMap : Symbol n V W m → _) :=
  coefficient_injective

/-- **Linear maps into symbols from their coefficients.** Let `F` be a linear map from a Fréchet
space, or more generally a complete metrizable topological vector space, to the functions on
`ℝⁿ × ℝⁿ` such that every `F t` is the coefficient of a symbol of order `m` and every value
`F t (x, ξ)` depends continuously on `t`. This is the continuous linear map to the symbols of order
`m` with the coefficients `F t`. -/
noncomputable def clmOfCoefficient
    (F : A →ₗ[ℂ] CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (hF : ∀ t, ∃ b : Symbol n V W m, b.coefficient = F t) (hc : ∀ p, Continuous fun t ↦ F t p) :
    A →L[ℂ] Symbol n V W m :=
  { F.codRestrictOfInjective coefficientLinearMap coefficientLinearMap_injective
      fun t ↦ LinearMap.mem_range.mpr (hF t) with
    cont := continuous_of_forall_continuous_coefficient _ fun p ↦ (hc p).congr fun t ↦ by
      rw [← coefficientLinearMap_apply, LinearMap.codRestrictOfInjective_comp_apply] }

@[simp]
theorem coefficient_clmOfCoefficient
    (F : A →ₗ[ℂ] CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (hF : ∀ t, ∃ b : Symbol n V W m, b.coefficient = F t) (hc : ∀ p, Continuous fun t ↦ F t p)
    (t : A) : (clmOfCoefficient F hF hc t).coefficient = F t := by
  rw [← coefficientLinearMap_apply, clmOfCoefficient, ContinuousLinearMap.coe_mk',
    LinearMap.codRestrictOfInjective_comp_apply]

end Symbol

namespace ClassicalSymbol

/-- **Automatic continuity for classical symbols.** A linear map `L` from a Fréchet space, or more
generally a complete metrizable topological vector space, to the classical symbols of order `m` is
continuous, in all the seminorms of the homogeneous terms and of the remainders, as soon as every
value `(L t)(x, ξ)` of the full symbol depends continuously on `t`. -/
theorem continuous_of_forall_continuous_coefficient (L : A →ₗ[ℂ] ClassicalSymbol n V W m)
    (hL : ∀ p, Continuous fun t ↦ (L t).toSymbol.coefficient p) : Continuous L :=
  L.continuous_of_injective_comp_eq (continuous_pi hL)
    (continuous_pi fun p ↦ (Symbol.continuous_coefficient_apply p).comp continuous_toSymbol)
    (Symbol.coefficient_injective.comp toSymbol_injective) fun _ ↦ rfl

/-- **Automatic continuity for classical symbols, through the quantized operators.** A linear map
`L` from a Fréchet space, or more generally a complete metrizable topological vector space, to the
classical symbols of order `m` is continuous, in all the seminorms of the homogeneous terms and of
the remainders, as soon as `t ↦ (Op(L t) u)(x)` is continuous for every compactly supported Schwartz
function `u` and every point `x`. -/
theorem continuous_of_forall_continuous_quantizeSchwartzValue [CompleteSpace V]
    (L : A →ₗ[ℂ] ClassicalSymbol n V W m)
    (hL : ∀ u : 𝓢(CoordinateSpace n, V), HasCompactSupport u → ∀ x,
      Continuous fun t ↦ quantizeSchwartzValue (L t).toSymbol.coefficient u x) : Continuous L :=
  continuous_of_forall_continuous_coefficient L fun p ↦
    (Symbol.continuous_coefficient_apply p).comp <| by
      simpa [Function.comp_def] using Symbol.continuous_of_forall_continuous_quantizeSchwartzValue
        ((toSymbolCLM n V W m).toLinearMap.comp L) (by simpa using hL)

end ClassicalSymbol

namespace UniformSymbol

/-- **Automatic continuity for uniform symbols.** A linear map `L` from a Fréchet space, or more
generally a complete metrizable topological vector space, to the uniform symbols of order `m` is
continuous, in all the seminorms taken over all positions, as soon as every value `(L t)(x, ξ)` of
the coefficient depends continuously on `t`. -/
theorem continuous_of_forall_continuous_coefficient (L : A →ₗ[ℂ] UniformSymbol n V W m)
    (hL : ∀ p, Continuous fun t ↦ (L t).toSymbol.coefficient p) : Continuous L :=
  L.continuous_of_injective_comp_eq (continuous_pi hL) (continuous_pi continuous_coefficient_apply)
    (Symbol.coefficient_injective.comp toSymbol_injective) fun _ ↦ rfl

/-- **Automatic continuity for uniform symbols, through the quantized operators.** A linear map `L`
from a Fréchet space, or more generally a complete metrizable topological vector space, to the
uniform symbols of order `m` is continuous, in all the seminorms taken over all positions, as soon
as `t ↦ (Op(L t) u)(x)` is continuous for every compactly supported Schwartz function `u` and every
point `x`. -/
theorem continuous_of_forall_continuous_quantizeSchwartzValue [CompleteSpace V]
    (L : A →ₗ[ℂ] UniformSymbol n V W m)
    (hL : ∀ u : 𝓢(CoordinateSpace n, V), HasCompactSupport u → ∀ x,
      Continuous fun t ↦ quantizeSchwartzValue (L t).toSymbol.coefficient u x) : Continuous L :=
  continuous_of_forall_continuous_coefficient L fun p ↦
    (Symbol.continuous_coefficient_apply p).comp <| by
      simpa [Function.comp_def] using Symbol.continuous_of_forall_continuous_quantizeSchwartzValue
        ((toSymbolCLM n V W m).toLinearMap.comp L) (by simpa using hL)

end UniformSymbol

end TauCeti
