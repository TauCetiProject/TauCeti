/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Quantization
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Topology
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.Pseudodifferential.Quantization.Continuity
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Complete
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.Complete
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Automatic continuity of linear maps into spaces of symbols

For a complete `W`, the symbols of order `m` with values in `V →L[ℂ] W` form a Fréchet space, and
so do the classical symbols. By the closed graph theorem, a linear map `L` from a Fréchet space `A`,
or more generally a complete metrizable topological vector space, into either of them is continuous
as soon as it is continuous for a weaker Hausdorff topology of the target. Two such topologies are
used here:

* pointwise convergence of the coefficients: `L` is continuous if `t ↦ (L t)(x, ξ)` is continuous
  for all `x` and `ξ`;
* pointwise convergence of the quantized operators: `L` is continuous if `t ↦ (Op(L t) u)(x)` is
  continuous for all compactly supported Schwartz functions `u` and all `x`. This topology is
  Hausdorff because a symbol is determined by its quantization
  (`TauCeti.Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq`).

The conclusion is much stronger than the hypothesis: every seminorm of `L t`, and for classical
symbols every seminorm of its homogeneous terms and of its remainders, is bounded by a continuous
seminorm of `t`. So an operation on symbols which is defined through the quantized operators, by the
existence of a symbol of the resulting operator, satisfies seminorm estimates automatically.

## Main results

* `TauCeti.Symbol.continuous_of_forall_continuous_coefficient`,
  `TauCeti.Symbol.continuous_of_forall_continuous_quantizeSchwartzValue`: automatic continuity of
  linear maps into the symbols of order `m`.
* `TauCeti.Symbol.clmOfCoefficient`: the continuous linear map to the symbols of order `m` with
  given coefficients, when these are symbols of order `m` depending linearly and pointwise
  continuously on the parameter.
* `TauCeti.Symbol.exists_seminorm_apply_le_sum`: the seminorm estimates of a continuous linear map
  between spaces of symbols.
* `TauCeti.ClassicalSymbol.continuous_of_forall_continuous_coefficient`,
  `TauCeti.ClassicalSymbol.continuous_of_forall_continuous_quantizeSchwartzValue`: automatic
  continuity of linear maps into the classical symbols of order `m`.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorem 2.15.
-/

public section

open Filter Topology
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
  L.continuous_of_seq_closed_graph_of_hasZeroSequenceOfUnits fun _ t₀ _ ht hb ↦
    Symbol.ext <| funext fun p ↦ tendsto_nhds_unique
      (((continuous_coefficient_apply p).tendsto _).comp hb) (((hL p).tendsto t₀).comp ht)

/-- **Automatic continuity for symbols, through the quantized operators.** A linear map `L` from a
Fréchet space, or more generally a complete metrizable topological vector space, to the symbols of
order `m` is continuous as soon as `t ↦ (Op(L t) u)(x)` is continuous for every compactly supported
Schwartz function `u` and every point `x`. -/
theorem continuous_of_forall_continuous_quantizeSchwartzValue [CompleteSpace V]
    (L : A →ₗ[ℂ] Symbol n V W m)
    (hL : ∀ u : 𝓢(CoordinateSpace n, V), HasCompactSupport u → ∀ x,
      Continuous fun t ↦ quantizeSchwartzValue (L t).coefficient u x) : Continuous L :=
  L.continuous_of_seq_closed_graph_of_hasZeroSequenceOfUnits fun _ t₀ _ ht hb ↦
    Symbol.ext <| coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u hu ↦ funext fun x ↦
      tendsto_nhds_unique (((continuous_quantizeSchwartzValue_apply u x).tendsto _).comp hb)
        (((hL u hu x).tendsto t₀).comp ht)

/-- **Linear maps into symbols from their coefficients.** Let `F` be a linear map from a Fréchet
space, or more generally a complete metrizable topological vector space, to the functions on
`ℝⁿ × ℝⁿ` such that every `F t` is the coefficient of a symbol of order `m` and every value
`F t (x, ξ)` depends continuously on `t`. This is the continuous linear map to the symbols of order
`m` with the coefficients `F t`. -/
noncomputable def clmOfCoefficient
    (F : A →ₗ[ℂ] CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (hF : ∀ t, ∃ b : Symbol n V W m, b.coefficient = F t) (hc : ∀ p, Continuous fun t ↦ F t p) :
    A →L[ℂ] Symbol n V W m :=
  let L : A →ₗ[ℂ] Symbol n V W m :=
    { toFun t := (hF t).choose
      map_add' s t := Symbol.ext <| (hF (s + t)).choose_spec.trans <| by
        rw [coefficient_add, (hF s).choose_spec, (hF t).choose_spec, map_add]
      map_smul' c t := Symbol.ext <| (hF (c • t)).choose_spec.trans <| by
        rw [RingHom.id_apply, coefficient_smul, (hF t).choose_spec, map_smul] }
  { L with
    cont := continuous_of_forall_continuous_coefficient L fun p ↦
      (hc p).congr fun t ↦ (congrFun (hF t).choose_spec p).symm }

@[simp]
theorem coefficient_clmOfCoefficient
    (F : A →ₗ[ℂ] CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (hF : ∀ t, ∃ b : Symbol n V W m, b.coefficient = F t) (hc : ∀ p, Continuous fun t ↦ F t p)
    (t : A) : (clmOfCoefficient F hF hc t).coefficient = F t :=
  (hF t).choose_spec

omit [CompleteSpace W] in
/-- **Continuous linear maps between symbols are bounded.** For a continuous linear map `L` from the
symbols of order `m` to those of order `m'`, every seminorm of `L a` is at most a constant times a
finite sum of seminorms of `a`. -/
theorem exists_seminorm_apply_le_sum {m' : ℝ} {V' W' : Type*} [NormedAddCommGroup V']
    [NormedSpace ℂ V'] [NormedAddCommGroup W'] [NormedSpace ℂ W']
    (L : Symbol n V W m →L[ℂ] Symbol n V' W' m') (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) :
    ∃ (s : Finset (Compacts (CoordinateSpace n) × List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ a, Symbol.seminorm K α β (L a) ≤ C * ∑ i ∈ s, Symbol.seminorm i.1 i.2.1 i.2.2 a := by
  have hK : Continuous ((Symbol.seminorm K α β).comp L.toLinearMap) := by
    have := (withSeminorms.continuous_seminorm (K, α, β)).comp L.continuous
    rwa [seminormFamily_apply] at this
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous withSeminorms _ hK
  refine ⟨s, C, C.coe_nonneg, fun a ↦ (h a).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ((Seminorm.finset_sup_le_sum _ s a).trans_eq ?_) C.coe_nonneg
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun ⟨K, α, β⟩ _ ↦ by rw [seminormFamily_apply]

end Symbol

namespace ClassicalSymbol

/-- **Automatic continuity for classical symbols.** A linear map `L` from a Fréchet space, or more
generally a complete metrizable topological vector space, to the classical symbols of order `m` is
continuous, in all the seminorms of the homogeneous terms and of the remainders, as soon as every
value `(L t)(x, ξ)` of the full symbol depends continuously on `t`. -/
theorem continuous_of_forall_continuous_coefficient (L : A →ₗ[ℂ] ClassicalSymbol n V W m)
    (hL : ∀ p, Continuous fun t ↦ (L t).toSymbol.coefficient p) : Continuous L :=
  L.continuous_of_seq_closed_graph_of_hasZeroSequenceOfUnits fun _ t₀ _ ht hb ↦
    ClassicalSymbol.ext <| Symbol.ext <| funext fun p ↦ tendsto_nhds_unique
      ((((Symbol.continuous_coefficient_apply p).comp continuous_toSymbol).tendsto _).comp hb)
      (((hL p).tendsto t₀).comp ht)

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

end TauCeti
