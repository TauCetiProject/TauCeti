/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.LinearAlgebra.Determinant.Line

/-!
# The determinant line of a first-order operator after an invertible field of maps

Let `G` be an essentially bounded field of maps with essentially bounded pointwise two-sided
inverses `G'`. On a space of jets mapped in by `ι`, the first-order operator of the composite
coefficient field `G ∘ N` is the operator of `N` followed by the invertible multiplication by `G`
(`TauCeti.jetOperator_comp_eq_operatorMultiplication_comp`), so the two operators have the same
kernel and isomorphic cokernels, and the same index (`TauCeti.index_jetOperator_comp_comp`). This
file identifies their determinant lines (`TauCeti.detLineJetOperatorCompEquiv`), by the transport
of determinant lines along that commuting square (`LinearMap.detLineCongr`).

A typical use is an operator read in a chart that rotates the target fibres: a linearized Floer
operator on a cylinder, read in the end chart of a pair of pants, is followed by multiplication by
the rotation of the chart, and its determinant line is identified with that of the original
operator.

## Main definitions

* `TauCeti.detLineJetOperatorCompEquiv`: the determinant line of the operator of `N` is that of
  the operator of `G ∘ N`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {V W U X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)}
  {G : ℝ × ℝ → W →L[ℝ] U} {G' : ℝ × ℝ → U →L[ℝ] W} {N : ℝ × ℝ → V × V × V →L[ℝ] W}

/-- **The determinant line after an invertible field of maps.** If the essentially bounded field
`G` of maps has essentially bounded pointwise two-sided inverses `G'`, then on a space of jets
mapped in by `ι` the operator of the composite field `G ∘ N` is the operator of `N` followed by the
invertible multiplication by `G`. This is the transport of determinant lines
(`LinearMap.detLineCongr`) along that commuting square: it is the identity on the common kernel and
the map induced by the multiplication on cokernels. -/
noncomputable def detLineJetOperatorCompEquiv (hG : MemLp G ∞ μ) (hG' : MemLp G' ∞ μ)
    (hN : MemLp N ∞ μ) (hGG' : ∀ᵐ z ∂μ, (G z).comp (G' z) = ContinuousLinearMap.id ℝ U)
    (hG'G : ∀ᵐ z ∂μ, (G' z).comp (G z) = ContinuousLinearMap.id ℝ W)
    (ι : X →L[ℝ] Lp (V × V × V) p μ) :
    (((jetOperator p μ N).comp ι : X →L[ℝ] Lp W p μ) : X →ₗ[ℝ] Lp W p μ).detLine ≃ₗ[ℝ]
      (((jetOperator p μ fun z ↦ (G z).comp (N z)).comp ι : X →L[ℝ] Lp U p μ) :
        X →ₗ[ℝ] Lp U p μ).detLine :=
  LinearMap.detLineCongr _ (LinearEquiv.refl ℝ X)
    (LinearEquiv.ofLinearMap
      (Lp.operatorMultiplication p (hG.toLp G) : Lp W p μ →ₗ[ℝ] Lp U p μ)
      (Lp.operatorMultiplication p (hG'.toLp G'))
      (congrArg ContinuousLinearMap.toLinearMap
        (Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id hG' hG hGG'))
      (congrArg ContinuousLinearMap.toLinearMap
        (Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id hG hG' hG'G)))
    (LinearMap.ext fun ξ ↦
      congrArg (fun T ↦ T (ι ξ)) (jetOperator_comp_eq_operatorMultiplication_comp hG hN))

/-- `TauCeti.detLineJetOperatorCompEquiv` is the transport of determinant lines along the
commuting square of the identity and the multiplication by `G`. -/
theorem detLineJetOperatorCompEquiv_def (hG : MemLp G ∞ μ) (hG' : MemLp G' ∞ μ)
    (hN : MemLp N ∞ μ) (hGG' : ∀ᵐ z ∂μ, (G z).comp (G' z) = ContinuousLinearMap.id ℝ U)
    (hG'G : ∀ᵐ z ∂μ, (G' z).comp (G z) = ContinuousLinearMap.id ℝ W)
    (ι : X →L[ℝ] Lp (V × V × V) p μ) :
    detLineJetOperatorCompEquiv hG hG' hN hGG' hG'G ι =
      LinearMap.detLineCongr _ (LinearEquiv.refl ℝ X)
        (LinearEquiv.ofLinearMap
          (Lp.operatorMultiplication p (hG.toLp G) : Lp W p μ →ₗ[ℝ] Lp U p μ)
          (Lp.operatorMultiplication p (hG'.toLp G'))
          (congrArg ContinuousLinearMap.toLinearMap
            (Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id
              hG' hG hGG'))
          (congrArg ContinuousLinearMap.toLinearMap
            (Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id
              hG hG' hG'G)))
        (LinearMap.ext fun ξ ↦
          congrArg (fun T ↦ T (ι ξ)) (jetOperator_comp_eq_operatorMultiplication_comp hG hN)) :=
  (rfl)

end TauCeti
