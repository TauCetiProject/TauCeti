/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
public import TauCeti.Geometry.Diffeomorphism.HaarAverage
public import TauCeti.Geometry.Manifold.Sobolev.Diffeomorph

/-!
# Haar averages of pseudodifferential operators on the Sobolev scale

Let `M` be a compact manifold modelled on `ℝⁿ`, with the Sobolev spaces `H^s(M)` of chart
partitions (`TauCeti.chartSobolevSpace`), and let `ρ : G →* (M ≃ₘ M)` be an action of a group `G`
by diffeomorphisms. Each `ρ h` acts on the Sobolev spaces by precomposition,
`(ρ h)^* : H^s(M) ≃L H^s(M)` (`Diffeomorph.chartSobolevCompEquiv`). The **Haar average** of an
operator `P` on the smooth functions on `M`, for a measure `ν` on `G`, is the operator

`Q u (x) = ∫ ((ρ g)_* P) u (x) dν(g)`,

where `(ρ g)_* P : u ↦ P (u ∘ ρ g) ∘ (ρ g)⁻¹` is the pushforward. Suppose that `M` has positive
dimension and a measure `μ` with smooth nonvanishing densities in the charts, and that a compact
boundaryless manifold `G` acts on `M` by diffeomorphisms preserving `μ`, with smooth inverse action
`(g, x) ↦ (ρ g)⁻¹ x` (for instance a compact Lie group acting smoothly and preserving a Riemannian
volume). If `ν` is finite and `P` is a classical pseudodifferential operator of order `m`, then
the Haar average `Q` is again one
(`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`),
so it extends to `H^s(M) → H^t(M)` for `t ≤ s - m` (`TauCeti.chartSobolevExtension`).

This file shows that this extension is **equivariant**: for a left-invariant `ν`, such as a Haar
measure, it commutes with the action of every `ρ h` on the Sobolev spaces,

`Q ∘ (ρ h)^* = (ρ h)^* ∘ Q` on `H^s(M)`

(`TauCeti.chartSobolevExtension_comp_chartSobolevCompEquiv_of_forall_apply_eq_integral`). On
smooth functions `Q` is invariant, `(ρ h)_* Q = Q`
(`TauCeti.pushforwardOperator_eq_of_forall_apply_eq_integral`), and the extension of an invariant
operator satisfying an a priori estimate commutes with the action of the diffeomorphism
(`Diffeomorph.chartSobolevExtension_comp_chartSobolevCompEquiv`). The a priori estimate of a
classical pseudodifferential operator of order `m` is
`TauCeti.exists_norm_chartReading_apply_le`.

## Main results

* `TauCeti.chartSobolevExtension_comp_chartSobolevCompEquiv_of_forall_apply_eq_integral`: the
  extension of a classical Haar average to the Sobolev spaces commutes with the group action.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, (5.5)–(5.6), pp. 516–517: averaging pseudodifferential operators over a compact group.
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  {ι ι' : Type*} [Fintype ι] [Fintype ι']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ' : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)}
  {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {ν : Measure G}
  [ν.IsMulLeftInvariant]
  {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {P Q : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m s t : ℝ}

/-- **Haar averages are equivariant on the Sobolev scale.** Let `ν` be a left-invariant measure on
a group `G` acting on `M` by diffeomorphisms `ρ g`, and let `Q` be the Haar average
`Q u (x) = ∫ ((ρ g)_* P) u (x) dν(g)` of an operator `P`. If `Q` is a classical pseudodifferential
operator of order `m` (for instance by
`exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`, for a
classical `P` and a compact group acting smoothly and preserving a smooth positive density on `M`),
then for chart partitions of `M` and `t ≤ s - m` the extension `H^s(M) → H^t(M)` of `Q` commutes
with the action of every `ρ h` on the Sobolev spaces. -/
theorem chartSobolevExtension_comp_chartSobolevCompEquiv_of_forall_apply_eq_integral
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hψ' : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ' i) 1 x = 1)
    (hQ : Q ∈ classicalPseudodifferentialOperators m)
    (hQP : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) (ht : t ≤ s - m) (h : G) :
    chartSobolevExtension he ψ he' ψ' Q s t ∘L
        ((ρ h).chartSobolevCompEquiv hψ hψ s : _ →L[ℂ] _) =
      ((ρ h).chartSobolevCompEquiv hψ' hψ' t : _ →L[ℂ] _) ∘L
        chartSobolevExtension he ψ he' ψ' Q s t :=
  Diffeomorph.chartSobolevExtension_comp_chartSobolevCompEquiv hψ hψ'
    (exists_norm_chartReading_apply_le hQ hψ ht)
    (pushforwardOperator_eq_of_forall_apply_eq_integral hQP h)

end TauCeti
