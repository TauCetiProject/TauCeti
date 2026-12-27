/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Flow.WeakBundle
public import TauCeti.Topology.VectorBundle.Complementary.Projection
import TauCeti.LinearAlgebra.Projection
import TauCeti.Topology.VectorBundle.Riemannian.ComplementBound

/-!
# Continuity of the splitting of a hyperbolic set of a flow

Let `Λ` be a hyperbolic set of a `C¹` flow with generator `X`, on a manifold modelled on a
finite-dimensional space, for a continuous Riemannian metric, with hyperbolic splitting
`T_xM = E^s_x ⊕ ℝX(x) ⊕ E^u_x`. Each summand has a projection along the sum of the other two.

* The three projections have norms bounded uniformly in `x ∈ Λ`
  (`TauCeti.FlowHyperbolicSplitting.exists_norm_projection_le`). Equivalently, the three summands
  are uniformly transverse: `‖v‖, ‖w‖, ‖z‖ ≤ C ‖v + w + z‖` for `v ∈ E^s_x`, `w ∈ ℝX(x)`,
  `z ∈ E^u_x` (`TauCeti.FlowHyperbolicSplitting.exists_norm_le_mul_norm_add_add`).
* Read in any linear trivialization of the tangent bundle, the three projections are continuous
  functions of `x ∈ Λ`
  (`TauCeti.FlowHyperbolicSplitting.continuousOn_projectionInCoordinates_stable`,
  `TauCeti.FlowHyperbolicSplitting.continuousOn_projectionInCoordinates_unstable`,
  `TauCeti.FlowHyperbolicSplitting.continuousOn_projectionInCoordinates_span_generator`). This is
  the continuity of the splitting, which the definition of a hyperbolic set does not assume.

Each summand and its complement are closed over `Λ`, by `TauCeti.Dynamics.HyperbolicSet.Flow.Closed`
and `TauCeti.Dynamics.HyperbolicSet.Flow.WeakBundle`, so both statements are instances of the
results on closed complementary families of subspaces of a vector bundle,
`TauCeti.BundleSubspace.exists_norm_projection_le` and
`TauCeti.BundleSubspace.continuousOn_projectionInCoordinates`.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
* R. Bowen, D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975), 181–202,
  §1.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold

namespace TauCeti.FlowHyperbolicSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {g : Flow ℝ M} {Λ : Set M} (S : FlowHyperbolicSplitting I g Λ)

/-- **Uniformly bounded projections of a flow splitting.** On a hyperbolic set `Λ` of a flow, the
projections onto `E^s_x` along `E^u_x ⊕ ℝX(x)`, onto `ℝX(x)` along `E^s_x ⊕ E^u_x` and onto `E^u_x`
along `E^s_x ⊕ ℝX(x)` are bounded by one constant for all `x ∈ Λ`. -/
theorem exists_norm_projection_le (h : IsFlowHyperbolicSet I g Λ) :
    ∃ C, 0 < C ∧ ∀ (x : M) (hx : x ∈ Λ) (u : TangentSpace I x),
      ‖(S.stable x).projection _ (S.isCompl_unstable_sup_span hx).symm u‖ ≤ C * ‖u‖ ∧
      ‖(Submodule.span ℝ {g.generator I x}).projection _ (S.isCompl_span_generator hx) u‖ ≤
        C * ‖u‖ ∧
      ‖(S.unstable x).projection _ (S.isCompl x hx).symm u‖ ≤ C * ‖u‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := BundleSubspace.exists_norm_projection_le (fun x : Λ ↦ S.stable x)
    (fun x : Λ ↦ S.unstable x ⊔ Submodule.span ℝ {g.generator I (x : M)})
    (fun x ↦ (S.isCompl_unstable_sup_span x.property).symm)
    (S.isClosed_setOf_snd_mem_stable h) (S.isClosed_setOf_snd_mem_unstable_sup_span h) h.isCompact
  obtain ⟨C₂, -, h₂⟩ := BundleSubspace.exists_norm_projection_le
    (fun x : Λ ↦ Submodule.span ℝ {g.generator I (x : M)})
    (fun x : Λ ↦ S.stable x ⊔ S.unstable x) (fun x ↦ S.isCompl_span_generator x.property)
    h.isClosed_setOf_snd_mem_span_generator (S.isClosed_setOf_snd_mem_stable_sup_unstable h)
    h.isCompact
  obtain ⟨C₃, -, h₃⟩ := BundleSubspace.exists_norm_projection_le (fun x : Λ ↦ S.unstable x)
    (fun x : Λ ↦ S.stable x ⊔ Submodule.span ℝ {g.generator I (x : M)})
    (fun x ↦ (S.isCompl x x.property).symm)
    (S.isClosed_setOf_snd_mem_unstable h) (S.isClosed_setOf_snd_mem_stable_sup_span h) h.isCompact
  refine ⟨max C₁ (max C₂ C₃), lt_max_of_lt_left hC₁, fun x hx u ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (h₁ ⟨x, hx⟩ u).trans (by gcongr; exact le_max_left _ _)
  · exact (h₂ ⟨x, hx⟩ u).trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · exact (h₃ ⟨x, hx⟩ u).trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))

/-- **Uniform transversality of a flow splitting.** On a hyperbolic set `Λ` of a flow there is
`C > 0` such that each of `v ∈ E^s_x`, `w ∈ ℝX(x)`, `z ∈ E^u_x` has norm at most
`C ‖v + w + z‖`, for every `x ∈ Λ`. -/
theorem exists_norm_le_mul_norm_add_add (h : IsFlowHyperbolicSet I g Λ) :
    ∃ C, 0 < C ∧ ∀ x ∈ Λ, ∀ v ∈ S.stable x, ∀ w ∈ Submodule.span ℝ {g.generator I x},
      ∀ z ∈ S.unstable x,
        ‖v‖ ≤ C * ‖v + w + z‖ ∧ ‖w‖ ≤ C * ‖v + w + z‖ ∧ ‖z‖ ≤ C * ‖v + w + z‖ := by
  obtain ⟨C, hC, hproj⟩ := S.exists_norm_projection_le h
  refine ⟨C, hC, fun x hx v hv w hw z hz ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hproj x hx (v + w + z)
  rw [Submodule.projection_apply_eq_of_mem_of_sub_mem _ hv (by
    rw [show v + w + z - v = z + w by abel]; exact Submodule.add_mem_sup hz hw)] at h₁
  rw [Submodule.projection_apply_eq_of_mem_of_sub_mem _ hw (by
    rw [show v + w + z - w = v + z by abel]; exact Submodule.add_mem_sup hv hz)] at h₂
  rw [Submodule.projection_apply_eq_of_mem_of_sub_mem _ hz (by
    rw [add_sub_cancel_right]; exact Submodule.add_mem_sup hv hw)] at h₃
  exact ⟨h₁, h₂, h₃⟩

/-- **Continuity of `E^s`.** On a hyperbolic set of a flow, the projection onto `E^s_x` along
`E^u_x ⊕ ℝX(x)`, read in a linear trivialization of the tangent bundle, is continuous in `x`. -/
theorem continuousOn_projectionInCoordinates_stable (h : IsFlowHyperbolicSet I g Λ)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [e.IsLinear ℝ] :
    ContinuousOn (BundleSubspace.projectionInCoordinates (fun x : Λ ↦ S.stable x)
      (fun x : Λ ↦ S.unstable x ⊔ Submodule.span ℝ {g.generator I (x : M)})
      (fun x ↦ (S.isCompl_unstable_sup_span x.property).symm) e) {x : Λ | (x : M) ∈ e.baseSet} :=
  BundleSubspace.continuousOn_projectionInCoordinates _ _ _ (S.isClosed_setOf_snd_mem_stable h)
    (S.isClosed_setOf_snd_mem_unstable_sup_span h) e

/-- **Continuity of `E^u`.** On a hyperbolic set of a flow, the projection onto `E^u_x` along
`E^s_x ⊕ ℝX(x)`, read in a linear trivialization of the tangent bundle, is continuous in `x`. -/
theorem continuousOn_projectionInCoordinates_unstable (h : IsFlowHyperbolicSet I g Λ)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [e.IsLinear ℝ] :
    ContinuousOn (BundleSubspace.projectionInCoordinates (fun x : Λ ↦ S.unstable x)
      (fun x : Λ ↦ S.stable x ⊔ Submodule.span ℝ {g.generator I (x : M)})
      (fun x ↦ (S.isCompl x x.property).symm) e) {x : Λ | (x : M) ∈ e.baseSet} :=
  BundleSubspace.continuousOn_projectionInCoordinates _ _ _ (S.isClosed_setOf_snd_mem_unstable h)
    (S.isClosed_setOf_snd_mem_stable_sup_span h) e

/-- On a hyperbolic set of a flow, the projection onto the flow direction `ℝX(x)` along
`E^s_x ⊕ E^u_x`, read in a linear trivialization of the tangent bundle, is continuous in `x`. -/
theorem continuousOn_projectionInCoordinates_span_generator (h : IsFlowHyperbolicSet I g Λ)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [e.IsLinear ℝ] :
    ContinuousOn (BundleSubspace.projectionInCoordinates
      (fun x : Λ ↦ Submodule.span ℝ {g.generator I (x : M)})
      (fun x : Λ ↦ S.stable x ⊔ S.unstable x) (fun x ↦ S.isCompl_span_generator x.property) e)
      {x : Λ | (x : M) ∈ e.baseSet} :=
  BundleSubspace.continuousOn_projectionInCoordinates _ _ _
    h.isClosed_setOf_snd_mem_span_generator (S.isClosed_setOf_snd_mem_stable_sup_unstable h) e

end TauCeti.FlowHyperbolicSplitting
