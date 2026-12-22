/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Flow.WeakBundle
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.VectorBundle.Complementary.Projection
import TauCeti.Topology.VectorBundle.FiniteDimensional

/-!
# The dimensions of the subspaces of a hyperbolic set of a flow are locally constant

Let `Λ` be a hyperbolic set of a `C¹` flow with generator `X`, on a manifold modelled on a
finite-dimensional space `E`, with hyperbolic splitting `T_xM = E^s_x ⊕ ℝX(x) ⊕ E^u_x`. Then
`dim E^s_x + 1 + dim E^u_x = dim E` at every `x ∈ Λ`
(`TauCeti.FlowHyperbolicSplitting.finrank_stable_add_one_add_finrank_unstable`), and `dim E^s_x`,
`dim E^u_x` and the dimensions of the weak subspaces `E^s_x ⊕ ℝX(x)` and `E^u_x ⊕ ℝX(x)` are
locally constant on `Λ`.

The weak stable and the unstable bundles are complementary and closed over `Λ`
(`TauCeti.FlowHyperbolicSplitting.isClosed_setOf_snd_mem_stable_sup_span`,
`TauCeti.FlowHyperbolicSplitting.isClosed_setOf_snd_mem_unstable`), so their ranks are locally
constant by `TauCeti.BundleSubspace.isLocallyConstant_finrank`; the other two follow by reversing
time.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

open Bundle Module Set
open scoped Manifold

namespace TauCeti.FlowHyperbolicSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {g : Flow ℝ M} {Λ : Set M} (S : FlowHyperbolicSplitting I g Λ)

/-- The weak stable subspace has one dimension more than the stable subspace. -/
theorem finrank_stable_sup_span (h : IsFlowHyperbolicSet I g Λ) {x : M} (hx : x ∈ Λ) :
    finrank ℝ ↥(S.stable x ⊔ Submodule.span ℝ {g.generator I x}) =
      finrank ℝ (S.stable x) + 1 := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (S.stable x)
    (Submodule.span ℝ {g.generator I x})
  rwa [(S.disjoint_span_generator x hx).eq_bot, finrank_bot, add_zero,
    finrank_span_singleton (h.generator_ne_zero hx)] at hsum

/-- The weak unstable subspace has one dimension more than the unstable subspace. -/
theorem finrank_unstable_sup_span (h : IsFlowHyperbolicSet I g Λ) {x : M} (hx : x ∈ Λ) :
    finrank ℝ ↥(S.unstable x ⊔ Submodule.span ℝ {g.generator I x}) =
      finrank ℝ (S.unstable x) + 1 := by
  have hrev := S.reverse.finrank_stable_sup_span h.reverse hx
  rwa [reverse_stable, Flow.generator_reverse, ← Set.neg_singleton, Submodule.span_neg] at hrev

/-- On a hyperbolic set of a flow, `dim E^s_x + 1 + dim E^u_x` is the dimension of the
manifold. -/
theorem finrank_stable_add_one_add_finrank_unstable (h : IsFlowHyperbolicSet I g Λ) {x : M}
    (hx : x ∈ Λ) :
    finrank ℝ (S.stable x) + 1 + finrank ℝ (S.unstable x) = finrank ℝ E := by
  rw [← S.finrank_stable_sup_span h hx]
  exact finrank_add_finrank_eq_of_isCompl E (S.isCompl x hx)

/-- **Local constancy of `dim E^u`.** On a hyperbolic set of a flow, `x ↦ dim E^u_x` is locally
constant. -/
theorem isLocallyConstant_finrank_unstable (h : IsFlowHyperbolicSet I g Λ) :
    IsLocallyConstant fun x : Λ ↦ finrank ℝ (S.unstable x) :=
  BundleSubspace.isLocallyConstant_finrank (fun x : Λ ↦ S.unstable x)
    (fun x : Λ ↦ S.stable x ⊔ Submodule.span ℝ {g.generator I (x : M)})
    (fun x ↦ (S.isCompl x x.property).symm) (S.isClosed_setOf_snd_mem_unstable h)
    (S.isClosed_setOf_snd_mem_stable_sup_span h)

/-- **Local constancy of `dim E^s`.** On a hyperbolic set of a flow, `x ↦ dim E^s_x` is locally
constant. -/
theorem isLocallyConstant_finrank_stable (h : IsFlowHyperbolicSet I g Λ) :
    IsLocallyConstant fun x : Λ ↦ finrank ℝ (S.stable x) :=
  S.reverse.isLocallyConstant_finrank_unstable h.reverse

/-- On a hyperbolic set of a flow, the dimension of the weak stable subspace `E^s_x ⊕ ℝX(x)` is
locally constant. -/
theorem isLocallyConstant_finrank_stable_sup_span (h : IsFlowHyperbolicSet I g Λ) :
    IsLocallyConstant fun x : Λ ↦
      finrank ℝ ↥(S.stable x ⊔ Submodule.span ℝ {g.generator I (x : M)}) := by
  simp_rw [fun x : Λ ↦ S.finrank_stable_sup_span h x.property]
  exact (S.isLocallyConstant_finrank_stable h).comp (· + 1)

/-- On a hyperbolic set of a flow, the dimension of the weak unstable subspace `E^u_x ⊕ ℝX(x)` is
locally constant. -/
theorem isLocallyConstant_finrank_unstable_sup_span (h : IsFlowHyperbolicSet I g Λ) :
    IsLocallyConstant fun x : Λ ↦
      finrank ℝ ↥(S.unstable x ⊔ Submodule.span ℝ {g.generator I (x : M)}) := by
  simp_rw [fun x : Λ ↦ S.finrank_unstable_sup_span h x.property]
  exact (S.isLocallyConstant_finrank_unstable h).comp (· + 1)

end TauCeti.FlowHyperbolicSplitting
