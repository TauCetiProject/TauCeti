/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Flow.Closed
import TauCeti.Topology.VectorBundle.Complementary.ClosedSum

/-!
# The weak stable and weak unstable bundles of a hyperbolic set of a flow are closed

Let `Λ` be a hyperbolic set of a `C¹` flow `g` with generator `X`, on a manifold modelled on a
finite-dimensional space, with hyperbolic splitting `T_xM = E^s_x ⊕ ℝX(x) ⊕ E^u_x`. The *weak
stable* and *weak unstable* subspaces at `x ∈ Λ` are `E^s_x ⊕ ℝX(x)` and `E^u_x ⊕ ℝX(x)`. When `Λ`
is closed, for instance when `M` is Hausdorff, the set of tangent vectors `v` with base point
`x ∈ Λ` and `v ∈ E^s_x ⊕ ℝX(x)` is closed in the total space of the tangent bundle
(`TauCeti.FlowHyperbolicSplitting.isClosed_weakStableBundle`), and likewise for `E^u_x ⊕ ℝX(x)`
(`TauCeti.FlowHyperbolicSplitting.isClosed_weakUnstableBundle`).

The bundle `E^s` is closed by `TauCeti.FlowHyperbolicSplitting.isClosed_stableBundle`, and the line
bundle `ℝX` is closed because `X` is continuous without zeros on `Λ`. These two bundles meet only
in the zero vectors, and the sum of two such closed families of subspaces is closed
(`TauCeti.BundleSubspace.isClosed_sup`). The same argument applies to `E^s ⊕ E^u`.

For the uniform bounds and the continuity of the three projections of the splitting, the relevant
statement is closedness in the part of the tangent bundle over `Λ`, which needs no closedness of
`Λ`: `TauCeti.FlowHyperbolicSplitting.isClosed_setOf_snd_mem_stable_sup_span` and its companions.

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

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

namespace FlowHyperbolicSplitting

variable {g : Flow ℝ M} {Λ : Set M} (S : FlowHyperbolicSplitting I g Λ)

/-- The weak stable bundle of a hyperbolic splitting of a flow: the tangent vectors `v` with base
point `x ∈ Λ` and `v ∈ E^s_x ⊕ ℝX(x)`. -/
def weakStableBundle : Set (TangentBundle I M) :=
  {v | v.proj ∈ Λ ∧ v.snd ∈ S.stable v.proj ⊔ Submodule.span ℝ {g.generator I v.proj}}

/-- The weak unstable bundle of a hyperbolic splitting of a flow: the tangent vectors `v` with base
point `x ∈ Λ` and `v ∈ E^u_x ⊕ ℝX(x)`. -/
def weakUnstableBundle : Set (TangentBundle I M) :=
  {v | v.proj ∈ Λ ∧ v.snd ∈ S.unstable v.proj ⊔ Submodule.span ℝ {g.generator I v.proj}}

@[simp]
theorem mem_weakStableBundle {v : TangentBundle I M} :
    v ∈ S.weakStableBundle ↔
      v.proj ∈ Λ ∧ v.snd ∈ S.stable v.proj ⊔ Submodule.span ℝ {g.generator I v.proj} :=
  Iff.rfl

@[simp]
theorem mem_weakUnstableBundle {v : TangentBundle I M} :
    v ∈ S.weakUnstableBundle ↔
      v.proj ∈ Λ ∧ v.snd ∈ S.unstable v.proj ⊔ Submodule.span ℝ {g.generator I v.proj} :=
  Iff.rfl

theorem stableBundle_subset_weakStableBundle : S.stableBundle ⊆ S.weakStableBundle :=
  fun _ hv ↦ (S.mem_stableBundle.1 hv).imp_right Submodule.mem_sup_left

theorem unstableBundle_subset_weakUnstableBundle : S.unstableBundle ⊆ S.weakUnstableBundle :=
  fun _ hv ↦ (S.mem_unstableBundle.1 hv).imp_right Submodule.mem_sup_left

/-- The weak unstable bundle of a flow is the weak stable bundle of the reversed flow. -/
@[simp]
theorem weakStableBundle_reverse : S.reverse.weakStableBundle = S.weakUnstableBundle := by
  ext v
  rw [mem_weakStableBundle, mem_weakUnstableBundle, reverse_stable, Flow.generator_reverse,
    ← Set.neg_singleton, Submodule.span_neg]

/-- The weak stable bundle of a flow is the weak unstable bundle of the reversed flow. -/
@[simp]
theorem weakUnstableBundle_reverse : S.reverse.weakUnstableBundle = S.weakStableBundle := by
  ext v
  rw [mem_weakStableBundle, mem_weakUnstableBundle, reverse_unstable, Flow.generator_reverse,
    ← Set.neg_singleton, Submodule.span_neg]

/-- The weak unstable and stable subspaces are complementary: `T_xM = (E^u_x ⊕ ℝX(x)) ⊕ E^s_x`. -/
theorem isCompl_unstable_sup_span {x : M} (hx : x ∈ Λ) :
    IsCompl (S.unstable x ⊔ Submodule.span ℝ {g.generator I x}) (S.stable x) := by
  rw [sup_comm]
  exact (Disjoint.isCompl_sup_right_of_isCompl_sup_left (S.disjoint_span_generator x hx)
    (S.isCompl x hx)).symm

/-- The flow direction is complementary to `E^s_x ⊕ E^u_x`. -/
theorem isCompl_span_generator {x : M} (hx : x ∈ Λ) :
    IsCompl (Submodule.span ℝ {g.generator I x}) (S.stable x ⊔ S.unstable x) :=
  Disjoint.isCompl_sup_right_of_isCompl_sup_left (S.disjoint_span_generator x hx).symm
    (sup_comm (S.stable x) _ ▸ S.isCompl x hx)

/-- The stable and unstable subspaces of a flow meet only in zero. -/
theorem disjoint_stable_unstable {x : M} (hx : x ∈ Λ) : Disjoint (S.stable x) (S.unstable x) :=
  (S.isCompl x hx).disjoint.mono_left le_sup_left

end FlowHyperbolicSplitting

variable {g : Flow ℝ M} {Λ : Set M}

/-- Over a hyperbolic set `Λ` of a flow, the multiples of the generator form a closed subset of the
part of the tangent bundle over `Λ`. -/
theorem IsFlowHyperbolicSet.isClosed_setOf_snd_mem_span_generator
    (h : IsFlowHyperbolicSet I g Λ) :
    IsClosed {v : {v : TangentBundle I M // v.proj ∈ Λ} |
      v.val.snd ∈ Submodule.span ℝ {g.generator I v.val.proj}} :=
  BundleSubspace.isClosed_span_singleton (Flow.continuous_generator h.contMDiff).continuousOn
    fun _ hx ↦ h.generator_ne_zero hx

namespace FlowHyperbolicSplitting

variable [FiniteDimensional ℝ E] (S : FlowHyperbolicSplitting I g Λ)

/-- Over a hyperbolic set `Λ` of a flow, the vectors `v ∈ E^s_x ⊕ ℝX(x)` form a closed subset of
the part of the tangent bundle over `Λ`. -/
theorem isClosed_setOf_snd_mem_stable_sup_span (h : IsFlowHyperbolicSet I g Λ) :
    IsClosed {v : {v : TangentBundle I M // v.proj ∈ Λ} |
      v.val.snd ∈ S.stable v.val.proj ⊔ Submodule.span ℝ {g.generator I v.val.proj}} :=
  BundleSubspace.isClosed_sup (V := fun x : Λ ↦ S.stable x)
    (W := fun x : Λ ↦ Submodule.span ℝ {g.generator I (x : M)})
    (S.isClosed_setOf_snd_mem_stable h) h.isClosed_setOf_snd_mem_span_generator
    fun x ↦ S.disjoint_span_generator x x.property

/-- Over a hyperbolic set `Λ` of a flow, the vectors `v ∈ E^u_x ⊕ ℝX(x)` form a closed subset of
the part of the tangent bundle over `Λ`. -/
theorem isClosed_setOf_snd_mem_unstable_sup_span (h : IsFlowHyperbolicSet I g Λ) :
    IsClosed {v : {v : TangentBundle I M // v.proj ∈ Λ} |
      v.val.snd ∈ S.unstable v.val.proj ⊔ Submodule.span ℝ {g.generator I v.val.proj}} :=
  BundleSubspace.isClosed_sup (V := fun x : Λ ↦ S.unstable x)
    (W := fun x : Λ ↦ Submodule.span ℝ {g.generator I (x : M)})
    (S.isClosed_setOf_snd_mem_unstable h) h.isClosed_setOf_snd_mem_span_generator
    fun x ↦ (S.isCompl x x.property).disjoint.symm.mono_right le_sup_right

/-- Over a hyperbolic set `Λ` of a flow, the vectors `v ∈ E^s_x ⊕ E^u_x` form a closed subset of
the part of the tangent bundle over `Λ`. -/
theorem isClosed_setOf_snd_mem_stable_sup_unstable (h : IsFlowHyperbolicSet I g Λ) :
    IsClosed {v : {v : TangentBundle I M // v.proj ∈ Λ} |
      v.val.snd ∈ S.stable v.val.proj ⊔ S.unstable v.val.proj} :=
  BundleSubspace.isClosed_sup (V := fun x : Λ ↦ S.stable x) (W := fun x : Λ ↦ S.unstable x)
    (S.isClosed_setOf_snd_mem_stable h) (S.isClosed_setOf_snd_mem_unstable h)
    fun x ↦ S.disjoint_stable_unstable x.property

/-- **The weak stable bundle of a closed hyperbolic set of a flow is closed.** Over a closed
hyperbolic set `Λ` of a flow, the tangent vectors `v` with base point `x ∈ Λ` and
`v ∈ E^s_x ⊕ ℝX(x)` form a closed subset of the tangent bundle. -/
theorem isClosed_weakStableBundle (h : IsFlowHyperbolicSet I g Λ) (hΛ : IsClosed Λ) :
    IsClosed S.weakStableBundle := by
  convert (hΛ.preimage (FiberBundle.continuous_proj E _)).isClosedEmbedding_subtypeVal.isClosedMap
    _ (S.isClosed_setOf_snd_mem_stable_sup_span h) using 1
  ext v
  exact ⟨fun hv ↦ ⟨⟨v, hv.1⟩, hv.2, rfl⟩, by rintro ⟨w, hw, rfl⟩; exact ⟨w.property, hw⟩⟩

/-- **The weak unstable bundle of a closed hyperbolic set of a flow is closed.** Over a closed
hyperbolic set `Λ` of a flow, the tangent vectors `v` with base point `x ∈ Λ` and
`v ∈ E^u_x ⊕ ℝX(x)` form a closed subset of the tangent bundle. -/
theorem isClosed_weakUnstableBundle (h : IsFlowHyperbolicSet I g Λ) (hΛ : IsClosed Λ) :
    IsClosed S.weakUnstableBundle := by
  rw [← S.weakStableBundle_reverse]
  exact S.reverse.isClosed_weakStableBundle h.reverse hΛ

end FlowHyperbolicSplitting

variable [FiniteDimensional ℝ E] [T2Space M]

/-- The weak stable bundle of a hyperbolic set of a flow on a Hausdorff manifold is closed. -/
theorem IsFlowHyperbolicSet.isClosed_weakStableBundle (h : IsFlowHyperbolicSet I g Λ)
    (S : FlowHyperbolicSplitting I g Λ) : IsClosed S.weakStableBundle :=
  S.isClosed_weakStableBundle h h.isCompact.isClosed

/-- The weak unstable bundle of a hyperbolic set of a flow on a Hausdorff manifold is closed. -/
theorem IsFlowHyperbolicSet.isClosed_weakUnstableBundle (h : IsFlowHyperbolicSet I g Λ)
    (S : FlowHyperbolicSplitting I g Λ) : IsClosed S.weakUnstableBundle :=
  S.isClosed_weakUnstableBundle h h.isCompact.isClosed

end TauCeti
