/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import TauCeti.Dynamics.Flow.Diffeomorph
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.TangentCone.Diffeomorph

/-!
# Transversality of the unstable and stable sets of a flow

A real flow `φ` on a manifold has *transverse stable sets* (`Flow.HasTransverseStableSets`) if, at
each common point `y` of an unstable set `W^u(p)` and a stable set `W^s(q)`, the tangent spaces of
the two sets span the tangent space of the manifold. For the negative gradient flow of a function
with nondegenerate critical points this is the Morse–Smale condition.

If the time maps of the flow are `C¹`, transversality at `y` is the same as transversality at any
other point of the orbit of `y` (`Flow.span_mtangentConeAt_apply_sup_eq_top_iff`). For a flow with a
strict Lyapunov function and isolated rest points, the condition is therefore a conjunction of
conditions on orbits confined to fixed compact neighbourhoods `N p` of the rest points: for each
pair `p`, `q` of rest points and each `n : ℕ`, transversality at the points `y` whose orbit lies in
`N p` up to time `0` and in `N q` from time `n` on (`Flow.hasTransverseStableSets_iff`). For
finitely many rest points these are countably many conditions, each of them on a compact set
of orbits.

## Main declarations

* `Flow.HasTransverseStableSets I φ`: all unstable and stable sets of `φ` meet transversally.
* `Flow.span_mtangentConeAt_apply_sup_eq_top_iff`: transversality of invariant sets is invariant
  under the flow.
* `Flow.span_mtangentConeAt_le_range_mfderiv_comp`: the flow carries a parametrization reaching the
  tangent space of an invariant set to another one.
* `Flow.hasTransverseStableSets_iff`: transversality is a condition on confined orbits.

## References

* S. Smale, *On gradient dynamical systems*, Annals of Mathematics **74** (1961), 199–206.
* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 3.
-/

public section

open Filter Set Topology TauCeti
open scoped Manifold

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {φ : Flow ℝ M}

variable (I) in
/-- A real flow on a manifold **has transverse stable sets** if, at each point `y` whose orbit runs
from `p` to `q`, the tangent spaces at `y` of the unstable set of `p` and of the stable set of `q`
span the tangent space of the manifold. On a Hausdorff manifold, the points `p` and `q` are then
rest points of the flow. -/
def HasTransverseStableSets (φ : Flow ℝ M) : Prop :=
  ∀ ⦃p q y : M⦄, y ∈ φ.unstableSet p → y ∈ φ.stableSet q →
    Submodule.span ℝ (mtangentConeAt I (φ.unstableSet p) y) ⊔
      Submodule.span ℝ (mtangentConeAt I (φ.stableSet q) y) = ⊤

/-- The definition of `Flow.HasTransverseStableSets`, unfolded. -/
theorem hasTransverseStableSets_def :
    φ.HasTransverseStableSets I ↔ ∀ ⦃p q y : M⦄, y ∈ φ.unstableSet p → y ∈ φ.stableSet q →
      Submodule.span ℝ (mtangentConeAt I (φ.unstableSet p) y) ⊔
        Submodule.span ℝ (mtangentConeAt I (φ.stableSet q) y) = ⊤ :=
  Iff.rfl

/-- **Transversality of invariant sets is invariant under the flow.** For a flow with `C¹` time
maps, the tangent spaces of two invariant sets span the tangent space at `φ t y` exactly when they
do at `y`. -/
theorem span_mtangentConeAt_apply_sup_eq_top_iff (hφ : ∀ t, ContMDiff I I 1 (φ t)) {A B : Set M}
    (hA : IsInvariant φ A) (hB : IsInvariant φ B) (t : ℝ) (y : M) :
    Submodule.span ℝ (mtangentConeAt I A (φ t y)) ⊔ Submodule.span ℝ (mtangentConeAt I B (φ t y)) =
        ⊤ ↔
      Submodule.span ℝ (mtangentConeAt I A y) ⊔ Submodule.span ℝ (mtangentConeAt I B y) = ⊤ := by
  have h := (φ.toDiffeomorph hφ t).span_mtangentConeAt_preimage_sup_eq_top_iff one_ne_zero A B y
  have hpre {S : Set M} (hS : IsInvariant φ S) : φ t ⁻¹' S = S :=
    Set.ext fun _ ↦ hS.flow_apply_mem_iff t
  rwa [coe_toDiffeomorph, hpre hA, hpre hB, Iff.comm] at h

/-- **The flow carries parametrizations of an invariant set to parametrizations.** Let `A` be
invariant under a flow with `C¹` time maps. If the differential of `J` at `b` reaches the whole
tangent space of `A` at `J b`, then the differential of `φ t ∘ J` at `b` reaches the whole tangent
space of `A` at `φ t (J b)`. -/
theorem span_mtangentConeAt_le_range_mfderiv_comp {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] (hφ : ∀ t, ContMDiff I I 1 (φ t))
    {A : Set M} (hA : IsInvariant φ A) (t : ℝ) {J : N → M} {b : N}
    (hJ : MDifferentiableAt I' I J b)
    (h : Submodule.span ℝ (mtangentConeAt I A (J b)) ≤
      LinearMap.range ((mfderiv I' I J b).toLinearMap : E' →ₗ[ℝ] E)) :
    Submodule.span ℝ (mtangentConeAt I A (φ t (J b))) ≤
      LinearMap.range ((mfderiv I' I (fun b ↦ φ t (J b)) b).toLinearMap : E' →ₗ[ℝ] E) := by
  have hmap := (φ.toDiffeomorph hφ t).map_span_mtangentConeAt_preimage one_ne_zero A (J b)
  rw [coe_toDiffeomorph, show φ t ⁻¹' A = A from Set.ext fun _ ↦ hA.flow_apply_mem_iff t] at hmap
  rw [← hmap]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨u, hu⟩ := h hw
  exact ⟨u, (congrArg (fun L : E' →L[ℝ] E ↦ L u)
    (mfderiv_comp b ((hφ t).mdifferentiable one_ne_zero _) hJ)).trans
      (congrArg (mfderiv I I (φ t) (J b) : E → E) hu)⟩

/-- **Transversality is a condition on confined orbits.** Let a real flow with `C¹` time maps have
a continuous strict Lyapunov function `f`, and let every rest point `p` have a compact neighbourhood
`N p` containing no other rest point. The flow has transverse stable sets if and only if, for all
rest points `p`, `q` and all `n : ℕ`, the unstable set of `p` and the stable set of `q` are
transverse at each point whose orbit lies in `N p` up to time `0` and in `N q` from time `n` on. -/
theorem hasTransverseStableSets_iff [T2Space M] (hφ : ∀ t, ContMDiff I I 1 (φ t)) {f : M → ℝ}
    (hf : Continuous f) (hlt : ∀ y t, 0 < t → φ t y ≠ y → f (φ t y) < f y) {N : M → Set M}
    (hN : ∀ p, (∀ t, φ t p = p) → N p ∈ 𝓝 p ∧ IsCompact (N p) ∧
      ∀ y ∈ N p, (∀ t, φ t y = y) → y = p) :
    φ.HasTransverseStableSets I ↔ ∀ p q, (∀ t, φ t p = p) → (∀ t, φ t q = q) → ∀ (n : ℕ) (y : M),
      (∀ t ≤ 0, φ t y ∈ N p) → (∀ t ≥ (n : ℝ), φ t y ∈ N q) →
        Submodule.span ℝ (mtangentConeAt I (φ.unstableSet p) y) ⊔
          Submodule.span ℝ (mtangentConeAt I (φ.stableSet q) y) = ⊤ := by
  refine ⟨fun h p q hp hq n y hyp hyq ↦ ?_, fun h p q y hyp hyq ↦ ?_⟩
  · obtain ⟨-, hNp, hrp⟩ := hN p hp
    obtain ⟨-, hNq, hrq⟩ := hN q hq
    exact h (mem_unstableSet_of_eventually_mem hf hlt hNp hrp (eventually_atBot.2 ⟨0, hyp⟩))
      (mem_stableSet_of_eventually_mem hf hlt hNq hrq (eventually_atTop.2 ⟨n, hyq⟩))
  · have hp := fixed_of_mem_unstableSet hyp
    have hq := fixed_of_mem_stableSet hyq
    obtain ⟨a, ha⟩ := eventually_atBot.1 ((mem_unstableSet.1 hyp).eventually (hN p hp).1)
    obtain ⟨b, hb⟩ := eventually_atTop.1 ((mem_stableSet.1 hyq).eventually (hN q hq).1)
    obtain ⟨n, hn⟩ := exists_nat_ge (b - a)
    -- Start the clock at time `a`.
    rw [← span_mtangentConeAt_apply_sup_eq_top_iff hφ (isInvariant_unstableSet φ p)
      (isInvariant_stableSet φ q) a y]
    refine h p q hp hq n _ (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [← map_add]
      exact ha _ (by linarith)
    · rw [← map_add]
      exact hb _ (by linarith)

end Flow
