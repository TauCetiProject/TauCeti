/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Data.EReal.Basic
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Infima over open sets and the relative interior of the domain

Let `f : E → EReal` have convex real epigraph on a Hausdorff real topological vector space, with
effective domain `D = {x | f x ≠ ⊤}` of finite-dimensional affine span. Then the infimum of `f`
over an open set `G` is already the infimum over `G ∩ intrinsicInterior ℝ D`
(`Convex.biInf_inter_intrinsicInterior_eq_of_convex_epigraph`). Every point `x` of `G ∩ D` is the
limit of the points `s • x₀ + (1 - s) • x`, `s ↓ 0`, of the open segment towards a point `x₀` of
the relative interior. These points lie in the relative interior, eventually in `G`, and by
convexity `f` there is at most `s` times a value at `x₀` plus `(1 - s)` times a value at `x`.

This is how a lower bound proved only at the relative interior points of the domain of a convex
rate function, such as the Gärtner–Ellis lower bound over exposed points, becomes a lower bound
over every open set.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, second edition,
  Springer, 1998, proof of Theorem 2.3.6 (c).
-/

public section

namespace TauCeti

open Filter Set Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] {f : E → EReal}

/-- **Infima over open sets can be computed on the relative interior.** For `f : E → EReal` with
convex real epigraph on a Hausdorff real topological vector space, whose effective domain
`{x | f x ≠ ⊤}` has finite-dimensional affine span, and an open set `G`, the infimum of `f` over
`G` equals its infimum over the points of `G` in the relative interior of the effective domain. -/
theorem _root_.Convex.biInf_inter_intrinsicInterior_eq_of_convex_epigraph
    [FiniteDimensional ℝ (vectorSpan ℝ {x | f x ≠ ⊤})] (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {G : Set E} (hG : IsOpen G) :
    ⨅ x ∈ G ∩ intrinsicInterior ℝ {x | f x ≠ ⊤}, f x = ⨅ x ∈ G, f x := by
  refine le_antisymm (le_iInf₂ fun x hxG ↦ ?_) (biInf_mono fun x hx ↦ hx.1)
  by_cases hx : f x = ⊤
  · simp [hx]
  -- A point `x₀` of the relative interior of the domain.
  obtain ⟨x₀, hx₀⟩ := (convex_setOf_ne_top hf).intrinsicInterior_nonempty.2 ⟨x, hx⟩
  have hx₀D : f x₀ ≠ ⊤ := intrinsicInterior_subset hx₀
  refine EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_
  obtain ⟨b, hxb, hbc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  rw [EReal.coe_lt_coe_iff] at hbc
  -- The points `s • x₀ + (1 - s) • x` tend to `x` and their convexity bounds tend to `b < c`.
  have hpt : Tendsto (fun s : ℝ ↦ s • x₀ + (1 - s) • x) (𝓝 0) (𝓝 x) := by
    have : Continuous fun s : ℝ ↦ s • x₀ + (1 - s) • x := by fun_prop
    simpa using this.tendsto 0
  have hval : Tendsto (fun s : ℝ ↦ s * (f x₀).toReal + (1 - s) * b) (𝓝 0) (𝓝 b) := by
    have : Continuous fun s : ℝ ↦ s * (f x₀).toReal + (1 - s) * b := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨s, ⟨hsG, hsc⟩, hs0, hs1⟩ := ((((hpt.eventually (hG.mem_nhds hxG)).and
    (hval.eventually (gt_mem_nhds hbc))).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hseg : s • x₀ + (1 - s) • x ∈ intrinsicInterior ℝ {x | f x ≠ ⊤} :=
    (convex_setOf_ne_top hf).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hx₀ (subset_intrinsicClosure hx) ⟨s, 1 - s, hs0, by linarith, by ring, rfl⟩
  calc ⨅ y ∈ G ∩ intrinsicInterior ℝ {x | f x ≠ ⊤}, f y ≤ f (s • x₀ + (1 - s) • x) :=
        biInf_le _ ⟨hsG, hseg⟩
    _ ≤ ((s * (f x₀).toReal + (1 - s) * b : ℝ) : EReal) :=
        convex_epigraph_iff.1 hf (EReal.le_coe_toReal hx₀D) hxb.le hs0.le (by linarith)
          (by ring)
    _ ≤ c := EReal.coe_le_coe_iff.2 hsc.le

end TauCeti
