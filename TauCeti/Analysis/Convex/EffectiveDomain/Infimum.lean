/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Infima over open sets and the relative interior of the domain

Let `f : E → EReal` have convex real epigraph on a Hausdorff real topological vector space, with
effective domain `D = {x | f x ≠ ⊤}` of finite-dimensional affine span. Then the infimum of `f`
over an open set `G` is already the infimum over `G ∩ intrinsicInterior ℝ D`
(`Convex.biInf_inter_intrinsicInterior_eq_of_convex_epigraph`). Every point `x` of `G ∩ D` is the
limit of the points `(1 - s) • x + s • x₀`, `s ↓ 0`, of the open segment towards a point `x₀` of
the relative interior. These points lie in the relative interior, eventually in `G`, and by
convexity `f` is eventually less than any `c > f x` there
(`Convex.eventually_apply_lt_of_convex_epigraph`). For the same reason the infimum of `f` over the
open segment from `x` to a point of `D` is at most `f x`
(`Convex.biInf_openSegment_le_of_convex_epigraph`), on every real vector space.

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

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
/-- Let `f` have convex real epigraph and be less than `c` at `x`, and let `f y ≠ ⊤`. Then `f` is
less than `c` at the points `(1 - s) • x + s • y` of the segment for all small `s > 0`. -/
theorem _root_.Convex.eventually_apply_lt_of_convex_epigraph
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {x y : E} (hy : f y ≠ ⊤) {c : EReal} (hc : f x < c) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, f ((1 - s) • x + s • y) < c := by
  obtain ⟨b, hxb, hbc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  -- By convexity the values are at most `(1 - s) b + s f(y)`, which tends to `b < c`.
  have hval : Tendsto (fun s : ℝ ↦ (((1 - s) * b + s * (f y).toReal : ℝ) : EReal)) (𝓝 0) (𝓝 b) := by
    have h : Continuous fun s : ℝ ↦ (((1 - s) * b + s * (f y).toReal : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp (by fun_prop)
    simpa using h.tendsto 0
  filter_upwards [(hval.eventually_lt_const hbc).filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsGT one_pos] with s hs hs01
  exact (convex_epigraph_iff.1 hf hxb.le (EReal.le_coe_toReal hy) (sub_nonneg.2 hs01.2.le)
    hs01.1.le (by ring)).trans_lt hs

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
/-- If `f` has convex real epigraph and `f y ≠ ⊤`, then the infimum of `f` over the open segment
from `x` to `y` is at most `f x`. -/
theorem _root_.Convex.biInf_openSegment_le_of_convex_epigraph
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {x y : E} (hy : f y ≠ ⊤) :
    ⨅ z ∈ openSegment ℝ x y, f z ≤ f x := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨s, hs, hs₀, hs₁⟩ := ((hf.eventually_apply_lt_of_convex_epigraph hy hc).and
    (Ioo_mem_nhdsGT one_pos)).exists
  exact (iInf₂_le ((1 - s) • x + s • y) ⟨1 - s, s, sub_pos.2 hs₁, hs₀, by ring, rfl⟩).trans hs.le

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
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  -- The points `(1 - s) • x + s • x₀` tend to `x`, and `f` is less than `c` there for small `s`.
  have hpt : Tendsto (fun s : ℝ ↦ (1 - s) • x + s • x₀) (𝓝 0) (𝓝 x) := by
    have : Continuous fun s : ℝ ↦ (1 - s) • x + s • x₀ := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨s, ⟨hsG, hsc⟩, hs₀, hs₁⟩ := ((((hpt.eventually (hG.mem_nhds hxG)).filter_mono
    nhdsWithin_le_nhds).and (hf.eventually_apply_lt_of_convex_epigraph hx₀D hc)).and
      (Ioo_mem_nhdsGT one_pos)).exists
  have hseg : (1 - s) • x + s • x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤} :=
    (convex_setOf_ne_top hf).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hx₀ (subset_intrinsicClosure hx) ⟨s, 1 - s, hs₀, sub_pos.2 hs₁, by ring, add_comm _ _⟩
  exact (iInf₂_le ((1 - s) • x + s • x₀) ⟨hsG, hseg⟩).trans hsc.le

end TauCeti
