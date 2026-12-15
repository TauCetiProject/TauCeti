/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Topology.Instances.EReal

/-!
# Subgradients of convex functions bounded above near a point

Let `E` be a real topological vector space and `f : E → EReal` a function with convex real
epigraph. If `f` is finite at `x` and bounded above on a
neighbourhood of `x`, then the epigraph has nonempty interior and the point `(x, f x)` of its
boundary is separated from that interior by a continuous linear functional on `E × ℝ`; the
separating hyperplane is not vertical, and its slope is a continuous linear subgradient of `f`
at `x`. In particular `f` has a subgradient at every point where it is finite and continuous.
Applied to a real function convex on a neighbourhood of a point of continuity and extended by `⊤`
elsewhere, this gives a supporting affine function at that point.

## Main results

* `TauCeti.apply_ne_bot_of_eventually_le`: a convex function bounded above near a point where it
  is not `⊥` takes the value `⊥` nowhere.
* `TauCeti.lt_of_mem_interior_epigraph`: a point of the interior of the real epigraph lies
  strictly above the graph.
* `TauCeti.mem_interior_epigraph_of_eventually_le`: a point above a local upper bound lies in the
  interior of the real epigraph.
* `TauCeti.nonempty_subdifferential_of_eventually_le`: a convex function that is finite at `x`
  and bounded above near `x` has a continuous linear subgradient at `x`.
* `TauCeti.nonempty_subdifferential_of_continuousAt`: the same at a point of continuity.
* `ConvexOn.exists_continuousLinearMap_add_le`, `ConcaveOn.exists_continuousLinearMap_le_add`: a
  real function convex (or concave) on a neighbourhood of a point and continuous at that point has
  a supporting affine function there with continuous linear slope.

## References

* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed., Springer,
  2006, Theorem 4.1.6.
* J. M. Borwein and J. D. Vanderwerff, *Convex Functions*, Cambridge University Press, 2010,
  Proposition 4.1.26.

The subgradient construction is adapted from `CKMA/Analysis/Convex/Duality/Subdifferential.lean`
of the project [lean-CKMA](https://github.com/bjbraams/lean-CKMA).
-/

public section

namespace TauCeti

open Set Filter Topology ContinuousLinearMap

variable {E : Type*} [TopologicalSpace E] {f : E → EReal}

/-- A point of the interior of the real epigraph lies strictly above the graph. -/
theorem lt_of_mem_interior_epigraph {x : E} {r : ℝ}
    (h : (x, r) ∈ interior {p : E × ℝ | f p.1 ≤ p.2}) : f x < r := by
  have hcont : Tendsto (fun t : ℝ ↦ (x, r - t)) (𝓝 0) (𝓝 (x, r)) := by
    have h : Tendsto (fun t : ℝ ↦ r - t) (𝓝 0) (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact (tendsto_const_nhds (x := x)).prodMk_nhds h
  obtain ⟨t, ht, ht0⟩ := ((hcont.eventually (isOpen_interior.mem_nhds h)).filter_mono
    nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.exists (f := 𝓝[>] (0 : ℝ))
  exact (interior_subset ht : f x ≤ ((r - t : ℝ) : EReal)).trans_lt
    (EReal.coe_lt_coe_iff.2 (sub_lt_self r ht0))

/-- If `f ≤ M` near `x` and `M < r`, then `(x, r)` lies in the interior of the real
epigraph. -/
theorem mem_interior_epigraph_of_eventually_le {x : E} {M r : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M)
    (hr : M < r) : (x, r) ∈ interior {p : E × ℝ | f p.1 ≤ p.2} :=
  mem_interior_iff_mem_nhds.2 <| mem_of_superset (prod_mem_nhds hM (Ioi_mem_nhds hr))
    fun _ hp ↦ hp.1.trans (EReal.coe_le_coe_iff.2 (le_of_lt hp.2))

variable [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- A function with convex real epigraph on a real topological vector space that is bounded above
near a point where it is not `⊥` takes the value `⊥` nowhere. -/
theorem apply_ne_bot_of_eventually_le {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {x : E} (hx : f x ≠ ⊥) {M : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) (y : E) : f y ≠ ⊥ := by
  intro hy
  -- A point `z = x - c • (y - x)` with `c > 0` and `f z ≤ M` lies on the far side of `x`.
  have hcont : Tendsto (fun c : ℝ ↦ x - c • (y - x)) (𝓝 0) (𝓝 x) := by
    simpa using tendsto_const_nhds.sub ((continuous_id.smul continuous_const).tendsto' 0 0
      (zero_smul ℝ (y - x)))
  obtain ⟨c, hcM, hc⟩ :=
    ((hcont.eventually hM).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.exists
      (f := 𝓝[>] (0 : ℝ))
  have hc : 0 < c := hc
  -- Along the ray from `z` through `y`, the value `⊥` at `y` propagates back to `x`.
  have hbot := hf.apply_add_smul_eq_bot_of_convex_epigraph (x := x - c • (y - x)) (d := y - x)
    (t := 1 + c) (s := c) hcM (by convert hy using 2; module) hc (by linarith)
  exact hx (by convert hbot using 2; module)

/-- **Subgradients from local upper bounds.** On a real topological vector space, a function with
convex real epigraph that is finite at `x` and bounded above on a neighbourhood of `x` has a
continuous linear subgradient at `x`. -/
theorem nonempty_subdifferential_of_eventually_le (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {x : E} (hxb : f x ≠ ⊥) {M : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) :
    (subdifferential (topDualPairing ℝ E).flip f x).Nonempty := by
  have hx := ne_top_of_le_ne_top (EReal.coe_ne_top M) hM.self_of_nhds
  have hbot := apply_ne_bot_of_eventually_le hf hxb hM
  set epi := {p : E × ℝ | f p.1 ≤ p.2}
  set c : ℝ := (f x).toReal
  have hfc : f x = c := (EReal.coe_toReal hx (hbot x)).symm
  have hcM : c ≤ M := EReal.coe_le_coe_iff.1 (hfc ▸ hM.self_of_nhds)
  have hint : (x, M + 1) ∈ interior epi := mem_interior_epigraph_of_eventually_le hM (by linarith)
  have hnot : (x, c) ∉ interior epi := fun h ↦ (lt_of_mem_interior_epigraph h).ne hfc
  obtain ⟨sep, hsep⟩ := geometric_hahn_banach_open_point hf.interior isOpen_interior hnot
  -- The separating functional is `≤ sep (x, c)` on the closure of the interior, hence on `epi`.
  have hle (p : E × ℝ) (hp : p ∈ epi) : sep p ≤ sep (x, c) := by
    have hp' : p ∈ closure (interior epi) := by
      rw [hf.closure_interior_eq_closure_of_nonempty_interior ⟨_, hint⟩]
      exact subset_closure hp
    exact closure_minimal (fun q hq ↦ (hsep q hq).le)
      (isClosed_le sep.continuous continuous_const) hp'
  set ℓ : StrongDual ℝ E := sep.comp (inl ℝ E ℝ)
  set s : ℝ := sep (0, 1)
  have hdecomp (y : E) (r : ℝ) : sep (y, r) = ℓ y + r * s := by
    have h := comp_inl_add_comp_inr sep (y, r)
    have hr : sep (0, r) = r * s := by
      simpa [s, smul_eq_mul] using sep.map_smul r ((0 : E), (1 : ℝ))
    simpa [ℓ, hr] using h.symm
  have hs : s < 0 := by
    have h := hsep _ hint
    rw [hdecomp, hdecomp] at h
    nlinarith
  refine ⟨(-s)⁻¹ • ℓ, (mem_subdifferential_iff_forall_toReal_add_le _ hbot hx).2 fun y hy ↦ ?_⟩
  have h := hle (y, (f y).toReal) (EReal.le_coe_toReal hy)
  rw [hdecomp, hdecomp] at h
  have hℓ : ℓ (y - x) ≤ -s * ((f y).toReal - c) := by rw [map_sub]; linarith
  simp only [LinearMap.flip_apply, topDualPairing_apply, smul_apply, smul_eq_mul]
  rw [← le_sub_iff_add_le', inv_mul_le_iff₀ (neg_pos.2 hs)]
  exact hℓ

/-- **Subgradients at points of continuity.** On a real topological vector space, a function with
convex real epigraph that is finite and continuous at `x` has a continuous linear subgradient
at `x`. -/
theorem nonempty_subdifferential_of_continuousAt (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {x : E} (hxb : f x ≠ ⊥) (hx : f x ≠ ⊤) (hc : ContinuousAt f x) :
    (subdifferential (topDualPairing ℝ E).flip f x).Nonempty := by
  obtain ⟨M, hM⟩ := hc.exists_eventually_le_real_of_ne_top hx
  exact nonempty_subdifferential_of_eventually_le hf hxb hM

end TauCeti

open Topology ContinuousLinearMap

/-- **Supporting affine functions.** A function `g` convex on a neighbourhood `s` of `a` and
continuous at `a` lies above an affine function through `(a, g a)` on `s`: there is a continuous
linear `ℓ` with `g a + ℓ (x - a) ≤ g x` for every `x ∈ s`. -/
theorem ConvexOn.exists_continuousLinearMap_add_le {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {s : Set F} {g : F → ℝ} {a : F} (hg : ConvexOn ℝ s g) (hs : s ∈ 𝓝 a)
    (hgc : ContinuousAt g a) : ∃ ℓ : F →L[ℝ] ℝ, ∀ x ∈ s, g a + ℓ (x - a) ≤ g x := by
  classical
  have ha : a ∈ s := mem_of_mem_nhds hs
  -- Extended by `⊤` off `s`, `g` is still continuous at `a`, so it has a continuous linear
  -- subgradient there.
  let G : F → EReal := fun x ↦ if x ∈ s then (g x : EReal) else ⊤
  have hepi : {p : F × ℝ | G p.1 ≤ p.2} = {p | p.1 ∈ s ∧ g p.1 ≤ p.2} := by
    ext p
    by_cases hp : p.1 ∈ s
    · simp only [G, hp, ite_true, Set.mem_ofPred_eq, true_and]
      exact_mod_cast Iff.rfl
    · simp [G, hp]
  have hGa : (fun x ↦ (g x : EReal)) =ᶠ[𝓝 a] G :=
    Filter.mem_of_superset hs fun x hx ↦ by simp [G, hx]
  obtain ⟨ℓ, hℓ⟩ := TauCeti.nonempty_subdifferential_of_continuousAt
    (hepi ▸ hg.convex_epigraph) (by simp [G, ha]) (by simp [G, ha])
    ((continuous_coe_real_ereal.continuousAt.comp hgc).congr hGa)
  refine ⟨ℓ, fun x hx ↦ ?_⟩
  have h := ((TauCeti.mem_subdifferential_iff _).1 hℓ).2.2 x
  simp only [G, hx, ha, ite_true, LinearMap.flip_apply, topDualPairing_apply] at h
  rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at h

/-- **Supporting affine functions.** A function `g` concave on a neighbourhood `s` of `a` and
continuous at `a` lies below an affine function through `(a, g a)` on `s`: there is a continuous
linear `ℓ` with `g x ≤ g a + ℓ (x - a)` for every `x ∈ s`. -/
theorem ConcaveOn.exists_continuousLinearMap_le_add {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {s : Set F} {g : F → ℝ} {a : F} (hg : ConcaveOn ℝ s g) (hs : s ∈ 𝓝 a)
    (hgc : ContinuousAt g a) : ∃ ℓ : F →L[ℝ] ℝ, ∀ x ∈ s, g x ≤ g a + ℓ (x - a) := by
  obtain ⟨ℓ, hℓ⟩ := hg.neg.exists_continuousLinearMap_add_le hs hgc.neg
  refine ⟨-ℓ, fun x hx ↦ ?_⟩
  have h := hℓ x hx
  simp only [Pi.neg_apply, neg_apply] at h ⊢
  linarith
