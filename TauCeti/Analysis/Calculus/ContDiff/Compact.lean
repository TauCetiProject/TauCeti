/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Topology.MetricSpace.Thickening
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Differentiability on compact sets

Local eventual `C^n` regularity admits a common eventual threshold on a compact set
(`IsCompact.eventually_forall_contDiffAt_of_eventually_contDiffOn`). In particular, a family of maps
that is jointly `C^n`, `n ≠ ∞`, at the points `(x₀, y)`, `y` in a compact set, consists for `x` near
`x₀` of maps that are `C^n` on this set (`IsCompact.eventually_forall_contDiffAt_apply`). A map that
is `C^n`, `1 ≤ n`, at every point of a compact set has bounded derivative on it
(`IsCompact.exists_norm_fderiv_le`). A map that is `C^n`, `2 ≤ n`, on an open set containing a
compact set has its first two derivatives uniformly bounded on some thickening of the compact set
inside the open set
(`IsCompact.exists_thickening_subset_and_norm_fderiv_le_and_norm_iteratedFDeriv_le`).

The values and the derivatives of a `C¹` map on an open neighbourhood of a compact set `K` change by
a uniformly small amount between a point of `K` and the points close to it, which need not lie in
`K` (`ContDiffOn.eventually_forall_norm_fderiv_sub_lt`). This is the case of a single map in the
estimates for compact families `IsCompact.exists_pos_forall_dist_lt` and
`IsCompact.exists_pos_forall_norm_fderiv_sub_le`.

## References

* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set Filter Function Metric
open scoped ContDiff Topology NNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞}

/-- A compact subset admits one eventual threshold for pointwise `C^n` regularity when each
point has an eventually `C^n` neighborhood. -/
theorem IsCompact.eventually_forall_contDiffAt_of_eventually_contDiffOn
    {K : Set E} {ι : Type*} {l : Filter ι} {f : ι → E → F} (hK : IsCompact K)
    (hlocal : ∀ x ∈ K, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
      ∀ᶠ k in l, ContDiffOn 𝕜 n (f k) V) :
    ∀ᶠ k in l, ∀ x ∈ K, ContDiffAt 𝕜 n (f k) x := by
  refine hK.induction_on (p := fun S ↦ ∀ᶠ k in l,
    ∀ x ∈ S, ContDiffAt 𝕜 n (f k) x) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (by simp)
  · intro S T hST hT
    exact hT.mono fun _ hk x hx ↦ hk x (hST hx)
  · intro S T hS hT
    filter_upwards [hS, hT] with k hkS hkT x hx
    exact hx.elim (hkS x) (hkT x)
  · intro x hx
    obtain ⟨V, hV, hxV, hVsmooth⟩ := hlocal x hx
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV),
      hVsmooth.mono fun _ hk _ hy ↦ hk.contDiffAt (hV.mem_nhds hy)⟩

/-- For `n ≠ ∞`, if a family `(x, y) ↦ f x y` is jointly `C^n` at `(x₀, y)` for every `y` in a
compact set `K`, then for all `x` near `x₀` the map `f x` is `C^n` at every point of `K`. -/
theorem IsCompact.eventually_forall_contDiffAt_apply {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {K : Set F} (hK : IsCompact K) {f : E → F → G} {x₀ : E} (hn : n ≠ ∞)
    (hf : ∀ y ∈ K, ContDiffAt 𝕜 n (uncurry f) (x₀, y)) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, ContDiffAt 𝕜 n (f x) y :=
  hK.eventually_forall_of_forall_eventually fun y hy ↦ ((hf y hy).eventually hn).mono fun p hp ↦
    ContDiffAt.comp (g := uncurry f) p.2 hp (contDiff_prodMk_right p.1).contDiffAt

/-- The derivative of a map that is `C^n`, with `1 ≤ n`, at every point of a compact set `K` is
bounded on `K` by a single constant. -/
theorem IsCompact.exists_norm_fderiv_le {f : E → F} {K : Set E}
    (hK : IsCompact K) (hn : 1 ≤ n) (hf : ∀ x ∈ K, ContDiffAt 𝕜 n f x) :
    ∃ M : ℝ≥0, ∀ x ∈ K, ‖fderiv 𝕜 f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn fun x hx ↦
    ((hf x hx).continuousAt_fderiv (zero_lt_one.trans_le hn).ne').continuousWithinAt
  exact ⟨M.toNNReal, fun x hx ↦ (hM x hx).trans (Real.le_coe_toNNReal M)⟩

/-- **Uniform bounds on the first two derivatives near a compact set.** If `f` is `C^n`, with
`2 ≤ n`, on an open set `Ω` containing a compact set `K`, then there are `δ > 0` and a constant
`M` such that the `δ`-thickening of `K` lies in `Ω` and both `‖fderiv 𝕜 f‖` and
`‖iteratedFDeriv 𝕜 2 f‖` are at most `M` on it. -/
theorem IsCompact.exists_thickening_subset_and_norm_fderiv_le_and_norm_iteratedFDeriv_le
    {f : E → F} {Ω K : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hn : 2 ≤ n)
    (hf : ContDiffOn 𝕜 n f Ω) :
    ∃ δ > 0, ∃ M : ℝ≥0, thickening δ K ⊆ Ω ∧
      ∀ y ∈ thickening δ K, ‖fderiv 𝕜 f y‖ ≤ M ∧ ‖iteratedFDeriv 𝕜 2 f y‖ ≤ M := by
  have h₁ : ContinuousOn (fderiv 𝕜 f) Ω :=
    (hf.fderiv_of_isOpen hΩ (m := 1) (by exact_mod_cast hn)).continuousOn
  have h₂ : ContinuousOn (iteratedFDeriv 𝕜 2 f) Ω :=
    (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hn) hΩ.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen 2 hΩ hx).symm
  obtain ⟨δ, hδ, M, hδΩ, hM⟩ :=
    hK.exists_thickening_subset_and_norm_le_of_continuousOn hΩ hKΩ (h₁.prodMk h₂)
  exact ⟨δ, hδ, M, hδΩ, fun y hy ↦
    ⟨(norm_fst_le _).trans (hM y hy), (norm_snd_le _).trans (hM y hy)⟩⟩

/-- Let `f` be `C¹` on an open set `O` which contains the compact set `K`. For every `ε > 0` and all
small `ρ > 0`, a point `y` at distance less than `ρ` from a point `x` of `K` lies in `O`, and the
values and the derivatives of `f` at `x` and `y` differ by less than `ε`. -/
theorem ContDiffOn.eventually_forall_norm_fderiv_sub_lt {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {K O : Set V}
    (hf : ContDiffOn ℝ 1 f O) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ y ∈ ball x ρ,
      y ∈ O ∧ ‖f y - f x‖ < ε ∧ ‖fderiv ℝ f y - fderiv ℝ f x‖ < ε := by
  have hfK (x : V) (hx : x ∈ K) : ContDiffAt ℝ 1 (fun q : V × V ↦ f q.2) (x, id x) :=
    (hf.contDiffAt (hO.mem_nhds (hKO hx))).snd''
  obtain ⟨δ₀, hδ₀, h₀⟩ := hK.exists_thickening_subset_open hO hKO
  obtain ⟨δ₁, hδ₁, h₁⟩ := hK.exists_pos_forall_dist_lt continuousOn_id
    (fun x hx ↦ (hfK x hx).continuousAt) hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hK.exists_pos_forall_norm_fderiv_sub_le (F := fun _ ↦ f) hfK
    continuousOn_id (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ (lt_min hδ₁ hδ₂))] with ρ hρ x hx y hy
  simp only [mem_Ioo, lt_min_iff] at hρ
  have hy' := mem_ball.1 hy
  refine ⟨h₀ (mem_thickening_iff.2 ⟨x, hx, hy'.trans hρ.2.1⟩), ?_,
    (h₂ x hx y ?_).trans_lt (half_lt_self hε)⟩
  · simpa only [dist_eq_norm, id] using h₁ x hx y (hy'.trans hρ.2.2.1)
  · rw [← dist_eq_norm]
    exact (hy'.trans hρ.2.2.2).le
