/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.AffineSubspaceCover

/-!
# Closed convex sets with finitely many families of free directions are polyhedra

Let `s` be a closed convex set in a real topological vector space. Call a vector `v` a *free
direction* of `s` at `y ∈ s` if `y + r v ∈ s` for all small `r` of either sign. Suppose that there
are finitely many affine subspaces `A k = {y | ∀ a ∈ N k, a y = a (p k)}`, each cut out by a finite
set `N k` of linear functionals, such that every point `y ∈ s` lies on some `A k` all of whose
directions are free for `s` at `y`. Then `s` is a polyhedron, and it is cut out by inequalities
`c ≤ a x` in which `±a` belongs to one of the sets `N k` and `c` is the minimum of `a` on `s`
(`Convex.exists_finset_forall_isLeast_and_eq_setOf_forall_le`).

The hypothesis is weaker than a description of `s` near each of its points: the directions of `A k`
need not exhaust the free directions at `y`, and nothing is assumed about the cone spanned by
`s - y`. The conclusion controls the normals of `s`: for instance, if all the sets `N k` consist of
functionals that are integral for some lattice, then `s` is cut out by integral functionals.

For the proof, let `x ∉ s`. The set `s` is not covered by those affine spans of `x` and some `A k`
which do not contain `s` (`Convex.subset_biUnion_affineSubspace_iff`), so there is a point `x₀ ∈ s`
outside all of them. Let `y` be the last point of `s` on the segment from `x₀` to `x`, and let
`y ∈ A k` as in the hypothesis. The line through `y` and `x` contains `x₀`, so the span of `x` and
`A k` contains `x₀`, and hence all of `s`. The vector `x - y` is not a free direction at `y`, so
some `a ∈ ± N k` is negative on it. If a point `z = y + d + r (x - y)` of `s`, with `d` a direction
of `A k`, had `r > 0`, then the midpoint of `y + ε (z - y)` and `y - ε d` would lie in `s` beyond
`y` on the segment. So `r ≤ 0`, which says that `a y ≤ a z`: the functional `a` attains its minimum
on `s` at `y`, and it separates `x` from `s`.
-/

public section

open Module Set Filter
open scoped Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {s : Set V}

/-- Let `y` be a point of a convex set `s` with no point of `s` beyond it in the direction of `x`,
and let `d` be a free direction of `s` at `y`. If `y + d + r • (x - y) ∈ s`, then `r ≤ 0`:
otherwise the midpoint of `y + ε • (d + r • (x - y))` and `y - ε • d` is a point beyond `y`. -/
private theorem nonpos_of_sub_eq_add_smul (hs : Convex ℝ s) {x y z d : V} {r : ℝ} (hy : y ∈ s)
    (hz : z ∈ s) (hlast : ∀ r : ℝ, 0 < r → r ≤ 1 → y + r • (x - y) ∉ s)
    (hd : ∀ᶠ ε in 𝓝 (0 : ℝ), y + ε • -d ∈ s) (hzy : z - y = d + r • (x - y)) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨ε, hεd, hε₀, hε₁⟩ := ((hd.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (lt_min one_pos (one_div_pos.2 hr)))).exists
  have hεr : ε * r ≤ 1 := by
    rw [← le_div_iff₀ hr]
    exact hε₁.trans (min_le_right _ _)
  refine hlast (ε * r / 2) (by positivity) (by linarith) ?_
  convert hs.add_smul_sub_mem hεd
    (hs.add_smul_sub_mem hy hz ⟨hε₀.le, hε₁.trans (min_le_left _ _)⟩)
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩ using 1
  rw [hzy]
  module

/-- If `y = x₀ + τ • (x - x₀)` with `τ < 1` lies on the affine subspace `p + W`, then `x₀` lies on
the span of `x` and `p + W`, and every `z` in that span is `y + d + r • (x - y)` with `d ∈ W`. -/
private theorem mem_mk'_sup_span_and_exists_sub_eq {W : Submodule ℝ V} {p x₀ x y : V} {τ : ℝ}
    (hτ : τ < 1) (hy : y = x₀ + τ • (x - x₀)) (hyW : y - p ∈ W) :
    x₀ ∈ AffineSubspace.mk' p (W ⊔ ℝ ∙ (x - p)) ∧
      ∀ z ∈ AffineSubspace.mk' p (W ⊔ ℝ ∙ (x - p)),
        ∃ d ∈ W, ∃ r : ℝ, z - y = d + r • (x - y) := by
  simp only [AffineSubspace.mem_mk', vsub_eq_sub]
  constructor
  · have h : x₀ - p = (1 - τ)⁻¹ • (y - p) + (1 - (1 - τ)⁻¹) • (x - p) := by
      have : 1 - τ ≠ 0 := by linarith
      rw [hy]
      match_scalars <;> field_simp <;> ring
    rw [h]
    exact add_mem (Submodule.mem_sup_left (W.smul_mem _ hyW))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  · intro z hz
    obtain ⟨d, hd, e, he, hde⟩ := Submodule.mem_sup.1 hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 he
    refine ⟨d + (r - 1) • (y - p), add_mem hd (W.smul_mem _ hyW), r, ?_⟩
    rw [← sub_sub_sub_cancel_right z y p, ← hde]
    module

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- The segment from a point `x₀` of a closed set `s` to a point `x` outside `s` has a last point
`y` in `s`. -/
private theorem exists_last_mem_segment (hsc : IsClosed s) {x₀ x : V} (hx₀ : x₀ ∈ s) (hx : x ∉ s) :
    ∃ y : V, ∃ τ < (1 : ℝ), y = x₀ + τ • (x - x₀) ∧ y ∈ s ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 → y + r • (x - y) ∉ s := by
  have hcont : Continuous fun τ : ℝ ↦ x₀ + τ • (x - x₀) := by fun_prop
  obtain ⟨τ, ⟨⟨hτ₀, hτ₁⟩, hτs⟩, hmax⟩ :=
    (isCompact_Icc.inter_right (hsc.preimage hcont)).exists_isGreatest
      ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩, by simpa using hx₀⟩
  have hτ₁' : τ < 1 := lt_of_le_of_ne hτ₁ fun h ↦ hx (by simpa [h] using hτs)
  refine ⟨_, τ, hτ₁', rfl, hτs, fun r hr₀ hr₁ hr ↦ ?_⟩
  have h : τ + r * (1 - τ) ≤ τ := hmax ⟨⟨by nlinarith, by nlinarith⟩, by
    rw [mem_preimage]
    convert hr using 1
    module⟩
  nlinarith

/-- In the setting of `Convex.exists_finset_forall_isLeast_and_eq_setOf_forall_le`, a point outside
`s` is separated from `s` by one of the functionals `±a`, `a ∈ N k`, which attains its minimum on
`s` at a point of the `k`-th affine subspace. -/
private theorem exists_isLeast_and_apply_lt {κ : Type*} [Finite κ] (hs : Convex ℝ s)
    (hsc : IsClosed s) (hne : s.Nonempty) (p : κ → V) (N : κ → Finset (Dual ℝ V))
    (h : ∀ y ∈ s, ∃ k, (∀ a ∈ N k, a y = a (p k)) ∧
      ∀ v, (∀ a ∈ N k, a v = 0) → ∀ᶠ r in 𝓝 (0 : ℝ), y + r • v ∈ s) {x : V} (hx : x ∉ s) :
    ∃ k, ∃ a : Dual ℝ V, (a ∈ N k ∨ -a ∈ N k) ∧ IsLeast (a '' s) (a (p k)) ∧ a x < a (p k) := by
  classical
  -- The directions of the `k`-th affine subspace, and its affine span with `x`.
  let W (k : κ) : Submodule ℝ V := ⨅ a ∈ N k, LinearMap.ker a
  have hW (k : κ) (v : V) : v ∈ W k ↔ ∀ a ∈ N k, a v = 0 := by simp [W]
  let A (k : κ) : AffineSubspace ℝ V := AffineSubspace.mk' (p k) (W k ⊔ ℝ ∙ (x - p k))
  -- A point of `s` outside all the spans that do not contain `s`.
  obtain ⟨x₀, hx₀, hx₀A⟩ : ∃ x₀ ∈ s, ∀ k, x₀ ∈ A k → s ⊆ A k := by
    have := Fintype.ofFinite κ
    by_contra! hcon
    obtain ⟨k, hk, hsk⟩ := (hs.subset_biUnion_affineSubspace_iff hne
      (t := Finset.univ.filter fun k ↦ ¬ s ⊆ A k) (p := A)).1 fun z hz ↦ by
        obtain ⟨k, hzk, hk⟩ := hcon z hz
        exact mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩, hzk⟩
    exact (Finset.mem_filter.1 hk).2 hsk
  -- The last point `y` of `s` on the segment from `x₀` to `x`.
  obtain ⟨y, τ, hτ, hy, hys, hlast⟩ := exists_last_mem_segment hsc hx₀ hx
  obtain ⟨k, hyk, hfree⟩ := h y hys
  have hyW : y - p k ∈ W k := (hW k _).2 fun a ha ↦ by rw [map_sub, hyk a ha, sub_self]
  obtain ⟨hx₀k, hdecomp⟩ := mem_mk'_sup_span_and_exists_sub_eq hτ hy hyW
  -- The vector `x - y` is not a free direction, so some `±a` is negative on it.
  obtain ⟨a, ha, hax⟩ : ∃ a, (a ∈ N k ∨ -a ∈ N k) ∧ a (x - y) < 0 := by
    by_contra! hcon
    have hxy := hfree (x - y) fun a ha ↦ le_antisymm
      (by simpa using hcon (-a) (.inr (by simpa using ha))) (hcon a (.inl ha))
    obtain ⟨r, hr, hr₀, hr₁⟩ := ((hxy.filter_mono nhdsWithin_le_nhds).and
      (Ioc_mem_nhdsGT zero_lt_one)).exists
    exact hlast r hr₀ hr₁ hr
  have haW (d : V) (hd : d ∈ W k) : a d = 0 := ha.elim (fun ha ↦ (hW k d).1 hd a ha)
    fun ha ↦ by simpa using (hW k d).1 hd (-a) ha
  have hay : a y = a (p k) := sub_eq_zero.1 (by rw [← map_sub, haW _ hyW])
  refine ⟨k, a, ha, ⟨⟨y, hys, hay⟩, ?_⟩, by rwa [map_sub, sub_neg, hay] at hax⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨d, hd, r, hzy⟩ := hdecomp z (hx₀A k hx₀k hz)
  have hr := nonpos_of_sub_eq_add_smul hs hys hz hlast
    (hfree (-d) ((hW k _).1 ((W k).neg_mem hd))) hzy
  have := congrArg a hzy
  rw [map_sub, map_add, haW d hd, map_smul, smul_eq_mul, zero_add, hay] at this
  linarith [mul_nonneg_of_nonpos_of_nonpos hr hax.le]

/-- **A closed convex set with finitely many families of free directions is a polyhedron.** Let `s`
be a nonempty closed convex set, and suppose that every `y ∈ s` lies on one of finitely many affine
subspaces `{y | ∀ a ∈ N k, a y = a (p k)}` whose directions `v` are free for `s` at `y`, meaning
that `y + r • v ∈ s` for all small real `r`. Then `s` is cut out by finitely many inequalities
`c ≤ a x`, where `a` or `-a` belongs to some `N k` and `c` is the minimum of `a` on `s`. -/
theorem Convex.exists_finset_forall_isLeast_and_eq_setOf_forall_le {κ : Type*} [Finite κ]
    (hs : Convex ℝ s) (hsc : IsClosed s) (hne : s.Nonempty) (p : κ → V)
    (N : κ → Finset (Dual ℝ V))
    (h : ∀ y ∈ s, ∃ k, (∀ a ∈ N k, a y = a (p k)) ∧
      ∀ v, (∀ a ∈ N k, a v = 0) → ∀ᶠ r in 𝓝 (0 : ℝ), y + r • v ∈ s) :
    ∃ F : Finset (Dual ℝ V × ℝ),
      (∀ f ∈ F, (∃ k, f.1 ∈ N k ∨ -f.1 ∈ N k) ∧ IsLeast (f.1 '' s) f.2) ∧
        s = {x | ∀ f ∈ F, f.2 ≤ f.1 x} := by
  classical
  -- The functionals `±a`, `a ∈ N k`, whose value at `p k` is their minimum on `s`.
  have hfin : {f : Dual ℝ V × ℝ | (∃ k, (f.1 ∈ N k ∨ -f.1 ∈ N k) ∧ f.2 = f.1 (p k)) ∧
      IsLeast (f.1 '' s) f.2}.Finite := by
    refine (finite_iUnion fun k ↦ ((N k ∪ (N k).image (-·)).image
      fun a ↦ (a, a (p k))).finite_toSet).subset ?_
    rintro ⟨a, _⟩ ⟨⟨k, hk, hc⟩, -⟩
    refine mem_iUnion.2 ⟨k, Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, Finset.mem_union.2 ?_,
      Prod.ext rfl hc.symm⟩)⟩
    exact hk.imp_right fun ha ↦ Finset.mem_image.2 ⟨-a, ha, neg_neg a⟩
  refine ⟨hfin.toFinset, fun f hf ↦ ?_, Subset.antisymm (fun x hx f hf ↦ ?_) fun x hx ↦ ?_⟩
  · obtain ⟨⟨k, hk, -⟩, hf⟩ := hfin.mem_toFinset.1 hf
    exact ⟨⟨k, hk⟩, hf⟩
  · exact (hfin.mem_toFinset.1 hf).2.2 (mem_image_of_mem _ hx)
  · by_contra hxs
    obtain ⟨k, a, ha, hmin, hlt⟩ := exists_isLeast_and_apply_lt hs hsc hne p N h hxs
    exact hlt.not_ge (hx (a, a (p k)) (hfin.mem_toFinset.2 ⟨⟨k, ha, rfl⟩, hmin⟩))
