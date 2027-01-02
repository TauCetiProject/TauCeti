/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Rank

/-!
# Thin maps between manifolds

A smooth map between manifolds is *thin* if its differential has rank at most one at every point
(`TauCeti.IsThinMap I J f`). A thin map of a surface sweeps out no area: this is the condition on a
homotopy of paths under which the parallel transport of an arbitrary connection, flat or not, does
not change.

Every smooth map from a manifold of dimension at most one is thin
(`ContMDiff.isThinMap_of_finrank_le_one`), and precomposing a thin map with a smooth map gives a
thin map (`TauCeti.IsThinMap.comp_contMDiff`). So every smooth map which factors smoothly through an
interval is thin. Two maps which agree near their interface, each thin on its own side, glue to a
thin map (`TauCeti.IsThinMap.ite_le`).

The rank is the cardinal `LinearMap.rank`, so a thin map has a differential with finite-dimensional
image. Where the image is known to be finite-dimensional, as for a source or target of finite
dimension, it may be replaced by the natural number `TauCeti.mfderivRank`
(`TauCeti.isThinMapAt_iff_mfderivRank_le_one`); in general it may not, since `TauCeti.mfderivRank`
is zero for a differential of infinite rank.

## Main definitions

* `TauCeti.IsThinMapAt I J f x`: `f` is smooth at `x`, with differential of rank at most one there.
* `TauCeti.IsThinMap I J f`: `f` is thin at every point.

## References

* U. Schreiber and K. Waldorf, [*Parallel transport and functors*](https://arxiv.org/abs/0705.0452),
  J. Homotopy Relat. Struct. 4 (2009), Definition 2.2.
-/

public section

open Filter Module
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {f g : M → N} {x : M}

variable (I J) in
/-- A map between manifolds is **thin at `x`** if it is smooth at `x` and its differential there has
rank at most one. -/
structure IsThinMapAt (f : M → N) (x : M) : Prop where
  /-- A map which is thin at `x` is smooth at `x`. -/
  contMDiffAt : ContMDiffAt I J ∞ f x
  /-- A map which is thin at `x` has rank at most one there. -/
  rank_mfderiv_le_one : (mfderiv I J f x).toLinearMap.rank ≤ 1

variable (I J) in
/-- A map between manifolds is **thin** if it is smooth and its differential has rank at most one
at every point. -/
def IsThinMap (f : M → N) : Prop :=
  ∀ x, IsThinMapAt I J f x

/-- A map is thin exactly when it is thin at every point. -/
theorem isThinMap_iff_forall_isThinMapAt : IsThinMap I J f ↔ ∀ x, IsThinMapAt I J f x :=
  Iff.rfl

/-- A map is thin exactly when it is smooth and has rank at most one everywhere. -/
theorem isThinMap_iff :
    IsThinMap I J f ↔ ContMDiff I J ∞ f ∧ ∀ x, (mfderiv I J f x).toLinearMap.rank ≤ 1 :=
  ⟨fun h ↦ ⟨fun x ↦ (h x).contMDiffAt, fun x ↦ (h x).rank_mfderiv_le_one⟩,
    fun h x ↦ ⟨h.1 x, h.2 x⟩⟩

/-- Let the image of the differential of `f` at `x` be finite-dimensional, as it is when the source
or the target is. Then `f` is thin at `x` exactly when it is smooth at `x` and the natural number
`TauCeti.mfderivRank` is at most one at `x`. -/
theorem isThinMapAt_iff_mfderivRank_le_one
    [FiniteDimensional 𝕜 (LinearMap.range (mfderiv I J f x).toLinearMap)] :
    IsThinMapAt I J f x ↔ ContMDiffAt I J ∞ f x ∧ mfderivRank I J f x ≤ 1 := by
  have h : (mfderiv I J f x).toLinearMap.rank ≤ 1 ↔ mfderivRank I J f x ≤ 1 := by
    rw [mfderivRank_def, LinearMap.rank, ← finrank_eq_rank]
    exact_mod_cast Iff.rfl
  exact ⟨fun hf ↦ ⟨hf.contMDiffAt, h.1 hf.rank_mfderiv_le_one⟩, fun hf ↦ ⟨hf.1, h.2 hf.2⟩⟩

theorem IsThinMap.isThinMapAt (hf : IsThinMap I J f) (x : M) : IsThinMapAt I J f x :=
  hf x

/-- A thin map is smooth. -/
theorem IsThinMap.contMDiff (hf : IsThinMap I J f) : ContMDiff I J ∞ f :=
  (isThinMap_iff.1 hf).1

/-- Thinness at a point only depends on the map near that point. -/
theorem IsThinMapAt.congr_of_eventuallyEq (hf : IsThinMapAt I J f x) (h : g =ᶠ[𝓝 x] f) :
    IsThinMapAt I J g x := by
  refine ⟨hf.contMDiffAt.congr_of_eventuallyEq h, ?_⟩
  rw [h.mfderiv_eq, ContinuousLinearMap.toLinearMap_comp]
  exact (LinearMap.rank_comp_le_right _ _).trans hf.rank_mfderiv_le_one

/-- A map from a manifold of dimension at most one is thin at every point where it is smooth. -/
theorem _root_.ContMDiffAt.isThinMapAt_of_finrank_le_one [FiniteDimensional 𝕜 E]
    (hf : ContMDiffAt I J ∞ f x) (hE : finrank 𝕜 E ≤ 1) : IsThinMapAt I J f x :=
  isThinMapAt_iff_mfderivRank_le_one.2 ⟨hf, mfderivRank_le_finrank_source.trans hE⟩

/-- A smooth map from a manifold of dimension at most one is thin. -/
theorem _root_.ContMDiff.isThinMap_of_finrank_le_one [FiniteDimensional 𝕜 E]
    (hf : ContMDiff I J ∞ f) (hE : finrank 𝕜 E ≤ 1) : IsThinMap I J f := fun x ↦
  (hf x).isThinMapAt_of_finrank_le_one hE

/-- If `f` is smooth at `x` and `g` is thin at `f x`, then `g ∘ f` is thin at `x`. -/
theorem IsThinMapAt.comp_contMDiffAt {g : N → P} (hg : IsThinMapAt J K g (f x))
    (hf : ContMDiffAt I J ∞ f x) : IsThinMapAt I K (g ∘ f) x := by
  refine ⟨hg.contMDiffAt.comp x hf, ?_⟩
  rw [mfderiv_comp x (hg.contMDiffAt.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
    ContinuousLinearMap.toLinearMap_comp]
  exact (LinearMap.rank_comp_le_left _ _).trans hg.rank_mfderiv_le_one

/-- Precomposing a thin map with a smooth map gives a thin map. -/
theorem IsThinMap.comp_contMDiff {g : N → P} (hg : IsThinMap J K g)
    (hf : ContMDiff I J ∞ f) : IsThinMap I K (g ∘ f) := fun x ↦
  (hg (f x)).comp_contMDiffAt (hf x)

/-- **Gluing thin maps.** Let `u` be a continuous real function, let `f` be thin at every point
where `u ≤ c`, and let `g` be thin at every point where `c < u`. If `f` and `g` agree near every
point where `u = c`, the map which is `f` where `u ≤ c` and `g` elsewhere is thin. -/
theorem IsThinMap.ite_le {u : M → ℝ} (hu : Continuous u) {c : ℝ}
    (hf : ∀ x, u x ≤ c → IsThinMapAt I J f x) (hg : ∀ x, c < u x → IsThinMapAt I J g x)
    (h : ∀ x, u x = c → f =ᶠ[𝓝 x] g) : IsThinMap I J fun x ↦ if u x ≤ c then f x else g x := by
  intro x
  rcases lt_trichotomy (u x) c with hx | hx | hx
  · refine (hf x hx.le).congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.eventually_lt_const hx] with y hy using ite_eq_left hy.le
  · refine (hf x hx.le).congr_of_eventuallyEq ?_
    filter_upwards [h x hx] with y hy
    split_ifs
    exacts [rfl, hy.symm]
  · refine (hg x hx).congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.eventually_const_lt hx] with y hy using ite_eq_right hy.not_ge

end TauCeti
