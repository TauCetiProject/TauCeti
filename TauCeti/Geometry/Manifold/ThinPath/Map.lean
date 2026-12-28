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
(`TauCeti.IsThin I J f`). A thin map of a surface sweeps out no area: this is the condition on a
homotopy of paths under which the parallel transport of an arbitrary connection, flat or not, does
not change.

Every smooth map from a manifold of dimension at most one is thin
(`ContMDiff.isThin_of_finrank_le_one`), and precomposing a thin map with a smooth map gives a
thin map (`TauCeti.IsThin.comp_contMDiff`). So every smooth map which factors smoothly through an
interval is thin. Two thin maps which agree near their interface glue to a thin map
(`TauCeti.IsThin.ite_le`).

The rank is `TauCeti.mfderivRank`, which is zero by convention when the image of the differential is
infinite-dimensional. The definition is therefore meant for sources or targets of finite dimension,
and the composition lemmas assume the finiteness they need.

## Main definitions

* `TauCeti.IsThinAt I J f x`: `f` is smooth at `x`, with differential of rank at most one there.
* `TauCeti.IsThin I J f`: `f` is thin at every point.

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
structure IsThinAt (f : M → N) (x : M) : Prop where
  /-- A map which is thin at `x` is smooth at `x`. -/
  contMDiffAt : ContMDiffAt I J ∞ f x
  /-- A map which is thin at `x` has rank at most one there. -/
  mfderivRank_le_one : mfderivRank I J f x ≤ 1

variable (I J) in
/-- A map between manifolds is **thin** if it is smooth and its differential has rank at most one
at every point. -/
def IsThin (f : M → N) : Prop :=
  ∀ x, IsThinAt I J f x

/-- A map is thin exactly when it is thin at every point. -/
theorem isThin_iff_forall_isThinAt : IsThin I J f ↔ ∀ x, IsThinAt I J f x :=
  Iff.rfl

/-- A map is thin exactly when it is smooth and has rank at most one everywhere. -/
theorem isThin_iff : IsThin I J f ↔ ContMDiff I J ∞ f ∧ ∀ x, mfderivRank I J f x ≤ 1 :=
  ⟨fun h ↦ ⟨fun x ↦ (h x).contMDiffAt, fun x ↦ (h x).mfderivRank_le_one⟩,
    fun h x ↦ ⟨h.1 x, h.2 x⟩⟩

theorem IsThin.isThinAt (hf : IsThin I J f) (x : M) : IsThinAt I J f x :=
  hf x

/-- A thin map is smooth. -/
theorem IsThin.contMDiff (hf : IsThin I J f) : ContMDiff I J ∞ f :=
  (isThin_iff.1 hf).1

/-- Thinness at a point only depends on the map near that point. -/
theorem IsThinAt.congr_of_eventuallyEq (hf : IsThinAt I J f x) (h : g =ᶠ[𝓝 x] f) :
    IsThinAt I J g x :=
  ⟨hf.contMDiffAt.congr_of_eventuallyEq h, h.mfderivRank_eq.trans_le hf.mfderivRank_le_one⟩

/-- A smooth map from a manifold of dimension at most one is thin. -/
theorem _root_.ContMDiffAt.isThinAt_of_finrank_le_one [FiniteDimensional 𝕜 E]
    (hf : ContMDiffAt I J ∞ f x) (hE : finrank 𝕜 E ≤ 1) : IsThinAt I J f x :=
  ⟨hf, mfderivRank_le_finrank_source.trans hE⟩

/-- A smooth map from a manifold of dimension at most one is thin. -/
theorem _root_.ContMDiff.isThin_of_finrank_le_one [FiniteDimensional 𝕜 E]
    (hf : ContMDiff I J ∞ f) (hE : finrank 𝕜 E ≤ 1) : IsThin I J f := fun x ↦
  (hf x).isThinAt_of_finrank_le_one hE

/-- Precomposing a thin map with a smooth map gives a thin map. -/
theorem IsThinAt.comp_contMDiffAt [FiniteDimensional 𝕜 E'] {g : N → P} (hg : IsThinAt J K g (f x))
    (hf : ContMDiffAt I J ∞ f x) : IsThinAt I K (g ∘ f) x :=
  ⟨hg.contMDiffAt.comp x hf,
    (mfderivRank_comp_le_left (hg.contMDiffAt.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))).trans hg.mfderivRank_le_one⟩

/-- Precomposing a thin map with a smooth map gives a thin map. -/
theorem IsThin.comp_contMDiff [FiniteDimensional 𝕜 E'] {g : N → P} (hg : IsThin J K g)
    (hf : ContMDiff I J ∞ f) : IsThin I K (g ∘ f) := fun x ↦
  (hg (f x)).comp_contMDiffAt (hf x)

/-- **Gluing thin maps.** Let `u` be a continuous real function. If two thin maps agree near every
point where `u = c`, the map which is the first one where `u ≤ c` and the second one elsewhere is
thin. -/
theorem IsThin.ite_le (hf : IsThin I J f) (hg : IsThin I J g) {u : M → ℝ} (hu : Continuous u)
    {c : ℝ} (h : ∀ x, u x = c → f =ᶠ[𝓝 x] g) :
    IsThin I J fun x ↦ if u x ≤ c then f x else g x := by
  intro x
  rcases lt_trichotomy (u x) c with hx | hx | hx
  · refine (hf x).congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.eventually_lt_const hx] with y hy using ite_eq_left hy.le
  · refine (hf x).congr_of_eventuallyEq ?_
    filter_upwards [h x hx] with y hy
    split_ifs
    exacts [rfl, hy.symm]
  · refine (hg x).congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.eventually_const_lt hx] with y hy using ite_eq_right hy.not_ge

end TauCeti
