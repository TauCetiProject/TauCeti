/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Flow
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import TauCeti.Dynamics.Flow.LevelCrossing
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# Level crossings of the flow of a Morse–Bott pseudo-gradient

Let `X` be a pseudo-gradient field adapted to `f` in the Morse–Bott sense
(`TauCeti.IsBottAdaptedPseudoGradient`) on a compact boundaryless manifold `M`, and let `C` and `D`
be sets of points. This file collects the facts about how the levels of `f` meet the trajectories of
`X` and the sets invariant under its flow, using only the flow and tangent cones. They give the
level slices of the trajectory spaces, both between critical submanifolds
(`TauCeti.Geometry.Manifold.Morse.Bott.Transversality`) and between isolated critical points
(`TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice`).

* **Level crossings.** If `C` and `D` are disjoint, no point of
  `W^u(C) ∩ W^s(D) = (⋃ p ∈ C, W^u(p)) ∩ ⋃ q ∈ D, W^s(q)` is critical, so `f` strictly decreases
  along each trajectory from `C` to `D`. If `C` and `D` lie on the levels `c` and `d`, such a
  trajectory runs strictly between them and crosses every level strictly between `d` and `c`
  exactly once.
* **Level slices of invariant sets.** At a noncritical point `y` of a set `T` invariant under the
  flow, the velocity `X y` is tangent to `T` and `df_y (X y) < 0`, so the level of `f` through `y`
  cuts `T` transversally, in one dimension less. If `f` is smooth and `T` is flattened by a chart
  near `y`, then so is the level slice of `T`.

## Main results

In the namespace `TauCeti.IsBottAdaptedPseudoGradient`:

* `mem_mtangentConeAt_of_isInvariant`: the velocity of the flow is tangent to invariant sets.
* `mfderiv_ne_zero_of_mem_biUnion_unstableSet_inter_biUnion_stableSet`,
  `strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet`,
  `mem_Ioo_of_mem_biUnion_unstableSet_inter_biUnion_stableSet` and
  `existsUnique_flow_eq_of_mem_biUnion_unstableSet_inter_biUnion_stableSet`: trajectories between
  disjoint sets avoid the critical points, `f` strictly decreases along them, they run strictly
  between the levels of their ends, and they cross each intermediate level once.
* `exists_forall_exists_flow_eq`: some level is met by every trajectory between disjoint pieces.
* `span_mtangentConeAt_sup_ker_eq_top_of_isInvariant`,
  `finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant`,
  `exists_isSliceChart_inter_level_of_isInvariant` and
  `span_mtangentConeAt_inter_level_of_isInvariant`: a level cuts a flow-invariant set transversally
  at a noncritical point, in a slice flattened by a chart and of one dimension less.
* `span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_sup_ker_eq_top`: in particular,
  levels are transverse to the trajectories between disjoint sets.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2.
* A. Banyaga and D. E. Hurtubise, *Lectures on Morse Homology*, Kluwer, 2004, Section 3.5
  (Morse–Bott functions).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {C D : Set M} {c d e : ℝ} {y : M}

namespace IsBottAdaptedPseudoGradient

variable (hX : IsBottAdaptedPseudoGradient f X)
include hX

/-- The velocity `X y` of the trajectory through a point `y` of a set `T` invariant under the flow
is tangent to `T`, since the trajectory stays in `T`. This applies to `W^u(C) ∩ W^s(D)`. -/
theorem mem_mtangentConeAt_of_isInvariant {T : Set M} (hT : IsInvariant hX.flow T) (hy : y ∈ T) :
    X y ∈ mtangentConeAt 𝓘(ℝ, E) T y := by
  have h := ((hX.isMIntegralCurve_flow y).isMIntegralCurveAt 0).mem_mtangentConeAt (s := T)
    (Eventually.of_forall fun t ↦ hT t hy)
  rwa [Flow.map_zero_apply] at h

/-! ### Level crossings -/

section LevelCrossing

/-- **Trajectories between disjoint pieces avoid the critical points.** A point `y` on a trajectory
from a point of `C` to a point of `D`, with `C` and `D` disjoint, is not a critical point of `f`:
a critical point is a rest point of the flow, whose limits in both directions of time are itself.
-/
theorem mfderiv_ne_zero_of_mem_biUnion_unstableSet_inter_biUnion_stableSet (hCD : Disjoint C D)
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0 := fun h0 ↦ by
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy.1
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy.2
  have hyp' := Flow.mem_unstableSet.1 hyp
  have hyq' := Flow.mem_stableSet.1 hyq
  simp only [hX.flow_apply_of_mfderiv_eq_zero h0, tendsto_const_nhds_iff] at hyp' hyq'
  exact hCD.ne_of_mem hp hq (hyp'.symm.trans hyq')

/-- **`f` strictly decreases along a trajectory between disjoint pieces.** -/
theorem strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet (hCD : Disjoint C D)
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) :
    StrictAnti fun t ↦ f (hX.flow t y) :=
  hX.strictAnti_comp (hX.isMIntegralCurve_flow y) fun t ↦
    hX.mfderiv_ne_zero_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hCD
      (Flow.isInvariant_biUnion_unstableSet_inter_biUnion_stableSet _ C D t hy)

/-- **Trajectories between pieces lie strictly between their levels.** A point `y` on a trajectory
from a point of `C`, on the level `c`, to a point of `D`, on the level `d`, with `C` and `D`
disjoint, satisfies `d < f y < c`. -/
theorem mem_Ioo_of_mem_biUnion_unstableSet_inter_biUnion_stableSet (hC : ∀ p ∈ C, f p = c)
    (hD : ∀ q ∈ D, f q = d) (hCD : Disjoint C D)
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) :
    f y ∈ Ioo d c := by
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy.1
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy.2
  have hf := hX.mdifferentiable
  have hanti := hX.strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hCD hy
  -- Compare `y` with its images at times `1` and `-1`, which lie on the same trajectory.
  have hd : f q ≤ f (hX.flow 1 y) := Flow.le_of_mem_stableSet_of_antitone
    ((Flow.apply_mem_stableSet_iff _ 1).2 hyq) hf.continuous.continuousAt (hX.antitone_flow _)
  have hc : f (hX.flow (-1) y) ≤ f p := Flow.le_of_mem_unstableSet_of_antitone
    ((Flow.apply_mem_unstableSet_iff _ (-1)).2 hyp) hf.continuous.continuousAt
    (hX.antitone_flow _)
  have h₁ : f (hX.flow 1 y) < f y := by
    simpa only [Flow.map_zero_apply] using hanti zero_lt_one
  have h₂ : f y < f (hX.flow (-1) y) := by
    simpa only [Flow.map_zero_apply] using hanti (neg_lt_zero.2 zero_lt_one)
  rw [hD q hq] at hd
  rw [hC p hp] at hc
  exact ⟨hd.trans_lt h₁, h₂.trans_le hc⟩

/-- **A trajectory crosses each intermediate level exactly once.** Along a trajectory from a point
of `C`, on the level `c`, to a point of `D`, on the level `d`, the function `f` strictly decreases
from `c` to `d`, so it takes each value `e` with `d < e < c` at exactly one time. -/
theorem existsUnique_flow_eq_of_mem_biUnion_unstableSet_inter_biUnion_stableSet
    (hC : ∀ p ∈ C, f p = c) (hD : ∀ q ∈ D, f q = d)
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)
    (hde : d < e) (hec : e < c) :
    ∃! t : ℝ, f (hX.flow t y) = e := by
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy.1
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy.2
  -- The two pieces lie on different levels, so they are disjoint.
  have hCD : Disjoint C D := disjoint_left.2 fun x hxC hxD ↦ by
    linarith [hC x hxC, hD x hxD]
  have hf := hX.mdifferentiable
  exact Flow.existsUnique_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hf.continuous.comp (hX.flow.continuous continuous_id continuous_const))
    hf.continuous.continuousAt hf.continuous.continuousAt
    (hX.strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hCD hy) ⟨hyp, hyq⟩
    ⟨(hD q hq).symm ▸ hde, (hC p hp).symm ▸ hec⟩

/-- **Some level is met by every trajectory between pieces.** For disjoint pieces `C` and `D` on
the levels `c` and `d`, some value `e` is taken by `f` along every trajectory from `C` to `D`: if
there are trajectories, the level of any point on one of them. -/
theorem exists_forall_exists_flow_eq (hC : ∀ p ∈ C, f p = c) (hD : ∀ q ∈ D, f q = d)
    (hCD : Disjoint C D) :
    ∃ e, ∀ y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q,
      ∃ t, f (hX.flow t y) = e := by
  rcases ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q).eq_empty_or_nonempty
    with h | ⟨y, hy⟩
  · exact ⟨0, by simp [h]⟩
  · have he := hX.mem_Ioo_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hC hD hCD hy
    exact ⟨f y, fun z hz ↦
      (hX.existsUnique_flow_eq_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hC hD hz he.1
        he.2).exists⟩

/-- **Levels are transverse to invariant sets away from the critical points.** At a point `y` of a
set `T` invariant under the flow where `f` is not critical, the tangent space of `T` and the kernel
of `df_y`, the tangent space of the level of `f` through `y`, span the tangent space of `M`: the
velocity `X y` is tangent to `T`, and `df_y (X y) < 0`. -/
theorem span_mtangentConeAt_sup_ker_eq_top_of_isInvariant {T : Set M}
    (hT : IsInvariant hX.flow T) (hyT : y ∈ T) (hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y) ⊔ (mvfderiv 𝓘(ℝ, E) f y).ker = ⊤ := by
  have hmem := Submodule.subset_span (R := ℝ) (hX.mem_mtangentConeAt_of_isInvariant hT hyT)
  exact top_unique ((LinearMap.span_singleton_sup_ker_eq_top _
    (hX.mvfderiv_apply_lt_zero y hy).ne).ge.trans
      (sup_le_sup_right ((Submodule.span_singleton_le_iff_mem _ _).2 hmem) _))

/-- **A level cuts an invariant set in one dimension less.** At a point `y` of a set `T` invariant
under the flow where `f` is not critical, cutting the tangent space of `T` by the hyperplane
`ker df_y`, which misses the velocity `X y`, drops one dimension. -/
theorem finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant {T : Set M}
    (hT : IsInvariant hX.flow T) (hyT : y ∈ T) (hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) :
    Module.finrank ℝ ↥(Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y) ⊓
        (mvfderiv 𝓘(ℝ, E) f y).ker) + 1 =
      Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y)) :=
  LinearMap.finrank_inf_ker_add_one_of_apply_ne_zero _
    (Submodule.subset_span (R := ℝ) (hX.mem_mtangentConeAt_of_isInvariant hT hyT))
    (hX.mvfderiv_apply_lt_zero y hy).ne

/-- **Levels are transverse to trajectories between disjoint pieces.** At a point `y` of
`W^u(C) ∩ W^s(D)` with `C` and `D` disjoint, the tangent space of `W^u(C) ∩ W^s(D)` and the kernel
of `df_y`, the tangent space of the level of `f` through `y`, span the tangent space of `M`. -/
theorem span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_sup_ker_eq_top
    (hCD : Disjoint C D)
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) y) ⊔
      (mvfderiv 𝓘(ℝ, E) f y).ker = ⊤ :=
  hX.span_mtangentConeAt_sup_ker_eq_top_of_isInvariant
    (Flow.isInvariant_biUnion_unstableSet_inter_biUnion_stableSet _ C D) hy
    (hX.mfderiv_ne_zero_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hCD hy)

end LevelCrossing

/-! ### Level slices of invariant sets -/

section InvariantLevelSlice

variable (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) {T : Set M} (hT : IsInvariant hX.flow T)
  (hyT : y ∈ T) (hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) {ψ : OpenPartialHomeomorph M E}
  (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hyψ : y ∈ ψ.source) {L : Submodule ℝ E}
  (hs : IsSliceChart ψ (L : Set E) T)
include hfs hT hyT hy hψ hyψ hs

/-- Let `f` be smooth and `T` a set invariant under the flow, flattened onto a subspace near a
point `y ∈ T` where `f` is not critical by a chart of the maximal atlas. If `f y = e`, then near
`y` a chart of the maximal atlas flattens `T ∩ {f = e}` onto the tangent space of `T` cut by
`ker df_y`, which is the tangent space of `T ∩ {f = e}` at `y`. -/
private theorem inter_level_of_isInvariant (hye : f y = e) :
    (∃ ψ' : OpenPartialHomeomorph M E, y ∈ ψ'.source ∧
      ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart ψ' ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y) ⊓
          (mvfderiv 𝓘(ℝ, E) f y).ker : Submodule ℝ E) : Set E) (T ∩ {x | f x = e})) ∧
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (T ∩ {x | f x = e}) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y) ⊓ (mvfderiv 𝓘(ℝ, E) f y).ker := by
  have hlevel : {x | f x = e} = f ⁻¹' {e} := by
    ext
    simp
  -- Subspaces of the tangent space at `y`, such as `ker df_y`, are read as subspaces of `E`.
  have hcc (V : Submodule ℝ E) : V.ClosedComplemented := .of_finiteDimensional V
  have hrange := range_mvfderiv_eq_top_of_mfderiv_ne_zero hy
  have htr := hX.span_mtangentConeAt_sup_ker_eq_top_of_isInvariant hT hyT hy
  rw [hlevel]
  exact ⟨exists_isSliceChart_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top (by simp) hψ hs
      hyψ isOpen_univ (mem_univ y) hfs.contMDiffOn hye hrange htr (hcc _) (hcc _) (hcc _),
    span_mtangentConeAt_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top (by simp) hψ hs
      hyψ isOpen_univ (mem_univ y) hfs.contMDiffOn hye hrange htr (hcc _) (hcc _) (hcc _)⟩

/-- **A regular level cuts a flattened invariant set in a flattened slice.** Let `f` be smooth and
`T` a set invariant under the flow, flattened onto a subspace near a point `y ∈ T` where `f` is not
critical by a chart `ψ` of the maximal atlas. If `f y = e`, then near `y` a chart of the
maximal atlas flattens the level slice `T ∩ {f = e}` onto the tangent space of `T` cut by
`ker df_y`. -/
theorem exists_isSliceChart_inter_level_of_isInvariant (hye : f y = e) :
    ∃ ψ' : OpenPartialHomeomorph M E, y ∈ ψ'.source ∧
      ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart ψ' ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y) ⊓
          (mvfderiv 𝓘(ℝ, E) f y).ker : Submodule ℝ E) : Set E) (T ∩ {x | f x = e}) :=
  (hX.inter_level_of_isInvariant hfs hT hyT hy hψ hyψ hs hye).1

/-- **The tangent space of a regular level slice of an invariant set.** Let `f` be smooth and `T` a
set invariant under the flow, flattened onto a subspace near a point `y ∈ T` where `f` is not
critical by a chart of the maximal atlas. If `f y = e`, then the tangent space of the level slice
`T ∩ {f = e}` at `y` is the tangent space of `T` cut by `ker df_y`. -/
theorem span_mtangentConeAt_inter_level_of_isInvariant (hye : f y = e) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (T ∩ {x | f x = e}) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y) ⊓ (mvfderiv 𝓘(ℝ, E) f y).ker :=
  (hX.inter_level_of_isInvariant hfs hT hyT hy hψ hyψ hs hye).2

end InvariantLevelSlice

end IsBottAdaptedPseudoGradient

end TauCeti
