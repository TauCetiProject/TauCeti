/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Flow
public import TauCeti.Geometry.Manifold.Flow.Basic
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.VectorField.Chart.Basic

/-!
# Homogeneity of connected manifolds

For any two points `x` and `y` of a connected open subset `U` of a finite-dimensional
Hausdorff boundaryless manifold `M`, some diffeotopy of `M` which fixes every point outside a
compact subset of `U` carries `x` to `y`.
In particular the diffeomorphisms of a connected manifold isotopic to the identity act
transitively on it. On a smooth manifold, a single compactly supported smooth vector field
suffices: its time-one flow carries `x` to `y`.

Near a point `x`, take a bump function `ρ` in a chart around `x` and, for a nearby point `y`, the
vector field `ρ • (y - x)` read in that chart (`TauCeti.bumpChartField`). Extended by zero, it is
a compactly supported vector field on `M` whose flow line through `x` is the straight segment from
`x` to `y` in the chart, so its compactly supported flow diffeotopy moves `x` to `y`. Diffeotopies
compose and invert, and the points reachable in this way from a given point form an open and
closed subset of `U`.

This is the first step in comparing two ball embeddings in a connected manifold (the disc
theorem): it moves the centre of one ball to the centre of the other.

## Main results

* `TauCeti.eventually_exists_diffeotopy_final_apply_eq`: every point near `x` is reached from `x`
  by a diffeotopy fixing everything outside a compact subset of a given neighbourhood of `x`.
* `TauCeti.exists_diffeotopy_final_apply_eq_of_isPreconnected`: a point of a preconnected
  open set `U` is carried to any other point of `U` by a diffeotopy fixing everything outside a
  compact subset of `U`.
* `TauCeti.exists_diffeotopy_final_apply_eq`: a point of a connected manifold is carried to any
  other point by a compactly supported diffeotopy.
* `TauCeti.eventually_exists_flowOf_one_eq`: every point near `x` is reached from `x` at time
  one by a smooth vector field supported in a compact subset of a given neighborhood.
* `TauCeti.exists_flowOf_one_eq`: on a preconnected smooth manifold, any point is reached from
  any other at time one by a compactly supported smooth vector field (Milnor's Homogeneity Lemma).

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia
  (1965), §4, Homogeneity Lemma; the flow of a cut-off constant vector field is the one used
  there.
-/

public section

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-! ### Homogeneity -/

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

section Diffeotopy

variable {n : ℕ∞ω}
  [IsManifold I n M] {m : ℕ∞}

/-- Every point near `x` is reached from `x` by a diffeotopy fixing everything outside a compact
subset of a given open neighbourhood `U` of `x`. -/
theorem eventually_exists_diffeotopy_final_apply_eq (hm : 1 ≤ m)
    (hmn : (m : ℕ∞ω) + 1 ≤ n) {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, ∃ (Φ : Diffeotopy I m M) (K : Set M), IsCompact K ∧ K ⊆ U ∧
      (∀ t, EqOn (fun z ↦ Φ (t, z)) id Kᶜ) ∧ Φ.final x = y := by
  have : IsManifold I m M := .of_le (le_self_add.trans hmn)
  have : IsManifold I 1 M := .of_le ((by exact_mod_cast hm : (1 : ℕ∞ω) ≤ m).trans
    (le_self_add.trans hmn))
  set e := extChartAt I x with he
  -- A bump function `ρ` around `e x`, supported in the chart target and in the image of `U`.
  obtain ⟨ρ, hρt, hρU⟩ := exists_contDiffBump_extChartAt_subset (I := I)
    BoundarylessManifold.isInteriorPoint (hU.mem_nhds hx)
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    (continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds (e x) (half_pos ρ.rIn_pos))]
    with y hys hyr
  -- The vector field `ρ • d` in the chart, with `ρ = 1` on the inner ball of `ρ`.
  set d : E := e y - e x with hd
  have hdr : ‖d‖ < ρ.rIn / 2 := by rwa [mem_preimage, mem_ball, dist_eq_norm] at hyr
  have hv := contMDiff_bumpChartField d hmn hρt
  have hL := isCompact_extChartAt_symm_image_closedBall hρt
  refine ⟨compactlySupportedFlowDiffeotopy hm hv hL (fun z hz ↦ bumpChartField_eq_zero d hz) 1,
    _, hL, hρU, compactlySupportedFlowDiffeotopy_eqOn_compl hm hv hL _ 1, ?_⟩
  -- The segment `s ↦ e.symm (e x + s • d)` is the flow line of `x`.
  have h1 := maximalIntegralCurve_bumpChartField_extChartAt_symm d hm hmn hρt (c := e x) (t := 1)
    (by rw [sub_self, norm_zero, zero_add, abs_one, one_mul]; linarith [ρ.rIn_pos])
  rw [he, extChartAt_to_inv] at h1
  rw [Diffeotopy.final_apply, compactlySupportedFlowDiffeotopy_apply]
  dsimp only
  rw [Set.Icc.coe_one, one_mul, h1]
  simp only [one_smul, hd, he, add_sub_cancel]
  exact e.left_inv hys

/-- **Homogeneity lemma.** For two points `x` and `y` of a preconnected open subset `U` of a
finite-dimensional Hausdorff boundaryless manifold, some diffeotopy fixing everything outside a
compact subset of `U` has final map sending `x` to `y`. For a `C^n` manifold the diffeotopy is `C^m`
for every `m` with `1 ≤ m` and `m + 1 ≤ n`; in particular it is smooth on a smooth manifold. -/
theorem exists_diffeotopy_final_apply_eq_of_isPreconnected (hm : 1 ≤ m)
    (hmn : (m : ℕ∞ω) + 1 ≤ n) {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U) {x y : M}
    (hx : x ∈ U) (hy : y ∈ U) :
    ∃ (Φ : Diffeotopy I m M) (K : Set M), IsCompact K ∧ K ⊆ U ∧
      (∀ t, EqOn (fun z ↦ Φ (t, z)) id Kᶜ) ∧ Φ.final x = y := by
  refine hUc.induction₂ _ (fun a ha ↦ nhdsWithin_le_nhds
    (eventually_exists_diffeotopy_final_apply_eq hm hmn hU ha)) ?_ ?_ hx hy
  · rintro a b c - - - ⟨Φ, K, hK, hKU, hΦK, hab⟩ ⟨Ψ, L, hL, hLU, hΨL, hbc⟩
    refine ⟨Φ.trans Ψ, K ∪ L, hK.union hL, union_subset hKU hLU, fun t z hz ↦ ?_, ?_⟩
    · rw [compl_union] at hz
      simp [hΦK t hz.1, hΨL t hz.2]
    · simp [hab, hbc]
  · rintro a b - - ⟨Φ, K, hK, hKU, hΦK, hab⟩
    refine ⟨Φ.symm, K, hK, hKU, fun t z hz ↦ Φ.symm_apply_eq_self_iff.2 (hΦK t hz), ?_⟩
    rw [Diffeotopy.final_symm, ← hab, Diffeomorph.symm_apply_apply]

/-- **Homogeneity lemma.** For two points `x` and `y` of a connected finite-dimensional Hausdorff
boundaryless manifold, some compactly supported diffeotopy has final map sending `x` to `y`.
For a `C^n` manifold the diffeotopy is `C^m` for every `m` with `1 ≤ m` and `m + 1 ≤ n`. -/
theorem exists_diffeotopy_final_apply_eq [PreconnectedSpace M] (hm : 1 ≤ m)
    (hmn : (m : ℕ∞ω) + 1 ≤ n) (x y : M) :
    ∃ (Φ : Diffeotopy I m M) (K : Set M), IsCompact K ∧
      (∀ t, EqOn (fun z ↦ Φ (t, z)) id Kᶜ) ∧ Φ.final x = y := by
  obtain ⟨Φ, K, hK, -, hΦK, hxy⟩ :=
    exists_diffeotopy_final_apply_eq_of_isPreconnected (I := I) hm hmn isOpen_univ
      isPreconnected_univ (mem_univ x) (mem_univ y)
  exact ⟨Φ, K, hK, hΦK, hxy⟩

end Diffeotopy

section Smooth

variable [IsManifold I ∞ M]

/-- If `V` is a neighborhood of `x`, then every `y` near `x` is reached from `x` at time one
by a smooth vector field vanishing outside a compact subset of `V`. This is the local step
of Milnor's Homogeneity Lemma (*Topology from the Differentiable Viewpoint*, §4). -/
theorem eventually_exists_flowOf_one_eq {V : Set M} {x : M} (hV : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ v : (p : M) → TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p ↦ (⟨p, v p⟩ : TangentBundle I M)) ∧
        (∃ K ⊆ V, IsCompact K ∧ ∀ z ∉ K, v z = 0) ∧ flowOf v 1 x = y := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e := extChartAt I x
  obtain ⟨ρ, hρ, hKV⟩ :=
    exists_contDiffBump_extChartAt_subset (I := I) isOpen_interior
      (mem_interior_iff_mem_nhds.2 hV)
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    (continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds (e x) ρ.rIn_pos)]
    with y hys hyr
  let d := e y - e x
  let v := bumpChartField x ρ d
  have hv : ContMDiff I I.tangent ∞ (fun p ↦ (⟨p, v p⟩ : TangentBundle I M)) :=
    contMDiff_bumpChartField d (n := ∞) (by simp) hρ
  have hK : IsCompact (e.symm '' closedBall (e x) ρ.rOut) :=
    isCompact_extChartAt_symm_image_closedBall hρ
  have hd : ‖e x - e x‖ + |(1 : ℝ)| * ‖d‖ < ρ.rIn := by
    simpa only [sub_self, norm_zero, abs_one, one_mul, zero_add] using (mem_ball_iff_norm.1 hyr)
  have hflow := maximalIntegralCurve_bumpChartField_extChartAt_symm d
    (m := ⊤) (n := ∞) (by simp) (by simp) hρ hd
  refine ⟨v, hv, ⟨_, hKV.trans interior_subset, hK, fun _ hp ↦ bumpChartField_eq_zero d hp⟩, ?_⟩
  rw [e.left_inv (mem_extChartAt_source x), one_smul, add_sub_cancel, e.left_inv hys] at hflow
  simpa only [flowOf_apply, v] using hflow

/-- On a preconnected Hausdorff boundaryless smooth manifold of finite dimension, any point
`y` is reached from `x` by the time-one flow of a compactly supported smooth vector field.
Such a vector field is complete by `isCompleteVectorField_of_isCompact_of_eq_zero_off`.
See Milnor's Homogeneity Lemma (*Topology from the Differentiable Viewpoint*, §4). -/
theorem exists_flowOf_one_eq [PreconnectedSpace M] (x y : M) :
    ∃ v : (p : M) → TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p ↦ (⟨p, v p⟩ : TangentBundle I M)) ∧
        (∃ K : Set M, IsCompact K ∧ ∀ z ∉ K, v z = 0) ∧ flowOf v 1 x = y := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let Reaches (a b : M) : Prop := ∃ v : (p : M) → TangentSpace I p,
    ContMDiff I I.tangent ∞ (fun p ↦ (⟨p, v p⟩ : TangentBundle I M)) ∧
      (∃ K : Set M, IsCompact K ∧ ∀ p ∉ K, v p = 0) ∧ flowOf v 1 a = b
  have hpull (e : M ≃ₘ^∞⟮I, I⟯ M) {a b : M} (hab : Reaches a b) :
      Reaches (e.symm a) (e.symm b) := by
    obtain ⟨v, hv, ⟨K, hK, hvK⟩, hab⟩ := hab
    refine ⟨VectorField.mpullback I I e v,
      hv.mpullback_vectorField e.contMDiff (fun _ ↦ e.isInvertible_mfderiv (by simp)) (by simp),
      ⟨e ⁻¹' K, e.toHomeomorph.isCompact_preimage.2 hK,
        VectorField.mpullback_eq_zero_of_eq_zero_off hvK⟩, ?_⟩
    rw [e.flowOf_mpullback (by simp) (hv.of_le (by simp)), e.apply_symm_apply, hab]
  have hnear : ∀ᶠ z in 𝓝 x, Reaches x z :=
    (eventually_exists_flowOf_one_eq (I := I) univ_mem).mono fun _ hz ↦ by
      obtain ⟨v, hv, ⟨K, _, hK, hvK⟩, h⟩ := hz
      exact ⟨v, hv, ⟨K, hK, hvK⟩, h⟩
  have hloc : IsLocallyConstant (Reaches x) := (IsLocallyConstant.iff_eventually_eq _).2 fun z ↦ by
    by_cases hz : z = x
    · subst z
      exact Filter.mem_of_superset hnear fun _ hp ↦ propext (iff_of_true hp (mem_of_mem_nhds hnear))
    have hzV : z ∈ ({x} : Set M)ᶜ := mem_compl_singleton_iff.2 hz
    filter_upwards [eventually_exists_diffeotopy_final_apply_eq (I := I) (n := ∞) (m := ⊤)
      (by simp) (by simp) isClosed_singleton.isOpen_compl hzV] with p hp
    obtain ⟨Φ, K, -, hKV, hΦK, hep⟩ := hp
    have he : Φ.final x = x := by
      rw [Diffeotopy.final_apply]
      exact hΦK 1 (fun h ↦ (hKV h) (mem_singleton x))
    have hback : Φ.final.symm p = z := by rw [← hep, Φ.final.symm_apply_apply]
    have hfix : Φ.final.symm x = x := by rw [← he, Φ.final.symm_apply_apply, he]
    exact propext ⟨fun hp ↦ by simpa only [hfix, hback] using hpull Φ.final hp,
      fun hz ↦ by simpa only [Diffeomorph.symm_symm, he, hep] using hpull Φ.final.symm hz⟩
  have hy : Reaches x y := hloc.apply_eq_of_preconnectedSpace x y ▸ mem_of_mem_nhds hnear
  exact hy

end Smooth

end TauCeti
