/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.FDeriv.LevelSet
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.Order.LocalExtr

/-!
# The topology of sublevels at a regular value

Let `f : M → ℝ` be a real-valued function on a manifold and `c` a regular value of `f` whose level
`f⁻¹(c)` lies in the manifold interior (the manifold may have boundary away from that level). An
interior regular point of `f` is neither a local maximum nor a local minimum of `f`, by Fermat's
theorem (`TauCeti.IsRegularPoint.not_isLocalExtr`, `TauCeti.IsRegularPoint.not_isLocalMax`,
`TauCeti.IsRegularPoint.not_isLocalMin`), so each point of `f⁻¹(c)` is a limit both of points where
`f < c` and of points where `f > c`. Combined with the general order-topological criteria in
`TauCeti.Topology.Order.LocalExtr`, this identifies:

* the topological interior of `{f ≤ c}` as `{f < c}` when `{f < c}` is open
  (`TauCeti.IsRegularValue.interior_setOfPred_le`);
* the closure of `{f < c}` as `{f ≤ c}` when `{f ≤ c}` is closed
  (`TauCeti.IsRegularValue.closure_setOfPred_lt`), and dually the closure of `{c < f}` as
  `{c ≤ f}` when `{c ≤ f}` is closed (`TauCeti.IsRegularValue.closure_setOfPred_gt`);
* the frontier of `{f ≤ c}` as `f⁻¹(c)` when `{f ≤ c}` is closed and `{f < c}` is open
  (`TauCeti.IsRegularValue.frontier_setOfPred_le`).

These set identities require no global continuity or differentiability of `f`: at each point of
the level, the nonzero derivative implies differentiability there.

When moreover `f` is `C¹` at each point of the level `f⁻¹(c)`, every point of `f⁻¹(c)` has a basis
of open neighbourhoods meeting both `{f ≤ c}` and `{f < c}` in path-connected sets, pulled back
along a chart from `HasStrictFDerivAt.exists_isOpen_isPathConnected_inter_setOfPred_le_and_lt`
without finite-dimensionality, completeness, or smoothness of the atlas. Consequently:

* if `{f ≤ c}` is preconnected, then `{f < c}` is preconnected
  (`TauCeti.IsRegularValue.isPreconnected_setOfPred_lt`), and when `{f < c}` is open so is
  `interior {f ≤ c}` (`TauCeti.IsRegularValue.isPreconnected_interior_setOfPred_le`);
* when `{f < c}` is open, `{f ≤ c}` is locally path-connected in the subspace topology
  (`TauCeti.IsRegularValue.locallyPathConnectedSpace_setOfPred_le`), hence locally connected.

## Main results

* `TauCeti.mem_criticalPoints_of_mem_interior_setOf_le`: an interior point of the manifold in the
  interior of the sublevel through it is critical.
* `TauCeti.IsRegularPoint.not_isLocalExtr`, `TauCeti.IsRegularPoint.not_isLocalMax` and
  `TauCeti.IsRegularPoint.not_isLocalMin`: an interior regular point of a scalar function is not a
  local extremum, maximum or minimum.
* `TauCeti.IsRegularValue.interior_setOfPred_le`, `TauCeti.IsRegularValue.closure_setOfPred_lt`,
  `TauCeti.IsRegularValue.closure_setOfPred_gt` and
  `TauCeti.IsRegularValue.frontier_setOfPred_le`: the interior, closure and frontier of the
  sublevels and superlevels at a regular value whose level lies in the manifold interior, under the
  corresponding openness or closedness assumption.
* `TauCeti.IsRegularValue.isPreconnected_setOfPred_lt` and
  `TauCeti.IsRegularValue.isPreconnected_interior_setOfPred_le`: if `f` is `C¹` at each point of
  `f⁻¹(c)` and that level lies in the manifold interior, the strict sublevel of a preconnected
  regular sublevel is preconnected, and so is its ambient interior when `{f < c}` is open.
* `TauCeti.IsRegularValue.locallyPathConnectedSpace_setOfPred_le`: if `{f < c}` is open, `f` is
  `C¹` at each point of `f⁻¹(c)`, and that level lies in the manifold interior, the regular
  sublevel `{f ≤ c}` is locally path-connected in the subspace topology.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 5.47 (regular sublevel sets are regular domains).
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- An interior point of the manifold lying in the interior of the sublevel `{y | f y ≤ f x}`
through it is a critical point of `f`: it is a local maximum. -/
theorem mem_criticalPoints_of_mem_interior_setOf_le {f : M → ℝ} {x : M}
    (hx : x ∈ interior {y | f y ≤ f x}) (hxI : I.IsInteriorPoint x) : x ∈ criticalPoints I f :=
  IsLocalMax.mem_criticalPoints (mem_interior_iff_mem_nhds.1 hx) hxI

/-- An interior regular point of `f : M → ℝ` is not a local extremum of `f`. -/
theorem IsRegularPoint.not_isLocalExtr {f : M → ℝ} {x : M} (hx : IsRegularPoint I 𝓘(ℝ) f x)
    (hxI : I.IsInteriorPoint x) : ¬ IsLocalExtr f x :=
  fun hex ↦ isRegularPoint_iff_notMem_criticalPoints.1 hx (hex.mem_criticalPoints hxI)

/-- An interior regular point of `f : M → ℝ` is not a local maximum of `f`. -/
theorem IsRegularPoint.not_isLocalMax {f : M → ℝ} {x : M} (hx : IsRegularPoint I 𝓘(ℝ) f x)
    (hxI : I.IsInteriorPoint x) : ¬ IsLocalMax f x :=
  fun hmax ↦ hx.not_isLocalExtr hxI (.inr hmax)

/-- An interior regular point of `f : M → ℝ` is not a local minimum of `f`. -/
theorem IsRegularPoint.not_isLocalMin {f : M → ℝ} {x : M} (hx : IsRegularPoint I 𝓘(ℝ) f x)
    (hxI : I.IsInteriorPoint x) : ¬ IsLocalMin f x :=
  fun hmin ↦ hx.not_isLocalExtr hxI (.inl hmin)

section Topology

variable {f : M → ℝ} {c : ℝ}

/-- **The interior of a regular sublevel.** If `c` is a regular value of `f`, `{f < c}` is open
and the level `f⁻¹(c)` lies in the manifold interior, then the interior of `{f ≤ c}` is `{f < c}`:
a point of `f⁻¹(c)` in that interior would be a local maximum of `f`, hence a critical point. -/
theorem IsRegularValue.interior_setOfPred_le (hreg : IsRegularValue I 𝓘(ℝ) f c)
    (hopen : IsOpen {x | f x < c}) (hint : ∀ x, f x = c → I.IsInteriorPoint x) :
    interior {x | f x ≤ c} = {x | f x < c} :=
  interior_setOfPred_ge_eq_iff.2 ⟨hopen, fun x hxc ↦
    (hreg.isRegularPoint hxc).not_isLocalMax (hint x hxc)⟩

/-- **The closure of a regular strict sublevel.** If `c` is a regular value of `f`, the sublevel
`{f ≤ c}` is closed and the level `f⁻¹(c)` lies in the manifold interior, then the closure of
`{f < c}` is `{f ≤ c}`. -/
theorem IsRegularValue.closure_setOfPred_lt (hreg : IsRegularValue I 𝓘(ℝ) f c)
    (hclosed : IsClosed {x | f x ≤ c}) (hint : ∀ x, f x = c → I.IsInteriorPoint x) :
    closure {x | f x < c} = {x | f x ≤ c} :=
  closure_setOfPred_gt_eq_iff.2 ⟨hclosed, fun x hxc ↦
    (hreg.isRegularPoint hxc).not_isLocalMin (hint x hxc)⟩

/-- **The closure of a regular strict superlevel.** If `c` is a regular value of `f`, the superlevel
`{c ≤ f}` is closed and the level `f⁻¹(c)` lies in the manifold interior, then the closure of
`{c < f}` is `{c ≤ f}`. -/
theorem IsRegularValue.closure_setOfPred_gt (hreg : IsRegularValue I 𝓘(ℝ) f c)
    (hclosed : IsClosed {x | c ≤ f x}) (hint : ∀ x, f x = c → I.IsInteriorPoint x) :
    closure {x | c < f x} = {x | c ≤ f x} :=
  closure_setOfPred_lt_eq_iff.2 ⟨hclosed, fun x hxc ↦
    (hreg.isRegularPoint hxc).not_isLocalMax (hint x hxc)⟩

/-- **The frontier of a regular sublevel is the level.** If `c` is a regular value of `f`,
`{f ≤ c}` is closed, `{f < c}` is open, and the level `f⁻¹(c)` lies in the manifold interior,
then the frontier of `{f ≤ c}` is the level `f⁻¹(c)`. -/
theorem IsRegularValue.frontier_setOfPred_le (hreg : IsRegularValue I 𝓘(ℝ) f c)
    (hclosed : IsClosed {x | f x ≤ c}) (hopen : IsOpen {x | f x < c})
    (hint : ∀ x, f x = c → I.IsInteriorPoint x) :
    frontier {x | f x ≤ c} = {x | f x = c} :=
  frontier_setOfPred_ge_eq_iff.2 ⟨hclosed, hopen, fun x hxc ↦
    (hreg.isRegularPoint hxc).not_isLocalMax (hint x hxc)⟩

/-- Pull back the normed-space path-connectedness neighbourhoods along `extChartAt I x` at an
interior `C¹` regular point `x` of `f`. -/
private theorem exists_isOpen_isPathConnected_inter_setOfPred_le_and_lt {x : M}
    (hxreg : IsRegularPoint I 𝓘(ℝ) f x) (hfx : ContMDiffAt I 𝓘(ℝ) 1 f x)
    (hxI : I.IsInteriorPoint x) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧
      IsPathConnected (U ∩ {y | f y ≤ f x}) ∧ IsPathConnected (U ∩ {y | f y < f x}) := by
  set e := extChartAt I x
  have htgt : e.target ∈ 𝓝 (e x) :=
    nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hxI) ▸ extChartAt_target_mem_nhdsWithin x
  have hsymm : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm (I := I) x
  have hexx : e.symm (e x) = x := extChartAt_to_inv (I := I) x
  have hW : e.target ∩ e.symm ⁻¹' N ∈ 𝓝 (e x) :=
    inter_mem htgt (hsymm.preimage_mem_nhds (hexx.symm ▸ hN))
  have hg1 : ContDiffAt ℝ 1 (f ∘ e.symm) (e x) :=
    hfx.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hxI
  have hg : HasStrictFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) (e x)) (e x) :=
    hg1.hasStrictFDerivAt_fderiv one_ne_zero
  have hD : fderiv ℝ (f ∘ e.symm) (e x) ≠ 0 := by
    rw [ne_eq, ← mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_differentiableAt
      hg.differentiableAt]
    exact isRegularPoint_iff_notMem_criticalPoints.1 hxreg
  obtain ⟨V, hVopen, hpV, hVW, hVle, hVlt⟩ :=
    hg.exists_isOpen_isPathConnected_inter_setOfPred_le_and_lt hD hW
  set U := e.source ∩ e ⁻¹' V
  have hUopen : IsOpen U := isOpen_extChartAt_preimage' x hVopen
  have hcont : ContinuousOn e.symm V :=
    (continuousOn_extChartAt_symm x).mono (hVW.trans inter_subset_left)
  have hfe : (f ∘ e.symm) (e x) = f x := congrArg f hexx
  have himage : ∀ {P : ℝ → Prop},
      e.symm '' (V ∩ {z | P ((f ∘ e.symm) z)}) = U ∩ {y | P (f y)} := fun {P} ↦ by
    ext y
    refine ⟨?_, fun ⟨⟨hys, hyV⟩, hyP⟩ ↦ ⟨e y, ⟨hyV, ?_⟩, e.left_inv hys⟩⟩
    · rintro ⟨z, ⟨hzV, hzP⟩, rfl⟩
      have hzt : z ∈ e.target := (hVW hzV).1
      exact ⟨⟨e.map_target hzt, by simpa only [mem_preimage, e.right_inv hzt] using hzV⟩, hzP⟩
    · simpa only [mem_ofPred_eq, Function.comp_apply, e.left_inv hys] using hyP
  refine ⟨U, hUopen, ⟨mem_extChartAt_source x, hpV⟩, fun y ⟨hys, hyV⟩ ↦ ?_, ?_, ?_⟩
  · simpa only [mem_preimage, e.left_inv hys] using (hVW hyV).2
  · rw [← himage (P := (· ≤ f x))]
    exact (hfe ▸ hVle).image' (hcont.mono inter_subset_left)
  · rw [← himage (P := (· < f x))]
    exact (hfe ▸ hVlt).image' (hcont.mono inter_subset_left)

/-- The strict sublevel `{f < c}` of a preconnected sublevel `{f ≤ c}` at a regular value `c` is
preconnected, provided `f` is `C¹` at each point of the level `f⁻¹(c)` and that level lies in the
manifold interior. -/
theorem IsRegularValue.isPreconnected_setOfPred_lt
    (hreg : IsRegularValue I 𝓘(ℝ) f c)
    (hf : ∀ x, f x = c → ContMDiffAt I 𝓘(ℝ) 1 f x)
    (hint : ∀ x, f x = c → I.IsInteriorPoint x)
    (hD : IsPreconnected {x | f x ≤ c}) :
    IsPreconnected {x | f x < c} := by
  refine hD.of_subset_closure_of_isPreconnected_inter
    (fun _ hx ↦ mem_ofPred.2 (mem_ofPred.1 hx).le) (fun x hx ↦ ?_) ?_
  · rcases lt_or_eq_of_le (mem_ofPred.1 hx) with hlt | hxc
    · exact subset_closure hlt
    · rw [← hxc, mem_closure_setOfPred_gt_iff_not_isLocalMin]
      exact (hreg.isRegularPoint hxc).not_isLocalMin (hint x hxc)
  · rintro x ⟨hxle, hxlt⟩
    have hxc : f x = c := le_antisymm hxle (not_lt.1 hxlt)
    obtain ⟨U, hUopen, hxU, -, -, hUlt⟩ := exists_isOpen_isPathConnected_inter_setOfPred_le_and_lt
      (hreg.isRegularPoint hxc) (hf x hxc) (hint x hxc) univ_mem
    exact ⟨U, hUopen.mem_nhds hxU, (hxc ▸ hUlt).isConnected.isPreconnected⟩

/-- The ambient interior of a preconnected regular sublevel `{f ≤ c}` is preconnected, provided
`{f < c}` is open, `f` is `C¹` at each point of the level `f⁻¹(c)`, and that level lies in the
manifold interior. -/
theorem IsRegularValue.isPreconnected_interior_setOfPred_le
    (hreg : IsRegularValue I 𝓘(ℝ) f c) (hopen : IsOpen {x | f x < c})
    (hf : ∀ x, f x = c → ContMDiffAt I 𝓘(ℝ) 1 f x)
    (hint : ∀ x, f x = c → I.IsInteriorPoint x)
    (hD : IsPreconnected {x | f x ≤ c}) :
    IsPreconnected (interior {x | f x ≤ c}) := by
  rw [hreg.interior_setOfPred_le hopen hint]
  exact hreg.isPreconnected_setOfPred_lt hf hint hD

/-- A regular sublevel `{f ≤ c}` is locally path-connected (hence locally connected) in the
subspace topology, provided `{f < c}` is open, `f` is `C¹` at each point of the level `f⁻¹(c)`,
and that level lies in the manifold interior. -/
theorem IsRegularValue.locallyPathConnectedSpace_setOfPred_le
    (hreg : IsRegularValue I 𝓘(ℝ) f c) (hopen : IsOpen {x | f x < c})
    (hf : ∀ x, f x = c → ContMDiffAt I 𝓘(ℝ) 1 f x)
    (hint : ∀ x, f x = c → I.IsInteriorPoint x) :
    LocallyPathConnectedSpace {x | f x ≤ c} := by
  let _ : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  refine ⟨fun x ↦ Filter.hasBasis_self.2 fun s hs ↦ ?_⟩
  rw [nhds_induced, Filter.mem_comap] at hs
  obtain ⟨N, hN, hNs⟩ := hs
  rcases lt_or_eq_of_le (mem_ofPred.1 x.property) with hlt | hxc
  · obtain ⟨U, ⟨hUN, hUpc⟩, hUsub⟩ := (path_connected_basis (x : M)).mem_iff.1
      (inter_mem hN (hopen.mem_nhds hlt))
    dsimp only [id_eq] at hUsub
    refine ⟨Subtype.val ⁻¹' U, continuous_subtypeVal.continuousAt.preimage_mem_nhds hUN, ?_,
      (preimage_mono (hUsub.trans inter_subset_left)).trans hNs⟩
    rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_val,
      inter_eq_right.2 fun _ hy ↦ mem_ofPred.2 (mem_ofPred.1 (hUsub hy).2).le]
    exact hUpc
  · obtain ⟨U, hUopen, hxU, hUN, hUle, -⟩ := exists_isOpen_isPathConnected_inter_setOfPred_le_and_lt
      (hreg.isRegularPoint hxc) (hf x hxc) (hint x hxc) hN
    refine ⟨Subtype.val ⁻¹' U, (hUopen.preimage continuous_subtypeVal).mem_nhds hxU, ?_,
      (preimage_mono hUN).trans hNs⟩
    rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_val, inter_comm]
    exact hxc ▸ hUle

end Topology

end TauCeti
