/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cerf.Basic
public import TauCeti.Geometry.Manifold.Morse.Hessian
-- Private: used only inside proofs.
import TauCeti.Analysis.Calculus.Morse.Cerf.Fold
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Birth–death points of a family on a manifold are folds

Let `f t : M → ℝ` be a one-parameter family of functions on a boundaryless finite-dimensional
manifold, jointly `C³`, and let `x` be a degenerate critical point of `f t` at which the family has
only birth–death degeneracies (`TauCeti.HasManifoldBirthDeathCriticalPointsOn`): the family is
transverse there, and the third derivative does not vanish along the kernel of the Hessian. This
file proves that a pair of critical points of **adjacent Morse indices** is born or dies at `x`,
as in Cerf's local model `y³ / 3 - s y`
(`TauCeti.HasManifoldBirthDeathCriticalPointsOn.exists_mem_nhds_criticalPoints_inter_eq_pair`):
inside any neighbourhood of `x` there is a neighbourhood `U` of `x` such that

* `x` is the only critical point of `f t` in `U`;
* on one side of `t`, for parameters `s` close to `t`, the function `f s` has no critical point in
  `U`;
* on the other side, the critical points of `f s` in `U` are two nondegenerate critical points, of
  Morse indices `k + 1` and `k`, where `k` is the Morse index of `f t` at `x`.

A birth occurs when the pair exists for `s > t` and a death when it exists for `s < t`. Which one
occurs is decided by the sign of `D³(f t)_x (v, v, v) · ∂ₜ (d(f t)_x) v` for a kernel vector `v` of
the Hessian, read in a chart. The adjacent indices are what the cancellation of the two critical
points against each other in the Morse complex, at a birth or a death in a generic one-parameter
family, requires.

The statement is read off its Euclidean counterparts
`TauCeti.exists_mem_nhds_setOf_fderiv_eq_zero_eq_pair_of_mul_neg` and
`TauCeti.exists_mem_nhds_setOf_fderiv_eq_zero_eq_pair_of_mul_pos` in the preferred chart at `x`.
Since those give the neighbourhood inside any prescribed neighbourhood of the image of `x`, it can
be taken inside the target of the chart, where criticality, nondegeneracy and the Morse index of
the critical points of `f s` may all be read in the chart
(`TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero`,
`TauCeti.isManifoldNondegenerateCriticalPoint_symm_of_mem_maximalAtlas` and
`TauCeti.manifoldMorseIndex_symm_eq_morseIndex_of_mem_maximalAtlas`).

## Main results

* `TauCeti.HasManifoldBirthDeathCriticalPointsOn.exists_mem_nhds_criticalPoints_inter_eq_pair`:
  at a degenerate critical point of a family with only birth–death degeneracies, a pair of
  critical points of adjacent Morse indices is born or dies.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (generic one-parameter families and bifurcations).
-/

public section

open Function Module Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 3 M] {f : ℝ → M → ℝ} {t : ℝ} {x : M}

omit [FiniteDimensional ℝ E] in
/-- **Critical points over a part of the chart target.** If `U'` lies in the target of the extended
chart `φ` at `x`, and the critical points in `U'` of the coordinate expression of `f s` form the
set `S`, then the critical points of `f s` in `φ⁻¹ U'` are the points `φ⁻¹ z` with `z ∈ S`. -/
private theorem criticalPoints_inter_eq_image_symm {s : ℝ} {U' S : Set E}
    (hU' : U' ⊆ (extChartAt I x).target)
    (hS : {y ∈ U' | fderiv ℝ (fun y' ↦ f s ((extChartAt I x).symm y')) y = 0} = S) :
    criticalPoints I (f s) ∩ ((extChartAt I x).source ∩ extChartAt I x ⁻¹' U') =
      (extChartAt I x).symm '' S := by
  set φ := extChartAt I x
  have he : chartAt H x ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (m := 1) (by norm_num)
      (IsManifold.chart_mem_maximalAtlas (n := 3) x)
  -- On the source of the chart, critical points of `f s` are read in the chart.
  have hcrit {y : M} (hy : y ∈ φ.source) :
      y ∈ criticalPoints I (f s) ↔ fderiv ℝ (fun y' ↦ f s (φ.symm y')) (φ y) = 0 :=
    mem_criticalPoints.trans (mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero he
      (by rwa [← extChartAt_source (I := I)]))
  ext y
  refine ⟨fun ⟨hc, hys, hyU⟩ ↦ ⟨φ y, hS ▸ ⟨hyU, (hcrit hys).1 hc⟩, φ.left_inv hys⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  obtain ⟨hzU, hz0⟩ := hS.symm ▸ hz
  have hzs : φ.symm z ∈ φ.source := φ.map_target (hU' hzU)
  rw [← φ.right_inv (hU' hzU)] at hz0
  exact ⟨(hcrit hzs).2 hz0, hzs, by rwa [mem_preimage, φ.right_inv (hU' hzU)]⟩

omit [FiniteDimensional ℝ E] in
/-- **Transferring a fold from the preferred chart.** Let `l₁` and `l₂` be filters on the
parameter line, and suppose that the family read in the extended chart `φ` at `x` has, inside every
neighbourhood of `φ x`, a neighbourhood `U` of `φ x` in which `φ x` is the only critical point of
its member at `t`, in which its members have no critical point eventually along `l₁`, and in which
eventually along `l₂` their critical points are two nondegenerate critical points of Morse indices
`k + 1` and `k`, with `k` the Morse index at `φ x`. Then the same holds for `f` near `x`, inside
any neighbourhood `V` of `x`. -/
private theorem exists_mem_nhds_criticalPoints_inter_eq_pair_of_extChartAt {l₁ l₂ : Filter ℝ}
    (hE : ∀ W ∈ 𝓝 (extChartAt I x x), ∃ U ∈ 𝓝 (extChartAt I x x), U ⊆ W ∧
      {y ∈ U | fderiv ℝ (fun y' ↦ f t ((extChartAt I x).symm y')) y = 0} = {extChartAt I x x} ∧
      (∀ᶠ s in l₁, ∀ y ∈ U, fderiv ℝ (fun y' ↦ f s ((extChartAt I x).symm y')) y ≠ 0) ∧
      ∀ᶠ s in l₂, ∃ y₁ y₂,
        {y ∈ U | fderiv ℝ (fun y' ↦ f s ((extChartAt I x).symm y')) y = 0} = {y₁, y₂} ∧
        IsNondegenerateCriticalPoint (fun y' ↦ f s ((extChartAt I x).symm y')) y₁ ∧
        IsNondegenerateCriticalPoint (fun y' ↦ f s ((extChartAt I x).symm y')) y₂ ∧
        morseIndex (fun y' ↦ f s ((extChartAt I x).symm y')) y₁ =
          morseIndex (fun y' ↦ f t ((extChartAt I x).symm y')) (extChartAt I x x) + 1 ∧
        morseIndex (fun y' ↦ f s ((extChartAt I x).symm y')) y₂ =
          morseIndex (fun y' ↦ f t ((extChartAt I x).symm y')) (extChartAt I x x))
    {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, U ⊆ V ∧ criticalPoints I (f t) ∩ U = {x} ∧
      (∀ᶠ s in l₁, criticalPoints I (f s) ∩ U = ∅) ∧
      ∀ᶠ s in l₂, ∃ y₁ y₂, criticalPoints I (f s) ∩ U = {y₁, y₂} ∧
        IsManifoldNondegenerateCriticalPoint I (f s) y₁ ∧
        IsManifoldNondegenerateCriticalPoint I (f s) y₂ ∧
        manifoldMorseIndex I (f s) y₁ = manifoldMorseIndex I (f t) x + 1 ∧
        manifoldMorseIndex I (f s) y₂ = manifoldMorseIndex I (f t) x := by
  set φ := extChartAt I x
  have he : chartAt H x ∈ IsManifold.maximalAtlas I 2 M :=
    IsManifold.maximalAtlas_subset_of_le (m := 2) (by norm_num)
      (IsManifold.chart_mem_maximalAtlas (n := 3) x)
  -- Work inside the target of the chart, over `V`.
  have hW : φ.target ∩ φ.symm ⁻¹' V ∈ 𝓝 (φ x) :=
    inter_mem (extChartAt_target_mem_nhds x) ((continuousAt_extChartAt_symm x).preimage_mem_nhds
      (by rwa [extChartAt_to_inv]))
  obtain ⟨U', hU', hU'W, h₀, h₁, h₂⟩ := hE _ hW
  have hU'T : U' ⊆ φ.target := fun z hz ↦ (hU'W hz).1
  refine ⟨φ.source ∩ φ ⁻¹' U', inter_mem (extChartAt_source_mem_nhds x)
    ((continuousAt_extChartAt x).preimage_mem_nhds hU'), fun y ⟨hys, hyU⟩ ↦ ?_, ?_, ?_, ?_⟩
  · have hyV := (hU'W hyU).2
    rwa [mem_preimage, φ.left_inv hys] at hyV
  · rw [criticalPoints_inter_eq_image_symm hU'T h₀, image_singleton, extChartAt_to_inv]
  · filter_upwards [h₁] with s hs
    rw [criticalPoints_inter_eq_image_symm hU'T (S := ∅)
      (eq_empty_of_forall_notMem fun y ⟨hyU, hy0⟩ ↦ hs y hyU hy0), image_empty]
  · filter_upwards [h₂] with s ⟨z₁, z₂, hset, hnd₁, hnd₂, hi₁, hi₂⟩
    -- The two critical points in the chart lie in its target, and pull back to `M`.
    have hz₁ : z₁ ∈ φ.target := hU'T (hset.symm.subset (mem_insert z₁ {z₂})).1
    have hz₂ : z₂ ∈ φ.target := hU'T (hset.symm.subset (mem_insert_of_mem z₁ rfl)).1
    refine ⟨φ.symm z₁, φ.symm z₂, by rw [criticalPoints_inter_eq_image_symm hU'T hset,
        image_pair],
      isManifoldNondegenerateCriticalPoint_symm_of_mem_maximalAtlas he hz₁ hnd₁,
      isManifoldNondegenerateCriticalPoint_symm_of_mem_maximalAtlas he hz₂ hnd₂,
      (manifoldMorseIndex_symm_eq_morseIndex_of_mem_maximalAtlas he hz₁ hnd₁).trans
        (hi₁.trans (by rw [manifoldMorseIndex_def, comp_def])),
      (manifoldMorseIndex_symm_eq_morseIndex_of_mem_maximalAtlas he hz₂ hnd₂).trans
        (hi₂.trans (by rw [manifoldMorseIndex_def, comp_def]))⟩

namespace HasManifoldBirthDeathCriticalPointsOn

/-- **A pair of critical points of adjacent indices is born or dies at a birth–death point.** Let
`f t` be a family of functions on a boundaryless finite-dimensional manifold, jointly `C³` at
`(t, x)`, where `x` is a degenerate critical point of `f t` at which the family has only
birth–death degeneracies, and let `k` be the Morse index of `f t` at `x`. Then inside any
neighbourhood `V` of `x` there is a neighbourhood `U` of `x` in which `x` is the only critical
point of `f t`, and

* either `f s` has no critical point in `U` for `s < t` close to `t`, while for `s > t` close to
  `t` its critical points in `U` are two nondegenerate critical points, of Morse indices `k + 1`
  and `k` (a birth);
* or the same holds with the two sides of `t` exchanged (a death). -/
theorem exists_mem_nhds_criticalPoints_inter_eq_pair
    (h : HasManifoldBirthDeathCriticalPointsOn I f {(t, x)})
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) (t, x))
    (hc : x ∈ criticalPoints I (f t)) (hx : ¬ IsManifoldNondegenerateCriticalPoint I (f t) x)
    {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, U ⊆ V ∧ criticalPoints I (f t) ∩ U = {x} ∧
      (((∀ᶠ s in 𝓝[<] t, criticalPoints I (f s) ∩ U = ∅) ∧
        ∀ᶠ s in 𝓝[>] t, ∃ y₁ y₂, criticalPoints I (f s) ∩ U = {y₁, y₂} ∧
          IsManifoldNondegenerateCriticalPoint I (f s) y₁ ∧
          IsManifoldNondegenerateCriticalPoint I (f s) y₂ ∧
          manifoldMorseIndex I (f s) y₁ = manifoldMorseIndex I (f t) x + 1 ∧
          manifoldMorseIndex I (f s) y₂ = manifoldMorseIndex I (f t) x) ∨
      ((∀ᶠ s in 𝓝[>] t, criticalPoints I (f s) ∩ U = ∅) ∧
        ∀ᶠ s in 𝓝[<] t, ∃ y₁ y₂, criticalPoints I (f s) ∩ U = {y₁, y₂} ∧
          IsManifoldNondegenerateCriticalPoint I (f s) y₁ ∧
          IsManifoldNondegenerateCriticalPoint I (f s) y₂ ∧
          manifoldMorseIndex I (f s) y₁ = manifoldMorseIndex I (f t) x + 1 ∧
          manifoldMorseIndex I (f s) y₂ = manifoldMorseIndex I (f t) x)) := by
  set φ := extChartAt I x
  -- The family read in the preferred chart at `x` is jointly `C³` and has a birth–death point at
  -- `(t, φ x)`.
  have hg : ContDiffAt ℝ 3 (uncurry fun s y ↦ f s (φ.symm y)) (t, φ x) :=
    hf.contDiffAt_comp_prodMap_extend_symm (IsManifold.chart_mem_maximalAtlas (n := 3) x)
      (mem_chart_source H x)
  have hg₂ : ContDiffAt ℝ 2 (uncurry fun s y ↦ f s (φ.symm y)) (t, φ x) := hg.of_le (by norm_num)
  have hc' : fderiv ℝ (fun y ↦ f t (φ.symm y)) (φ x) = 0 := by
    simpa only [comp_def] using mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero.1 hc
  obtain ⟨hs, h3⟩ := hasBirthDeathCriticalPointsOn_iff.1
    (hasManifoldBirthDeathCriticalPointsOn_singleton_iff.1 h) (mem_singleton _) hc'
  -- Since `x` is degenerate, the Hessian in the chart has a nonzero kernel vector `v`.
  obtain ⟨v, hv, hv0⟩ : ∃ v, fderiv ℝ (fderiv ℝ (fun y ↦ f t (φ.symm y))) (φ x) v = 0 ∧ v ≠ 0 := by
    by_contra! hinj
    refine hx ((isManifoldNondegenerateCriticalPoint_iff I).2 ⟨?_, by simpa only [comp_def]
      using hc', ?_⟩)
    · exact (hg₂.comp (φ x) (contDiffAt_const.prodMk contDiffAt_id) :)
    · exact (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
        (by simp [ContinuousLinearMap.dual_finrank_eq])).2
        ((injective_iff_map_eq_zero _).2 hinj)
  -- The product deciding between a birth and a death is nonzero.
  have hκ : fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ f t (φ.symm y)))) (φ x) v v v ≠ 0 :=
    fun h0 ↦ hv0 (h3 v hv h0)
  have ha : deriv (fun s ↦ fderiv ℝ (fun y ↦ f s (φ.symm y)) (φ x)) t v ≠ 0 :=
    fun h0 ↦ hv0 ((surjective_fderiv_fderiv_iff hg₂).1 hs v hv h0)
  rcases (mul_ne_zero hκ ha).lt_or_gt with hneg | hpos
  · obtain ⟨U, hU, hUV, h₀, h₁, h₂⟩ := exists_mem_nhds_criticalPoints_inter_eq_pair_of_extChartAt
      (f := f) (t := t) (l₁ := 𝓝[<] t) (l₂ := 𝓝[>] t)
      (fun W hW ↦ exists_mem_nhds_setOf_fderiv_eq_zero_eq_pair_of_mul_neg hg hs hc' hv hneg hW) hV
    exact ⟨U, hU, hUV, h₀, Or.inl ⟨h₁, h₂⟩⟩
  · obtain ⟨U, hU, hUV, h₀, h₁, h₂⟩ := exists_mem_nhds_criticalPoints_inter_eq_pair_of_extChartAt
      (f := f) (t := t) (l₁ := 𝓝[>] t) (l₂ := 𝓝[<] t)
      (fun W hW ↦ exists_mem_nhds_setOf_fderiv_eq_zero_eq_pair_of_mul_pos hg hs hc' hv hpos hW) hV
    exact ⟨U, hU, hUV, h₀, Or.inr ⟨h₁, h₂⟩⟩

end HasManifoldBirthDeathCriticalPointsOn

end TauCeti
