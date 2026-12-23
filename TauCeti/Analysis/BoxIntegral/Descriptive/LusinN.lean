/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Descriptive.RestrictedVariation
public import TauCeti.MeasureTheory.Function.LusinN.Basic
import TauCeti.MeasureTheory.Function.Jacobian.ImageBound
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Topology.ConnectedComponents

/-!
# ACG* functions are VBG* and have Lusin's property (N)

A function that is `AC*` on a set `E` is `VB*` on each piece of `E` of small diameter, so it is
`VBG*` on `E`, and it has Lusin's property (N) on `E`: a null subset `Z` of `E` lies in an open
set of small measure, and on each connected component `C` of that open set the oscillation
of `F` over `E ∩ C` is controlled by the `AC*` condition. Both properties pass to countable unions,
so an `ACG*` function is `VBG*` and has property (N). With the image estimate this gives the
uniqueness theorem: an `ACG*` function on `[a, b]` with derivative `0` almost everywhere is
constant.

None of these results needs `F` to be continuous outside `E`, nor `E` to be bounded or closed.
They are the forward half of B. S. Thomson, *Real Functions*, LNM 1170, Springer 1985,
Theorem (45.3), p. 106, characterization (ii) (`ACG*` is `VBG*` together with property (N)), which
Thomson attributes to S. Saks, *Theory of the Integral*, Chapter VII.

## Main results

* `TauCeti.AbsContStarOn.isVBGStarOn`, `TauCeti.IsACGStarOn.isVBGStarOn`: `AC*` and `ACG*`
  functions are `VBG*`;
* `TauCeti.AbsContStarOn.exists_sum_ediam_image_inter_le`: the `AC*` condition for the
  oscillations of `F` over the parts of `E` in disjoint order-connected sets of small total
  measure;
* `TauCeti.AbsContStarOn.hasLusinN`, `TauCeti.IsACGStarOn.hasLusinN`: `AC*` and `ACG*` functions
  have Lusin's property (N);
* `TauCeti.IsACGStarOn.eq_of_ae_hasDerivAt_zero`: an `ACG*` function on `[a, b]` with derivative
  `0` at almost every point of `[a, b]` is constant on `[a, b]`.
-/

public section

namespace TauCeti

open Set MeasureTheory
open scoped ENNReal

variable {F : ℝ → ℝ} {a b : ℝ} {E : Set ℝ}

/-- **`AC*` gives `VBG*`.** A function `AC*` on `E` is `VBG*` on `E`. -/
theorem AbsContStarOn.isVBGStarOn (h : AbsContStarOn F E) : IsVBGStarOn F E := by
  obtain ⟨δ, hδ, h'⟩ := h 1 one_pos
  -- on the part of `E` in each cell `[k η, (k + 1) η)`, `η = δ / 2`, the variation is at most `1`
  have hη : 0 < δ / 2 := half_pos hδ
  refine ⟨fun n ↦ E ∩ {x | ⌊x / (δ / 2)⌋ = Equiv.intEquivNat.symm n}, ?_, fun n ↦ ?_⟩
  · ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx,
      fun hx ↦ ⟨Equiv.intEquivNat ⌊x / (δ / 2)⌋, hx, (Equiv.symm_apply_apply _ _).symm⟩⟩
  set k : ℤ := Equiv.intEquivNat.symm n
  have hmem : ∀ x ∈ E ∩ {x | ⌊x / (δ / 2)⌋ = k}, k * (δ / 2) ≤ x ∧ x ≤ (k + 1) * (δ / 2) := by
    rintro x ⟨-, hx⟩
    obtain ⟨h₁, h₂⟩ := Int.floor_eq_iff.1 hx
    rw [le_div_iff₀ hη] at h₁
    rw [div_lt_iff₀ hη] at h₂
    exact ⟨h₁, h₂.le⟩
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (eVariationStarOn_le_iff.2 fun p hp ↦ (h' p (hp.mono inter_subset_left) ?_).le)
  refine (sum_sub_le_of_pairwiseDisjoint_Ioo (u := k * (δ / 2)) (v := (k + 1) * (δ / 2))
    (by linarith) (fun i hi ↦ ?_) hp.2).trans_lt (by linarith)
  obtain ⟨h₁, h₂, h₃⟩ := hp.1 i (Finset.mem_range.1 hi)
  exact ⟨(hmem _ h₁).1, h₃, (hmem _ h₂).2⟩

/-- **`ACG*` gives `VBG*`.** -/
theorem IsACGStarOn.isVBGStarOn (h : IsACGStarOn F E) : IsVBGStarOn F E := by
  obtain ⟨-, S, hS, hS'⟩ := h
  rw [← hS]
  exact IsVBGStarOn.iUnion fun n ↦ (hS' n).isVBGStarOn

/-- **The `AC*` condition on order-connected sets.** If `F` is `AC*` on `E`, then for every
`ε > 0` there is `δ > 0` such that for finitely many pairwise disjoint order-connected sets `Uᵢ`
of total measure `< δ`, the oscillations of `F` over the sets `E ∩ Uᵢ` sum to at most `ε`. -/
theorem AbsContStarOn.exists_sum_ediam_image_inter_le {ι : Type*} (h : AbsContStarOn F E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (s : Finset ι) (U : ι → Set ℝ), (∀ i ∈ s, (U i).OrdConnected) →
      (s : Set ι).PairwiseDisjoint U → ∑ i ∈ s, volume (U i) < ENNReal.ofReal δ →
        ∑ i ∈ s, Metric.ediam (F '' (E ∩ U i)) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h'⟩ := h.exists_sum_ediam_lt (ι := ι) hε
  refine ⟨δ, hδ, fun s U hU hdisj hvol ↦ ?_⟩
  classical
  -- `P i q`: the pair `q` is an ordered pair of points of `E ∩ U i`
  let P : ι → ℝ × ℝ → Prop := fun i q ↦ q.1 ∈ E ∩ U i ∧ q.2 ∈ E ∩ U i ∧ q.1 ≤ q.2
  let g : ι → ℝ × ℝ → ℝ≥0∞ := fun i q ↦ ⨆ _ : P i q, Metric.ediam (F '' Icc q.1 q.2)
  have hle (i : ι) : Metric.ediam (F '' (E ∩ U i)) ≤ ⨆ φ : ι → ℝ × ℝ, g i (φ i) := by
    refine Metric.ediam_image_le_iff.2 fun x hx y hy ↦ ?_
    wlog hxy : x ≤ y generalizing x y
    · rw [edist_comm]
      exact this y hy x hx (le_of_not_ge hxy)
    exact (Metric.edist_le_ediam_of_mem (mem_image_of_mem F (left_mem_Icc.2 hxy))
      (mem_image_of_mem F (right_mem_Icc.2 hxy))).trans
      (le_iSup_of_le (fun _ ↦ (x, y)) (le_iSup_of_le (⟨hx, hy, hxy⟩ : P i (x, y)) le_rfl))
  refine (Finset.sum_le_sum fun i _ ↦ hle i).trans ?_
  -- the choices of pairs are directed: take the better of two choices at every index
  have hdir (φ ψ : ι → ℝ × ℝ) :
      ∃ k : ι → ℝ × ℝ, ∀ i, g i (φ i) ≤ g i (k i) ∧ g i (ψ i) ≤ g i (k i) := by
    refine ⟨fun i ↦ if g i (φ i) ≤ g i (ψ i) then ψ i else φ i, fun i ↦ ?_⟩
    beta_reduce
    split_ifs with hi
    exacts [⟨hi, le_rfl⟩, ⟨le_rfl, (not_le.1 hi).le⟩]
  rw [ENNReal.finsetSum_iSup (f := fun i (φ : ι → ℝ × ℝ) ↦ g i (φ i)) hdir]
  refine iSup_le fun φ ↦ ?_
  have hsub {i : ι} (his : i ∈ s) (hi : P i (φ i)) : Icc (φ i).1 (φ i).2 ⊆ U i :=
    (hU i his).out hi.1.2 hi.2.1.2
  have hsum : ∑ i ∈ s, g i (φ i) =
      ∑ i ∈ s with P i (φ i), Metric.ediam (F '' Icc (φ i).1 (φ i).2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    exacts [iSup_pos hi, iSup_neg hi]
  rw [hsum]
  refine (h' _ φ (fun i hi ↦ ?_) (fun i hi j hj hij ↦ ?_) ?_).le
  · have hP := (Finset.mem_filter.1 hi).2
    exact ⟨hP.1.1, hP.2.1.1, hP.2.2⟩
  · obtain ⟨his, hPi⟩ := Finset.mem_filter.1 hi
    obtain ⟨hjs, hPj⟩ := Finset.mem_filter.1 hj
    exact (hdisj his hjs hij).mono (Ioo_subset_Icc_self.trans (hsub his hPi))
      (Ioo_subset_Icc_self.trans (hsub hjs hPj))
  rw [← ENNReal.ofReal_lt_ofReal_iff hδ, ENNReal.ofReal_sum_of_nonneg fun i hi ↦
    sub_nonneg.2 (Finset.mem_filter.1 hi).2.2.2]
  refine lt_of_le_of_lt ?_ hvol
  calc ∑ i ∈ s with P i (φ i), ENNReal.ofReal ((φ i).2 - (φ i).1)
      = ∑ i ∈ s with P i (φ i), volume (Icc (φ i).1 (φ i).2) := by simp only [Real.volume_Icc]
    _ ≤ ∑ i ∈ s with P i (φ i), volume (U i) := Finset.sum_le_sum fun i hi ↦
        measure_mono (hsub (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2)
    _ ≤ ∑ i ∈ s, volume (U i) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ s)

/-- **`AC*` gives property (N).** A function `AC*` on `E` maps null subsets of `E` to null
sets. -/
theorem AbsContStarOn.hasLusinN (h : AbsContStarOn F E) : HasLusinN F E := by
  refine hasLusinN_def.2 fun Z hZE hZ ↦ ?_
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  obtain ⟨δ, hδ, h'⟩ := h.exists_sum_ediam_image_inter_le (ι := Set ℝ) (NNReal.coe_pos.2 hε)
  obtain ⟨G, hZG, hG, hGδ⟩ :=
    Z.exists_isOpen_lt_of_lt (ENNReal.ofReal δ) (by rwa [hZ, ENNReal.ofReal_pos])
  -- the connected components of `G`, countably many, through the points of `Z`
  have := hG.countable_connectedComponents
  have hcover : F '' Z ⊆ ⋃ c : ConnectedComponents G, F '' (E ∩ c.carrierIn) := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_iUnion.2 ⟨ConnectedComponents.mk ⟨x, hZG hx⟩, mem_image_of_mem F ⟨hZE hx, ?_⟩⟩
    rw [ConnectedComponents.carrierIn_mk]
    exact mem_connectedComponentIn (hZG hx)
  refine (measure_mono hcover).trans ((measure_iUnion_le _).trans
    (CompleteLattice.summable.tsum_le_of_sum_le fun s ↦ ?_))
  -- the carriers of the components in `s`, as a finite family of disjoint intervals
  set t := s.map ⟨ConnectedComponents.carrierIn, ConnectedComponents.carrierIn_injective⟩
  have hord : ∀ C ∈ t, C.OrdConnected := fun C hC ↦ by
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hC
    exact (ConnectedComponents.isPreconnected_carrierIn c).ordConnected
  have hdisj : (t : Set (Set ℝ)).PairwiseDisjoint id := by
    intro C hC D hD hCD
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hC
    obtain ⟨d, -, rfl⟩ := Finset.mem_map.1 hD
    exact ConnectedComponents.pairwise_disjoint_carrierIn fun h ↦ hCD (congrArg _ h)
  have hvol : ∑ C ∈ t, volume C < ENNReal.ofReal δ := by
    have hU : ∑ C ∈ t, volume C = volume (⋃ C ∈ t, C) :=
      (measure_biUnion_finset hdisj fun C hC ↦ (hord C hC).measurableSet).symm
    rw [hU]
    refine lt_of_le_of_lt (measure_mono (iUnion₂_subset fun C hC ↦ ?_)) hGδ
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hC
    exact ConnectedComponents.carrierIn_subset c
  calc ∑ c ∈ s, volume (F '' (E ∩ c.carrierIn)) ≤ ∑ C ∈ t, Metric.ediam (F '' (E ∩ C)) := by
        rw [Finset.sum_map]
        exact Finset.sum_le_sum fun C _ ↦ Real.volume_le_diam _
    _ ≤ ENNReal.ofReal ε := h' t id hord hdisj hvol
    _ = ε := ENNReal.ofReal_coe_nnreal

/-- **`ACG*` gives property (N).** -/
theorem IsACGStarOn.hasLusinN (h : IsACGStarOn F E) : HasLusinN F E := by
  obtain ⟨-, S, hS, hS'⟩ := h
  rw [← hS]
  exact HasLusinN.iUnion fun n ↦ (hS' n).hasLusinN

/-- **Uniqueness for `ACG*` functions.** An `ACG*` function on `[a, b]` whose derivative vanishes
at almost every point of `[a, b]` is constant on `[a, b]`. -/
theorem IsACGStarOn.eq_of_ae_hasDerivAt_zero (h : IsACGStarOn F (Icc a b))
    (h0 : ∀ᵐ x, x ∈ Icc a b → HasDerivAt F 0 x) : ∀ x ∈ Icc a b, F x = F a :=
  h.hasLusinN.eq_of_ae_hasDerivAt_zero h.1 h0

end TauCeti
