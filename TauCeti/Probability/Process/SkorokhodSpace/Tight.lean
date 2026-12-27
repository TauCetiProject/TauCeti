/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Probability.Process.SkorokhodSpace.MaxJump
public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.MeasureTheory.OuterMeasure.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Compact
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Probability.Process.SkorokhodSpace.Modulus
import TauCeti.Topology.Algebra.Order.Group
import TauCeti.Topology.UniformSpace.Cauchy

/-!
# Tightness in the Skorokhod space

A set of laws of càdlàg paths on the half-line is tight for the J1 topology if and only if it
satisfies two conditions, uniformly over the laws:

* *compact containment*: for every horizon `T`, up to small probability, the values of the path on
  `[0, T]` stay in a compact set;
* *control of the modulus*: for every horizon `T > 0`, up to small probability, the càdlàg modulus
  `w'(x, δ, T)` (`TauCeti.cadlagModulus`) is small if `δ` is.

If the space of values is complete, compact containment may be replaced by tightness of the laws of
the values `x t` at each time `t` of a dense set. If the closed balls are compact, compact
containment may be replaced by tightness of the laws of the initial value `x 0` and of the largest
jump on each interval `[0, T]` (`TauCeti.Cadlag.maxJump`): a path with small modulus moves little
between two cuts of a partition with a bounded number of intervals, so that only the jumps at the
cuts can be large.

The first characterization is the probabilistic form of the description of relatively compact sets
of paths, `TauCeti.Cadlag.isCompact_closure_iff`. It holds for arbitrary sets of measures and for
every pseudo-emetric space of values: neither completeness nor separability is needed.

In the second one, completeness cannot be dropped. In the space `(0, ∞)`, the point masses at the
paths `t ↦ max |t - 1| (1 / n)`, `n ≥ 1`, have tight laws at each time `t ≠ 1`, and these paths have
uniformly small modulus since they are `1`-Lipschitz, but their values at time `1` leave every
compact set. In the third one, compactness of the closed balls cannot be replaced by completeness.

## Main declarations

* `TauCeti.Cadlag.isTightMeasureSet_iff`: tightness is compact containment together with control of
  the modulus.
* `MeasureTheory.IsTightMeasureSet.cadlag_map_eval`: under tight laws of paths, the laws of the
  values at each time are tight.
* `MeasureTheory.IsTightMeasureSet.cadlag_map_maxJump`: under tight laws of paths, the laws of the
  largest jump on `[0, T]` are tight, for each `T`.
* `TauCeti.Cadlag.isTightMeasureSet_range_dirac_const_iff`: point masses at constant paths are tight
  if and only if the constants lie in one compact set.
* `Dense.cadlag_isTightMeasureSet_iff_map_eval_and_cadlagModulus`: for complete spaces of values,
  tightness is tightness at the times of a dense set together with control of the modulus.
* `Dense.cadlag_isTightMeasureSet_range_map_iff`: the same for the laws of a family of random paths
  under finite measures, where the modulus has to be controlled for all but finitely many of them.
* `TauCeti.Cadlag.isTightMeasureSet_iff_map_eval_zero_and_maxJump_and_cadlagModulus`: for spaces of
  values with compact closed balls, tightness is tightness of the initial value and of the largest
  jumps together with control of the modulus.
* `TauCeti.Cadlag.isTightMeasureSet_range_map_iff_map_eval_zero_and_maxJump_and_cadlagModulus`: the
  same for the laws of a family of random paths under finite measures.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Theorem 7.2, p. 128, and Remark 7.3, p. 129.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  Theorem 16.8 and its Corollary, p. 175, for real-valued paths.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*} [PseudoEMetricSpace E] {S : Set (Measure (Cadlag E))}

/-- Compact containment and control of the modulus give tightness. -/
private theorem isTightMeasureSet_of_compactContainment_of_cadlagModulus
    (hval : ∀ T : ℝ≥0, ∀ η : ℝ≥0∞, 0 < η → ∃ K : Set E, IsCompact K ∧
      ∀ P ∈ S, P {x | ∃ t ≤ T, x t ∉ K} ≤ η)
    (hmod : ∀ T : ℝ≥0, 0 < T → ∀ ε η : ℝ≥0∞, 0 < ε → 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ P ∈ S, P {x | ε ≤ cadlagModulus x δ T} ≤ η) :
    IsTightMeasureSet S := by
  -- The events to remove are indexed by the two conditions and the horizons `n`, resp. `n + 1`.
  refine isTightMeasureSet_of_forall_exists_isCompact_closure (ι := ℕ ⊕ ℕ) fun η' hη' ↦ ?_
  choose K hK hKS using fun n : ℕ ↦ hval n (η' (.inl n)) (hη' _)
  choose δ hδ hδS using fun n : ℕ ↦
    hmod (n + 1) (by positivity) (n : ℝ≥0∞)⁻¹ (η' (.inr n)) (by simp) (hη' _)
  let B : ℕ ⊕ ℕ → Set (Cadlag E) := Sum.elim (fun n ↦ {x | ∃ t ≤ (n : ℝ≥0), x t ∉ K n})
    fun n ↦ {x | (n : ℝ≥0∞)⁻¹ ≤ cadlagModulus x (δ n) (n + 1)}
  have hBK {x : Cadlag E} (hx : x ∈ (⋃ i, B i)ᶜ) (n : ℕ) {t : ℝ≥0} (ht : t ≤ n) : x t ∈ K n := by
    by_contra hxt
    exact hx (mem_iUnion.2 ⟨.inl n, t, ht, hxt⟩)
  have hBδ {x : Cadlag E} (hx : x ∈ (⋃ i, B i)ᶜ) (n : ℕ) :
      cadlagModulus x (δ n) (n + 1) < (n : ℝ≥0∞)⁻¹ :=
    not_le.1 fun hle ↦ hx (mem_iUnion.2 ⟨.inr n, hle⟩)
  refine ⟨B, fun P hP ↦ Sum.rec (hKS · P hP) (hδS · P hP),
    isCompact_closure_iff.2 ⟨fun T ↦ ?_, fun T hT ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge T
    refine (hK n).closure_of_subset (iUnion₂_subset fun x hx ↦ ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact hBK hx n (ht.trans hn)
  · refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    obtain ⟨n, hnε, hnT⟩ := ((ENNReal.tendsto_inv_nat_nhds_zero.eventually_le_const hε).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop T)).exists
    have hTn : T ≤ n + 1 := hnT.trans le_self_add
    filter_upwards [Ioc_mem_nhdsGT (hδ n)] with r hr
    exact iSup₂_le fun x hx ↦ calc
      cadlagModulus x r T ≤ cadlagModulus x (δ n) T := monotone_cadlagModulus x T hr.2
      _ ≤ cadlagModulus x (δ n) (n + 1) :=
        monotoneOn_cadlagModulus x (δ n) hT (hT.trans_le hTn) hTn
      _ ≤ ε := (hBδ hx n).le.trans hnε

/-- **Tightness in the Skorokhod space** (Ethier and Kurtz, Theorem 7.2, p. 128, and Remark 7.3,
p. 129). A set `S` of measures on the space of càdlàg paths is tight for the J1 topology iff

* for every `T` and `η > 0` there is a compact set `K` such that, for every `P ∈ S`, the paths that
  leave `K` during `[0, T]` have measure at most `η`; and
* for every `T > 0` and `ε, η > 0` there is `δ > 0` such that, for every `P ∈ S`, the paths with
  `w'(x, δ, T) ≥ ε` have measure at most `η`.

Ethier and Kurtz consider probability measures and a complete separable `E`; none of this is
needed. -/
theorem isTightMeasureSet_iff :
    IsTightMeasureSet S ↔
      (∀ T : ℝ≥0, ∀ η : ℝ≥0∞, 0 < η → ∃ K : Set E, IsCompact K ∧
        ∀ P ∈ S, P {x | ∃ t ≤ T, x t ∉ K} ≤ η) ∧
      ∀ T : ℝ≥0, 0 < T → ∀ ε η : ℝ≥0∞, 0 < ε → 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ P ∈ S, P {x | ε ≤ cadlagModulus x δ T} ≤ η := by
  refine ⟨fun hS ↦ ?_, fun h ↦
    isTightMeasureSet_of_compactContainment_of_cadlagModulus h.1 h.2⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hS
  refine ⟨fun T η hη ↦ ?_, fun T hT ε η hε hη ↦ ?_⟩ <;> obtain ⟨A, hA, hAS⟩ := hS η hη <;>
    obtain ⟨hval, hmod⟩ := isCompact_closure_iff.1 hA.closure
  · refine ⟨_, hval T, fun P hP ↦ (measure_mono ?_).trans (hAS P hP)⟩
    rintro x ⟨t, ht, hxt⟩ hxA
    exact hxt (subset_closure (mem_biUnion hxA (mem_image_of_mem x ht)))
  · obtain ⟨δ, hδε, hδ⟩ := (((hmod T hT).eventually_lt_const hε).and self_mem_nhdsWithin).exists
    refine ⟨δ, hδ, fun P hP ↦ (measure_mono ?_).trans (hAS P hP)⟩
    exact fun x hx hxA ↦ hδε.not_ge (le_iSup₂_of_le x hxA hx)

/-- If a set of measures on the space of càdlàg paths is tight, then so are the laws of the values
`x t` at each time `t`, although `x ↦ x t` need not be continuous. -/
theorem _root_.MeasureTheory.IsTightMeasureSet.cadlag_map_eval [MeasurableSpace E] [BorelSpace E]
    (hS : IsTightMeasureSet S) (t : ℝ≥0) :
    IsTightMeasureSet ((fun P : Measure (Cadlag E) ↦ P.map fun x ↦ x t) '' S) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun η hη ↦ ?_
  obtain ⟨K, hK, hKS⟩ := (isTightMeasureSet_iff.1 hS).1 t η hη
  refine ⟨closure K, hK.closure, forall_mem_image.2 fun P hP ↦ ?_⟩
  rw [Measure.map_apply (measurable_eval t) isClosed_closure.measurableSet.compl]
  refine (measure_mono ?_).trans (hKS P hP)
  exact fun x hx ↦ ⟨t, le_rfl, fun hxK ↦ hx (subset_closure hxK)⟩

/-- If a set of measures on the space of càdlàg paths is tight, then so are the laws of the largest
jump on `[0, T]`, for each `T`, although `x ↦ x.maxJump T` need not be continuous. -/
theorem _root_.MeasureTheory.IsTightMeasureSet.cadlag_map_maxJump {E : Type*} [PseudoMetricSpace E]
    {S : Set (Measure (Cadlag E))} (hS : IsTightMeasureSet S) (T : ℝ≥0) :
    IsTightMeasureSet ((fun P : Measure (Cadlag E) ↦ P.map fun x ↦ x.maxJump T) '' S) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hS ⊢
  intro η hη
  obtain ⟨A, hA, hAS⟩ := hS η hη
  -- The largest jump is upper semicontinuous, hence bounded above on the compact set `A`.
  obtain ⟨C, hC⟩ :=
    ((upperSemicontinuous_maxJump_apply T).upperSemicontinuousOn A).bddAbove_of_isCompact hA
  refine ⟨Icc 0 C, isCompact_Icc, forall_mem_image.2 fun P hP ↦ ?_⟩
  rw [Measure.map_apply (measurable_maxJump T) measurableSet_Icc.compl]
  refine (measure_mono ?_).trans (hAS P hP)
  exact fun x hx hxA ↦ hx ⟨x.maxJump_nonneg T, hC (mem_image_of_mem _ hxA)⟩

/-- The point masses at the constant paths `a i` are tight iff all the `a i` lie in one compact
set. -/
theorem isTightMeasureSet_range_dirac_const_iff {ι : Type*} {a : ι → E} :
    IsTightMeasureSet (range fun i ↦ Measure.dirac (const (a i))) ↔
      ∃ K, IsCompact K ∧ ∀ i, a i ∈ K := by
  refine isTightMeasureSet_range_dirac_iff.trans ⟨fun ⟨K, hK, hKa⟩ ↦ ?_, fun ⟨K, hK, hKa⟩ ↦ ?_⟩
  · exact ⟨_, hK.image continuous_eval_zero, fun i ↦ ⟨_, hKa i, const_apply (a i) 0⟩⟩
  · exact ⟨_, hK.image Cadlag.continuous_const, fun i ↦ mem_image_of_mem _ (hKa i)⟩

/-- **Approximate compact containment.** If the values at the times of a dense set have tight laws
and the modulus is controlled, then, up to small measure, the values on `[0, T]` are within `ε` of a
compact set. -/
private theorem exists_isCompact_forall_measure_le_edist_le [MeasurableSpace E] [BorelSpace E]
    {D : Set ℝ≥0} (hD : Dense D)
    (heval : ∀ t ∈ D, IsTightMeasureSet ((fun P : Measure (Cadlag E) ↦ P.map fun x ↦ x t) '' S))
    (hmod : ∀ T : ℝ≥0, 0 < T → ∀ ε η : ℝ≥0∞, 0 < ε → 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ P ∈ S, P {x | ε ≤ cadlagModulus x δ T} ≤ η)
    (T : ℝ≥0) {ε η : ℝ≥0∞} (hε : 0 < ε) (hη : 0 < η) :
    ∃ Γ : Set E, IsCompact Γ ∧ ∀ P ∈ S, P {x | ∃ t ≤ T, ∀ g ∈ Γ, ε ≤ edist (x t) g} ≤ η := by
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨δ, hδ, hδS⟩ := hmod (T + 1) (by positivity) ε (η / 2) hε hη2
  -- The finitely many times of `F ⊆ D` meet all intervals of length `δ` that start before `T`.
  obtain ⟨F, hFD, hF⟩ :=
    hD.exists_finset_forall_exists_mem_Ioo_add (isCompact_Icc (a := 0) (b := T)) hδ
  choose! Γ hΓ hΓS using fun s (hs : s ∈ F) ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (heval s (hFD hs)) (η / 2 / F.card)
      (ENNReal.div_pos hη2.ne' (ENNReal.natCast_ne_top _))
  refine ⟨⋃ s ∈ F, Γ s, F.isCompact_biUnion hΓ, fun P hP ↦ ?_⟩
  have hsub : {x : Cadlag E | ∃ t ≤ T, ∀ g ∈ ⋃ s ∈ F, Γ s, ε ≤ edist (x t) g} ⊆
      {x | ε ≤ cadlagModulus x δ (T + 1)} ∪ ⋃ s ∈ F, (fun x ↦ x s) ⁻¹' (Γ s)ᶜ := by
    rintro x ⟨t, ht, hxt⟩
    by_contra hx
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_compl_iff, not_or, not_le,
      not_exists, not_not, exists_prop, not_and] at hx
    -- `x t` is within `ε` of the values on an interval of length `δ`, hence of `x s` for some
    -- `s ∈ F`.
    obtain ⟨a, hat, ha⟩ :=
      exists_forall_mem_Icc_edist_lt_of_cadlagModulus_lt hx.1 (ht.trans_lt (lt_add_one T))
    obtain ⟨s, hs, has⟩ := hF a ⟨zero_le, hat.trans ht⟩
    have hst : edist (x s) (x t) < ε := ha s (Ioo_subset_Icc_self has)
    exact hst.not_ge (edist_comm (x t) (x s) ▸ hxt _ (mem_biUnion hs (hx.2 s hs)))
  calc P _ ≤ P {x | ε ≤ cadlagModulus x δ (T + 1)} + P (⋃ s ∈ F, (fun x ↦ x s) ⁻¹' (Γ s)ᶜ) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ η / 2 + η / 2 :=
        add_le_add (hδS P hP) <| measure_biUnion_finset_le_of_forall_le_div_card fun s hs ↦
          (Measure.le_map_apply (measurable_eval s).aemeasurable _).trans
            (hΓS s hs _ (mem_image_of_mem _ hP))
    _ = η := ENNReal.add_halves η

/-- In a complete space, approximate compact containment at every scale gives compact
containment. -/
private theorem exists_isCompact_forall_measure_notMem_le [CompleteSpace E] {T : ℝ≥0}
    (h : ∀ ε η : ℝ≥0∞, 0 < ε → 0 < η → ∃ Γ : Set E, IsCompact Γ ∧
      ∀ P ∈ S, P {x | ∃ t ≤ T, ∀ g ∈ Γ, ε ≤ edist (x t) g} ≤ η) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K : Set E, IsCompact K ∧ ∀ P ∈ S, P {x | ∃ t ≤ T, x t ∉ K} ≤ η := by
  obtain ⟨η', hη', hsum⟩ := ENNReal.exists_pos_sum_of_countable' hη.ne' ℕ
  choose Γ hΓ hΓS using fun n : ℕ ↦ h (n : ℝ≥0∞)⁻¹ (η' n) (by simp) (hη' n)
  let K : Set E := {y | ∀ n : ℕ, ∃ g ∈ Γ n, edist y g < (n : ℝ≥0∞)⁻¹}
  have hK : TotallyBounded K := totallyBounded_of_forall_exists_totallyBounded fun V hV ↦ by
    obtain ⟨ε, hε, hεV⟩ := mem_uniformity_edist.1 hV
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    refine ⟨Γ n, (hΓ n).totallyBounded, fun y hy ↦ ?_⟩
    obtain ⟨g, hg, hyg⟩ := hy n
    exact ⟨g, hg, hεV (hyg.trans hn)⟩
  refine ⟨closure K, hK.closure.isCompact_of_isClosed isClosed_closure, fun P hP ↦ ?_⟩
  calc P {x | ∃ t ≤ T, x t ∉ closure K}
      ≤ P (⋃ n : ℕ, {x | ∃ t ≤ T, ∀ g ∈ Γ n, (n : ℝ≥0∞)⁻¹ ≤ edist (x t) g}) := by
        refine measure_mono fun x ⟨t, ht, hxt⟩ ↦ ?_
        have hxK : x t ∉ K := fun hx ↦ hxt (subset_closure hx)
        simp only [K, mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hxK
        obtain ⟨n, hn⟩ := hxK
        exact mem_iUnion.2 ⟨n, t, ht, hn⟩
    _ ≤ ∑' n, η' n := (measure_iUnion_le _).trans (tsum_le_tsum fun n ↦ hΓS n P hP)
    _ ≤ η := hsum.le

/-- **Tightness in the Skorokhod space from the values at a dense set of times** (Ethier and Kurtz,
Theorem 7.2, p. 128; Billingsley, Corollary to Theorem 16.8, p. 175). Let `E` be complete and let
`D` be a dense set of times. A set `S` of measures on the space of càdlàg paths is tight for the J1
topology iff

* for every `t ∈ D`, the laws of `x t` under the measures of `S` form a tight set; and
* for every `T > 0` and `ε, η > 0` there is `δ > 0` such that, for every `P ∈ S`, the paths with
  `w'(x, δ, T) ≥ ε` have measure at most `η`. -/
theorem _root_.Dense.cadlag_isTightMeasureSet_iff_map_eval_and_cadlagModulus [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {D : Set ℝ≥0} (hD : Dense D) :
    IsTightMeasureSet S ↔
      (∀ t ∈ D, IsTightMeasureSet ((fun P : Measure (Cadlag E) ↦ P.map fun x ↦ x t) '' S)) ∧
      ∀ T : ℝ≥0, 0 < T → ∀ ε η : ℝ≥0∞, 0 < ε → 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ P ∈ S, P {x | ε ≤ cadlagModulus x δ T} ≤ η := by
  refine ⟨fun hS ↦ ⟨fun t _ ↦ hS.cadlag_map_eval t, (isTightMeasureSet_iff.1 hS).2⟩,
    fun ⟨heval, hmod⟩ ↦ isTightMeasureSet_iff.2 ⟨fun T η hη ↦ ?_, hmod⟩⟩
  exact exists_isCompact_forall_measure_notMem_le
    (fun _ _ ↦ exists_isCompact_forall_measure_le_edist_le hD heval hmod T) hη

/-- **Tightness in the Skorokhod space from the initial value and the largest jump** (Billingsley,
Corollary to Theorem 16.8, p. 175, for real paths). Let the closed balls of `E` be compact. A set
`S` of measures on the space of càdlàg paths is tight for the J1 topology iff

* the laws of the initial value `x 0` under the measures of `S` form a tight set;
* for every `T`, the laws of the largest jump of `x` on `[0, T]` form a tight set; and
* for every `T > 0` and `ε, η > 0` there is `δ > 0` such that, for every `P ∈ S`, the paths with
  `w'(x, δ, T) ≥ ε` have measure at most `η`.

Completeness of `E` is not enough: in an infinite-dimensional Hilbert space, the point masses at the
paths `e n 1_{[1, ∞)}`, for an orthonormal sequence `e`, satisfy the three conditions and are not
tight. -/
theorem isTightMeasureSet_iff_map_eval_zero_and_maxJump_and_cadlagModulus {E : Type*}
    [PseudoMetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : Set (Measure (Cadlag E))} :
    IsTightMeasureSet S ↔
      IsTightMeasureSet ((fun P : Measure (Cadlag E) ↦ P.map fun x ↦ x 0) '' S) ∧
      (∀ T, IsTightMeasureSet ((fun P : Measure (Cadlag E) ↦ P.map fun x ↦ x.maxJump T) '' S)) ∧
      ∀ T : ℝ≥0, 0 < T → ∀ ε η : ℝ≥0∞, 0 < ε → 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ P ∈ S, P {x | ε ≤ cadlagModulus x δ T} ≤ η := by
  refine ⟨fun hS ↦ ⟨hS.cadlag_map_eval 0, hS.cadlag_map_maxJump, (isTightMeasureSet_iff.1 hS).2⟩,
    fun ⟨h0, hjump, hmod⟩ ↦ isTightMeasureSet_iff.2 ⟨fun T η hη ↦ ?_, hmod⟩⟩
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by simp)
  -- Up to measure `η`, the initial value lies in `K₀`, the jumps on `[0, T + 1]` are at most
  -- `C`, and the modulus is less than `1`.
  obtain ⟨K₀, hK₀, hK₀S⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h0 (η / 3) hη3
  obtain ⟨K₁, hK₁, hK₁S⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (hjump (T + 1)) (η / 3) hη3
  obtain ⟨C, hC⟩ := hK₁.bddAbove
  obtain ⟨δ, hδ, hδS⟩ := hmod (T + 1) (by positivity) 1 (η / 3) one_pos hη3
  -- Then the values before `T + 1` form a set of diameter at most `M`.
  let M : ℝ≥0∞ := ((T + 1 : ℝ≥0) / δ + 1) * (1 + ENNReal.ofReal C)
  have hM : M ≠ ∞ := by
    have : (δ : ℝ≥0∞) ≠ 0 := by simpa using hδ.ne'
    finiteness
  refine ⟨Metric.cthickening M.toReal K₀, hK₀.cthickening, fun P hP ↦ ?_⟩
  have hsub : {x : Cadlag E | ∃ t ≤ T, x t ∉ Metric.cthickening M.toReal K₀} ⊆
      (fun x ↦ x 0) ⁻¹' K₀ᶜ ∪ (fun x ↦ x.maxJump (T + 1)) ⁻¹' K₁ᶜ ∪
        {x | 1 ≤ cadlagModulus x δ (T + 1)} := by
    rintro x ⟨t, ht, hxt⟩
    by_contra hx
    simp only [mem_union, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_or, not_not,
      not_le] at hx
    obtain ⟨⟨hx0, hxJ⟩, hxδ⟩ := hx
    refine hxt (Metric.mem_cthickening_of_edist_le _ _ _ _ hx0 ?_)
    rw [ENNReal.ofReal_toReal hM]
    calc edist (x t) (x 0) ≤ Metric.ediam (x '' Iio (T + 1)) :=
          Metric.edist_le_ediam_of_mem (mem_image_of_mem x (ht.trans_lt (lt_add_one T)))
            (mem_image_of_mem x (mem_Iio.2 (by positivity)))
      _ ≤ _ := ediam_image_Iio_le_of_cadlagModulus_lt hxδ
      _ ≤ M := by unfold M; gcongr; exact hC hxJ
  calc P _ ≤ P ((fun x ↦ x 0) ⁻¹' K₀ᶜ) + P ((fun x ↦ x.maxJump (T + 1)) ⁻¹' K₁ᶜ) +
        P {x | 1 ≤ cadlagModulus x δ (T + 1)} :=
        (measure_mono hsub).trans <| (measure_union_le _ _).trans <| by
          gcongr; exact measure_union_le _ _
    _ ≤ η / 3 + η / 3 + η / 3 := by
        gcongr
        · exact (Measure.le_map_apply (measurable_eval 0).aemeasurable _).trans
            (hK₀S _ (mem_image_of_mem _ hP))
        · exact (Measure.le_map_apply (measurable_maxJump (T + 1)).aemeasurable _).trans
            (hK₁S _ (mem_image_of_mem _ hP))
        · exact hδS P hP
    _ = η := ENNReal.add_thirds η

/-- **Tightness of a family of random càdlàg paths from the values at a dense set of times.** Let
`E` be complete, let `D` be a dense set of times, and let `X i` be almost everywhere measurable
random càdlàg paths under finite measures `μ i`. The laws of the `X i` form a tight set for the J1
topology iff

* for every `t ∈ D`, the laws of the values `X i t` form a tight set; and
* for every `T > 0` and `ε, η > 0` there is `δ > 0` such that, for all but finitely many `i`,
  `w'(X i, δ, T) ≥ ε` with measure at most `η`. -/
theorem _root_.Dense.cadlag_isTightMeasureSet_range_map_iff [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {D : Set ℝ≥0} (hD : Dense D)
    {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsFiniteMeasure (μ i)] {X : ∀ i, Ω i → Cadlag E} (hX : ∀ i, AEMeasurable (X i) (μ i)) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) ↔
      (∀ t ∈ D, IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ X i ω t)) ∧
      ∀ T : ℝ≥0, 0 < T → ∀ ε η : ℝ≥0∞, 0 < ε → 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ᶠ i in cofinite, μ i {ω | ε ≤ cadlagModulus (X i ω) δ T} ≤ η := by
  rw [hD.cadlag_isTightMeasureSet_iff_map_eval_and_cadlagModulus]
  simp only [forall_mem_range]
  refine and_congr (forall₂_congr fun t _ ↦ ?_) (forall₂_congr fun _ hT ↦ forall₄_congr
    fun _ _ hε hη ↦ exists_forall_map_le_cadlagModulus_le_iff_cofinite hX hT hε hη)
  simp only [← range_comp, Function.comp_def,
    AEMeasurable.map_map_of_aemeasurable (measurable_eval t).aemeasurable (hX _)]

/-- **Tightness of a family of random càdlàg paths from the initial value and the largest jump.**
Let the closed balls of `E` be compact, and let `X i` be almost everywhere measurable random càdlàg
paths under finite measures `μ i`. The laws of the `X i` form a tight set for the J1 topology iff

* the laws of the initial values `X i 0` form a tight set;
* for every `T`, the laws of the largest jump of `X i` on `[0, T]` form a tight set; and
* for every `T > 0` and `ε, η > 0` there is `δ > 0` such that, for all but finitely many `i`,
  `w'(X i, δ, T) ≥ ε` with measure at most `η`. -/
theorem isTightMeasureSet_range_map_iff_map_eval_zero_and_maxJump_and_cadlagModulus {E : Type*}
    [PseudoMetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsFiniteMeasure (μ i)] {X : ∀ i, Ω i → Cadlag E} (hX : ∀ i, AEMeasurable (X i) (μ i)) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) ↔
      IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ X i ω 0) ∧
      (∀ T, IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ (X i ω).maxJump T)) ∧
      ∀ T : ℝ≥0, 0 < T → ∀ ε η : ℝ≥0∞, 0 < ε → 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ᶠ i in cofinite, μ i {ω | ε ≤ cadlagModulus (X i ω) δ T} ≤ η := by
  rw [isTightMeasureSet_iff_map_eval_zero_and_maxJump_and_cadlagModulus]
  simp only [forall_mem_range]
  refine and_congr ?_ (and_congr (forall_congr' fun T ↦ ?_) (forall₂_congr fun _ hT ↦
    forall₄_congr fun _ _ hε hη ↦
      exists_forall_map_le_cadlagModulus_le_iff_cofinite hX hT hε hη))
  · simp only [← range_comp, Function.comp_def,
      AEMeasurable.map_map_of_aemeasurable (measurable_eval 0).aemeasurable (hX _)]
  · simp only [← range_comp, Function.comp_def,
      AEMeasurable.map_map_of_aemeasurable (measurable_maxJump T).aemeasurable (hX _)]

end TauCeti.Cadlag
