/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Measure.BoundedFn.Basic
public import TauCeti.Probability.RandomField.CanonicalDist

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Tight Borel measures on `ℓ^∞(T)` and intrinsic semimetrics

Every tight Borel measure `L` on `ℓ^∞(T)` is concentrated on the closed separable subspace
`TauCeti.BoundedFn.uniformContinuousSubmodule ρ` of bounded `ρ`-uniformly continuous functions for
some totally bounded semimetric `ρ` on `T`
(`TauCeti.BoundedFn.exists_semimetric_of_isTightMeasureSet`).
For any finite Borel measure concentrated on `UC(T, ρ)`, the closures of the modulus events
`{∃ s t, ρ s t < (k + 1)⁻¹ ∧ ε < |z s - z t|}` have measure tending to `0`
(`TauCeti.BoundedFn.tendsto_measure_closure_modulus_zero`).

When the increments `z ↦ z s - z t` of a tight Borel measure `L` have a uniform lower tail at scale
`ρ s t`, `(T, ρ)` is itself totally bounded
(`TauCeti.BoundedFn.totallyBounded_of_isTightMeasureSet_of_le_measure`). Whenever the increments of
a tight Borel measure `L` are equicontinuous in `L`-probability with respect to `ρ : T → T → ℝ`,
`L` is concentrated on `UC(T, ρ)`
(`TauCeti.BoundedFn.measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet`). In
particular, when the increments lie in `L²(L)`, the canonical distance
`ρ = TauCeti.canonicalDist (fun t z ↦ z t) L` satisfies `L`-probability equicontinuity via
Chebyshev's inequality, yielding concentration on `UC(T, ρ)` via
`TauCeti.BoundedFn.measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet_of_memLp`.

## Main results

* `TauCeti.BoundedFn.tendsto_measure_closure_modulus_zero`: for a finite Borel measure concentrated
  on `UC(T, ρ)`, the closures of the modulus events have measure tending to `0`.
* `TauCeti.BoundedFn.exists_semimetric_of_isTightMeasureSet`: every tight Borel measure on `ℓ^∞(T)`
  is concentrated on `UC(T, ρ)` for some totally bounded semimetric `ρ` on `T`.
* `TauCeti.BoundedFn.totallyBounded_of_isTightMeasureSet_of_le_measure`: total boundedness of
  `(T, ρ)` from tightness of `L` and a uniform lower tail at scale `ρ s t`.
* `TauCeti.BoundedFn.measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet`:
  concentration of a tight Borel measure `L` on `UC(T, ρ)` from equicontinuity in `L`-probability.
* `TauCeti.BoundedFn.measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet_of_memLp`:
  concentration on `UC(T, ρ)` for a tight Borel measure with `L²` increments for
  `ρ = TauCeti.canonicalDist (fun t z ↦ z t) L`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §18.2,
  Theorem 18.14 and Lemma 18.15, pp. 261–263.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §1.5, Theorem 1.5.7, p. 36.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti.BoundedFn

variable {T : Type*}

/-! ### Modulus events and existence of a totally bounded semimetric -/

/-- For a finite Borel measure `L` on `ℓ^∞(T)` concentrated on `UC(T, ρ)` and any `ε > 0`, the
closures of the modulus events `{z | ∃ s t, ρ s t < (k + 1)⁻¹ ∧ ε < |z s - z t|}` have
`L`-measure tending to `0`. -/
theorem tendsto_measure_closure_modulus_zero {L : Measure (BoundedFn T)} [IsFiniteMeasure L]
    {ρ : T → T → ℝ} (hUC : L (uniformContinuousSubmodule ρ : Set (BoundedFn T))ᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ L (closure
      {z : BoundedFn T | ∃ s t, ρ s t < ((k : ℝ) + 1)⁻¹ ∧ ε < |z s - z t|})) atTop (𝓝 0) := by
  let F : ℕ → Set (BoundedFn T) := fun k ↦
    closure {z : BoundedFn T | ∃ s t, ρ s t < ((k : ℝ) + 1)⁻¹ ∧ ε < |z s - z t|}
  have hFanti : Antitone F := fun k₁ k₂ hk ↦ closure_mono fun z ⟨s, t, hst, hgt⟩ ↦
    ⟨s, t, hst.trans_le (inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1)), hgt⟩
  have hFinter : (⋂ k, F k) ⊆ (uniformContinuousSubmodule ρ : Set (BoundedFn T))ᶜ := by
    intro z hz hUCz
    obtain ⟨δ, hδ, hst⟩ :=
      (mem_uniformContinuousSubmodule_iff.1 (SetLike.mem_coe.1 hUCz)) (ε / 2) (half_pos hε)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    rw [one_div] at hk
    obtain ⟨w, ⟨s, t, hρst, hgt⟩, hzw⟩ :=
      Metric.mem_closure_iff.1 (mem_iInter.1 hz k) (ε / 4) (by positivity)
    rw [dist_eq_norm] at hzw
    linarith [lp.infty_abs_apply_sub_apply_le w z s t, norm_sub_rev z w, hst s t (hρst.trans hk)]
  rw [← measure_mono_null hFinter hUC]
  exact tendsto_measure_iInter_atTop (fun _ ↦ isClosed_closure.measurableSet.nullMeasurableSet)
    hFanti ⟨0, measure_ne_top L _⟩

/-- **Every tight Borel measure on `ℓ^∞(T)` is concentrated on `UC(T, ρ)` for a totally bounded
semimetric `ρ`.** -/
theorem exists_semimetric_of_isTightMeasureSet {L : Measure (BoundedFn T)}
    (hL : IsTightMeasureSet {L}) :
    ∃ ρ : T → T → ℝ, (∀ t, ρ t t = 0) ∧ (∀ s t, ρ s t = ρ t s) ∧
      (∀ r s t, ρ r t ≤ ρ r s + ρ s t) ∧
      (∀ δ > 0, ∃ S : Finset T, ∀ t, ∃ s ∈ S, ρ s t < δ) ∧
      L (uniformContinuousSubmodule ρ : Set (BoundedFn T))ᶜ = 0 := by
  classical
  obtain ⟨K, hKc, -, hKcar⟩ := hL.exists_seq_isCompact_measure_compl_le
  have (n : ℕ) : CompactSpace (K n) := isCompact_iff_compactSpace.1 (hKc n)
  let φ (t : T) (n : ℕ) : C(K n, ℝ) :=
    ⟨fun z ↦ z.val t, (lp.evalCLM ℝ (fun _ : T ↦ ℝ) ∞ t).continuous.comp continuous_subtypeVal⟩
  have hφ (t : T) (n : ℕ) (z : K n) : φ t n z = z.val t := rfl
  let : PseudoMetricSpace (∀ n : ℕ, C(K n, ℝ)) := PiCountable.pseudoMetricSpace
  let : PseudoMetricSpace T := PseudoMetricSpace.induced φ inferInstance
  have hdist (s t : T) : dist s t = dist (φ s) (φ t) := rfl
  refine ⟨dist, dist_self, dist_comm, dist_triangle, fun δ hδ ↦ ?_, ?_⟩
  · have htb_fac (n : ℕ) : TotallyBounded (range fun t : T ↦ φ t n) :=
      Metric.totallyBounded_range_iff.2 fun r hr ↦ by
        obtain ⟨S, hS⟩ := exists_finset_forall_abs_sub_lt_of_totallyBounded (hKc n).totallyBounded
          (half_pos hr)
        refine ⟨(S : Set T), S.finite_toSet, fun t ↦ ?_⟩
        obtain ⟨s, hsS, hst⟩ := hS t
        refine ⟨s, hsS, ((ContinuousMap.dist_le (half_pos hr).le).2 fun z ↦ ?_).trans_lt
          (half_lt_self hr)⟩
        rw [Real.dist_eq, hφ, hφ, abs_sub_comm]
        exact (hst z.val z.property).le
    have htb_range : TotallyBounded (range φ) := by
      refine (isCompact_univ_pi fun n ↦ isCompact_iff_totallyBounded_isComplete.2
        ⟨(htb_fac n).closure, isClosed_closure.isComplete⟩).totallyBounded.subset ?_
      rintro _ ⟨t, rfl⟩ n _
      exact subset_closure ⟨t, rfl⟩
    obtain ⟨u, hufin, hcov⟩ := Metric.totallyBounded_range_iff.1 htb_range δ hδ
    refine ⟨hufin.toFinset, fun t ↦ ?_⟩
    obtain ⟨s, hs, hts⟩ := hcov t
    exact ⟨s, hufin.mem_toFinset.2 hs, by rw [hdist, dist_comm]; exact hts⟩
  · refine measure_mono_null (compl_subset_compl.2 ?_) (hKcar L rfl)
    intro z hz
    rw [SetLike.mem_coe, mem_uniformContinuousSubmodule_iff]
    intro ε hε
    obtain ⟨n, hzn⟩ := mem_iUnion.1 hz
    refine ⟨min (2⁻¹ ^ Encodable.encode n) ε, lt_min (by positivity) hε, fun s t hst ↦ ?_⟩
    rw [hdist] at hst
    have hle := PiCountable.dist_le_dist_pi_of_dist_lt (x := φ s) (y := φ t) (i := n)
      (hst.trans_le (min_le_left _ _))
    have hcoe := ContinuousMap.dist_apply_le_dist (f := φ s n) (g := φ t n) ⟨z, hzn⟩
    rw [Real.dist_eq, hφ, hφ] at hcoe
    exact (hcoe.trans hle).trans_lt (hst.trans_le (min_le_right _ _))

/-! ### General tightness-to-intrinsic-semimetric transfer -/

/-- **Total boundedness from tightness and a lower tail bound.** If `L` is a tight Borel measure on
`ℓ^∞(T)` and there is `c > 0` such that `c ≤ L {z | ρ s t ≤ |z s - z t|}` whenever `0 < ρ s t`,
then `(T, ρ)` is totally bounded. -/
theorem totallyBounded_of_isTightMeasureSet_of_le_measure {L : Measure (BoundedFn T)}
    (hL : IsTightMeasureSet {L}) {ρ : T → T → ℝ}
    (hlow : ∃ c > 0, ∀ s t, 0 < ρ s t → c ≤ L {z | ρ s t ≤ |z s - z t|}) :
    ∀ δ > 0, ∃ S : Finset T, ∀ t, ∃ s ∈ S, ρ s t < δ := by
  obtain ⟨c, hc, hle⟩ := hlow
  obtain ⟨c', hc'pos, hc'lt⟩ := exists_between hc
  obtain ⟨K, hKc, hLK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hL c' hc'pos
  intro δ hδ
  obtain ⟨S, hS⟩ := exists_finset_forall_abs_sub_lt_of_totallyBounded hKc.totallyBounded hδ
  refine ⟨S, fun t ↦ ?_⟩
  obtain ⟨s, hsS, hst⟩ := hS t
  refine ⟨s, hsS, ?_⟩
  by_contra! hge
  have hsub : {z : BoundedFn T | ρ s t ≤ |z s - z t|} ⊆ Kᶜ := fun z hz hzK ↦
    (hst z hzK).not_ge (hge.trans hz)
  have hlt : L {z : BoundedFn T | ρ s t ≤ |z s - z t|} < c :=
    ((measure_mono hsub).trans (hLK L rfl)).trans_lt hc'lt
  exact hlt.not_ge (hle s t (hδ.trans_le hge))

/-- On a totally bounded set `K ⊆ ℓ^∞(T)`, equicontinuity of the increments in `L`-probability with
respect to `ρ` gives an `L`-null subset of `K` outside which every `z ∈ K` satisfies the
`ε`-modulus condition for a common `δ > 0`. -/
private theorem measure_inter_not_exists_pos_abs_sub_lt_eq_zero
    {L : Measure (BoundedFn T)} {ρ : T → T → ℝ}
    (hprob : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → L {z | ε ≤ |z s - z t|} ≤ η)
    {K : Set (BoundedFn T)} (hK : TotallyBounded K) {ε : ℝ} (hε : 0 < ε) :
    L (K ∩ {z | ¬∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| < ε}) = 0 := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_forall_abs_sub_lt_of_totallyBounded hK (by positivity : 0 < ε / 8)
  let cell (a : T) : Set T := {t | ∀ z ∈ K, |z a - z t| < ε / 8}
  let near (a b : T) : Prop := ∀ δ > 0, ∃ s ∈ cell a, ∃ t ∈ cell b, ρ s t < δ
  let bad : Finset (T × T) := (S ×ˢ S).filter fun p ↦ near p.1 p.2
  let good : Finset (T × T) := (S ×ˢ S).filter fun p ↦ ¬near p.1 p.2
  have hgood (p : T × T) (hp : p ∈ good) :
      ∃ δ > 0, ∀ s ∈ cell p.1, ∀ t ∈ cell p.2, δ ≤ ρ s t := by
    have hnot : ¬near p.1 p.2 := (Finset.mem_filter.1 hp).2
    simpa [near] using hnot
  choose δg hδg_pos hδg_le using fun p : good ↦ hgood p.val p.property
  let D : Finset ℝ := insert 1 (good.attach.image fun p ↦ δg p)
  have hδ₀_pos : 0 < D.min' (Finset.insert_nonempty _ _) :=
    (Finset.lt_min'_iff _ _).2 fun r hr ↦ by
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact one_pos
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
        exact hδg_pos p
  have hbad_null (p : T × T) (hp : p ∈ bad) : L {z ∈ K | ε / 2 ≤ |z p.1 - z p.2|} = 0 := by
    refine nonpos_iff_eq_zero.1 (le_of_forall_pos_le_add fun η hη ↦ ?_)
    rw [zero_add]
    obtain ⟨δ, hδ, hδle⟩ := hprob (ε / 4) (by positivity) η hη
    obtain ⟨s, hs, t, ht, hρst⟩ := (Finset.mem_filter.1 hp).2 δ hδ
    refine (measure_mono ?_).trans (hδle s t hρst)
    rintro z ⟨hzK, hge⟩
    simp only [mem_ofPred_eq]
    linarith [abs_sub_le (z p.1) (z s) (z p.2), abs_sub_le (z s) (z t) (z p.2),
      abs_sub_comm (z t) (z p.2), hs z hzK, ht z hzK]
  refine measure_mono_null (fun z ⟨hzK, hzbad⟩ ↦ ?_)
    ((measure_biUnion_null_iff bad.countable_toSet).2 hbad_null)
  by_contra hz
  refine hzbad ⟨D.min' (Finset.insert_nonempty _ _), hδ₀_pos, fun s t hρst ↦ ?_⟩
  obtain ⟨a, haS, hsa⟩ := hS s
  obtain ⟨b, hbS, htb⟩ := hS t
  have hab_bad : (a, b) ∈ bad := by
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨haS, hbS⟩, ?_⟩
    by_contra hnot
    have hp : (a, b) ∈ good := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨haS, hbS⟩, hnot⟩
    have hle : D.min' (Finset.insert_nonempty _ _) ≤ δg ⟨(a, b), hp⟩ :=
      Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)))
    exact (hρst.trans_le (hle.trans (hδg_le ⟨(a, b), hp⟩ s hsa t htb))).false
  have hlt : |z a - z b| < ε / 2 := by
    by_contra! hge
    exact hz (mem_biUnion hab_bad ⟨hzK, hge⟩)
  linarith [abs_sub_le (z s) (z a) (z t), abs_sub_le (z a) (z b) (z t),
    abs_sub_comm (z s) (z a), hsa z hzK, htb z hzK]

/-- **Concentration on `UC(T, ρ)` for a tight Borel measure.** Let `L` be a tight Borel measure on
`ℓ^∞(T)` and `ρ : T → T → ℝ`. Suppose that for all `ε > 0` and `η > 0` there exists `δ > 0` such
that `L {z | ε ≤ |z s - z t|} ≤ η` whenever `ρ s t < δ`. Then `L (UC(T, ρ))ᶜ = 0`. -/
theorem measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet
    {L : Measure (BoundedFn T)} (hL : IsTightMeasureSet {L}) {ρ : T → T → ℝ}
    (hprob : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → L {z | ε ≤ |z s - z t|} ≤ η) :
    L (uniformContinuousSubmodule ρ : Set (BoundedFn T))ᶜ = 0 := by
  obtain ⟨K, hKc, -, hKcar⟩ := hL.exists_seq_isCompact_measure_compl_le
  have hnull : L (⋃ n : ℕ, ⋃ m : ℕ,
      K n ∩ {z | ¬∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| < ((m : ℝ) + 1)⁻¹}) = 0 :=
    measure_iUnion_null fun n ↦ measure_iUnion_null fun m ↦
      measure_inter_not_exists_pos_abs_sub_lt_eq_zero hprob (hKc n).totallyBounded (by positivity)
  refine measure_mono_null (fun z hz ↦ ?_) (measure_union_null (hKcar L rfl) hnull)
  by_contra hgood
  rw [mem_union, not_or, mem_compl_iff, not_not] at hgood
  obtain ⟨hmem, hnotbad⟩ := hgood
  obtain ⟨n, hzn⟩ := mem_iUnion.1 hmem
  refine hz (SetLike.mem_coe.2 (mem_uniformContinuousSubmodule_iff.2 fun ε hε ↦ ?_))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  rw [one_div] at hm
  have hok : ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| < ((m : ℝ) + 1)⁻¹ := by
    by_contra hno
    exact hnotbad (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨m, hzn, hno⟩⟩)
  obtain ⟨δ, hδ, hst⟩ := hok
  exact ⟨δ, hδ, fun s t hρ ↦ (hst s t hρ).trans hm⟩

/-! ### Intrinsic `L²` increment semimetric on `ℓ^∞(T)` -/

/-- Probability equicontinuity with respect to `canonicalDist (fun t z ↦ z t) L` for increments in
`L²(L)`, by Chebyshev's inequality. -/
private theorem measure_abs_sub_le_of_memLp {L : Measure (BoundedFn T)}
    (h2 : ∀ s t : T, MemLp (fun z : BoundedFn T ↦ z s - z t) 2 L)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∀ s t, canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t < δ →
      L {z | ε ≤ |z s - z t|} ≤ η := by
  obtain ⟨η', -, hη'pos, hη'le⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  replace hη'pos : 0 < η' := ENNReal.ofReal_pos.1 hη'pos
  refine ⟨ε * √η', by positivity, fun s t hlt ↦ ?_⟩
  have hsq_int : Integrable (fun z : BoundedFn T ↦ |z s - z t| ^ 2) L := by
    simpa only [sq_abs] using (h2 s t).integrable_sq
  have hcheb : L {z | ε ≤ |z s - z t|} ≤
      ENNReal.ofReal (canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t ^ 2 / ε ^ 2) := by
    rw [canonicalDist_sq]
    simpa only [sq_abs] using meas_ge_le_integral_sq_div_sq hsq_int hε
  have hsq_le : canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t ^ 2 ≤ ε ^ 2 * η' := by
    calc canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t ^ 2
        ≤ (ε * √η') ^ 2 :=
          pow_le_pow_left₀ (canonicalDist_nonneg ..) hlt.le 2
      _ = ε ^ 2 * η' := by rw [mul_pow, Real.sq_sqrt hη'pos.le]
  exact hcheb.trans <| (ENNReal.ofReal_le_ofReal
    ((div_le_iff₀ (sq_pos_of_pos hε)).2 (by linarith))).trans hη'le.le

/-- **Concentration on `UC(T, ρ)` for a tight Borel measure with `L²` increments.** If `L` is a
tight Borel measure on `ℓ^∞(T)` whose increments `z ↦ z s - z t` lie in `L²(L)`, then
`L (UC(T, ρ))ᶜ = 0` for `ρ = TauCeti.canonicalDist (fun t z ↦ z t) L`. -/
theorem measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet_of_memLp
    {L : Measure (BoundedFn T)} (hL : IsTightMeasureSet {L})
    (h2 : ∀ s t : T, MemLp (fun z : BoundedFn T ↦ z s - z t) 2 L) :
    L (uniformContinuousSubmodule (canonicalDist (fun t (z : BoundedFn T) ↦ z t) L) :
      Set (BoundedFn T))ᶜ = 0 :=
  measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet hL
    fun _ hε _ hη ↦ measure_abs_sub_le_of_memLp h2 hε hη

end TauCeti.BoundedFn
