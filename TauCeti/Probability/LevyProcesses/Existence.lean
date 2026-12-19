/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Existence
public import TauCeti.Probability.LevyProcesses.Basic
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Existence in law of Lévy processes

For every Lévy–Khintchine triplet `T`, with exponent `ψ`, this file builds a probability measure
on the path space `ℝ≥0 → ℝ`, with the product σ-algebra, under which the coordinate process
`(ω ↦ ω t)_t` is a Lévy process in law whose law at time `1` has triplet `T`. It is the converse
of the uniqueness in law `TauCeti.IsLevyProcessInLaw.map_path_eq`: every triplet arises from a
Lévy process in law, and its path law is determined by the triplet. The statement is about laws
only; the set of càdlàg paths is not measurable for the product σ-algebra.

## Construction

For `t ≥ 0` let `μ_t` be a law with triplet `t • T`, so `charFun μ_t = exp (t ψ)`
(`TauCeti.LevyTriplet.exists_hasLevyTriplet`). For a finite set `J` of times, the law at the times
of `J` is the image of the product of the laws `μ_{u - u⁻}`, `u ∈ J`, under the partial-sum map,
where `u⁻` is the previous element of `J` (or `0`). Its characteristic function along times
`s_k ∈ J` with coefficients `a_k` is `exp ∫_0^∞ ψ(∑_{k, r ≤ s_k} a_k) dr`. This expression does
not depend on `J`, so the laws form a projective family, and Mathlib's Kolmogorov extension
theorem (`MeasureTheory.projectiveLimit`) gives the law on the path space. The same formula,
applied to increments over disjoint intervals, shows that the increments are independent with
laws `μ_{t - s}`; continuity in probability follows from the bound of
`measureReal_abs_gt_le_integral_charFun` and the continuity of `h ↦ exp (h ψ)`.

## Main results

* `TauCeti.exists_isLevyProcessInLaw`: for every triplet `T` there is a probability measure on
  `ℝ≥0 → ℝ` under which the coordinate process is a Lévy process in law whose law at time `1`
  has triplet `T`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 7.10.
* J. L. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités,
  Lecture Notes in Mathematics 307, Springer, 1973; translated with notes by P. Ouwehand as
  *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, §1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex Set Filter
open scoped NNReal Topology

namespace TauCeti

namespace LevyTriplet

variable (T : LevyTriplet)

/-- A law with triplet `t • T`. -/
private def lawAt (t : ℝ≥0) : Measure ℝ := (t • T).exists_hasLevyTriplet.choose

private lemma hasLevyTriplet_lawAt (t : ℝ≥0) : HasLevyTriplet (T.lawAt t) (t • T) :=
  (t • T).exists_hasLevyTriplet.choose_spec.2

private instance (t : ℝ≥0) : IsProbabilityMeasure (T.lawAt t) :=
  (T.hasLevyTriplet_lawAt t).isProbabilityMeasure

private lemma charFun_lawAt (t : ℝ≥0) (u : ℝ) :
    charFun (T.lawAt t) u = cexp (t * T.exponent u) := by
  rw [(T.hasLevyTriplet_lawAt t).charFun_eq, exponent_smul]

end LevyTriplet

/-- The last time of `J` strictly before `t`, or `0` if there is none. -/
private def prevTime (J : Finset ℝ≥0) (t : ℝ≥0) : ℝ≥0 := (J.filter (· < t)).sup id

private lemma prevTime_le (J : Finset ℝ≥0) (t : ℝ≥0) : prevTime J t ≤ t :=
  Finset.sup_le fun _ hu ↦ (Finset.mem_filter.1 hu).2.le

private lemma le_prevTime {J : Finset ℝ≥0} {t u : ℝ≥0} (hu : u ∈ J) (hut : u < t) :
    u ≤ prevTime J t :=
  Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hu, hut⟩)

private lemma prevTime_lt {J : Finset ℝ≥0} {t r : ℝ≥0} (hr : 0 < r)
    (h : ∀ u ∈ J, u < t → u < r) : prevTime J t < r :=
  (Finset.sup_lt_iff hr).2 fun u hu ↦ h u (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hu).2

/-- The intervals `(prevTime J u, u]`, `u ∈ J`, are pairwise disjoint. -/
private lemma pairwise_disjoint_Ioc_prevTime (J : Finset ℝ≥0) :
    (J : Set ℝ≥0).PairwiseDisjoint fun u ↦ Ioc (prevTime J u : ℝ) u := by
  have key {u v : ℝ≥0} (hu : u ∈ J) (huv : u < v) :
      Disjoint (Ioc (prevTime J u : ℝ) u) (Ioc (prevTime J v : ℝ) v) := by
    have : (u : ℝ) ≤ prevTime J v := by exact_mod_cast le_prevTime hu huv
    exact Set.disjoint_left.2 fun r hr hr' ↦ by linarith [hr.2, hr'.1]
  intro u hu v hv huv
  rcases lt_or_gt_of_ne huv with h | h
  · exact key hu h
  · exact (key hv h).symm

/-- Every positive time up to some element of `J` lies in one of the intervals
`(prevTime J u, u]`, `u ∈ J`. -/
private lemma exists_mem_Ioc_prevTime {J : Finset ℝ≥0} {r : ℝ} (hr : 0 < r)
    (h : ∃ u ∈ J, r ≤ u) : ∃ v ∈ J, r ∈ Ioc (prevTime J v : ℝ) v := by
  set K := J.filter fun u : ℝ≥0 ↦ r ≤ u
  have hK : K.Nonempty := let ⟨u, hu, hru⟩ := h; ⟨u, Finset.mem_filter.2 ⟨hu, hru⟩⟩
  have hv := Finset.mem_filter.1 (K.min'_mem hK)
  refine ⟨K.min' hK, hv.1, ?_, hv.2⟩
  have hr' : (0 : ℝ≥0) < r.toNNReal := Real.toNNReal_pos.2 hr
  have hlt : prevTime J (K.min' hK) < r.toNNReal := prevTime_lt hr' fun u hu huv ↦ by
    by_contra hru
    have hru : r ≤ u := by
      have := not_lt.1 hru
      exact (Real.toNNReal_le_iff_le_coe).1 this
    exact (K.min'_le u (Finset.mem_filter.2 ⟨hu, hru⟩)).not_gt huv
  have := (Real.lt_toNNReal_iff_coe_lt).1 hlt
  exact this

/-- The integral over `(0, ∞)` of a function that is constant on each interval
`(prevTime J u, u]`, `u ∈ J`, and vanishes after the last element of `J`, is the sum of the
lengths of these intervals times the values. -/
private lemma integral_Ioi_eq_sum_prevTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (J : Finset ℝ≥0) (G : ℝ → E)
    (hG : ∀ u ∈ J, ∀ r ∈ Ioc (prevTime J u : ℝ) u, G r = G u)
    (hG0 : ∀ r, 0 < r → (∀ u ∈ J, (u : ℝ) < r) → G r = 0) :
    ∫ r in Ioi (0 : ℝ), G r = ∑ u ∈ J, ((u : ℝ) - prevTime J u) • G u := by
  have hsub : (⋃ u ∈ J, Ioc (prevTime J u : ℝ) u) ⊆ Ioi 0 :=
    iUnion₂_subset fun u _ r hr ↦ lt_of_le_of_lt (prevTime J u).coe_nonneg hr.1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub,
    integral_biUnion_finset J (fun _ _ ↦ measurableSet_Ioc) (pairwise_disjoint_Ioc_prevTime J)]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioc (hG u hu), setIntegral_const,
      Real.volume_real_Ioc_of_le (by exact_mod_cast prevTime_le J u)]
  · intro u hu
    exact (integrableOn_const (by simp)).congr_fun (fun r hr ↦ (hG u hu r hr).symm)
      measurableSet_Ioc
  · intro r ⟨hr, hrU⟩
    refine hG0 r hr fun u hu ↦ not_le.1 fun hru ↦ hrU ?_
    obtain ⟨v, hv, hrv⟩ := exists_mem_Ioc_prevTime hr ⟨u, hu, hru⟩
    exact mem_iUnion₂.2 ⟨v, hv, hrv⟩

/-- The partial sums `t ↦ ∑_{u ≤ t} y u` of a vector indexed by a finite set of times. -/
private def partialSum (J : Finset ℝ≥0) (y : J → ℝ) (t : J) : ℝ :=
  ∑ u ∈ Finset.univ.filter (· ≤ t), y u

private lemma continuous_partialSum (J : Finset ℝ≥0) : Continuous (partialSum J) :=
  continuous_pi fun _ ↦ by unfold partialSum; fun_prop

namespace LevyTriplet

variable (T : LevyTriplet)

/-- The finite-dimensional law at the times of `J`: the partial sums of independent increments
with laws `μ_{u - prevTime J u}`, `u ∈ J`. -/
private def fdLaw (J : Finset ℝ≥0) : Measure (J → ℝ) :=
  (Measure.pi fun u : J ↦ T.lawAt (u - prevTime J u)).map (partialSum J)

private instance (J : Finset ℝ≥0) : IsProbabilityMeasure (T.fdLaw J) := by
  unfold fdLaw
  infer_instance

/-- The characteristic function of `T.fdLaw J`, along an arbitrary finite family of times
`s k ∈ J` with coefficients `a k`, is `exp ∫_0^∞ ψ(∑_{k, r ≤ s k} a k) dr`. -/
private lemma integral_cexp_fdLaw (J : Finset ℝ≥0) {ι : Type*} [Fintype ι] (s : ι → J)
    (a : ι → ℝ) :
    ∫ x, cexp (↑(∑ k, x (s k) * a k) * I) ∂T.fdLaw J =
      cexp (∫ r in Ioi (0 : ℝ), T.exponent (∑ k, if r ≤ (s k : ℝ) then a k else 0)) := by
  classical
  set b : J → ℝ := fun u ↦ ∑ k, if (u : ℝ) ≤ (s k : ℝ) then a k else 0
  have hsum (y : J → ℝ) : ∑ k, partialSum J y (s k) * a k = ∑ u, y u * b u := by
    simp only [partialSum, b, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Subtype.coe_le_coe, NNReal.coe_le_coe]
    split_ifs <;> ring
  rw [fdLaw, integral_map (continuous_partialSum J).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  simp_rw [hsum, ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun u x ↦ cexp (↑(x * b u) * I))]
  have hfac (u : J) : ∫ x, cexp (↑(x * b u) * I) ∂T.lawAt (u - prevTime J u) =
      cexp (((u - prevTime J u : ℝ≥0) : ℂ) * T.exponent (b u)) := by
    rw [← T.charFun_lawAt, charFun_apply_real]
    congr 1 with x
    push_cast
    ring_nf
  simp_rw [hfac, ← Complex.exp_sum]
  congr 1
  rw [integral_Ioi_eq_sum_prevTime J _ ?_ ?_, ← Finset.sum_coe_sort J]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [NNReal.coe_sub (prevTime_le J u), Complex.real_smul]
  · intro u _ r hr
    refine congrArg T.exponent (Finset.sum_congr rfl fun k _ ↦ if_congr ⟨fun hrk ↦ ?_,
      fun huk ↦ hr.2.trans huk⟩ rfl rfl)
    by_contra huk
    have : (s k : ℝ≥0) ≤ prevTime J u :=
      le_prevTime (s k).property (by exact_mod_cast (not_le.1 huk))
    have : ((s k : ℝ≥0) : ℝ) ≤ prevTime J u := by exact_mod_cast this
    linarith [hr.1]
  · intro r _ hJ
    have hk (k : ι) : ¬r ≤ ((s k : ℝ≥0) : ℝ) := not_le.2 (hJ _ (s k).property)
    simp [hk, exponent_zero]

/-- The finite-dimensional laws `T.fdLaw J` form a projective family. -/
private lemma isProjectiveMeasureFamily_fdLaw :
    IsProjectiveMeasureFamily (α := fun _ : ℝ≥0 ↦ ℝ) T.fdLaw := by
  classical
  intro I J hJI
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [charFunDual_apply, charFunDual_apply,
    integral_map (Finset.measurable_restrict₂ (X := fun _ : ℝ≥0 ↦ ℝ) hJI).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  -- Write `L` in coordinates, `L v = ∑ j, v j * c j`.
  set c : J → ℝ := fun j ↦ L fun i ↦ if j = i then 1 else 0
  have hL (v : J → ℝ) : cexp (↑(L v) * Complex.I) = cexp (↑(∑ j, v j * c j) * Complex.I) := by
    rw [← L.coe_coe, LinearMap.pi_apply_eq_sum_univ]
    simp [c]
  simp only [hL, Finset.restrict₂_def]
  rw [T.integral_cexp_fdLaw J (fun j : J ↦ j) c]
  exact (T.integral_cexp_fdLaw I (fun j : J ↦ ⟨j, hJI j.property⟩) c).symm

/-- The law on the path space `ℝ≥0 → ℝ` with the finite-dimensional laws `T.fdLaw J`, given by
the Kolmogorov extension theorem. -/
private def pathLaw : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit (α := fun _ : ℝ≥0 ↦ ℝ) T.fdLaw T.isProjectiveMeasureFamily_fdLaw

private instance : IsProbabilityMeasure T.pathLaw := by
  unfold pathLaw
  infer_instance

private lemma isProjectiveLimit_pathLaw : IsProjectiveLimit T.pathLaw T.fdLaw :=
  isProjectiveLimit_projectiveLimit _

/-- The characteristic function of `T.pathLaw` along a finite family of times `s k` with
coefficients `a k` is `exp ∫_0^∞ ψ(∑_{k, r ≤ s k} a k) dr`. -/
private lemma integral_cexp_pathLaw {ι : Type*} [Fintype ι] (s : ι → ℝ≥0) (a : ι → ℝ) :
    ∫ ω, cexp (↑(∑ k, ω (s k) * a k) * I) ∂T.pathLaw =
      cexp (∫ r in Ioi (0 : ℝ), T.exponent (∑ k, if r ≤ (s k : ℝ) then a k else 0)) := by
  classical
  have hs (k : ι) : s k ∈ Finset.univ.image s := Finset.mem_image_of_mem s (Finset.mem_univ k)
  have h := T.integral_cexp_fdLaw (Finset.univ.image s) (fun k ↦ ⟨s k, hs k⟩) a
  rw [← T.isProjectiveLimit_pathLaw, integral_map (Finset.measurable_restrict _).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))] at h
  simpa only [Finset.restrict_def] using h

/-- The integral over `(0, ∞)` of `ψ` of a combination of the indicators of pairwise disjoint
intervals `(s k, s' k]` with coefficients `a k` is `∑ k (s' k - s k) ψ(a k)`. -/
private lemma integral_exponent_indicator {ι : Type*} [Fintype ι] {s s' : ι → ℝ≥0}
    (hss' : ∀ k, s k ≤ s' k)
    (hdisj : Pairwise fun k l ↦ Disjoint (Ioc (s k : ℝ) (s' k)) (Ioc (s l : ℝ) (s' l)))
    (a : ι → ℝ) :
    ∫ r in Ioi (0 : ℝ), T.exponent ((∑ k, if r ≤ (s' k : ℝ) then a k else 0) +
      ∑ k, if r ≤ (s k : ℝ) then -a k else 0) =
      ∑ k, ((s' k - s k : ℝ≥0) : ℂ) * T.exponent (a k) := by
  have hk (k : ι) (r : ℝ) : ((if r ≤ (s' k : ℝ) then a k else 0) +
      if r ≤ (s k : ℝ) then -a k else 0) = (Ioc (s k : ℝ) (s' k)).indicator (fun _ ↦ a k) r := by
    have := NNReal.coe_le_coe.2 (hss' k)
    by_cases h1 : r ≤ s k
    · simp [indicator, h1, h1.trans this]
    · by_cases h2 : r ≤ s' k <;> simp [indicator, h1, h2]
  have hpt (r : ℝ) : T.exponent ((∑ k, if r ≤ (s' k : ℝ) then a k else 0) +
      ∑ k, if r ≤ (s k : ℝ) then -a k else 0) =
      ∑ k, (Ioc (s k : ℝ) (s' k)).indicator (fun _ ↦ T.exponent (a k)) r := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hk]
    by_cases hr : ∃ j, r ∈ Ioc (s j : ℝ) (s' j)
    · obtain ⟨j, hj⟩ := hr
      have hother {M : Type} [Zero M] (c : ι → M) (k : ι) (_ : k ∈ Finset.univ) (hkj : k ≠ j) :
          (Ioc (s k : ℝ) (s' k)).indicator (fun _ ↦ c k) r = 0 :=
        indicator_of_notMem (fun hk' ↦ Set.disjoint_left.1 (hdisj hkj) hk' hj) _
      rw [Finset.sum_eq_single j (hother a) (by simp),
        Finset.sum_eq_single j (hother fun k ↦ T.exponent (a k)) (by simp), indicator_of_mem hj,
        indicator_of_mem hj]
    · simp only [not_exists] at hr
      rw [Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (hr k) _,
        Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (hr k) _, exponent_zero]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ ↦ ?_]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.2 (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (s k).coe_nonneg)),
      setIntegral_const,
      Real.volume_real_Ioc_of_le (by exact_mod_cast hss' k), NNReal.coe_sub (hss' k),
      Complex.real_smul]
  · exact ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn

/-- The joint characteristic function of increments of the coordinate process over pairwise
disjoint intervals `(s k, s' k]`. -/
private lemma integral_cexp_sum_sub_pathLaw {ι : Type*} [Fintype ι] {s s' : ι → ℝ≥0}
    (hss' : ∀ k, s k ≤ s' k)
    (hdisj : Pairwise fun k l ↦ Disjoint (Ioc (s k : ℝ) (s' k)) (Ioc (s l : ℝ) (s' l)))
    (a : ι → ℝ) :
    ∫ ω, cexp (↑(∑ k, (ω (s' k) - ω (s k)) * a k) * I) ∂T.pathLaw =
      ∏ k, cexp (((s' k - s k : ℝ≥0) : ℂ) * T.exponent (a k)) := by
  have h := T.integral_cexp_pathLaw (Sum.elim s' s) (Sum.elim a (-a))
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply] at h
  have hω (ω : ℝ≥0 → ℝ) : ∑ k, (ω (s' k) - ω (s k)) * a k =
      ∑ k, ω (s' k) * a k + ∑ k, ω (s k) * -a k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hω]
  -- The decidability instances in `h` still mention `Sum.elim`; `congr!` identifies them.
  rw [h, ← Complex.exp_sum, ← T.integral_exponent_indicator hss' hdisj]
  congr!

/-- The increment `ω t - ω s`, `s ≤ t`, has characteristic function `exp((t - s) ψ)` under
`T.pathLaw`. -/
private lemma charFun_map_sub_pathLaw {s t : ℝ≥0} (hst : s ≤ t) (u : ℝ) :
    charFun (T.pathLaw.map fun ω ↦ ω t - ω s) u =
      cexp (((t - s : ℝ≥0) : ℂ) * T.exponent u) := by
  rw [charFun_apply_real,
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  have h := T.integral_cexp_sum_sub_pathLaw (ι := Unit) (s := fun _ ↦ s) (s' := fun _ ↦ t)
    (fun _ ↦ hst) (Subsingleton.pairwise) (fun _ ↦ u)
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton] at h
  rw [← h]
  congr 1 with ω
  push_cast
  ring_nf

/-- The increment `ω t - ω s`, `s ≤ t`, has triplet `(t - s) • T` under `T.pathLaw`. -/
private lemma hasLevyTriplet_map_sub_pathLaw {s t : ℝ≥0} (hst : s ≤ t) :
    HasLevyTriplet (T.pathLaw.map fun ω ↦ ω t - ω s) ((t - s) • T) :=
  hasLevyTriplet_iff.2 fun u ↦ by rw [T.charFun_map_sub_pathLaw hst, exponent_smul]

/-- Under `T.pathLaw`, the coordinate at time `0` vanishes almost surely. -/
private lemma ae_eval_zero_pathLaw : ∀ᵐ ω ∂T.pathLaw, ω 0 = 0 := by
  have hmap : T.pathLaw.map (fun ω ↦ ω 0) = Measure.dirac 0 := by
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    rw [charFun_dirac, charFun_apply_real, integral_map (measurable_pi_apply 0).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    have h := T.integral_cexp_pathLaw (ι := Unit) (fun _ ↦ 0) (fun _ ↦ u)
    have hzero : ∫ r in Ioi (0 : ℝ), T.exponent (∑ _ : Unit, if r ≤ ((0 : ℝ≥0) : ℝ) then u else 0)
        = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun r hr ↦ by
        simp [not_le.2 (show (0 : ℝ) < r from hr), exponent_zero]]
      simp
    rw [hzero] at h
    simp only [Finset.univ_unique, Finset.sum_singleton, Complex.exp_zero] at h
    simp only [inner_zero_left, ofReal_zero, zero_mul, Complex.exp_zero]
    rw [← h]
    congr 1 with ω
    push_cast
    ring_nf
  have : ∀ᵐ x ∂T.pathLaw.map (fun ω ↦ ω 0), x = 0 := by
    rw [hmap]
    exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable this

/-- The coordinate at time `t` has triplet `t • T` under `T.pathLaw`. -/
private lemma hasLevyTriplet_map_eval_pathLaw (t : ℝ≥0) :
    HasLevyTriplet (T.pathLaw.map fun ω ↦ ω t) (t • T) := by
  have h : T.pathLaw.map (fun ω ↦ ω t) = T.pathLaw.map (fun ω ↦ ω t - ω 0) :=
    Measure.map_congr (by filter_upwards [T.ae_eval_zero_pathLaw] with ω hω; simp [hω])
  simpa [h] using T.hasLevyTriplet_map_sub_pathLaw (s := 0) (t := t) zero_le

/-- The coordinate process has independent increments under `T.pathLaw`. -/
private lemma hasIndepIncrements_pathLaw :
    HasIndepIncrements (fun t (ω : ℝ≥0 → ℝ) ↦ ω t) T.pathLaw := by
  classical
  intro n t ht
  have hmono (k : Fin n) : t k.castSucc ≤ t k.succ := ht (Fin.castSucc_le_succ k)
  have hdisj : Pairwise fun k l : Fin n ↦
      Disjoint (Ioc (t k.castSucc : ℝ) (t k.succ)) (Ioc (t l.castSucc : ℝ) (t l.succ)) := by
    have key {k l : Fin n} (hkl : k < l) :
        Disjoint (Ioc (t k.castSucc : ℝ) (t k.succ)) (Ioc (t l.castSucc : ℝ) (t l.succ)) := by
      have : (t k.succ : ℝ) ≤ t l.castSucc := by exact_mod_cast ht (Fin.succ_le_castSucc_iff.2 hkl)
      exact Set.disjoint_left.2 fun r hr hr' ↦ by linarith [hr.2, hr'.1]
    intro k l hkl
    rcases lt_or_gt_of_ne hkl with h | h
    · exact key h
    · exact (key h).symm
  rw [iIndepFun_iff_charFunDual_pi fun k ↦ by fun_prop]
  intro L
  -- Write `L` in coordinates, `L v = ∑ k, v k * c k`.
  set c : Fin n → ℝ := fun k ↦ L fun i ↦ if k = i then 1 else 0
  have hLv (v : Fin n → ℝ) : L v = ∑ k, v k * c k := by
    rw [← L.coe_coe, LinearMap.pi_apply_eq_sum_univ]
    simp [c]
  rw [charFunDual_apply,
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [hLv]
  rw [T.integral_cexp_sum_sub_pathLaw hmono hdisj]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← T.charFun_map_sub_pathLaw (hmono k), charFunDual_apply, charFun_apply_real]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, hLv,
    Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1 with x
  push_cast
  ring_nf

/-- The increment `ω (s + t) - ω s` has the law of `ω t` under `T.pathLaw`. -/
private lemma identDistrib_eval_add_sub_pathLaw (s t : ℝ≥0) :
    IdentDistrib (fun ω : ℝ≥0 → ℝ ↦ ω (s + t) - ω s) (fun ω ↦ ω t) T.pathLaw T.pathLaw where
  aemeasurable_fst := by fun_prop
  aemeasurable_snd := (measurable_pi_apply t).aemeasurable
  map_eq := by
    refine (T.hasLevyTriplet_map_sub_pathLaw le_self_add).measure_eq ?_
    simpa using T.hasLevyTriplet_map_eval_pathLaw t

/-- Under `T.pathLaw`, the probability that `ω t` and `ω s`, `s ≤ t`, are `ε` apart is
controlled by the characteristic function `exp((t - s) ψ)` of the increment. -/
private lemma measureReal_le_dist_le {ε : ℝ} (hε : 0 < ε) {s t : ℝ≥0} (hst : s ≤ t) :
    T.pathLaw.real {ω | ε ≤ dist (ω t) (ω s)} ≤
      2⁻¹ * (ε / 2) * ‖∫ u in (-2 * (ε / 2)⁻¹)..(2 * (ε / 2)⁻¹),
        1 - cexp (((t - s : ℝ≥0) : ℂ) * T.exponent u)‖ := by
  have hmeas : Measurable fun ω : ℝ≥0 → ℝ ↦ ω t - ω s := by fun_prop
  calc T.pathLaw.real {ω | ε ≤ dist (ω t) (ω s)}
      ≤ T.pathLaw.real ((fun ω ↦ ω t - ω s) ⁻¹' {x | ε / 2 < |x|}) := by
        refine measureReal_mono fun ω (hω : ε ≤ dist (ω t) (ω s)) ↦ ?_
        rw [Real.dist_eq] at hω
        exact (by linarith : ε / 2 < |ω t - ω s|)
    _ = (T.pathLaw.map fun ω ↦ ω t - ω s).real {x | ε / 2 < |x|} :=
        (map_measureReal_apply hmeas
          (measurableSet_lt measurable_const continuous_abs.measurable)).symm
    _ ≤ _ := by
        have := (T.hasLevyTriplet_map_sub_pathLaw hst).isProbabilityMeasure
        refine (measureReal_abs_gt_le_integral_charFun (by positivity)).trans_eq ?_
        simp_rw [T.charFun_map_sub_pathLaw hst]

/-- The coordinate process is continuous in probability under `T.pathLaw`. -/
private lemma tendstoInMeasure_pathLaw (t : ℝ≥0) :
    TendstoInMeasure T.pathLaw (fun t (ω : ℝ≥0 → ℝ) ↦ ω t) (𝓝 t) fun ω ↦ ω t := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  set B : ℝ → ℝ := fun h ↦ 2⁻¹ * (ε / 2) *
    ‖∫ u in (-2 * (ε / 2)⁻¹)..(2 * (ε / 2)⁻¹), 1 - cexp ((h : ℂ) * T.exponent u)‖
  have hB : Continuous B := continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop (disch := exact T.continuous_exponent)) _ _).norm
  have hlim : Tendsto (fun s : ℝ≥0 ↦ B (dist s t)) (𝓝 t) (𝓝 0) := by
    have : B 0 = 0 := by simp [B]
    rw [← this]
    have hd := (tendsto_id (x := 𝓝 t)).dist (tendsto_const_nhds (x := t))
    rw [dist_self] at hd
    exact (hB.tendsto 0).comp hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ measureReal_nonneg) fun s ↦ ?_
  rcases le_total t s with hts | hst
  · have := T.measureReal_le_dist_le hε hts
    rwa [NNReal.coe_sub hts, ← abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hts)),
      ← NNReal.dist_eq] at this
  · have := T.measureReal_le_dist_le hε hst
    have hset : {ω : ℝ≥0 → ℝ | ε ≤ dist (ω t) (ω s)} = {ω | ε ≤ dist (ω s) (ω t)} := by
      simp_rw [dist_comm (_ : ℝ)]
    rw [hset] at this
    rwa [NNReal.coe_sub hst, ← abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)),
      ← NNReal.dist_eq, dist_comm] at this

end LevyTriplet

/-- **Existence in law of Lévy processes.** For every Lévy–Khintchine triplet `T` there is a
probability measure `Q` on the path space `ℝ≥0 → ℝ`, with the product σ-algebra, under which the
coordinate process `(ω ↦ ω t)_t` is a Lévy process in law whose law at time `1` has triplet
`T`. -/
theorem exists_isLevyProcessInLaw (T : LevyTriplet) :
    ∃ Q : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure Q ∧
      IsLevyProcessInLaw (fun t ω ↦ ω t) Q ∧ HasLevyTriplet (Q.map fun ω ↦ ω 1) T :=
  ⟨T.pathLaw, inferInstance,
    { measurable := measurable_pi_apply
      ae_eval_zero := T.ae_eval_zero_pathLaw
      hasIndepIncrements := T.hasIndepIncrements_pathLaw
      identDistrib_eval_add_sub := T.identDistrib_eval_add_sub_pathLaw
      tendstoInMeasure := T.tendstoInMeasure_pathLaw },
    by simpa using T.hasLevyTriplet_map_eval_pathLaw 1⟩

end TauCeti
