/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.MeanInequalities.Pow
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Integrability on pieces of a space

Let `G` be a topological space with a measurable structure in which open sets are measurable. A
function that agrees on an open set `U` of finite measure with `Φ ∘ π`, for a locally constant map
`π : U → R` to a finite type, is a simple function on `U` for the pulled-back measure, hence
integrable on `U` (`MeasureTheory.integrableOn_of_eq_comp`).

On a set of finite measure, integrability of `v ^ s`, `s > 0`, for `v ≥ 0` gives integrability of
`(v + N) ^ s` for every constant `N ≥ 0` (`MeasureTheory.IntegrableOn.add_const_rpow`).

An almost everywhere finitely strongly measurable function, on an arbitrary measure space, is
integrable on each piece of a countable measurable partition of a set off which it vanishes almost
everywhere (`MeasureTheory.AEFinStronglyMeasurable.exists_pairwise_disjoint_integrableOn`). This
reduces statements about such functions to statements about integrable ones, piece by piece.

A map into a Borel space that is continuous at almost every point is almost everywhere measurable,
with no measurability hypothesis (`TauCeti.aemeasurable_of_ae_continuousAt`): its continuity set has
full measure, hence is null-measurable, and Mathlib's `ContinuousOn.aemeasurable₀` applies. This is
what lets the mapping theorem of weak convergence push laws forward along maps that are only
continuous at almost every point of the limit law.

A map continuous on a set `U` is integrable on the sublevel set `{x ∈ U | f x < t}` when
`{x ∈ U | f x ≤ t}` is compact (`ContinuousOn.integrableOn_sep_lt`), and a density `ψ(f) e` cut off
beyond a compact sublevel set is integrable on `U`
(`TauCeti.integrableOn_comp_mul_of_isCompact_sep_le`).

A locally constant map to a vector space without a topology has an integral over a compact set, a
vector that is characterized by its images under linear maps to Banach spaces
(`IsLocallyConstant.exists_forall_setIntegral_apply_eq`).
-/

public section

open Function Set

namespace MeasureTheory

/-- Weighting a zero extension is integrable exactly when the weighted function is
integrable on the null-measurable set. The weight need not be measurable. -/
theorem integrable_smul_indicator_iff {α R E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [ESeminormedAddMonoid E] [SMulZeroClass R E]
    {μ : Measure α} {s : Set α}
    {w : α → R} {f : α → E} (hs : NullMeasurableSet s μ) :
    Integrable (fun x ↦ w x • s.indicator f x) μ ↔ IntegrableOn (fun x ↦ w x • f x) s μ := by
  simp_rw [← Set.indicator_smul_apply]
  exact integrable_indicator_iff₀ hs

/-- Integrability of the square implies integrability of the identity outside `[-a, a]`
for `a > 0`, where `|x| ≤ a⁻¹ x²`. -/
theorem IntegrableOn.id_compl_Icc_of_sq {μ : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (h : IntegrableOn (fun x ↦ x ^ 2) (Icc (-a) a)ᶜ μ) :
    IntegrableOn id (Icc (-a) a)ᶜ μ := by
  refine (h.const_mul a⁻¹).mono' (by fun_prop)
    ((ae_restrict_iff' measurableSet_Icc.compl).2 (ae_of_all _ fun x hx ↦ ?_))
  rw [mem_compl_Icc_neg_self_iff] at hx
  rw [id, Real.norm_eq_abs, le_inv_mul_iff₀ ha, ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right hx.le (abs_nonneg x)

/-- If `v, N ≥ 0` and `v ^ s`, `s > 0`, is integrable on a set `B` of finite measure, then so is
`(v + N) ^ s`. -/
theorem IntegrableOn.add_const_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X} {v : X → ℝ}
    {B : Set X} {s N : ℝ} (hint : IntegrableOn (fun x ↦ v x ^ s) B μ) (hs : 0 < s) (hN : 0 ≤ N)
    (hB : μ B ≠ ⊤) (hv₀ : ∀ᵐ x ∂μ.restrict B, 0 ≤ v x) :
    IntegrableOn (fun x ↦ (v x + N) ^ s) B μ := by
  -- `v = (v ^ s) ^ (1 / s)` is measurable.
  have hv : AEMeasurable v (μ.restrict B) :=
    (hint.aestronglyMeasurable.aemeasurable.pow_const s⁻¹).congr
      (hv₀.mono fun x hx ↦ Real.rpow_rpow_inv hx hs.ne')
  refine Integrable.mono'
    ((hint.add (integrableOn_const (C := N ^ s) hB)).const_mul (2 ^ (max s 1 - 1)))
    ((hv.add_const N).pow_const s).aestronglyMeasurable ?_
  filter_upwards [hv₀] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg hx hN) s)]
  exact Real.rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow hx hN hs.le

variable {G R E : Type*} [MeasurableSpace G] {μ : Measure G} [NormedAddCommGroup E]
  [TopologicalSpace G] [OpensMeasurableSpace G]

/-- In a space whose open sets are measurable, a function that agrees on an open set `U` of finite
measure with a function of a locally constant map `π : U → R` to a finite type is integrable on
`U`. -/
theorem integrableOn_of_eq_comp [Finite R] {U : Set G} (hU : IsOpen U) (hμU : μ U ≠ ⊤)
    {π : U → R} (hπ : IsLocallyConstant π) {f : G → E} {Φ : R → E}
    (hf : ∀ x : U, f x = Φ (π x)) : IntegrableOn f U μ := by
  have : IsFiniteMeasure (μ.comap Subtype.val) :=
    ⟨by
      rw [comap_subtypeVal_apply hU.measurableSet, Set.image_univ, Subtype.range_coe]
      exact hμU.lt_top⟩
  -- `π` is a simple function on `U`: its fibres are open and its range is finite
  let p : SimpleFunc U R := ⟨π, fun r ↦ (hπ.isOpen_fiber r).measurableSet, Set.toFinite _⟩
  have hp : ⇑p = π := SimpleFunc.coe_mk _ _ _
  have hfp : f ∘ Subtype.val = p.map Φ := by
    rw [SimpleFunc.coe_map, hp]
    exact funext hf
  rw [integrableOn_iff_comap_subtypeVal hU.measurableSet, hfp]
  exact (p.map Φ).integrable_of_isFiniteMeasure

/-- An almost everywhere finitely strongly measurable function vanishes almost everywhere off the
union of a sequence of pairwise disjoint measurable sets, on each of which it is integrable. The
measure is arbitrary. -/
theorem AEFinStronglyMeasurable.exists_pairwise_disjoint_integrableOn {α : Type*}
    [MeasurableSpace α] {ν : Measure α} {f : α → E} (hf : AEFinStronglyMeasurable f ν) :
    ∃ D : ℕ → Set α, (∀ n, MeasurableSet (D n)) ∧ Pairwise (Disjoint on D) ∧
      f =ᵐ[ν.restrict (⋃ n, D n)ᶜ] 0 ∧ ∀ n, IntegrableOn f (D n) ν := by
  obtain ⟨t, ht, hft, htσ⟩ := hf.exists_set_sigmaFinite
  have hg := hf.finStronglyMeasurable_mk.stronglyMeasurable
  -- Spanning sets of finite `ν.restrict t`-measure on which a representative is bounded by `n`.
  obtain ⟨s, hs, hsU⟩ := exists_spanning_measurableSet_le hg.nnNorm.measurable (ν.restrict t)
  set P : ℕ → Set α := fun n ↦ t ∩ s n
  have hPm : ∀ n, MeasurableSet (P n) := fun n ↦ ht.inter (hs n).1
  have hPt : ⋃ n, P n = t := by rw [← inter_iUnion, hsU, inter_univ]
  refine ⟨disjointed P, MeasurableSet.disjointed hPm, disjoint_disjointed P, by
    rwa [iUnion_disjointed, hPt], fun n ↦ (IntegrableOn.mono_set ?_ (disjointed_subset P n))⟩
  -- Each piece has finite measure, and `f` is bounded by `n` almost everywhere on it.
  refine Measure.integrableOn_of_bounded (M := n) ?_
    (hg.aestronglyMeasurable.congr hf.ae_eq_mk.symm) ?_
  · rw [show P n = s n ∩ t from inter_comm _ _, ← Measure.restrict_apply (hs n).1]
    exact (hs n).2.1.ne
  · filter_upwards [ae_restrict_of_ae hf.ae_eq_mk, ae_restrict_mem (hPm n)] with a ha haP
    exact ha ▸ NNReal.coe_le_coe.2 ((hs n).2.2 a haP.2)

end MeasureTheory

open MeasureTheory Metric in
/-- A function continuous on a compact closed ball is integrable on the corresponding open ball
for any measure finite on compact sets. -/
theorem ContinuousOn.integrableOn_ball {X E : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup E] {f : X → E} {x : X} {r : ℝ} (hf : ContinuousOn f (closedBall x r)) :
    IntegrableOn f (ball x r) μ :=
  hf.integrableOn_of_subset_isCompact (isCompact_closedBall x r) measurableSet_ball
    ball_subset_closedBall measure_ball_ne_top

open MeasureTheory in
/-- A map continuous on `U` is integrable on the sublevel set `{x ∈ U | f x < t}` when
`{x ∈ U | f x ≤ t}` is compact. -/
theorem ContinuousOn.integrableOn_sep_lt {X α F : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [Preorder α] [NormedAddCommGroup F] {U : Set X} {f : X → α} {e : X → F} {t : α}
    (he : ContinuousOn e U) (hK : IsCompact {x ∈ U | f x ≤ t}) :
    IntegrableOn e {x ∈ U | f x < t} μ :=
  ((he.mono (sep_subset _ _)).integrableOn_compact hK).mono_set fun _ hx ↦ ⟨hx.1, hx.2.le⟩

namespace TauCeti

open MeasureTheory

/-- A map into a Borel space that is continuous at almost every point is almost everywhere
measurable. -/
theorem aemeasurable_of_ae_continuousAt {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {f : X → Y} (hf : ∀ᵐ x ∂μ, ContinuousAt f x) : AEMeasurable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (s := {x | ContinuousAt f x}) hf]
  have hs : NullMeasurableSet {x | ContinuousAt f x} μ := by
    simpa only [Set.compl_ofPred, not_not] using (NullMeasurableSet.of_null (ae_iff.1 hf)).compl
  exact (continuousOn_of_forall_continuousAt fun _ hx ↦ hx).aemeasurable₀ hs

/-- A density `ψ(f) e`, for a cutoff `ψ` vanishing beyond `ρ`, is integrable on a measurable
set `U` when the sublevel set `{x ∈ U | f x ≤ ρ}` is compact. -/
theorem integrableOn_comp_mul_of_isCompact_sep_le {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {U : Set X} {f e : X → ℝ} {ψ : ℝ → ℝ} {ρ : ℝ} (hU : MeasurableSet U) (hf : ContinuousOn f U)
    (he : ContinuousOn e U) (hψ : Continuous ψ) (hψρ : ∀ s, ρ < s → ψ s = 0)
    (hK : IsCompact {x ∈ U | f x ≤ ρ}) :
    IntegrableOn (fun x ↦ ψ (f x) * e x) U μ := by
  have hc : ContinuousOn (fun x ↦ ψ (f x) * e x) U := by fun_prop
  refine ((hc.mono (sep_subset _ _)).integrableOn_compact hK).of_forall_sdiff_eq_zero
    hU fun x hx ↦ ?_
  simp [hψρ _ (not_le.1 fun h ↦ hx.2 ⟨hx.1, h⟩)]

end TauCeti

open MeasureTheory in
/-- **Integrals of linear functions of a locally constant map.** A locally constant map `φ` to a
real vector space takes finitely many values on a compact set `D`, so there is a vector `v`, the
integral of `φ` over `D`, with `∫ x in D, L (φ x) = L v` for every linear map `L` to a Banach space.
No topology on the vector space is needed. -/
theorem IsLocallyConstant.exists_forall_setIntegral_apply_eq {X V : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [AddCommGroup V] [Module ℝ V] {φ : X → V}
    (hφ : IsLocallyConstant φ) {D : Set X} (hD : IsCompact D) (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] :
    ∃ v : V, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (L : V →ₗ[ℝ] E), ∫ x in D, L (φ x) ∂μ = L v := by
  have hfin := hφ.finite_image_of_isCompact hD
  have hm (w : V) : MeasurableSet (φ ⁻¹' {w}) := (hφ.isOpen_fiber w).measurableSet
  refine ⟨∑ w ∈ hfin.toFinset, (μ.restrict D).real (φ ⁻¹' {w}) • w, fun {E} _ _ _ L ↦ ?_⟩
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hD.measure_lt_top⟩
  have hU : ∀ᵐ x ∂μ.restrict D, x ∈ ⋃ w ∈ hfin.toFinset, φ ⁻¹' {w} := by
    rw [ae_iff, ← Set.compl_def, Measure.restrict_apply
      (Finset.measurableSet_biUnion _ fun w _ ↦ hm w).compl]
    refine measure_mono_null (fun x hx ↦ hx.1 ?_) measure_empty
    exact Set.mem_iUnion₂.2 ⟨φ x, hfin.mem_toFinset.2 ⟨x, hx.2, rfl⟩, rfl⟩
  have hconst (w : V) : Set.EqOn (fun x ↦ L (φ x)) (fun _ ↦ L w) (φ ⁻¹' {w}) :=
    fun x hx ↦ congrArg L hx
  rw [← Measure.restrict_eq_self_of_ae_mem hU,
    integral_biUnion_finset _ (fun w _ ↦ hm w) (fun w _ w' _ hw ↦ ?_) (fun w _ ↦ ?_), map_sum]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [setIntegral_congr_fun (hm w) (hconst w), setIntegral_const, map_smul,
      Measure.restrict_eq_self_of_ae_mem hU]
  · exact Set.disjoint_left.2 fun x hx hx' ↦ hw (hx.symm.trans hx')
  · exact (integrableOn_congr_fun (hconst w) (hm w)).2 integrableOn_const
