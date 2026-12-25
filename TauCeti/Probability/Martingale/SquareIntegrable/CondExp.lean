/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpLp
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
public import TauCeti.Probability.Martingale.SquareIntegrable.Space
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.Convergence.UniformIntegrable
import TauCeti.Probability.Martingale.Quasimartingale
import TauCeti.Probability.Martingale.RightLimit
import TauCeti.Probability.Martingale.SquareIntegrable.Complete
import TauCeti.Topology.Order.LeftRight

/-!
# The square-integrable martingale closed by a random variable

Let `E` be a Banach space, `P` a finite measure and `𝓕` a filtration satisfying the usual
conditions: it is right-continuous and contains the null sets. For `ξ ∈ L²(P; E)`, the martingale
`t ↦ E[ξ | 𝓕_t]` has a modification all of whose paths are càdlàg. This modification is unique up to
indistinguishability, so that it defines an element of the space `ℳ²(E)` of square-integrable
martingales, which depends linearly and continuously on `ξ`.

This is how the elements of `ℳ²(E)` are constructed in practice. For a Hilbert space `E`, the
martingale is recovered from its terminal value in this way: see
`TauCeti.Probability.Martingale.SquareIntegrable.TerminalValue`.

If `E` has the Radon–Nikodým property, for instance if `E` is a Hilbert space, then every martingale
bounded in `L²` is closed by a random variable in `L²`, and therefore has a càdlàg modification.

The space `E` need not be separable. The time index is any linear order whose order topology is
second countable; it need not have a least element.

## Main declarations

* `TauCeti.SquareIntegrable.ofL2`: the càdlàg version of `t ↦ E[ξ | 𝓕_t]`, as a continuous linear
  map from `L²(P; E)` to `ℳ²(E)`.
* `TauCeti.SquareIntegrable.coeFn_ofL2`, `TauCeti.SquareIntegrable.eq_ofL2_iff`: it is characterized
  by `ofL2 ξ t = E[ξ | 𝓕_t]` almost surely, for every `t`.
* `MeasureTheory.MemLp.exists_isSquareIntegrable_ae_eq_condExp`: the existence of the càdlàg
  version, for functions.
* `MeasureTheory.Martingale.exists_isSquareIntegrable_ae_eq`: a martingale bounded in `L²`, with
  values in a space with the Radon–Nikodým property, has a modification which is a square-integrable
  martingale.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-! ### Real martingales -/

/-- Along a countable set of times, almost every path of a real martingale has one-sided limits at
all times. -/
private theorem ae_forall_exists_tendsto {X : ι → Ω → ℝ} (hX : Martingale X 𝓕 P) {T : Set ι}
    (hT : T.Countable) : ∀ᵐ ω ∂P, ∀ x, (∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi x] x) (𝓝 y)) ∧
      ∃ y, Tendsto (X · ω) (𝓝[T ∩ Iio x] x) (𝓝 y) := by
  cases isEmpty_or_nonempty ι
  · exact .of_forall fun _ ↦ isEmptyElim
  -- The paths are regular between `r n` and `d n`, where `r n → -∞` and `d n → ∞`.
  obtain ⟨r, -, hr⟩ := exists_seq_antitone_tendsto_atTop_atBot ι
  obtain ⟨d, -, hd⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  filter_upwards [ae_all_iff.2 fun n ↦ hX.submartingale.ae_mem_regularitySet
    (hT.mono inter_subset_left) (inter_subset_right (s := T) (t := Ici (r n))) (d n)] with ω hω x
  have hreg (n : ℕ) := isRegularityFamily_regularitySet (T ∩ Ici (r n)) X
  refine ⟨?_, ?_⟩
  · obtain hTx | ⟨s, -, hxs⟩ := (T ∩ Ioi x).eq_empty_or_nonempty
    · simp [hTx]
    obtain ⟨n, hrn, hdn⟩ := ((hr.eventually_le_atBot x).and (hd.eventually_ge_atTop s)).exists
    obtain ⟨y, hy⟩ := (hreg n).exists_tendsto_nhdsGT (lt_of_lt_of_le hxs hdn) (hω n)
    exact ⟨y, hy.mono_left <| nhdsWithin_mono _ fun u hu ↦ ⟨⟨hu.1, hrn.trans hu.2.le⟩, hu.2⟩⟩
  · obtain hTx | ⟨s, -, hsx⟩ := (T ∩ Iio x).eq_empty_or_nonempty
    · simp [hTx]
    obtain ⟨n, hrn, hdn⟩ := ((hr.eventually_le_atBot s).and (hd.eventually_ge_atTop x)).exists
    obtain ⟨y, hy⟩ := (hreg n).exists_tendsto_nhdsLT hdn (hω n)
    refine ⟨y, hy.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hsx)]
      with u hu hsu using ⟨⟨hu.1, hrn.trans hsu.le⟩, hu.2⟩

/-- For a real random variable `ξ ∈ L²`, the martingale `t ↦ E[ξ | 𝓕_t]` has a càdlàg version. -/
private theorem exists_isSquareIntegrable_ae_eq_condExp_real [𝓕.IsRightContinuous]
    [𝓕.IsComplete P] {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P) :
    ∃ Y : ι → Ω → ℝ, IsSquareIntegrable Y 𝓕 P ∧ ∀ t, Y t =ᵐ[P] P[ξ | 𝓕 t] := by
  obtain ⟨T, hT, hTd, hT'⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  have hlim := ae_forall_exists_tendsto (martingale_condExp ξ 𝓕 P) hT
  obtain ⟨Y, hY, hYc, hYξ⟩ := (martingale_condExp ξ 𝓕 P).exists_isCadlag_ae_eq hT hTd hT'
    (hlim.mono fun ω hω t ↦ (hω t).1) (hlim.mono fun ω hω t ↦ (hω t).2)
  exact ⟨Y, hY.stronglyAdapted.isSquareIntegrable_of_ae_eq_condExp hYc hξ hYξ, hYξ⟩

namespace SquareIntegrable

/-! ### Existence -/

/-- The classes `ξ ∈ L²(P; E)` for which `t ↦ E[ξ | 𝓕_t]` has a version in `ℳ²(E)` form a closed
set, because `ℳ²(E)` is complete and conditional expectations are contractions. -/
private theorem isClosed_setOf_exists_evalL2_eq [𝓕.IsComplete P] :
    IsClosed {ξ : Lp E 2 P | ∃ X : SquareIntegrable E P 𝓕,
      ∀ t, evalL2 E P 𝓕 t X = condExpLpCLM ℝ 2 (𝓕 t) P ξ} := by
  refine IsSeqClosed.isClosed fun ξ η hξ hη ↦ ?_
  choose X hX using hξ
  have hle (m n : ℕ) : dist (X m) (X n) ≤ dist (ξ m) (ξ n) := by
    rw [dist_eq_norm, dist_eq_norm, norm_le_iff (norm_nonneg _)]
    intro t
    rw [map_sub, hX, hX, ← map_sub]
    exact norm_condExpLpCLM_apply_le _
  obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_iff_tendsto_dist_atTop_0.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ hle p.1 p.2)
      (cauchySeq_iff_tendsto_dist_atTop_0.1 hη.cauchySeq)
  refine ⟨Y, fun t ↦ tendsto_nhds_unique (((evalL2 E P 𝓕 t).continuous.tendsto Y).comp hY) ?_⟩
  exact (((condExpLpCLM ℝ 2 (𝓕 t) P).continuous.tendsto η).comp hη).congr fun n ↦ (hX n t).symm

/-- Every `ξ ∈ L²(P; E)` closes an element of `ℳ²(E)`. -/
private theorem exists_evalL2_eq_condExpLpCLM [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (ξ : Lp E 2 P) : ∃ X : SquareIntegrable E P 𝓕,
      ∀ t, evalL2 E P 𝓕 t X = condExpLpCLM ℝ 2 (𝓕 t) P ξ := by
  -- This holds for the indicators `1_A c`, by the real case; the set of such `ξ` is a closed
  -- subspace.
  induction ξ using Lp.induction ENNReal.ofNat_ne_top (p := 2) with
  | @indicatorConst c s hs hμs =>
    let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight c
    have h1 : MemLp (s.indicator fun _ ↦ (1 : ℝ)) 2 P :=
      (memLp_const 1).indicator hs.nullMeasurableSet
    obtain ⟨Y, hY, hYs⟩ := exists_isSquareIntegrable_ae_eq_condExp_real (𝓕 := 𝓕) h1
    have hLs : L ∘ s.indicator (fun _ ↦ (1 : ℝ)) = s.indicator fun _ ↦ c := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [L, hω]
    refine ⟨mk _ (hY.continuousLinearMap_comp L).isAESquareIntegrable, fun t ↦ Lp.ext ?_⟩
    rw [evalL2_mk, Lp.simpleFunc.coe_indicatorConst]
    refine (MemLp.coeFn_toLp _).trans (.trans ?_ (coeFn_condExpLpCLM _).symm)
    refine .trans ?_ (condExp_congr_ae (hLs ▸ indicatorConstLp_coeFn.symm))
    exact ((hYs t).fun_comp L).trans (L.comp_condExp_comm (h1.integrable one_le_two))
  | add hf hg _ hf' hg' =>
    obtain ⟨X, hX⟩ := hf'
    obtain ⟨Y, hY⟩ := hg'
    exact ⟨X + Y, fun t ↦ by rw [map_add, map_add, hX, hY]⟩
  | isClosed => exact isClosed_setOf_exists_evalL2_eq

/-! ### The martingale closed by a random variable -/

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P]

variable (E P 𝓕) in
/-- The element of `ℳ²(E)` closed by `ξ ∈ L²(P; E)`, that is the càdlàg version of the martingale
`t ↦ E[ξ | 𝓕_t]`, as a continuous linear map from `L²(P; E)` to `ℳ²(E)`. The filtration satisfies
the usual conditions. -/
def ofL2 : Lp E 2 P →L[ℝ] SquareIntegrable E P 𝓕 :=
  LinearMap.mkContinuous
    { toFun ξ := (exists_evalL2_eq_condExpLpCLM ξ).choose
      map_add' ξ η := ext_evalL2 fun t ↦ by
        rw [(exists_evalL2_eq_condExpLpCLM (ξ + η)).choose_spec t, map_add, map_add,
          (exists_evalL2_eq_condExpLpCLM ξ).choose_spec t,
          (exists_evalL2_eq_condExpLpCLM η).choose_spec t]
      map_smul' c ξ := ext_evalL2 fun t ↦ by
        rw [(exists_evalL2_eq_condExpLpCLM (c • ξ)).choose_spec t, RingHom.id_apply, map_smul,
          map_smul, (exists_evalL2_eq_condExpLpCLM ξ).choose_spec t] }
    1 fun ξ ↦ (norm_le_iff (by positivity)).2 fun t ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk,
        (exists_evalL2_eq_condExpLpCLM ξ).choose_spec t]
      exact norm_condExpLpCLM_apply_le ξ

/-- The value at time `t` of the martingale closed by `ξ` is `E[ξ | 𝓕_t]`, in `L²(P; E)`. -/
@[simp]
theorem evalL2_ofL2 (ξ : Lp E 2 P) (t : ι) :
    evalL2 E P 𝓕 t (ofL2 E P 𝓕 ξ) = condExpLpCLM ℝ 2 (𝓕 t) P ξ :=
  (exists_evalL2_eq_condExpLpCLM ξ).choose_spec t

/-- The value at time `t` of the martingale closed by `ξ` is almost surely `E[ξ | 𝓕_t]`. -/
theorem coeFn_ofL2 (ξ : Lp E 2 P) (t : ι) : ofL2 E P 𝓕 ξ t =ᵐ[P] P[ξ | 𝓕 t] :=
  (coeFn_evalL2 t _).symm.trans <| by
    rw [evalL2_ofL2]
    exact coeFn_condExpLpCLM ξ

/-- An element of `ℳ²(E)` is the martingale closed by `ξ` iff it is a version of
`t ↦ E[ξ | 𝓕_t]`. -/
theorem eq_ofL2_iff {X : SquareIntegrable E P 𝓕} {ξ : Lp E 2 P} :
    X = ofL2 E P 𝓕 ξ ↔ ∀ t, X t =ᵐ[P] P[ξ | 𝓕 t] := by
  refine ⟨fun h t ↦ h ▸ coeFn_ofL2 ξ t, fun h ↦ ext_evalL2 fun t ↦ Lp.ext ?_⟩
  rw [evalL2_ofL2]
  exact (coeFn_evalL2 t X).trans ((h t).trans (coeFn_condExpLpCLM ξ).symm)

variable (E P 𝓕) in
/-- The map from `ξ` to the martingale it closes is a contraction from `L²(P; E)` to `ℳ²(E)`. -/
theorem norm_ofL2_le : ‖ofL2 E P 𝓕‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end SquareIntegrable

/-! ### Càdlàg modifications of martingales bounded in `L²` -/

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- Under the usual conditions, the martingale `t ↦ E[ξ | 𝓕_t]` closed by a random variable
`ξ ∈ L²` with values in a Banach space has a modification which is a square-integrable martingale.
All paths of this modification are càdlàg. -/
theorem _root_.MeasureTheory.MemLp.exists_isSquareIntegrable_ae_eq_condExp {ξ : Ω → E}
    (hξ : MemLp ξ 2 P) :
    ∃ Y : ι → Ω → E, IsSquareIntegrable Y 𝓕 P ∧ ∀ t, Y t =ᵐ[P] P[ξ | 𝓕 t] :=
  ⟨_, (SquareIntegrable.ofL2 E P 𝓕 (hξ.toLp ξ)).isSquareIntegrable, fun t ↦
    (SquareIntegrable.coeFn_ofL2 _ t).trans (condExp_congr_ae hξ.coeFn_toLp)⟩

omit [CompleteSpace E] in
/-- **Càdlàg modification of a martingale bounded in `L²`.** Under the usual conditions, a
martingale bounded in `L²`, with values in a space with the Radon–Nikodým property, has a
modification which is a square-integrable martingale. All paths of this modification are càdlàg. -/
theorem _root_.MeasureTheory.Martingale.exists_isSquareIntegrable_ae_eq (hE : HasRNP E)
    {X : ι → Ω → E} (hX : Martingale X 𝓕 P) (hbdd : ⨆ t, eLpNorm (X t) 2 P ≠ ∞) :
    ∃ Y : ι → Ω → E, IsSquareIntegrable Y 𝓕 P ∧ ∀ t, Y t =ᵐ[P] X t := by
  have := hE.completeSpace
  cases isEmpty_or_nonempty ι
  · exact ⟨0, 𝓕.isSquareIntegrable_zero P, isEmptyElim⟩
  have hUI : UniformIntegrable X 1 P := uniformIntegrable_of_eLpNorm_le ENNReal.one_lt_two hbdd
    (le_iSup fun t ↦ eLpNorm (X t) 2 P)
  obtain ⟨Z, -, hZint, hXZ, hlim⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  -- By Fatou's lemma along a sequence of times, the limit `Z` of `X` in `L¹` is in `L²`.
  obtain ⟨u, -, huZ⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hlim).exists_seq_tendsto_ae'
  have hZ : MemLp Z 2 P := memLp_iff_eLpNorm_of_ne_zero two_ne_zero |>.2 <|
    (Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun n ↦ le_iSup (fun t ↦ eLpNorm (X t) 2 P) (u n))
      (fun n ↦ (hX.integrable (u n)).aestronglyMeasurable) hZint.aestronglyMeasurable
      huZ).trans_lt hbdd.lt_top
  obtain ⟨Y, hY, hYZ⟩ := hZ.exists_isSquareIntegrable_ae_eq_condExp (𝓕 := 𝓕)
  exact ⟨Y, hY, fun t ↦ (hYZ t).trans (hXZ t).symm⟩

end TauCeti
