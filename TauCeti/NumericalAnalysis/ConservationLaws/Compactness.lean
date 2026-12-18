/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.TotalVariation

import TauCeti.Analysis.BoundedVariation.Compactness
import TauCeti.Order.Filter.AtTopBot

/-!
# Compactness in `C([0, T]; L¹_loc)`

A function `u : ℝ → α → E` of time and space is continuous in time with values in `L¹` on a set
`s` of times, `TauCeti.IsL1ContinuousOn u s`, when `∫⁻ x, ‖u t x - u t₀ x‖ₑ → 0` as `t → t₀`
within `s`, for every `t₀ ∈ s`. The distance is an extended integral, so the slices `u t` need not
be integrable themselves, only close to each other.

The compactness theorem of this file is the time-dependent form of the compactness of functions
of bounded variation, as used for the convergence of finite volume schemes. Let `w k t` be
functions on a finite-dimensional real inner product space `E` with an additive Haar measure `μ`,
for `k : ℕ` and times `t ∈ [0, T]`, such that

* the slices `w k t` are a.e. strongly measurable and bounded in `L¹(K)` for every compact `K`,
  uniformly in `k` and `t`;
* their variations `|D (w k t)|(E)` are at most a finite `V`;
* they are equicontinuous in time in `L¹` up to errors `ρ k → 0`:
  `∫⁻ |w k t - w k s| ≤ ω |t - s| + ρ k`, where the modulus `ω` tends to `0` at `0`.

Then a subsequence `w (φ j)` converges in `L¹(K)` uniformly in `t ∈ [0, T]`, for every compact
`K`, to a limit `w'` whose slices are a.e. strongly measurable and satisfy
`∫⁻ |w' t - w' s| ≤ ω |t - s|`. In particular `w'` is continuous in time with values in `L¹` on
`[0, T]`. For `T < 0` the interval is empty and the statement is vacuous.

The proof extracts, by the compactness theorem for functions of bounded variation
(`TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_totalVariationOn_top_le`) and a diagonal
extraction (`TauCeti.extraction_forall_of_antitone`), a subsequence converging in `L¹_loc` at all
the times `T i / (m + 1)`, `i ≤ m + 1`. The equicontinuity in time makes it uniformly Cauchy in
`L¹(K)` on `[0, T]`; at each time a further subsequence converges, hence the whole subsequence
does, and the Cauchy bound passes to the limit uniformly in time.

## Main definitions

* `TauCeti.IsL1ContinuousOn u s`: `u` is continuous in time with values in `L¹` on `s`.

## Main results

* `TauCeti.isL1ContinuousOn_of_lintegral_enorm_sub_le`: an `L¹` modulus of continuity in time
  gives continuity with values in `L¹`.
* `TauCeti.exists_subseq_tendsto_iSup_setLIntegral_enorm_sub`: compactness in `C([0, T]; L¹_loc)`
  for families of bounded variation on `E`, equicontinuous in time up to vanishing errors.
* `TauCeti.exists_subseq_tendsto_iSup_lintegral`: the case of uniformly bounded functions on the
  line with a Lipschitz modulus `L |t - s|`.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015, Theorem A.11, p. 437.
-/

public section

namespace TauCeti

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### Continuity in time with values in `L¹` -/

section L1Continuity

variable {α E : Type*} [MeasureSpace α] [SeminormedAddGroup E] {u : ℝ → α → E} {s s' : Set ℝ}

/-- A function `u` of time and space is continuous in time with values in `L¹` on the set `s` of
times: for every `t₀ ∈ s`, `∫⁻ x, ‖u t x - u t₀ x‖ₑ → 0` as `t → t₀` within `s`. The slices need
not be integrable, only their differences small. -/
def IsL1ContinuousOn (u : ℝ → α → E) (s : Set ℝ) : Prop :=
  ∀ t₀ ∈ s, Tendsto (fun t => ∫⁻ x, ‖u t x - u t₀ x‖ₑ) (𝓝[s] t₀) (𝓝 0)

/-- The defining property of `TauCeti.IsL1ContinuousOn`. -/
theorem isL1ContinuousOn_iff : IsL1ContinuousOn u s ↔
    ∀ t₀ ∈ s, Tendsto (fun t => ∫⁻ x, ‖u t x - u t₀ x‖ₑ) (𝓝[s] t₀) (𝓝 0) :=
  Iff.rfl

/-- Every function is continuous in time with values in `L¹` on the empty set. -/
@[simp]
theorem isL1ContinuousOn_empty : IsL1ContinuousOn u ∅ :=
  fun _ h => h.elim

/-- Continuity in time with values in `L¹` passes to subsets of times. -/
theorem IsL1ContinuousOn.mono (h : IsL1ContinuousOn u s) (hs : s' ⊆ s) :
    IsL1ContinuousOn u s' :=
  fun t₀ ht₀ => (h t₀ (hs ht₀)).mono_left (nhdsWithin_mono t₀ hs)

/-- **An `L¹` modulus of continuity gives continuity in time with values in `L¹`.** If
`∫⁻ x, ‖u t x - u t₀ x‖ₑ ≤ ω |t - t₀|` for all `t₀, t ∈ s`, where `ω h → 0` as `h → 0⁺`, then
`u` is continuous in time with values in `L¹` on `s`. -/
theorem isL1ContinuousOn_of_lintegral_enorm_sub_le {ω : ℝ → ℝ≥0∞}
    (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0))
    (h : ∀ t₀ ∈ s, ∀ t ∈ s, ∫⁻ x, ‖u t x - u t₀ x‖ₑ ≤ ω |t - t₀|) :
    IsL1ContinuousOn u s := fun t₀ ht₀ => by
  have hdist : Tendsto (fun t => |t - t₀|) (𝓝[s] t₀) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun t => abs_nonneg (t - t₀)⟩
    simpa using ((continuous_sub_right t₀).abs.tendsto t₀).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hω.comp hdist)
    (.of_forall fun _ => zero_le) (eventually_mem_nhdsWithin.mono fun t ht => h t₀ ht₀ t ht)

end L1Continuity

/-! ### Compactness in `C([0, T]; L¹_loc)` -/

section Compactness

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {w : ℕ → ℝ → E → ℝ} {T : ℝ}
  {V : ℝ≥0∞} {ω : ℝ → ℝ≥0∞} {ρ : ℕ → ℝ≥0∞}

/-- Every point of `[0, T]` lies within `T / (m + 1)` of a grid point `T i / (m + 1)` with
`i ≤ m + 1`. -/
private theorem exists_abs_sub_grid_le {t : ℝ} (ht : t ∈ Icc 0 T) (m : ℕ) :
    ∃ i : Fin (m + 2), |t - T * i / (m + 1)| ≤ T / (m + 1) := by
  obtain hT | hT := (ht.1.trans ht.2).eq_or_lt
  · exact ⟨0, by simp [← hT, le_antisymm (hT ▸ ht.2) ht.1]⟩
  set x := t * (m + 1) / T with hx
  have hx0 : 0 ≤ x := by have := ht.1; positivity
  have hxm : x ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [hx, div_le_iff₀ hT]
    push_cast
    nlinarith [ht.2]
  refine ⟨⟨⌊x⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hxm)⟩, ?_⟩
  have key : t - T * (⌊x⌋₊ : ℝ) / (m + 1) = T / (m + 1) * (x - ⌊x⌋₊) := by
    rw [hx]
    field_simp
  rw [Fin.val_mk, key, abs_mul, abs_of_pos (by positivity),
    abs_of_nonneg (sub_nonneg.2 (Nat.floor_le hx0))]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Nat.lt_floor_add_one x])

/-- The time estimate on a subset `K`. -/
private theorem setLIntegral_edist_le_of_mem
    (htime : ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∫⁻ x, ‖w k t x - w k s x‖ₑ ∂μ ≤ ω |t - s| + ρ k)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (K : Set E) (k : ℕ) :
    ∫⁻ x in K, edist (w k t x) (w k s x) ∂μ ≤ ω |t - s| + ρ k := by
  simpa only [eDist_eq_eNorm_sub] using (setLIntegral_le_lintegral K _).trans (htime k s hs t ht)

/-- Two members at time `t` are close in `L¹(K)` when both are close at a time `s` near `t` to a
common function `v`. -/
private theorem setLIntegral_edist_le_of_mem_of_mem
    (hmeas : ∀ k, ∀ t ∈ Icc 0 T, AEStronglyMeasurable (w k t) μ)
    (htime : ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∫⁻ x, ‖w k t x - w k s x‖ₑ ∂μ ≤ ω |t - s| + ρ k)
    {v : E → ℝ} (hv : AEStronglyMeasurable v μ) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (K : Set E) (a b : ℕ) :
    ∫⁻ x in K, edist (w a t x) (w b t x) ∂μ ≤ ω |t - s| + ρ a +
      (∫⁻ x in K, edist (w a s x) (v x) ∂μ + ∫⁻ x in K, edist (w b s x) (v x) ∂μ +
        (ω |t - s| + ρ b)) := by
  calc ∫⁻ x in K, edist (w a t x) (w b t x) ∂μ
      ≤ ∫⁻ x in K, edist (w a t x) (w a s x) ∂μ + ∫⁻ x in K, edist (w b t x) (w a s x) ∂μ :=
        lintegral_edist_triangle (hmeas a t ht).restrict (hmeas a s hs).restrict
    _ ≤ ∫⁻ x in K, edist (w a t x) (w a s x) ∂μ + (∫⁻ x in K, edist (w a s x) (w b s x) ∂μ +
          ∫⁻ x in K, edist (w b t x) (w b s x) ∂μ) := by
        gcongr
        calc ∫⁻ x in K, edist (w b t x) (w a s x) ∂μ
            = ∫⁻ x in K, edist (w a s x) (w b t x) ∂μ := lintegral_congr fun x => edist_comm _ _
          _ ≤ _ := lintegral_edist_triangle (hmeas a s hs).restrict (hmeas b s hs).restrict
    _ ≤ _ := add_le_add (setLIntegral_edist_le_of_mem htime hs ht K a) (add_le_add
        (lintegral_edist_triangle (hmeas a s hs).restrict hv.restrict)
        (setLIntegral_edist_le_of_mem htime hs ht K b))

/-- **Uniform Cauchy property.** A subsequence converging in `L¹_loc` at the grid times
`T i / (m + 1)` is Cauchy in `L¹(K)` uniformly in `t ∈ [0, T]`. -/
private theorem eventually_forall_setLIntegral_edist_le [TopologicalSpace E]
    (hmeas : ∀ k, ∀ t ∈ Icc 0 T, AEStronglyMeasurable (w k t) μ)
    (htime : ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∫⁻ x, ‖w k t x - w k s x‖ₑ ∂μ ≤ ω |t - s| + ρ k)
    (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0)) (hρ : Tendsto ρ atTop (𝓝 0)) {φ : ℕ → ℕ}
    (hφm : StrictMono φ) (hφ : ∀ m i : ℕ, T * i / (m + 1) ∈ Icc 0 T →
      ∃ v : E → ℝ, AEStronglyMeasurable v μ ∧ ∀ K, IsCompact K → Tendsto
        (fun n => ∫⁻ x in K, edist (w (φ n) (T * i / (m + 1)) x) (v x) ∂μ) atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ p in atTop ×ˢ atTop, ∀ t ∈ Icc 0 T,
      ∫⁻ x in K, edist (w (φ p.1) t x) (w (φ p.2) t x) ∂μ ≤ ε := by
  rcases lt_or_ge T 0 with hT | hT
  · exact .of_forall fun p t ht => absurd (ht.1.trans ht.2) hT.not_ge
  have hη : 0 < ε / 6 := ENNReal.div_pos hε.ne' (by norm_num)
  -- A grid of mesh `T / (m + 1)` on which the time modulus is at most `ε / 6`.
  obtain ⟨δ, hδ, hωδ⟩ :=
    mem_nhdsGE_iff_exists_Ico_subset.1 (ENNReal.tendsto_nhds_zero.1 hω _ hη)
  have hδ0 : 0 < δ := mem_Ioi.1 hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (T / δ)
  have hmesh : T / (m + 1) < δ := by
    have := (div_lt_iff₀ hδ0).1 hm
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hgrid (i : Fin (m + 2)) : T * i / (m + 1) ∈ Icc 0 T :=
    ⟨by positivity, (div_le_iff₀ (by positivity)).2
      (mul_le_mul_of_nonneg_left (by exact_mod_cast i.is_le) hT)⟩
  choose v hv hlim using fun i : Fin (m + 2) => hφ m i (hgrid i)
  have hev : ∀ᶠ n in atTop, ρ (φ n) ≤ ε / 6 ∧
      ∀ i : Fin (m + 2), ∫⁻ x in K, edist (w (φ n) (T * i / (m + 1)) x) (v i x) ∂μ ≤ ε / 6 :=
    (hφm.tendsto_atTop.eventually (ENNReal.tendsto_nhds_zero.1 hρ _ hη)).and
      (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hlim i K hK) _ hη)
  filter_upwards [hev.prod_mk hev] with p hp t ht
  obtain ⟨i, hi⟩ := exists_abs_sub_grid_le ht m
  have hωi : ω |t - T * i / (m + 1)| ≤ ε / 6 := hωδ ⟨abs_nonneg _, hi.trans_lt hmesh⟩
  calc _ ≤ _ := setLIntegral_edist_le_of_mem_of_mem hmeas htime (hv i) (hgrid i) ht K _ _
    _ ≤ ε / 6 + ε / 6 + (ε / 6 + ε / 6 + (ε / 6 + ε / 6)) :=
        add_le_add (add_le_add hωi hp.1.1)
          (add_le_add (add_le_add (hp.1.2 i) (hp.2.2 i)) (add_le_add hωi hp.2.1))
    _ = 6 * (ε / 6) := by ring
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-- **Cauchy sequences with a convergent subsequence.** If `f a` is within `η` of all late terms
`f b` in `L¹(K)`, and `f b → v` in `L¹(K)` along a filter finer than `atTop`, then `f a` is within
`η` of `v`. -/
private theorem setLIntegral_edist_le_of_tendsto {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {K : Set α} {f : ℕ → α → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) ν)
    {v : α → ℝ} {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {a : ℕ} {η : ℝ≥0∞}
    (hη : ∀ᶠ b in atTop, ∫⁻ x in K, edist (f a x) (f b x) ∂ν ≤ η)
    (hv : Tendsto (fun b => ∫⁻ x in K, edist (f b x) (v x) ∂ν) l (𝓝 0)) :
    ∫⁻ x in K, edist (f a x) (v x) ∂ν ≤ η := by
  refine ge_of_tendsto (by simpa using hv.const_add η) ((hη.filter_mono hl).mono fun b hb => ?_)
  calc ∫⁻ x in K, edist (f a x) (v x) ∂ν
      ≤ ∫⁻ x in K, edist (f a x) (f b x) ∂ν + ∫⁻ x in K, edist (v x) (f b x) ∂ν :=
        lintegral_edist_triangle (hf a).restrict (hf b).restrict
    _ ≤ η + ∫⁻ x in K, edist (f b x) (v x) ∂ν := by
        simp_rw [edist_comm (v _)]
        gcongr

open Metric in
/-- The limit inherits the time modulus `ω`. -/
private theorem lintegral_enorm_sub_le_of_tendsto [SeminormedAddCommGroup E] [ProperSpace E]
    (hmeas : ∀ k, ∀ t ∈ Icc 0 T, AEStronglyMeasurable (w k t) μ)
    (htime : ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∫⁻ x, ‖w k t x - w k s x‖ₑ ∂μ ≤ ω |t - s| + ρ k)
    (hρ : Tendsto ρ atTop (𝓝 0)) {φ : ℕ → ℕ} (hφm : StrictMono φ) {w' : ℝ → E → ℝ}
    (hw'm : ∀ t, AEStronglyMeasurable (w' t) μ)
    (hw' : ∀ t ∈ Icc 0 T, ∀ K, IsCompact K →
      Tendsto (fun n => ∫⁻ x in K, edist (w (φ n) t x) (w' t x) ∂μ) atTop (𝓝 0))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ∫⁻ x, ‖w' t x - w' s x‖ₑ ∂μ ≤ ω |t - s| := by
  -- The integral over `E` is the supremum of the integrals over the balls `closedBall 0 n`.
  rw [← setLIntegral_univ, ← iUnion_closedBall_nat (0 : E), setLIntegral_iUnion_of_directed _
    (Monotone.directed_le fun m n h => closedBall_subset_closedBall (by exact_mod_cast h))]
  refine iSup_le fun n => ?_
  have hK := isCompact_closedBall (0 : E) n
  have hlim := (hw' t ht _ hK).add (((tendsto_const_nhds (x := ω |t - s|)).add
    (hρ.comp hφm.tendsto_atTop)).add (hw' s hs _ hK))
  rw [add_zero, add_zero, zero_add] at hlim
  refine ge_of_tendsto hlim (.of_forall fun a => ?_)
  calc ∫⁻ x in closedBall 0 n, ‖w' t x - w' s x‖ₑ ∂μ
      = ∫⁻ x in closedBall 0 n, edist (w' t x) (w' s x) ∂μ := by simp only [eDist_eq_eNorm_sub]
    _ ≤ ∫⁻ x in closedBall 0 n, edist (w' t x) (w (φ a) t x) ∂μ +
          ∫⁻ x in closedBall 0 n, edist (w' s x) (w (φ a) t x) ∂μ :=
        lintegral_edist_triangle (hw'm t).restrict (hmeas _ t ht).restrict
    _ ≤ ∫⁻ x in closedBall 0 n, edist (w (φ a) t x) (w' t x) ∂μ +
          (ω |t - s| + ρ (φ a) + ∫⁻ x in closedBall 0 n, edist (w (φ a) s x) (w' s x) ∂μ) := by
        simp_rw [edist_comm (w' _ _)]
        gcongr
        exact (lintegral_edist_triangle (hmeas _ t ht).restrict (hmeas _ s hs).restrict).trans
          (add_le_add (setLIntegral_edist_le_of_mem htime hs ht _ _)
            (lintegral_mono fun x => (edist_comm _ _).le))


section Haar

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure]

/-- At a fixed time of `[0, T]`, every subsequence has a further subsequence converging
in `L¹_loc`. -/
private theorem exists_subseq_tendsto_slice (hV : V ≠ ⊤)
    (hmeas : ∀ k, ∀ t ∈ Icc 0 T, AEStronglyMeasurable (w k t) μ)
    (hbd : ∀ K, IsCompact K → ∃ M ≠ ⊤, ∀ k, ∀ t ∈ Icc 0 T, ∫⁻ x in K, ‖w k t x‖ₑ ∂μ ≤ M)
    (hTV : ∀ k, ∀ t ∈ Icc 0 T, totalVariationOn μ ⊤ (w k t) ≤ V) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ψ : ℕ → ℕ) :
    ∃ v : E → ℝ, AEStronglyMeasurable v μ ∧ ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∀ K, IsCompact K →
      Tendsto (fun n => ∫⁻ x in K, edist (w (ψ (ψ' n)) t x) (v x) ∂μ) atTop (𝓝 0) := by
  obtain ⟨v, hv, ψ', hψ', hlim⟩ :=
    exists_subseq_tendsto_setLIntegral_enorm_sub_of_totalVariationOn_top_le
      (u := fun n => w (ψ n) t) hV (fun n => hmeas _ t ht)
      (fun K hK => (hbd K hK).imp fun M hM => ⟨hM.1, fun n => hM.2 _ t ht⟩) fun n => hTV _ t ht
  exact ⟨v, hv.aestronglyMeasurable, ψ', hψ', fun K hK => by
    simpa only [eDist_eq_eNorm_sub] using hlim K hK⟩

/-- **Diagonal extraction.** One subsequence converges in `L¹_loc` at each of countably many
times `τ j ∈ [0, T]`. -/
private theorem exists_strictMono_tendsto_slices (hV : V ≠ ⊤)
    (hmeas : ∀ k, ∀ t ∈ Icc 0 T, AEStronglyMeasurable (w k t) μ)
    (hbd : ∀ K, IsCompact K → ∃ M ≠ ⊤, ∀ k, ∀ t ∈ Icc 0 T, ∫⁻ x in K, ‖w k t x‖ₑ ∂μ ≤ M)
    (hTV : ∀ k, ∀ t ∈ Icc 0 T, totalVariationOn μ ⊤ (w k t) ≤ V) (τ : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, τ j ∈ Icc 0 T → ∃ v : E → ℝ, AEStronglyMeasurable v μ ∧
      ∀ K, IsCompact K →
        Tendsto (fun n => ∫⁻ x in K, edist (w (φ n) (τ j) x) (v x) ∂μ) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_antitone
    (P := fun j l => τ j ∈ Icc 0 T → ∃ v : E → ℝ, AEStronglyMeasurable v μ ∧ ∀ K, IsCompact K →
      Tendsto (fun n => ∫⁻ x in K, edist (w n (τ j) x) (v x) ∂μ) l (𝓝 0))
    (fun j l l' hl h hj => (h hj).imp fun v hv => ⟨hv.1, fun K hK => (hv.2 K hK).mono_left hl⟩)
    fun j ψ _ => by
      by_cases hj : τ j ∈ Icc 0 T
      · obtain ⟨v, hv, ψ', hψ', hlim⟩ := exists_subseq_tendsto_slice hV hmeas hbd hTV hj ψ
        exact ⟨ψ', hψ', fun _ => ⟨v, hv, fun K hK => tendsto_map'_iff.2 (hlim K hK)⟩⟩
      · exact ⟨id, strictMono_id, fun h => absurd h hj⟩
  exact ⟨φ, hφ, fun j hj => (hP j hj).imp fun v hv =>
    ⟨hv.1, fun K hK => tendsto_map'_iff.1 (hv.2 K hK)⟩⟩

/-- A subsequence that is Cauchy in `L¹(K)` uniformly in time converges in `L¹_loc` at every time
of `[0, T]`. -/
private theorem exists_tendsto_slice (hV : V ≠ ⊤)
    (hmeas : ∀ k, ∀ t ∈ Icc 0 T, AEStronglyMeasurable (w k t) μ)
    (hbd : ∀ K, IsCompact K → ∃ M ≠ ⊤, ∀ k, ∀ t ∈ Icc 0 T, ∫⁻ x in K, ‖w k t x‖ₑ ∂μ ≤ M)
    (hTV : ∀ k, ∀ t ∈ Icc 0 T, totalVariationOn μ ⊤ (w k t) ≤ V) {φ : ℕ → ℕ}
    (hc : ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ p in atTop ×ˢ atTop, ∀ t ∈ Icc 0 T,
      ∫⁻ x in K, edist (w (φ p.1) t x) (w (φ p.2) t x) ∂μ ≤ ε) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ v : E → ℝ, AEStronglyMeasurable v μ ∧ ∀ K, IsCompact K →
      Tendsto (fun n => ∫⁻ x in K, edist (w (φ n) t x) (v x) ∂μ) atTop (𝓝 0) := by
  obtain ⟨v, hv, ψ, hψ, hlim⟩ := exists_subseq_tendsto_slice hV hmeas hbd hTV ht φ
  refine ⟨v, hv, fun K hK => ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_⟩
  filter_upwards [(hc K hK ε hε).curry] with a ha
  exact setLIntegral_edist_le_of_tendsto (f := fun n => w (φ n) t) (fun n => hmeas _ t ht)
    hψ.tendsto_atTop (ha.mono fun b hb => hb t ht) (tendsto_map'_iff.2 (hlim K hK))

/-- **Compactness in `C([0, T]; L¹_loc)`.** Let `w k t` be functions on `E`, for `k : ℕ` and
`t ∈ [0, T]`, that are a.e. strongly measurable, bounded in `L¹(K)` for every compact `K` uniformly
in `k` and `t`, of variation at most a finite `V` on `E`, and equicontinuous in time in `L¹` up to
errors `ρ k → 0`: `∫⁻ |w k t - w k s| ≤ ω |t - s| + ρ k` with `ω h → 0` as `h → 0⁺`. Then a
subsequence `w (φ j)` converges in `L¹(K)`, uniformly in `t ∈ [0, T]`, for every compact `K`, to a
limit `w'` with a.e. strongly measurable slices and `∫⁻ |w' t - w' s| ≤ ω |t - s|` on `[0, T]`.
The slices `w' t` for `t ∉ [0, T]` are junk values. -/
theorem exists_subseq_tendsto_iSup_setLIntegral_enorm_sub (hV : V ≠ ⊤)
    (hmeas : ∀ k, ∀ t ∈ Icc 0 T, AEStronglyMeasurable (w k t) μ)
    (hbd : ∀ K, IsCompact K → ∃ M ≠ ⊤, ∀ k, ∀ t ∈ Icc 0 T, ∫⁻ x in K, ‖w k t x‖ₑ ∂μ ≤ M)
    (hTV : ∀ k, ∀ t ∈ Icc 0 T, totalVariationOn μ ⊤ (w k t) ≤ V)
    (htime : ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∫⁻ x, ‖w k t x - w k s x‖ₑ ∂μ ≤ ω |t - s| + ρ k)
    (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0)) (hρ : Tendsto ρ atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w' : ℝ → E → ℝ), StrictMono φ ∧ (∀ t, AEStronglyMeasurable (w' t) μ) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∫⁻ x, ‖w' t x - w' s x‖ₑ ∂μ ≤ ω |t - s|) ∧
      ∀ K, IsCompact K → Tendsto (fun j => ⨆ t ∈ Icc 0 T,
        ∫⁻ x in K, ‖w (φ j) t x - w' t x‖ₑ ∂μ) atTop (𝓝 0) := by
  obtain ⟨φ, hφm, hgrid⟩ := exists_strictMono_tendsto_slices hV hmeas hbd hTV
    fun j => T * (j.unpair.2 : ℕ) / ((j.unpair.1 : ℕ) + 1)
  have hc : ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ p in atTop ×ˢ atTop, ∀ t ∈ Icc 0 T,
      ∫⁻ x in K, edist (w (φ p.1) t x) (w (φ p.2) t x) ∂μ ≤ ε := fun K hK ε hε =>
    eventually_forall_setLIntegral_edist_le hmeas htime hω hρ hφm
      (fun m i => by simpa using hgrid (Nat.pair m i)) hK hε
  have hlim (t : ℝ) : ∃ v : E → ℝ, AEStronglyMeasurable v μ ∧ (t ∈ Icc 0 T → ∀ K, IsCompact K →
      Tendsto (fun n => ∫⁻ x in K, edist (w (φ n) t x) (v x) ∂μ) atTop (𝓝 0)) := by
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨v, hv, h⟩ := exists_tendsto_slice hV hmeas hbd hTV hc ht
      exact ⟨v, hv, fun _ => h⟩
    · exact ⟨0, aestronglyMeasurable_const, fun h => absurd h ht⟩
  choose w' hw'm hw' using hlim
  refine ⟨φ, w', hφm, hw'm, fun s hs t ht =>
    lintegral_enorm_sub_le_of_tendsto hmeas htime hρ hφm hw'm hw' hs ht,
    fun K hK => ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_⟩
  filter_upwards [(hc K hK ε hε).curry] with a ha
  refine iSup₂_le fun t ht => ?_
  simpa only [eDist_eq_eNorm_sub] using setLIntegral_edist_le_of_tendsto
    (f := fun n => w (φ n) t) (fun n => hmeas _ t ht) le_rfl (ha.mono fun b hb => hb t ht)
    (hw' t ht K hK)


end Haar

end Compactness

/-- **Compactness in `C([0, T]; L¹_loc)` on the line.** A sequence of space-time functions
`w k : ℝ → ℝ → ℝ` with a.e. strongly measurable slices, bounded by `C`, with
`|D (w k t)|(ℝ) ≤ V` for `t ∈ [0, T]`, and equicontinuous in time in `L¹` up to errors `ρ k → 0`,
`∫⁻ |w k t - w k s| ≤ L |t - s| + ρ k` on `[0, T]`, has a subsequence converging in `L¹(K)`
uniformly in `t ∈ [0, T]`, for every compact `K`, to a limit `w'` with a.e. strongly measurable
slices that is continuous in time with values in `L¹` on `[0, T]`. -/
theorem exists_subseq_tendsto_iSup_lintegral {w : ℕ → ℝ → ℝ → ℝ} {T C V L : ℝ} {ρ : ℕ → ℝ}
    (hmeas : ∀ k t, AEStronglyMeasurable (w k t) volume) (hbd : ∀ k t x, |w k t x| ≤ C)
    (hTV : ∀ k, ∀ t ∈ Icc 0 T, totalVariationOn volume ⊤ (w k t) ≤ ENNReal.ofReal V)
    (htime : ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ∫⁻ x, ‖w k t x - w k s x‖ₑ ≤ ENNReal.ofReal (L * |t - s| + ρ k))
    (hρ : Tendsto ρ atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w' : ℝ → ℝ → ℝ), StrictMono φ ∧
      (∀ t, AEStronglyMeasurable (w' t) volume) ∧ IsL1ContinuousOn w' (Icc 0 T) ∧
      ∀ K : Set ℝ, IsCompact K → Tendsto (fun j => ⨆ t ∈ Icc 0 T,
        ∫⁻ x in K, ‖w (φ j) t x - w' t x‖ₑ) atTop (𝓝 0) := by
  have hω : Tendsto (fun h : ℝ => ENNReal.ofReal (L * h)) (𝓝[≥] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul L).mono_left
      nhdsWithin_le_nhds)
  have hbd' (K : Set ℝ) (hK : IsCompact K) : ∃ M ≠ ⊤, ∀ k, ∀ t ∈ Icc 0 T,
      ∫⁻ x in K, ‖w k t x‖ₑ ≤ M := by
    refine ⟨ENNReal.ofReal C * volume K, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hK.measure_lt_top.ne, fun k t _ => ?_⟩
    calc ∫⁻ x in K, ‖w k t x‖ₑ ≤ ∫⁻ _ in K, ENNReal.ofReal C := lintegral_mono fun x => by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hbd k t x)
      _ = ENNReal.ofReal C * volume K := setLIntegral_const K _
  obtain ⟨φ, w', hφ, hw'm, hw'L, hw'⟩ := exists_subseq_tendsto_iSup_setLIntegral_enorm_sub
    (ω := fun h => ENNReal.ofReal (L * h)) (ρ := fun k => ENNReal.ofReal (ρ k))
    ENNReal.ofReal_ne_top (fun k t _ => hmeas k t) hbd' hTV
    (fun k s hs t ht => (htime k s hs t ht).trans ENNReal.ofReal_add_le) hω
    (by simpa using ENNReal.tendsto_ofReal hρ)
  exact ⟨φ, w', hφ, hw'm, isL1ContinuousOn_of_lintegral_enorm_sub_le hω hw'L, hw'⟩

end TauCeti
