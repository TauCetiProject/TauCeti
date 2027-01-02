/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Probability.Process.SimpleProcess.Stopping
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Uniform tails of the elementary integrals of bounded simple processes

For a process `X`, a continuous bilinear map `B`, a bound `c`, a time `T` and a level `ε`, this file
studies the supremum over the simple processes `W` with `‖W‖ ≤ c` of the probabilities
`P (ε < sup_{t ≤ T} ‖(W ●[B] X) t‖)`. It measures the size of `X` as an integrator: that it tends to
`0` along a sequence of processes, for every `T` and every `ε > 0`, means that their elementary
integrals converge to `0` uniformly on compacts in probability, uniformly in the integrand.

For the scalar multiplication and `c = 1`, these tails describe the Émery topology: if the
differences `Y n - Z` are controlled integrators, then `Y n` converges to `Z` in the Émery topology
if and only if `Y n ⊥` converges to `Z ⊥` in probability and, for every `T` and every `ε > 0`, the
uniform tails of `Y n - Z` tend to `0`
(`MeasureTheory.Filtration.tendstoEmery_iff_integralTail`).

All the statements follow from algebraic properties of the elementary integral. They hold for every
process `X` and every measure `P`, without measurability or regularity hypotheses, and need no
topology on the time index.

## Main definitions

* `ContinuousLinearMap.integralTail B X 𝓕 P c T ε`: the supremum of
  `P (ε < sup_{t ≤ T} ‖(W ●[B] X) t‖)` over the simple processes `W` with `‖W‖ ≤ c`.

## Main statements

* `ContinuousLinearMap.integralTail_add_le`, `integralTail_sub_le`: subadditivity in `X`.
* `ContinuousLinearMap.integralTail_le_of_intertwining`: images of `X` by continuous linear maps.
* `ContinuousLinearMap.integralTail_stoppedProcess_le`: stopping `X` does not increase the tail.
* `ContinuousLinearMap.integralTail_le_add_measure_le`: the tail of `X` is at most that of `X`
  stopped at `σ` plus `P (σ ≤ T)`.
* `ContinuousLinearMap.measure_lt_iSup_eNorm_sub_bot_le_integralTail`: for the scalar multiplication
  and `c = 1`, the tail bounds `P (ε < sup_{t ≤ T} ‖X t - X ⊥‖)`.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace ContinuousLinearMap

variable {ι Ω E F F' G G' : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {B : E →L[ℝ] F →L[ℝ] G} {X Y : ι → Ω → F} {c : ℝ} {T : ι} {δ ε : ℝ≥0∞}

/-- The **uniform tail** of the elementary integrals against `X`: the supremum of
`P (ε < sup_{t ≤ T} ‖(W ●[B] X) t‖)` over the simple processes `W` with `‖W‖ ≤ c`. Here `P` stands
for the outer measure when the event is not measurable. -/
noncomputable def integralTail (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) (c : ℝ) (T : ι) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (W : SimpleProcess E 𝓕) (_ : ∀ t ω, ‖W t ω‖ ≤ c), P {ω | ε < ⨆ t ≤ T, ‖(W ●[B] X) t ω‖ₑ}

/-- The uniform tail of the elementary integrals, by definition. -/
theorem integralTail_def : integralTail B X 𝓕 P c T ε =
    ⨆ (W : SimpleProcess E 𝓕) (_ : ∀ t ω, ‖W t ω‖ ≤ c), P {ω | ε < ⨆ t ≤ T, ‖(W ●[B] X) t ω‖ₑ} :=
  (rfl)

/-- The uniform tail is the least upper bound of the tails of the integrals of the simple processes
bounded by `c`. -/
theorem integralTail_le_iff : integralTail B X 𝓕 P c T ε ≤ δ ↔
    ∀ W : SimpleProcess E 𝓕, (∀ t ω, ‖W t ω‖ ≤ c) →
      P {ω | ε < ⨆ t ≤ T, ‖(W ●[B] X) t ω‖ₑ} ≤ δ :=
  iSup₂_le_iff

/-- The tail of the integral of a simple process bounded by `c` is at most the uniform tail. -/
theorem _root_.TauCeti.SimpleProcess.measure_lt_iSup_eNorm_integral_le_integralTail
    (W : SimpleProcess E 𝓕) (hW : ∀ t ω, ‖W t ω‖ ≤ c) :
    P {ω | ε < ⨆ t ≤ T, ‖(W ●[B] X) t ω‖ₑ} ≤ integralTail B X 𝓕 P c T ε :=
  integralTail_le_iff.1 le_rfl W hW

/-- The uniform tail decreases with the level. -/
theorem integralTail_anti (B : E →L[ℝ] F →L[ℝ] G) (h : δ ≤ ε) :
    integralTail B X 𝓕 P c T ε ≤ integralTail B X 𝓕 P c T δ :=
  iSup₂_mono fun _ _ ↦ measure_mono fun _ hω ↦ h.trans_lt hω

/-- The uniform tail increases with the time horizon. -/
theorem integralTail_mono (B : E →L[ℝ] F →L[ℝ] G) {S : ι} (h : S ≤ T) :
    integralTail B X 𝓕 P c S ε ≤ integralTail B X 𝓕 P c T ε :=
  iSup₂_mono fun _ _ ↦ measure_mono fun _ (hω : ε < _) ↦
    hω.trans_le (biSup_mono fun _ ht ↦ ht.trans h)

/-- The uniform tail up to `T` depends only on the increments of the integrator from the time `⊥` up
to `T`, almost surely. In particular, indistinguishable integrators have the same uniform tails. -/
theorem integralTail_congr (B : E →L[ℝ] F →L[ℝ] G)
    (h : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω - X ⊥ ω = Y t ω - Y ⊥ ω) :
    integralTail B X 𝓕 P c T ε = integralTail B Y 𝓕 P c T ε := by
  refine iSup_congr fun W ↦ iSup_congr fun _ ↦ measure_congr ?_
  filter_upwards [h] with ω hω
  have h_eq : (⨆ t ≤ T, ‖(W ●[B] X) t ω‖ₑ) = ⨆ t ≤ T, ‖(W ●[B] Y) t ω‖ₑ :=
    biSup_congr fun t ht ↦ by
      rw [W.integral_apply_eq_of_sub_bot fun s hs ↦ hω s (hs.trans ht)]
  simp only [h_eq]

/-- The uniform tail vanishes for an integrator constant in time. -/
@[simp]
theorem integralTail_const (C : Ω → F) : integralTail B (fun _ ↦ C) 𝓕 P c T ε = 0 := by
  simp [integralTail]

/-- The uniform tail vanishes for the zero integrator. -/
@[simp]
theorem integralTail_zero : integralTail B (0 : ι → Ω → F) 𝓕 P c T ε = 0 :=
  integralTail_const 0

/-- The uniform tail is unchanged when the integrator is replaced by its opposite. -/
@[simp]
theorem integralTail_neg : integralTail B (-X) 𝓕 P c T ε = integralTail B X 𝓕 P c T ε := by
  simp [integralTail]

/-- **Subadditivity in the integrator.** -/
theorem integralTail_add_le (X Y : ι → Ω → F) (δ ε : ℝ≥0∞) :
    integralTail B (X + Y) 𝓕 P c T (δ + ε) ≤
      integralTail B X 𝓕 P c T δ + integralTail B Y 𝓕 P c T ε := by
  refine integralTail_le_iff.2 fun W hW ↦ ?_
  suffices h_sub : {ω | δ + ε < ⨆ t ≤ T, ‖(W ●[B] (X + Y)) t ω‖ₑ} ⊆
      {ω | δ < ⨆ t ≤ T, ‖(W ●[B] X) t ω‖ₑ} ∪ {ω | ε < ⨆ t ≤ T, ‖(W ●[B] Y) t ω‖ₑ} from
    (measure_mono h_sub).trans <| (measure_union_le _ _).trans <| add_le_add
      (W.measure_lt_iSup_eNorm_integral_le_integralTail hW)
      (W.measure_lt_iSup_eNorm_integral_le_integralTail hW)
  intro ω (hω : δ + ε < _)
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h
  refine hω.not_ge (iSup₂_le fun t ht ↦ ?_)
  rw [W.integral_add_right]
  exact (eNorm_add_le _ _).trans <| add_le_add
    ((le_iSup₂_of_le t ht le_rfl).trans h.1) ((le_iSup₂_of_le t ht le_rfl).trans h.2)

/-- Subadditivity in the integrator, for differences. -/
theorem integralTail_sub_le (X Y : ι → Ω → F) (δ ε : ℝ≥0∞) :
    integralTail B (X - Y) 𝓕 P c T (δ + ε) ≤
      integralTail B X 𝓕 P c T δ + integralTail B Y 𝓕 P c T ε := by
  simpa only [sub_eq_add_neg, integralTail_neg] using integralTail_add_le (B := B) X (-Y) δ ε

/-- **Images by linear maps.** If `B' e (L x) = M (B e x)`, the uniform tail of `L ∘ X` for `B'` at
the level `ε` is at most that of `X` for `B` at the level `ε / ‖M‖`. For the scalar multiplications
of `F` and `F'`, take `M = L`. -/
theorem integralTail_le_of_intertwining {B' : E →L[ℝ] F' →L[ℝ] G'} (L : F →L[ℝ] F')
    (M : G →L[ℝ] G') (h : ∀ e x, B' e (L x) = M (B e x)) :
    integralTail B' (fun t ω ↦ L (X t ω)) 𝓕 P c T ε ≤ integralTail B X 𝓕 P c T (ε / ‖M‖ₑ) := by
  refine iSup₂_mono fun W _ ↦ measure_mono fun ω (hω : ε < _) ↦ ?_
  refine ENNReal.div_lt_of_lt_mul' (hω.trans_le (iSup₂_le fun t ht ↦ ?_))
  rw [W.integral_of_intertwining X L M h]
  exact M.le_opENorm_of_le (le_iSup₂_of_le t ht le_rfl)

/-- The uniform tail of a scalar multiple of the integrator. -/
theorem integralTail_smul_le (B : E →L[ℝ] F →L[ℝ] G) (a : ℝ) :
    integralTail B (a • X) 𝓕 P c T ε ≤ integralTail B X 𝓕 P c T (ε / ‖a‖ₑ) := by
  have h_eq : a • X = fun t ω ↦ (a • ContinuousLinearMap.id ℝ F) (X t ω) := by
    ext t ω
    simp
  have h_norm : ‖a • ContinuousLinearMap.id ℝ G‖ₑ ≤ ‖a‖ₑ := by
    rw [eNorm_le_iff_norm_le, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg a) norm_id_le
  rw [h_eq]
  exact (integralTail_le_of_intertwining _ (a • ContinuousLinearMap.id ℝ G) fun e x ↦ by simp).trans
    (integralTail_anti B (ENNReal.div_le_div_left h_norm ε))

/-- If the uniform tails of the differences `X a - Y a` tend to `0` at every level, then so do those
of the differences of the images of `X a` and `Y a` by a continuous linear map `L`, for `L` and `M`
as in `ContinuousLinearMap.integralTail_le_of_intertwining`. -/
theorem tendsto_integralTail_sub_of_intertwining {α : Type*} {l : Filter α}
    {B' : E →L[ℝ] F' →L[ℝ] G'} {X Y : α → ι → Ω → F} (L : F →L[ℝ] F') (M : G →L[ℝ] G')
    (h : ∀ e x, B' e (L x) = M (B e x)) (hXY : ∀ δ : ℝ≥0∞, 0 < δ →
      Tendsto (fun a ↦ integralTail B (X a - Y a) 𝓕 P c T δ) l (𝓝 0)) (hε : 0 < ε) :
    Tendsto (fun a ↦ integralTail B' ((fun t ω ↦ L (X a t ω)) - fun t ω ↦ L (Y a t ω)) 𝓕 P c T ε)
      l (𝓝 0) := by
  refine tendsto_const_nhds.squeeze (hXY (ε / ‖M‖ₑ) (ENNReal.div_pos hε.ne' eNorm_ne_top))
    (fun _ ↦ zero_le) fun a ↦ ?_
  have h_eq : ((fun t ω ↦ L (X a t ω)) - fun t ω ↦ L (Y a t ω)) =
      fun t ω ↦ L ((X a - Y a) t ω) := by
    ext t ω
    simp only [Pi.sub_apply, map_sub]
  rw [h_eq]
  exact integralTail_le_of_intertwining L M h

/-- **Stopping.** Stopping the integrator at a random time does not increase the uniform tail. The
random time need not be a stopping time, nor be measurable. -/
theorem integralTail_stoppedProcess_le (τ : Ω → WithTop ι) :
    integralTail B (stoppedProcess X τ) 𝓕 P c T ε ≤ integralTail B X 𝓕 P c T ε := by
  refine iSup₂_mono fun W _ ↦ measure_mono fun ω (hω : ε < _) ↦ hω.trans_le ?_
  rw [← W.stoppedProcess_integral, biSup_eNorm_stoppedProcess]
  exact biSup_mono fun s hs ↦ hs.trans (WithTop.untopA_le (min_le_left _ _))

/-- **Localization.** The uniform tail of `X` up to `T` is at most that of `X` stopped at a random
time `σ`, plus the probability that `σ ≤ T`. -/
theorem integralTail_le_add_measure_le (σ : Ω → WithTop ι) :
    integralTail B X 𝓕 P c T ε ≤
      integralTail B (stoppedProcess X σ) 𝓕 P c T ε + P {ω | σ ω ≤ T} := by
  refine integralTail_le_iff.2 fun W hW ↦ ?_
  suffices h_sub : {ω | ε < ⨆ t ≤ T, ‖(W ●[B] X) t ω‖ₑ} ⊆
      {ω | ε < ⨆ t ≤ T, ‖(W ●[B] stoppedProcess X σ) t ω‖ₑ} ∪ {ω | σ ω ≤ T} from
    (measure_mono h_sub).trans <| (measure_union_le _ _).trans <|
      add_le_add (W.measure_lt_iSup_eNorm_integral_le_integralTail hW) le_rfl
  intro ω (hω : ε < _)
  refine or_iff_not_imp_right.2 fun hσ ↦ ?_
  have hσ : (T : WithTop ι) < σ ω := not_le.1 hσ
  refine hω.trans_eq (biSup_congr fun t ht ↦ ?_)
  rw [W.integral_apply_congr fun s hs ↦ (stoppedProcess_eq_of_le
    ((WithTop.coe_le_coe.2 (hs.trans ht)).trans hσ.le)).symm]

/-- The uniform tail for the scalar multiplication and the bound `1` controls the increments of the
integrator from the time `⊥`, which are the integrals of the indicator of `⟦⊥, T⟧`. -/
theorem measure_lt_iSup_eNorm_sub_bot_le_integralTail (X : ι → Ω → F) :
    P {ω | ε < ⨆ t ≤ T, ‖X t ω - X ⊥ ω‖ₑ} ≤
      integralTail (lsmul ℝ ℝ) X 𝓕 P 1 T ε := by
  obtain ⟨K, hK, hK_int⟩ := (isStoppingTime_const 𝓕 T).exists_simpleProcess_eq_indicator (G := F)
    ((finite_singleton (T : WithTop ι)).subset (range_subset_iff.2 fun _ ↦ rfl))
    (u := T) fun _ ↦ le_rfl
  refine le_trans (measure_mono fun ω (hω : ε < _) ↦ ?_)
    (K.measure_lt_iSup_eNorm_integral_le_integralTail fun t ω ↦ ?_)
  · refine hω.trans_eq (biSup_congr fun t ht ↦ ?_)
    rw [hK_int, stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ι)) (WithTop.coe_le_coe.2 ht)]
  · have h_apply := congrFun hK (t, ω)
    rw [Function.uncurry_apply_pair] at h_apply
    rw [h_apply]
    exact (norm_indicator_le_norm_self _ _).trans (by simp)

/-- If the uniform tails of the processes `X a` for the scalar multiplication and the bound `1` tend
to `0` at every level, then their increments from the time `⊥` tend to `0` in probability, uniformly
on `[⊥, T]`. -/
theorem tendsto_measure_le_iSup_eNorm_sub_bot {α : Type*} {l : Filter α} {X : α → ι → Ω → F}
    (h : ∀ δ : ℝ≥0∞, 0 < δ →
      Tendsto (fun a ↦ integralTail (lsmul ℝ ℝ) (X a) 𝓕 P 1 T δ) l (𝓝 0)) (hε : 0 < ε) :
    Tendsto (fun a ↦ P {ω | ε ≤ ⨆ t ≤ T, ‖X a t ω - X a ⊥ ω‖ₑ}) l (𝓝 0) := by
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  refine tendsto_const_nhds.squeeze (h δ hδ) (fun _ ↦ zero_le) fun a ↦ ?_
  refine le_trans (measure_mono fun ω (hω : ε ≤ _) ↦ ?_)
    (measure_lt_iSup_eNorm_sub_bot_le_integralTail (X a))
  exact hδε.trans_le hω

end ContinuousLinearMap
