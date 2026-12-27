/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Skorokhod
public import TauCeti.Probability.WhiteNoise.Walsh.Basic
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.WhiteNoise.Walsh.Deterministic
import TauCeti.Probability.WhiteNoise.Walsh.Existence

/-!
# The Skorokhod integral extends the Walsh integral

Let `W` be a space-time white noise on `ℝ × E`, time first. A random field `g` on `(0, T] × E` may
be integrated against `W` in two ways. The Walsh integral asks that `g` be predictable; the
Skorokhod integral asks for no time order, but sees `g` only through its coordinates
`∫ eₙ g` in an orthonormal basis `(eₙ)` of `L²(dt ⊗ ν)`. This file shows that the two integrals
agree when both are at hand: if `g` is predictable of finite mean energy, for a filtration that
carries no information beyond the noise up to the present, then its coordinates are Skorokhod
integrable and the integral is the Walsh integral of `g`.

For a functional `F` of the noise up to the time `a` and a deterministic `f` that vanishes up to
`a`, both integrals of `F f` are `F W(f)`, and `F` need not be square integrable. The Skorokhod
integral only needs `F` to be a functional of the noise on a set of times disjoint from the support
of `f`. The Walsh integral needs the time order: if `F` is the indicator of `W(k) > 0`, for `k ≠ 0`
supported after `T`, then no predictable field agrees with `F f`.

## Main results

* `TauCeti.IsWalshIntegral.isSkorokhodIntegral`: the Walsh integral of a predictable field of finite
  mean energy is the Skorokhod integral of its coordinates.
* `TauCeti.IsWalshIntegral.ae_eq_of_isSkorokhodIntegral`: a Walsh and a Skorokhod integral of such a
  field agree almost surely.
* `TauCeti.IsIsonormal.isSkorokhodIntegral_mul_of_mem_timeSlab`: the Skorokhod integral of a
  functional of the noise on some times and a deterministic function supported in other times.
* `TauCeti.IsWalshIntegral.ae_eq_of_isSkorokhodIntegral_mul`: a Walsh and a Skorokhod integral of a
  past functional times a deterministic function of the future agree almost surely.
* `TauCeti.IsSpaceTimeWhiteNoise.not_isWalshIntegral_of_ae_eq_indicator_mul`: without the time order
  the Walsh integral need not exist.

## References

* J. Quastel, A. Ramírez, B. Virág, *KPZ fluctuations in the planar stochastic heat equation*,
  Duke Math. J. 174 (2025), arXiv:2210.13607, §2, for the `L¹` form of the Skorokhod integral.
* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, §1.3.2, for the
  agreement of the Skorokhod integral with the Itô integral on adapted integrands.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti

open WhiteNoise

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ν : Measure E} {ℱ : Filtration ℝ≥0 mΩ} {t₀ : ℝ}
  {W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ} {T : ℝ≥0}
  {g : ℝ≥0 → E → Ω → ℝ} {I S : Ω → ℝ} {φ : Lp ℝ 2 ((volume : Measure ℝ).prod ν)}
  {e : HilbertBasis ℕ ℝ (Lp ℝ 2 ((volume : Measure ℝ).prod ν))}

/-- **The Skorokhod integral of a product separated in time.** If `F` is an integrable functional of
the noise on the times `J`, and `φ` is supported in times `K` disjoint from `J`, then `F φ` is
Skorokhod integrable, with integral `F W(φ)`. Neither set of times has to precede the other. -/
theorem IsIsonormal.isSkorokhodIntegral_mul_of_mem_timeSlab (hW : IsIsonormal W P)
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 ((volume : Measure ℝ).prod ν))) {J K : Set ℝ}
    (hJK : Disjoint J K) {F : Ω → ℝ} (hF : Measurable[Probability.blockSigma W (timeSlab ν J)] F)
    (hFint : Integrable F P) (hφ : φ ∈ timeSlab ν K) :
    IsSkorokhodIntegral P W e (fun n ω ↦ F ω * ⟪e n, φ⟫) (fun ω ↦ F ω * W φ ω) := by
  refine hW.isSkorokhodIntegral_mul e (timeSlab ν J) ?_ hFint
    ((Submodule.mem_orthogonal _ _).2 fun ψ hψ ↦ inner_eq_zero_of_mem_timeSlab hJK hψ hφ)
  rwa [← isonormalSigma_restrict] at hF

/-- Information contained in the noise on some functions is contained in the whole noise. -/
private theorem le_isonormalSigma {m : MeasurableSpace Ω}
    {K : Set (Lp ℝ 2 ((volume : Measure ℝ).prod ν))} (h : m ≤ Probability.blockSigma W K) :
    m ≤ isonormalSigma W := by
  rw [isonormalSigma_def]
  exact h.trans (Probability.blockSigma_mono (subset_univ _))

section Coordinates

/-! ### Coordinates of a predictable field -/

/-- The product of a function in `L²(dt ⊗ ν)` and a section of finite energy is integrable. -/
private theorem integrable_mul_of_fieldEnergy_lt_top (hg : IsPredictableField ℱ g)
    (ψ : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) (t₀ : ℝ) {ω : Ω}
    (hω : ν.fieldEnergy g T ω < ∞) :
    Integrable (fun z : ℝ≥0 × E ↦ ψ (t₀ + z.1, z.2) * g z.1 z.2 ω)
      ((Probability.timeMeasure T).prod ν) := by
  have hm : AEStronglyMeasurable (fun z : ℝ≥0 × E ↦ g z.1 z.2 ω)
    ((Probability.timeMeasure T).prod ν) := (hg.measurable_section ω).aestronglyMeasurable
  rw [Measure.fieldEnergy_def] at hω
  exact (memLp_add_timeMeasure_prod ψ t₀ T).integrable_mul
    (hm.memLp_two_iff_lintegral_enorm_sq_lt_top.2 hω)

/-- The coordinate of a predictable field against a fixed function is known at the horizon. -/
private theorem measurable_integral_mul (hg : IsPredictableField ℱ g)
    (ψ : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) (t₀ : ℝ) (T : ℝ≥0) :
    Measurable[ℱ T] fun ω ↦
      ∫ z, ψ (t₀ + z.1, z.2) * g z.1 z.2 ω ∂(Probability.timeMeasure T).prod ν := by
  refine (IsPredictableField.mul (.of_measurable (f := fun s y ↦ ψ (t₀ + s, y)) ?_)
    hg).measurable_integral T
  exact (Lp.stronglyMeasurable ψ).measurable.comp (by fun_prop)

/-- The Cauchy–Schwarz bound for the coordinate of a predictable field against a fixed function. -/
private theorem eLpNorm_integral_mul_le [SFinite ν] [SFinite P] (hg : IsPredictableField ℱ g)
    (ψ : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) (t₀ : ℝ) (T : ℝ≥0) :
    eLpNorm (fun ω ↦ ∫ z, ψ (t₀ + z.1, z.2) * g z.1 z.2 ω ∂(Probability.timeMeasure T).prod ν) 2 P ≤
      eLpNorm (fun z : ℝ≥0 × E ↦ ψ (t₀ + z.1, z.2)) 2 ((Probability.timeMeasure T).prod ν) *
        eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2) 2
          (((Probability.timeMeasure T).prod P).prod ν) := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow,
    eLpNorm_two_sq_eq_lintegral_fieldEnergy hg.measurable.aemeasurable,
    eLpNorm_two_sq_eq_lintegral ((measurable_integral_mul hg ψ t₀ T).mono (ℱ.le T)
      le_rfl).aestronglyMeasurable,
    ← lintegral_const_mul _ ((hg.measurable_fieldEnergy T).mono (ℱ.le T) le_rfl)]
  refine lintegral_mono fun ω ↦ ?_
  rw [Measure.fieldEnergy_def,
    ← eLpNorm_two_sq_eq_lintegral (hg.measurable_section ω).aestronglyMeasurable, ← mul_pow]
  gcongr
  exact enorm_integral_mul_le

end Coordinates

/-- The Skorokhod integral of `1_{(r, r']}(s) a(ω) 1_A(y)`, for `a` a bounded functional of the
noise up to the time `t₀ + r`, is its elementary integral. -/
private theorem isSkorokhodIntegral_step (hW : IsIsonormal W P)
    (hℱ : ∀ r, ℱ r ≤ Probability.blockSigma W (timeSlab ν (Iic (t₀ + r)))) {r r' : ℝ≥0}
    (hr : r ≤ r') {a : Ω → ℝ} (haC : ∃ C, ∀ ω, |a ω| ≤ C) (ha : Measurable[ℱ r] a) {A : Set E}
    (hA : MeasurableSet A) (hνA : ν A ≠ ∞)
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 ((volume : Measure ℝ).prod ν))) (T : ℝ≥0) :
    IsSkorokhodIntegral P W e
      (fun n ω ↦ ∫ z, e n (t₀ + z.1, z.2) *
        ((Ioc r r').indicator 1 z.1 * a ω * A.indicator 1 z.2) ∂(Probability.timeMeasure T).prod ν)
      (fun ω ↦ a ω * (martingaleMeasure W t₀ (min r' T) hA hνA ω -
        martingaleMeasure W t₀ (min r T) hA hνA ω)) := by
  have := hW.isProbabilityMeasure
  obtain ⟨C, hC⟩ := haC
  set ψ := timeTensor ν (t₀ + (min r T : ℝ≥0)) (t₀ + (min r' T : ℝ≥0))
    (indicatorConstLp 2 hA hνA 1)
  have hψ : ψ ∈ timeSlab ν (Ioc (t₀ + (min r T : ℝ≥0)) (t₀ + (min r' T : ℝ≥0))) :=
    timeTensor_mem_timeSlab _ _ _
  have hdisj : Disjoint (Iic (t₀ + r)) (Ioc (t₀ + (min r T : ℝ≥0)) (t₀ + (min r' T : ℝ≥0))) := by
    refine disjoint_left.2 fun x hx hx' ↦ ?_
    rcases le_total r T with h | h
    · exact hx'.1.not_ge (by simpa [min_eq_left h] using hx)
    · simp [min_eq_right h, min_eq_right (h.trans hr)] at hx'
  refine (hW.isSkorokhodIntegral_mul_of_mem_timeSlab e hdisj (ha.mono (hℱ r) le_rfl)
    (.of_bound (ha.mono (ℱ.le r) le_rfl).aestronglyMeasurable C (.of_forall hC)) hψ).congr_ae
    (fun n ↦ .of_forall fun ω ↦ ?_) ?_
    (fun n ↦ (measurable_integral_mul (elementaryWalsh.isPredictableField
      (elementaryWalsh.step_mem (t₀ := t₀) (W := W) hr ⟨C, hC⟩ ha hA hνA)) _ t₀ T).mono
      (le_isonormalSigma (hℱ T)) le_rfl) ?_
  · -- the coordinates of `a ψ`
    simp only
    rw [← integral_add_timeMeasure_prod_mul (T := T) (t₀ := t₀) (e n)
      (timeSlab_mono (Ioc_subset_Ioc (by simp) (by gcongr; exact min_le_right _ _)) hψ),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [timeTensor_min_indicatorConstLp_ae_eq t₀ r r' T hA hνA] with z hz
    rw [hz]
    ring
  · filter_upwards [hW.cylindricalWiener_sub_ae_eq t₀ (min_le_min_right T hr)
      (indicatorConstLp 2 hA hνA 1)] with ω hω
    simp only [martingaleMeasure_eq_cylindricalWiener]
    rw [← hω, Pi.sub_apply]
  · simp only [martingaleMeasure_def]
    exact (ha.mono (le_isonormalSigma (hℱ r)) le_rfl).mul
      ((measurable_isonormalSigma W _).sub (measurable_isonormalSigma W _))

/-- The elementary case of `IsWalshIntegral.isSkorokhodIntegral`. -/
private theorem isSkorokhodIntegral_of_mem_elementaryWalsh [SFinite ν] (hW : IsIsonormal W P)
    (hℱ : ∀ r, ℱ r ≤ Probability.blockSigma W (timeSlab ν (Iic (t₀ + r))))
    {p : (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ)} (hp : p ∈ elementaryWalsh ℱ t₀ W)
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 ((volume : Measure ℝ).prod ν))) (T : ℝ≥0) :
    IsSkorokhodIntegral P W e
      (fun n ω ↦ ∫ z, e n (t₀ + z.1, z.2) * p.1 z.1 z.2 ω ∂(Probability.timeMeasure T).prod ν)
      (p.2 T) := by
  induction hp using elementaryWalsh.induction_on with
  | step r r' hr a haC ha A hA hνA => exact isSkorokhodIntegral_step hW hℱ hr haC ha hA hνA e T
  | zero =>
    convert IsSkorokhodIntegral.zero P W e using 1
    ext n ω
    simp
  | add p q hp hq hp' hq' =>
    convert hp'.add (fun n ↦ hW.measurable _) hq' using 3 with n ω
    rw [← integral_add
      (integrable_mul_of_fieldEnergy_lt_top (elementaryWalsh.isPredictableField hp) _ t₀
        (elementaryWalsh.fieldEnergy_lt_top hp T ω))
      (integrable_mul_of_fieldEnergy_lt_top (elementaryWalsh.isPredictableField hq) _ t₀
        (elementaryWalsh.fieldEnergy_lt_top hq T ω))]
    simp [mul_add]
  | smul c p _ hp =>
    convert hp.const_mul c using 3 with n ω
    rw [← integral_const_mul]
    simp [mul_left_comm]

namespace IsWalshIntegral

/-- **The Skorokhod integral extends the Walsh integral.** Let `g` be predictable of finite mean
energy for a filtration that knows at the time `r` no more than the noise up to the time `t₀ + r`,
such as the natural filtration of the noise. Then the coordinates of `g` in an orthonormal basis of
`L²(dt ⊗ ν)` are Skorokhod integrable, and their integral is the Walsh integral of `g`, chosen as a
functional of the noise. -/
theorem isSkorokhodIntegral [SigmaFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hℱ : ∀ r, ℱ r ≤ Probability.blockSigma W (timeSlab ν (Iic (t₀ + r))))
    (hfin : ∫⁻ ω, ν.fieldEnergy g T ω ∂P ≠ ∞) (hIm : Measurable[isonormalSigma W] I)
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 ((volume : Measure ℝ).prod ν))) :
    IsSkorokhodIntegral P W e
      (fun n ω ↦ ∫ z, e n (t₀ + z.1, z.2) * g z.1 z.2 ω ∂(Probability.timeMeasure T).prod ν) I := by
  have := hW.isProbabilityMeasure
  have hg := hI.isPredictableField
  obtain ⟨p, hp, hpg⟩ := elementaryWalsh.exists_seq_tendsto_lintegral_fieldEnergy_sub W t₀ hg hfin
  have hpm (i : ℕ) := elementaryWalsh.isPredictableField (hp i)
  refine .of_tendsto (fun n ↦ hW.measurable _) (l := atTop)
    (.of_forall fun i ↦ isSkorokhodIntegral_of_mem_elementaryWalsh hW.toIsIsonormal hℱ (hp i) e T)
    (fun n ↦ (measurable_integral_mul hg (e n) t₀ T).mono (le_isonormalSigma (hℱ T)) le_rfl) hIm
    (fun n ↦ MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm one_le_two ?_)
    (MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm one_le_two (hI.tendsto_eLpNorm_sub hW
      (fun i ↦ isWalshIntegral_of_mem (hp i) T) hpg))
  have hlim := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_sub_of_tendsto_lintegral_fieldEnergy
    (.of_forall fun i ↦ ((hpm i).sub hg).measurable.aemeasurable) hpg)
    (.inr (memLp_add_timeMeasure_prod (e n) t₀ T).eLpNorm_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun i ↦ ?_
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_integral_mul_le ((hpm i).sub hg) (e n) t₀ T)
  filter_upwards [hI.ae_fieldEnergy_lt_top] with ω hω
  rw [Pi.sub_apply, ← integral_sub
    (integrable_mul_of_fieldEnergy_lt_top (hpm i) _ t₀
      (elementaryWalsh.fieldEnergy_lt_top (hp i) T ω))
    (integrable_mul_of_fieldEnergy_lt_top hg _ t₀ hω)]
  simp [mul_sub]

/-- **Agreement of the Walsh and Skorokhod integrals.** Let `g` be predictable of finite mean energy
for a filtration that knows at the time `r` no more than the noise up to the time `t₀ + r`. If `I`
is a Walsh integral of `g` and `S` is a Skorokhod integral of the coordinates of `g`, then `I = S`
almost surely. -/
theorem ae_eq_of_isSkorokhodIntegral [SigmaFinite ν] (hI : IsWalshIntegral ℱ t₀ W P T g I)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hℱ : ∀ r, ℱ r ≤ Probability.blockSigma W (timeSlab ν (Iic (t₀ + r))))
    (hfin : ∫⁻ ω, ν.fieldEnergy g T ω ∂P ≠ ∞) {G : ℕ → Ω → ℝ} (hS : IsSkorokhodIntegral P W e G S)
    (hG : ∀ n, G n =ᵐ[P] fun ω ↦
      ∫ z, e n (t₀ + z.1, z.2) * g z.1 z.2 ω ∂(Probability.timeMeasure T).prod ν) :
    I =ᵐ[P] S := by
  obtain ⟨J, hJm, hJ⟩ := hI.exists_of_le hW le_rfl
  have hJS := hJ.isSkorokhodIntegral hW hℱ hfin
    (hJm.measurable.mono (le_isonormalSigma (hℱ T)) le_rfl) e
  exact (hI.ae_eq hJ hW).trans (hJS.ae_eq hW.toIsIsonormal
    (hS.congr_ae hG .rfl hJS.measurable_integrand hS.measurable))

/-- **Agreement for a past functional times a deterministic function of the future.** Let `F` be a
functional of the noise in the times `(t₀, t₀ + a]`, let `φ ∈ L²(dt ⊗ ν)` be supported in the times
`(t₀ + a, t₀ + T]`, and let `g` be a field that agrees with `F φ` when times are counted from `t₀`.
If `I` is a Walsh integral of `g` and `S` is a Skorokhod integral of the coordinates of `F φ`, then
`I = S` almost surely. No moment of `F` is assumed. -/
theorem ae_eq_of_isSkorokhodIntegral_mul [SigmaFinite ν] {a : ℝ≥0} {F : Ω → ℝ}
    (hI : IsWalshIntegral ℱ t₀ W P T g I) (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hF : Measurable[naturalFiltration W hW.measurable t₀ a] F)
    (hφ : φ ∈ timeSlab ν (Ioc (t₀ + a) (t₀ + T)))
    (hg : ∀ᵐ ω ∂P, ∀ᵐ z ∂(Probability.timeMeasure T).prod ν,
      g z.1 z.2 ω = F ω * φ (t₀ + z.1, z.2))
    (hS : IsSkorokhodIntegral P W e (fun n ω ↦ F ω * ⟪e n, φ⟫) S) : I =ᵐ[P] S := by
  -- the version of `φ` that vanishes at all times up to `a`
  set f : ℝ≥0 → E → ℝ := fun s y ↦ (Ioi a).indicator (fun s ↦ φ (t₀ + s, y)) s
  have hf : Measurable fun z : ℝ≥0 × E ↦ f z.1 z.2 :=
    ((Lp.stronglyMeasurable φ).measurable.comp (g := φ) (f := fun z : ℝ≥0 × E ↦ (t₀ + z.1, z.2))
      (by fun_prop)).indicator (measurable_fst measurableSet_Ioi)
  have hfφ : ∀ᵐ z ∂(Probability.timeMeasure T).prod ν, f z.1 z.2 = φ (t₀ + z.1, z.2) := by
    filter_upwards [(quasiMeasurePreserving_add_timeMeasure_prod ν t₀ T).ae
      (mem_timeSlab_iff.1 hφ)] with z hz
    by_cases hza : z.1 ∈ Ioi a
    · exact indicator_of_mem hza _
    · rw [hz fun h ↦ hza (by simpa using h.1)]
      exact indicator_of_notMem hza _
  have hFf := hW.isWalshIntegral_mul_deterministic (hF.mono (hW.naturalFiltration_le a) le_rfl)
    (timeSlab_mono (Ioc_subset_Ioc_left (by simp)) hφ) hf
    (fun s y hs ↦ indicator_of_notMem (notMem_Ioi.2 hs) _) hfφ
  refine ((hI.congr hFf.isPredictableField (hg.mono fun ω hω ↦ ?_) .rfl).ae_eq hFf hW).trans ?_
  · filter_upwards [hω, hfφ] with z h₁ h₂
    rw [h₁, h₂]
  by_cases hφ₀ : φ = 0
  · subst hφ₀
    have hS₀ : S =ᵐ[P] 0 := hS.ae_eq hW.toIsIsonormal <| by
      convert IsSkorokhodIntegral.zero P W e using 1
      ext n ω
      simp
    filter_upwards [hS₀, hW.isLinearRandomField.apply_zero] with ω h₁ h₂
    simp [h₁, h₂]
  · -- some coordinate of `φ` is not zero, so `F` is integrable
    obtain ⟨n, hn⟩ : ∃ n, ⟪e n, φ⟫ ≠ 0 := by
      by_contra! h
      refine hφ₀ ((LinearIsometryEquiv.map_eq_zero_iff e.repr).1 (lp.ext (funext fun n ↦ ?_)))
      simp [e.repr_apply_apply, h n]
    have hFint : Integrable F P := by
      simpa [hn] using (hS.integrable_integrand n).mul_const ⟪e n, φ⟫⁻¹
    rw [naturalFiltration_apply] at hF
    exact (hW.toIsIsonormal.isSkorokhodIntegral_mul_of_mem_timeSlab e
      (Ioc_disjoint_Ioc_of_le le_rfl) hF hFint hφ).ae_eq hW.toIsIsonormal hS

end IsWalshIntegral

/-- A nonzero variable `W k` of a white noise is positive with probability neither zero nor one, so
the indicator of this event is not almost surely constant. -/
private theorem IsIsonormal.not_ae_eq_const_indicator_pos (hW : IsIsonormal W P)
    {k : Lp ℝ 2 ((volume : Measure ℝ).prod ν)} (hk : k ≠ 0) (c : ℝ) :
    ¬ ({ω | 0 < W k ω}.indicator 1 : Ω → ℝ) =ᵐ[P] fun _ ↦ c := fun h ↦ by
  have := hW.isProbabilityMeasure
  have hint := (hW.memLp_two k).integrable one_le_two
  have h₀ : W k =ᵐ[P] 0 := by
    by_cases hc : c = 0
    · have hle : 0 ≤ᵐ[P] fun ω ↦ -W k ω := by
        filter_upwards [h] with ω hω
        by_contra hlt
        simp_all
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hle hint.neg).1
        (by rw [integral_neg, hW.integral_eq_zero, neg_zero])] with ω hω
      simpa using hω
    · refine (integral_eq_zero_iff_of_nonneg_ae ?_ hint).1 (hW.integral_eq_zero k)
      filter_upwards [h] with ω hω
      by_contra hlt
      have : ω ∉ {ω | 0 < W k ω} := fun h' ↦ hlt (le_of_lt h')
      simp_all
  have hnorm := hW.integral_sq k
  rw [integral_congr_ae (h₀.mono fun ω hω ↦ by rw [hω]; simp : _ =ᵐ[P] fun _ ↦ (0 : ℝ))] at hnorm
  exact hk (by simpa using hnorm.symm)

/-- **The Walsh integral needs the time order.** Let `φ ≠ 0` be supported in the times
`(t₀, t₀ + T]`, let `k ≠ 0` be supported in the times after `t₀ + T`, and let `F` be the indicator
of the event `W k > 0`. By `TauCeti.IsIsonormal.isSkorokhodIntegral_mul_of_mem_timeSlab`, the
product `F φ` has the Skorokhod integral `F W(φ)`. But no field that agrees with `F φ` almost
everywhere has a Walsh integral up to `T`, because none is predictable. -/
theorem IsSpaceTimeWhiteNoise.not_isWalshIntegral_of_ae_eq_indicator_mul
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hφ : φ ∈ timeSlab ν (Ioc t₀ (t₀ + T))) (hφ₀ : φ ≠ 0)
    {k : Lp ℝ 2 ((volume : Measure ℝ).prod ν)} (hk : k ∈ timeSlab ν (Ioi (t₀ + T))) (hk₀ : k ≠ 0)
    (hg : ∀ᵐ ω ∂P, ∀ᵐ z ∂(Probability.timeMeasure T).prod ν,
      g z.1 z.2 ω = {ω | 0 < W k ω}.indicator 1 ω * φ (t₀ + z.1, z.2)) :
    ¬ IsWalshIntegral ℱ t₀ W P T g I := fun hI ↦ by
  have hne : ¬ (fun z : ℝ≥0 × E ↦ φ (t₀ + z.1, z.2)) =ᵐ[(Probability.timeMeasure T).prod ν] 0 :=
    fun h ↦ hφ₀ <| by
      have h' := eLpNorm_add_timeMeasure_prod hφ
      rw [eLpNorm_congr_ae h, eLpNorm_zero] at h'
      exact eNorm_eq_zero.1 h'.symm
  have hind : Indep (.comap ({ω | 0 < W k ω}.indicator 1 : Ω → ℝ) inferInstance) (ℱ T) P := by
    refine indep_of_indep_of_le_left (hW.indep_blockSigma_Ioi T) (Measurable.comap_le ?_)
    refine Measurable.indicator ?_ (Probability.measurable_blockSigma_of_mem hk measurableSet_Ioi)
    exact measurable_const
  obtain ⟨c, hc⟩ := hI.isPredictableField.exists_ae_eq_const_of_indep hind hne hg
  exact hW.toIsIsonormal.not_ae_eq_const_indicator_pos hk₀ c hc

end TauCeti
