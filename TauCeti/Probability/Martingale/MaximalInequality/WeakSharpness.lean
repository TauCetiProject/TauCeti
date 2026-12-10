/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Collapse
public import TauCeti.MeasureTheory.Function.Lorentz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sharpness of the weak-type Doob inequality

Doob's maximal inequality bounds the weak `Lᵖ` norm of the running maximum of a martingale by
`p' = p / (p - 1)` times the weak `Lᵖ` norm of its terminal value, for `1 < p < ∞`. This file
shows that the constant `p'` cannot be improved, by comparing martingales with Hardy averages on
the half-line.

For a step `δ > 0`, level `-k ≤ 0` of `TauCeti.halfLineAtomFiltration δ` treats the interval
`(0, k δ]` as a single atom and keeps all Borel sets of its complement, and the levels `n ≥ 0`
are Borel. Conditioning a nonnegative `h` at level `-⌈t / δ⌉` averages it over an interval
`(0, a]` with `t ≤ a < t + δ`, which dominates the Hardy average `(t + δ)⁻¹ ∫₀ᵗ h`. For
`h(t) = 1_{(0,1]}(t) t^(-1/p)`, of weak `Lᵖ` norm at most one, the Hardy average at `t ∈ (0, 1]`
is `p' h(t)`, so the running maximum of the generated martingale has weak norm at least nearly
`p'` once `δ` is small.

## Main declarations

* `TauCeti.halfLineAtomFiltration`: the filtration of the real line collapsing `(0, -n δ]` at
  level `n`.
* `TauCeti.iInf_halfLineAtomFiltration`: for `δ > 0` its tail σ-algebra collapses `(0, ∞)`.
* `TauCeti.inv_mul_setIntegral_le_condExp_halfLineAtomFiltration`: for `t > 0`, the conditional
  expectation at level `-⌈t / δ⌉` dominates the averaged integral `(t + δ)⁻¹ ∫₀ᵗ h`.
* `TauCeti.exists_weak_doob_counterexample`: for every `C < p'` there is a martingale on the
  half-line whose terminal value has weak `Lᵖ` norm at most one and whose running maximum has
  weak `Lᵖ` norm larger than `C` times it.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, §3.2.a.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TauCeti

/-- The filtration of the real line, indexed by `ℤ`, whose level `n` collapses the interval
`(0, -n δ]` to an atom and keeps every Borel set of its complement. Levels `n ≥ 0` are the Borel
σ-algebra. For `δ > 0`, as `n → -∞` the atom grows to the whole half-line; for `δ = 0` every
atom is empty and every level is the Borel σ-algebra. -/
noncomputable def halfLineAtomFiltration (δ : ℝ≥0) :
    Filtration ℤ (inferInstance : MeasurableSpace ℝ) where
  seq n := MeasurableSpace.collapse (inferInstance : MeasurableSpace ℝ) (Ioc (0 : ℝ) (-n * δ))
  mono' _ _ hnm := MeasurableSpace.collapse_anti _ <| Ioc_subset_Ioc_right <| by gcongr
  le' _ := MeasurableSpace.collapse_le _ _

/-- Level `n` of the half-line atom filtration collapses `(0, -n δ]`. -/
theorem halfLineAtomFiltration_apply (δ : ℝ≥0) (n : ℤ) :
    halfLineAtomFiltration δ n =
      MeasurableSpace.collapse (inferInstance : MeasurableSpace ℝ) (Ioc (0 : ℝ) (-n * δ)) :=
  (rfl)

/-- Levels `n ≥ 0` of the half-line atom filtration are the Borel σ-algebra. -/
@[simp]
theorem halfLineAtomFiltration_of_nonneg (δ : ℝ≥0) {n : ℤ} (hn : 0 ≤ n) :
    halfLineAtomFiltration δ n = (inferInstance : MeasurableSpace ℝ) := by
  rw [halfLineAtomFiltration_apply, Ioc_eq_empty (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (by exact_mod_cast hn)) δ.coe_nonneg)), MeasurableSpace.collapse_empty]

/-- For `δ > 0` the tail σ-algebra of the half-line atom filtration collapses the whole
half-line `(0, ∞)`: its sets are the Borel sets that contain `(0, ∞)` or are disjoint from it. -/
theorem iInf_halfLineAtomFiltration {δ : ℝ≥0} (hδ : 0 < δ) :
    ⨅ n, halfLineAtomFiltration δ n =
      MeasurableSpace.collapse (inferInstance : MeasurableSpace ℝ) (Ioi 0) := by
  simp_rw [halfLineAtomFiltration_apply]
  rw [MeasurableSpace.iInf_collapse fun i j => ⟨min i j, Ioc_subset_Ioc_right (by gcongr; simp),
    Ioc_subset_Ioc_right (by gcongr; simp)⟩]
  congr 1
  ext x
  simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  refine ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (x / δ)
  refine ⟨-k, hx, ?_⟩
  rw [div_lt_iff₀ (by exact_mod_cast hδ)] at hk
  push_cast
  linarith

/-- The half-line atom filtration is σ-finite for every measure that is finite on compact sets. -/
instance (δ : ℝ≥0) (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    SigmaFiniteFiltration μ (halfLineAtomFiltration δ) :=
  ⟨fun _ => sigmaFinite_trim_collapse measure_Ioc_lt_top.ne⟩

/-- **Martingale averages dominate Hardy averages.** For a nonnegative integrable `h` on the
half-line and `t > 0`, the conditional expectation of `h` at level `-⌈t / δ⌉` of the half-line
atom filtration is, at `t`, at least `(t + δ)⁻¹ ∫₀ᵗ h`. -/
theorem inv_mul_setIntegral_le_condExp_halfLineAtomFiltration {δ : ℝ≥0} (hδ : 0 < δ)
    {h : ℝ → ℝ} (hint : Integrable h (volume.restrict (Ioi 0)))
    (hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] h) {t : ℝ} (ht : 0 < t) :
    (t + δ)⁻¹ * ∫ s in Ioc 0 t, h s ≤
      (volume.restrict (Ioi 0))[h | halfLineAtomFiltration δ (-⌈t / δ⌉₊)] t := by
  set ν := volume.restrict (Ioi (0 : ℝ))
  set a : ℝ := ⌈t / δ⌉₊ * δ
  have hδ' : (0 : ℝ) < δ := hδ
  have hta : t ≤ a := (div_le_iff₀ hδ').1 (Nat.le_ceil _)
  have hat : a < t + δ := by
    have := (mul_lt_mul_iff_left₀ hδ').2 (Nat.ceil_lt_add_one (div_pos ht hδ').le)
    rwa [add_mul, div_mul_cancel₀ _ hδ'.ne', one_mul] at this
  have ha : 0 < a := ht.trans_le hta
  have hF : (halfLineAtomFiltration δ (-⌈t / δ⌉₊) : MeasurableSpace ℝ) =
      MeasurableSpace.collapse (inferInstance : MeasurableSpace ℝ) (Ioc (0 : ℝ) a) := by
    rw [halfLineAtomFiltration_apply]; push_cast; rw [neg_neg]
  have hνa : ν (Ioc 0 a) = ENNReal.ofReal a := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
      Real.volume_Ioc, sub_zero]
  -- On the atom `(0, a]` the conditional expectation is the average of `h` over the atom.
  have hcond : ν[h | halfLineAtomFiltration δ (-⌈t / δ⌉₊)] t = a⁻¹ * ∫ s in Ioc 0 a, h s := by
    have := sigmaFinite_trim_collapse (μ := ν) (s := Ioc 0 a) (hνa ▸ ENNReal.ofReal_ne_top)
    rw [hF]
    refine (condExp_collapse_of_mem measurableSet_Ioc (by simpa [hνa] using ha) hint
      ⟨ht, hta⟩).trans ?_
    rw [setAverage_eq, smul_eq_mul, measureReal_def, hνa, ENNReal.toReal_ofReal ha.le,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  have hnn' (b : ℝ) : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] h := by
    rw [← Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]; exact ae_restrict_of_ae hnn
  have hmono : ∫ s in Ioc 0 t, h s ≤ ∫ s in Ioc 0 a, h s := by
    refine setIntegral_mono_set ?_ (hnn' a) (ae_of_all _ (Ioc_subset_Ioc_right hta))
    rw [IntegrableOn, ← Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
    exact hint.restrict
  rw [hcond]
  exact mul_le_mul (inv_anti₀ ha hat.le) hmono (integral_nonneg_of_ae (hnn' t))
    (inv_nonneg.2 ha.le)

/-- The test function `1_{(0,1]}(t) t^(-r)`. -/
private noncomputable def powIndicator (r : ℝ) : ℝ → ℝ :=
  (Ioc 0 1).indicator fun s => s ^ (-r)

private theorem measurable_powIndicator (r : ℝ) : Measurable (powIndicator r) :=
  (measurable_id.pow_const _).indicator measurableSet_Ioc

private theorem integrable_powIndicator {r : ℝ} (hr : r < 1) :
    Integrable (powIndicator r) (volume.restrict (Ioi 0)) :=
  ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -r)).1.integrable_indicator
    measurableSet_Ioc).restrict

private theorem powIndicator_nonneg (r : ℝ) (s : ℝ) : 0 ≤ powIndicator r s :=
  indicator_nonneg (fun s (hs : s ∈ Ioc (0 : ℝ) 1) => Real.rpow_nonneg hs.1.le _) s

/-- For `0 < t ≤ 1`, `∫₀ᵗ s^(-r) ds = t^(1 - r) / (1 - r)` when `r < 1`. -/
private theorem setIntegral_powIndicator {r : ℝ} (hr : r < 1) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) : ∫ s in Ioc 0 t, powIndicator r s = t ^ (1 - r) / (1 - r) := by
  unfold powIndicator
  rw [setIntegral_congr_fun measurableSet_Ioc fun s hs =>
      indicator_of_mem (Ioc_subset_Ioc_right ht1 hs) fun s => s ^ (-r),
    ← intervalIntegral.integral_of_le ht.le, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero, neg_add_eq_sub]

/-- The test function `1_{(0,1]}(t) t^(-1/p)` has weak `Lᵖ` norm at most one, the weak norm of
`t^(-1/p)` on the half-line. -/
private theorem eLorentzNorm_powIndicator_le_one {p : ℝ} (hp : 0 < p) :
    eLorentzNorm (powIndicator p⁻¹) (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0)) ≤ 1 := by
  have h1 := eLorentzNorm_rpow_neg_inv_Ioi (p := ENNReal.ofReal p)
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le] at h1
  exact (eLorentzNorm_indicator_le _ measurableSet_Ioc.nullMeasurableSet).trans h1.le

/-- With a step `0 < δ ≤ ε²`, on `[ε, 1]` the running maximum of the martingale generated by
`1_{(0,1]}(t) t^(-1/p)` is at least `(1 - ε) p'`, where `1 / p' = 1 - 1/p`. -/
private theorem ofReal_le_iSup_enorm_condExp_powIndicator {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    {δ : ℝ≥0} (hδ : 0 < δ) (hδε : (δ : ℝ) ≤ ε ^ 2) {t : ℝ} (ht : t ∈ Icc ε 1) :
    ENNReal.ofReal ((1 - ε) / (1 - p⁻¹)) ≤ ⨆ n : {n : ℤ // n ≤ 0},
      ‖(volume.restrict (Ioi 0))[powIndicator p⁻¹ | halfLineAtomFiltration δ n] t‖ₑ := by
  have hpinv1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  set q : ℝ := 1 - p⁻¹
  have hq : 0 < q := sub_pos.2 hpinv1
  have ht0 : 0 < t := hε.trans_le ht.1
  have hlow := inv_mul_setIntegral_le_condExp_halfLineAtomFiltration hδ
    (integrable_powIndicator hpinv1) (Eventually.of_forall (powIndicator_nonneg _)) ht0
  rw [setIntegral_powIndicator hpinv1 ht0 ht.2] at hlow
  refine le_iSup_of_le ⟨-⌈t / δ⌉₊, by simp⟩ ?_
  rw [Real.eNorm_eq_ofReal ((by positivity : (0 : ℝ) ≤ (t + δ)⁻¹ * (t ^ q / q)).trans hlow)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hlow)
  -- `(1 - ε) (t + ε²) ≤ t` for `t ≥ ε`, and `t ≤ t ^ q` for `t ≤ 1`.
  have htq : t ≤ t ^ q :=
    Real.self_le_rpow_of_le_one ht0.le ht.2 (sub_le_self _ (inv_nonneg.2 (by linarith)))
  have hδt : (0 : ℝ) < t + δ := by positivity
  have hεt : 0 ≤ t - ε + ε ^ 2 := by nlinarith [ht.1]
  have key : (1 - ε) * (t + δ) ≤ t := by
    nlinarith [mul_nonneg hε.le hεt,
      mul_le_mul_of_nonneg_left hδε (by linarith [ht.1, ht.2] : (0 : ℝ) ≤ 1 - ε)]
  have hle : 1 - ε ≤ t ^ q / (t + δ) := by
    rw [le_div_iff₀ hδt]; linarith
  calc (1 - ε) / q ≤ t ^ q / (t + δ) / q := div_le_div_of_nonneg_right hle hq.le
    _ = (t + δ)⁻¹ * (t ^ q / q) := by ring

/-- With a step `0 < δ ≤ ε²`, the running maximum of the martingale generated by
`1_{(0,1]}(t) t^(-1/p)` has weak `Lᵖ` norm at least `(1 - ε) p' (1 - ε)^(1/p)`. -/
private theorem ofReal_le_eLorentzNorm_iSup_condExp_powIndicator {p ε : ℝ} (hp : 1 < p)
    (hε : 0 < ε) (hε1 : ε < 1) {δ : ℝ≥0} (hδ : 0 < δ) (hδε : (δ : ℝ) ≤ ε ^ 2) :
    ENNReal.ofReal ((1 - ε) / (1 - p⁻¹) * (1 - ε) ^ p⁻¹) ≤
      eLorentzNorm (fun t => ⨆ n : {n : ℤ // n ≤ 0},
        ‖(volume.restrict (Ioi 0))[powIndicator p⁻¹ | halfLineAtomFiltration δ n] t‖ₑ)
        (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc : 0 ≤ (1 - ε) / (1 - p⁻¹) :=
    div_nonneg (by linarith) (sub_pos.2 (inv_lt_one_of_one_lt₀ hp)).le
  -- Compare the running maximum with the constant `(1 - ε) p'` on `[ε, 1]`.
  have hνI : volume.restrict (Ioi 0) (Icc ε 1) = ENNReal.ofReal (1 - ε) := by
    rw [Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.2 fun x (hx : x ∈ Icc ε 1) => hε.trans_le hx.1, Real.volume_Icc]
  have hind := eLorentzNorm_indicator_const_top (μ := volume.restrict (Ioi (0 : ℝ))) (A := Icc ε 1)
    measurableSet_Icc.nullMeasurableSet ((1 - ε) / (1 - p⁻¹))
    (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
  rw [hνI, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, Real.eNorm_eq_ofReal hc,
    ENNReal.ofReal_rpow_of_nonneg (by linarith) (inv_nonneg.2 hp0.le),
    ← ENNReal.ofReal_mul hc] at hind
  rw [← hind]
  refine eLorentzNorm_mono_eNorm_ae (aestronglyMeasurable_const.indicator measurableSet_Icc)
    (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc ε 1
  · rw [indicator_of_mem ht, eNorm_eq_self, Real.eNorm_eq_ofReal hc]
    exact ofReal_le_iSup_enorm_condExp_powIndicator hp hε hδ hδε ht
  · simp [indicator_of_notMem ht]

/-- **The weak-type Doob constant `p'` is sharp.** For `1 < p < ∞` and every `C < p / (p - 1)`,
there are a σ-finite filtration on the half-line and a martingale `f` whose terminal value `f 0`
has weak `Lᵖ` norm at most one, while the running maximum `sup_{n ≤ 0} ‖f n‖` has weak `Lᵖ` norm
strictly larger than `C` times that of `f 0`. -/
theorem exists_weak_doob_counterexample {p : ℝ} (hp : 1 < p) {C : ℝ≥0}
    (hC : (C : ℝ) < p / (p - 1)) :
    ∃ (F : Filtration ℤ (inferInstance : MeasurableSpace ℝ)) (f : ℤ → ℝ → ℝ),
      SigmaFiniteFiltration (volume.restrict (Ioi 0)) F ∧
      Martingale f F (volume.restrict (Ioi 0)) ∧
      eLorentzNorm (f 0) (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0)) ≤ 1 ∧
      C * eLorentzNorm (f 0) (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0)) <
        eLorentzNorm (fun t => ⨆ n : {n : ℤ // n ≤ 0}, ‖f n t‖ₑ) (ENNReal.ofReal p) ∞
          (volume.restrict (Ioi 0)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpinv1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  -- `q = 1 - 1/p` is the reciprocal of the conjugate exponent `p' = p / (p - 1)`.
  set q : ℝ := 1 - p⁻¹ with hq_def
  have hq : 0 < q := sub_pos.2 hpinv1
  have hCq : (C : ℝ) * q < 1 := by
    have hpq : p / (p - 1) = q⁻¹ := by rw [hq_def]; field_simp
    rw [hpq] at hC
    simpa [inv_mul_cancel₀ hq.ne'] using mul_lt_mul_of_pos_right hC hq
  -- Choose `ε` with `C q < (1 - ε)²`, and take the step `δ = ε²`.
  set ε : ℝ := (1 - C * q) / 2 with hε_def
  have hCq0 : 0 ≤ (C : ℝ) * q := mul_nonneg C.coe_nonneg hq.le
  have hε : 0 < ε := by rw [hε_def]; linarith
  have hε1 : ε < 1 := by rw [hε_def]; linarith
  have hεC : (C : ℝ) * q < (1 - ε) * (1 - ε) := by rw [hε_def]; nlinarith
  obtain ⟨δ, hδε⟩ : ∃ δ : ℝ≥0, (δ : ℝ) = ε ^ 2 := ⟨⟨ε ^ 2, sq_nonneg ε⟩, rfl⟩
  have hδ : 0 < δ := by rw [← NNReal.coe_pos, hδε]; positivity
  -- The terminal value is the test function itself, since level `0` is the Borel σ-algebra.
  have hf0 : (volume.restrict (Ioi 0))[powIndicator p⁻¹ | halfLineAtomFiltration δ 0] =
      powIndicator p⁻¹ := by
    have : SigmaFinite ((volume.restrict (Ioi (0 : ℝ))).trim le_rfl) := by
      rw [trim_eq_self]; infer_instance
    rw [halfLineAtomFiltration_of_nonneg δ le_rfl]
    exact condExp_of_stronglyMeasurable le_rfl (measurable_powIndicator _).stronglyMeasurable
      (integrable_powIndicator hpinv1)
  have hweak := eLorentzNorm_powIndicator_le_one hp0
  refine ⟨halfLineAtomFiltration δ,
    fun n => (volume.restrict (Ioi 0))[powIndicator p⁻¹ | halfLineAtomFiltration δ n],
    inferInstance, martingale_condExp _ _ _, by simpa only [hf0] using hweak, ?_⟩
  refine lt_of_lt_of_le ?_
    (ofReal_le_eLorentzNorm_iSup_condExp_powIndicator hp hε hε1 hδ hδε.le)
  simp only [hf0]
  have hrpow : 1 - ε ≤ (1 - ε) ^ p⁻¹ :=
    Real.self_le_rpow_of_le_one (by linarith) (by linarith) hpinv1.le
  calc (C : ℝ≥0∞) * eLorentzNorm (powIndicator p⁻¹) (ENNReal.ofReal p) ∞
          (volume.restrict (Ioi 0)) ≤ C * 1 := by gcongr
    _ = ENNReal.ofReal C := by rw [mul_one, ENNReal.ofReal_coe_nnreal]
    _ < ENNReal.ofReal ((1 - ε) / q * (1 - ε) ^ p⁻¹) := by
      rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      calc (C : ℝ) = C * q / q := by field_simp
        _ < (1 - ε) * (1 - ε) / q := div_lt_div_of_pos_right hεC hq
        _ ≤ (1 - ε) / q * (1 - ε) ^ p⁻¹ := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by linarith)) hq.le

end TauCeti
