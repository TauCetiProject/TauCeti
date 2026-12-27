/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.Moments.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Integral.Entropy.Duality
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EntropyMethod.Herbst
import TauCeti.Probability.Concentration.EntropyMethod.ModifiedLogSobolev

/-!
# The exponential Efron–Stein inequality

Resample each coordinate independently and sum the mean squared positive drops of `f`.
An exponential moment of this random variance proxy controls the upper tail of `f`,
even when no deterministic bound on the drops is available. For a.e. measurable `f`, the
moment bound implies integrability of each positive drop and hence of `f` itself.

* `TauCeti.entropy_exp_le_of_resampling` bounds entropy by a weighted mean of any
  upper bound on the proxy.
* `TauCeti.integrable_of_resampling` gives integrability of the upper bound and of `f`.
* `TauCeti.log_mgf_le_of_efronStein_of_le` allows such an upper bound in the exponential moment.
* `TauCeti.log_mgf_le_of_efronStein` uses the resampling proxy itself.

The factor `t θ / (2 - t θ)` obtained here, for `t θ < 2`, is at most half the factor
`t θ / (1 - t θ)` of the reference, which is stated for `t θ < 1`.

We use the same test function `(t / θ) V` in entropy duality at every rate `0 < s < t`.
This gives a uniform quadratic entropy bound to which Herbst's argument applies directly.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 6.16, pp. 186–187.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]
  {f V : (∀ i, α i) → ℝ}

/-- If nonnegative `V` dominates the sum of the mean squared positive drops under resampling,
then `Ent(exp (s f)) ≤ (s² / 2) E[V exp (s f)]` for nonnegative `s`. The function `f` need only be
almost everywhere measurable, since resampling a coordinate preserves the product measure. -/
theorem entropy_exp_le_of_resampling (hf : AEMeasurable f (Measure.pi P)) {s : ℝ} (hs : 0 ≤ s)
    (hV : 0 ≤ᵐ[Measure.pi P] V)
    (hle : ∀ᵐ x ∂(Measure.pi P), ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (Function.update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x))
    (hVe : Integrable (fun x ↦ V x * exp (s * f x)) (Measure.pi P)) :
    (Measure.pi P).entropy (fun x ↦ exp (s * f x)) ≤
      s ^ 2 / 2 * ∫ x, V x * exp (s * f x) ∂(Measure.pi P) := by
  have hs₂ : 0 ≤ s ^ 2 / 2 := by positivity
  have hn : 0 ≤ᵐ[Measure.pi P] fun x ↦ s ^ 2 / 2 * (V x * exp (s * f x)) := by
    filter_upwards [hV] with x hx using mul_nonneg hs₂ (mul_nonneg hx (exp_nonneg _))
  rw [← integral_const_mul, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hn),
    ofReal_integral_eq_lintegral_ofReal (hVe.const_mul _) hn]
  refine (entropy_exp_le_sum_lintegral_update (hf.const_mul s)).trans ?_
  have hu (i : ι) : AEMeasurable (fun q : (∀ j, α j) × α i ↦ f (Function.update q.1 i q.2))
      ((Measure.pi P).prod (P i)) :=
    hf.comp_quasiMeasurePreserving (measurePreserving_update_prod_pi P i).quasiMeasurePreserving
  have hφ : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (exp (s * p.1) *
      (exp (-max (s * p.1 - s * p.2) 0) + max (s * p.1 - s * p.2) 0 - 1)) := by fun_prop
  rw [← lintegral_finsetSum' _ (fun i _ ↦ by
    exact (hφ.comp_aemeasurable (hf.comp_fst.prodMk (hu i))).lintegral_prod_right')]
  refine lintegral_mono_ae ?_
  filter_upwards [hle] with x hx
  rw [mul_comm (V x), mul_left_comm, ENNReal.ofReal_mul (exp_nonneg _),
    ENNReal.ofReal_mul hs₂]
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right hx _) _)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y ↦ ?_
  set d := max (f x - f (Function.update x i y)) 0
  have hd : max (s * f x - s * f (Function.update x i y)) 0 = s * d := by
    rw [← mul_sub, mul_max_of_nonneg _ _ hs, mul_zero]
  rw [← ENNReal.ofReal_mul hs₂, ← ENNReal.ofReal_mul (exp_nonneg _), hd]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (exp_nonneg _))
  have h := exp_le_one_add_add_sq_div_two_of_nonpos
    (neg_nonpos.2 (mul_nonneg hs (le_max_right (f x - f (Function.update x i y)) 0)))
  linarith

/-- If a nonnegative upper bound `V` on the sum of mean squared positive drops has a finite
exponential moment at a positive rate, then both `V` and `f` are integrable. -/
theorem integrable_of_resampling (hf : AEMeasurable f (Measure.pi P))
    (hV : 0 ≤ᵐ[Measure.pi P] V)
    (hle : ∀ᵐ x ∂(Measure.pi P), ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (Function.update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x))
    {a : ℝ} (ha0 : 0 < a) (hVi : Integrable (fun x ↦ exp (a * V x)) (Measure.pi P)) :
    Integrable V (Measure.pi P) ∧ Integrable f (Measure.pi P) := by
  have hW : Integrable (fun x ↦ a * V x) (Measure.pi P) := by
    refine hVi.mono' ?_ ?_
    · simpa only [log_exp] using hVi.aemeasurable.log.aestronglyMeasurable
    · filter_upwards [hV] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha0.le hx)]
      exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)
  have hi := (integrable_const_mul_iff (isUnit_iff_ne_zero.2 ha0.ne') V).1 hW
  refine ⟨hi, integrable_of_integrable_update_drop hf ?_⟩
  intro i
  have hu : AEMeasurable (fun q : (∀ j, α j) × α i ↦ f (Function.update q.1 i q.2))
      ((Measure.pi P).prod (P i)) :=
    hf.comp_quasiMeasurePreserving (measurePreserving_update_prod_pi P i).quasiMeasurePreserving
  have hd := (hf.comp_fst.sub hu).sup (aemeasurable_const (b := (0 : ℝ)))
  refine MemLp.integrable one_le_two ((memLp_two_iff_integrable_sq hd.aestronglyMeasurable).2 ?_)
  have hs := hd.pow_const 2
  refine (lintegral_ofReal_ne_top_iff_integrable hs.aestronglyMeasurable
    (.of_forall fun _ ↦ sq_nonneg _)).mp ?_
  rw [lintegral_prod _ hs.ennreal_ofReal]
  refine ne_top_of_le_ne_top ((lintegral_ofReal_ne_top_iff_integrable
    hi.aestronglyMeasurable hV).mpr hi) (lintegral_mono_ae ?_)
  filter_upwards [hle] with x hx
  exact (Finset.single_le_sum (f := fun j ↦ ∫⁻ y,
    ENNReal.ofReal (max (f x - f (Function.update x j y)) 0 ^ 2) ∂(P j))
      (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans hx

-- Duality at the fixed rate a absorbs the entropy term at every smaller squared rate.
private theorem entropy_exp_le_of_resampling_of_bddAbove
    (hi : Integrable f (Measure.pi P)) {b : ℝ} (hb : ∀ x, f x ≤ b)
    (hV : 0 ≤ᵐ[Measure.pi P] V)
    (hle : ∀ᵐ x ∂(Measure.pi P), ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (Function.update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x))
    (hVi' : Integrable V (Measure.pi P)) {a t s : ℝ} (ha : t ^ 2 < 2 * a) (hs : 0 < s) (hst : s ≤ t)
    (hVi : Integrable (fun x ↦ exp (a * V x)) (Measure.pi P)) :
    (Measure.pi P).entropy (fun x ↦ exp (s * f x)) ≤
      s ^ 2 * (log (mgf V (Measure.pi P) a) / (a - t ^ 2 / 2)) / 2 * mgf f (Measure.pi P) s := by
  have hW := hVi'.const_mul a
  have he := integrable_exp_mul_of_le (μ := Measure.pi P) s b hs.le hi.aemeasurable (.of_forall hb)
  have hbound : ∀ᵐ x ∂(Measure.pi P), ‖exp (s * f x)‖ ≤ exp (s * b) :=
    .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (exp_nonneg _)]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (hb x) hs.le)
  have hfe := hi.mul_bdd he.aestronglyMeasurable hbound
  have hVe := hVi'.mul_bdd he.aestronglyMeasurable hbound
  have hent := entropy_exp_le_of_resampling hi.aemeasurable hs.le hV hle hVe
  have hdual := (Measure.pi P).integral_mul_le_entropy_add_mul_log_integral_exp
    (.of_forall fun x ↦ exp_nonneg _) he
    ((hfe.const_mul s).congr (.of_forall fun x ↦ by simp only [log_exp]; ring))
    hVi (hW.mul_bdd he.aestronglyMeasurable hbound)
  simp_rw [mul_assoc a, integral_const_mul] at hdual
  have hn := integral_nonneg_of_ae (μ := Measure.pi P) (f := fun x ↦ V x * exp (s * f x))
    (hV.mono fun x hx ↦ mul_nonneg hx (exp_nonneg _))
  have hkey : ∫ x, V x * exp (s * f x) ∂(Measure.pi P) ≤
      mgf f (Measure.pi P) s * log (mgf V (Measure.pi P) a) / (a - t ^ 2 / 2) := by
    rw [le_div_iff₀ (by linarith), mgf, mgf]
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hst 2) hn]
  exact hent.trans ((mul_le_mul_of_nonneg_left hkey (by positivity)).trans_eq (by ring))

/-- **Exponential Efron–Stein inequality with a majorant.** If the random sum of mean squared
positive drops is bounded above by nonnegative `V` and `E exp (a V)` is finite for `2 a > t²`
with `t > 0`, then the exponential moment at `t` exists and the centered log moment is at most
`t² / (2 a - t²) log E exp (a V)`. This allows the use of a simpler proxy for a supremum. -/
theorem log_mgf_le_of_efronStein_of_le (hf : AEMeasurable f (Measure.pi P))
    {a t : ℝ} (ht : 0 < t) (ha : t ^ 2 < 2 * a) (hV : 0 ≤ᵐ[Measure.pi P] V)
    (hle : ∀ᵐ x ∂(Measure.pi P), ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (Function.update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x))
    (hVi : Integrable (fun x ↦ exp (a * V x)) (Measure.pi P)) :
    Integrable (fun x ↦ exp (t * f x)) (Measure.pi P) ∧
      log (mgf (fun x ↦ f x - ∫ y, f y ∂(Measure.pi P)) (Measure.pi P) t) ≤
        t ^ 2 / (2 * a - t ^ 2) * log (mgf V (Measure.pi P) a) := by
  obtain ⟨hVi', hi⟩ := integrable_of_resampling hf hV hle (by linarith [sq_nonneg t] : 0 < a) hVi
  let F (n : ℕ) (x : ∀ i, α i) := min (f x) (n : ℝ)
  let B := t * (∫ y, f y ∂(Measure.pi P)) + t ^ 2 / (2 * a - t ^ 2) * log (mgf V (Measure.pi P) a)
  have hF (n : ℕ) : Integrable (F n) (Measure.pi P) := hi.inf (integrable_const _)
  have he (n : ℕ) : Integrable (fun x ↦ exp (t * F n x)) (Measure.pi P) :=
    integrable_exp_mul_of_le t n ht.le (hF n).aemeasurable (.of_forall fun _ ↦ min_le_right _ _)
  have hbound (n : ℕ) : ∫ x, exp (t * F n x) ∂(Measure.pi P) ≤ exp B := by
    have hc := cgf_le_of_entropy_le (v := log (mgf V (Measure.pi P) a) / (a - t ^ 2 / 2))
      (hF n) ht (he n) fun s hs ↦ entropy_exp_le_of_resampling_of_bddAbove
        (hF n) (fun _ ↦ min_le_right _ _) hV ?_ hVi' ha hs.1 hs.2.le hVi
    · apply (log_le_log_iff (integral_exp_pos (he n)) (exp_pos _)).1
      rw [log_exp]
      refine hc.trans (add_le_add (mul_le_mul_of_nonneg_left
        (integral_mono (hF n) hi fun _ ↦ min_le_left _ _) ht.le) (le_of_eq ?_))
      have : a - t ^ 2 / 2 ≠ 0 := by linarith
      have : 2 * a - t ^ 2 ≠ 0 := by linarith
      field_simp
    · filter_upwards [hle] with x hx
      refine le_trans (Finset.sum_le_sum fun i _ ↦ lintegral_mono fun y ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) ?_ 2)) hx
      grind
  -- Fatou transfers both finiteness and the uniform bound to the untruncated function.
  have hlim : ∀ᵐ x ∂(Measure.pi P), Tendsto (fun n ↦ exp (t * F n x)) atTop
      (𝓝 (exp (t * f x))) := by
    filter_upwards [] with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))]
      with n hn using by simp [F, min_eq_left hn]
  have hn : ∀ᶠ n in atTop, 0 ≤ᵐ[Measure.pi P] fun x ↦ exp (t * F n x) :=
    .of_forall fun _ ↦ .of_forall fun _ ↦ exp_nonneg _
  have hb := (Eventually.of_forall (f := atTop) hbound).frequently
  have hint := integrable_of_tendsto_of_integral_le (.of_forall he) hn hlim hb
  have hu := integral_le_of_tendsto_of_integral_le (.of_forall he) hn hlim hb
  refine ⟨hint, ?_⟩
  rw [mgf_sub_const, log_mul (exp_pos _).ne' (mgf_pos hint).ne', log_exp]
  have hlog := log_le_log (mgf_pos hint) hu
  rw [log_exp] at hlog
  unfold B at hlog
  linarith

/-- **Exponential Efron–Stein inequality.** Let `V⁺` be the sum of the mean squared
positive drops when one coordinate is resampled, finite almost everywhere. If `t, θ > 0`,
`t θ < 2` and `E exp ((t / θ) V⁺)` is finite, then `exp (t f)` is integrable and
`log E exp (t (f - E f)) ≤ t θ / (2 - t θ) log E exp ((t / θ) V⁺)`. -/
theorem log_mgf_le_of_efronStein (hf : AEMeasurable f (Measure.pi P))
    {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (htθ : t * θ < 2)
    (hV : ∀ᵐ x ∂(Measure.pi P), ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (Function.update x i y)) 0 ^ 2) ∂(P i) ≠ ∞)
    (hVi : Integrable (fun x ↦ exp (t / θ * (∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (Function.update x i y)) 0 ^ 2) ∂(P i)).toReal))
      (Measure.pi P)) :
    Integrable (fun x ↦ exp (t * f x)) (Measure.pi P) ∧
      log (mgf (fun x ↦ f x - ∫ y, f y ∂(Measure.pi P)) (Measure.pi P) t) ≤
        t * θ / (2 - t * θ) * log (∫ x, exp (t / θ * (∑ i, ∫⁻ y,
          ENNReal.ofReal (max (f x - f (Function.update x i y)) 0 ^ 2) ∂(P i)).toReal)
            ∂(Measure.pi P)) := by
  have ha : t ^ 2 < 2 * (t / θ) := by
    rw [← mul_div_assoc, lt_div_iff₀ hθ]
    nlinarith
  have hcoef : t ^ 2 / (2 * (t / θ) - t ^ 2) = t * θ / (2 - t * θ) := by
    rw [div_eq_div_iff (sub_pos.2 ha).ne' (sub_pos.2 htθ).ne']
    field_simp
  rw [← hcoef]
  exact log_mgf_le_of_efronStein_of_le hf ht ha (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (hV.mono fun _ hx ↦ (ENNReal.ofReal_toReal hx).symm.le) hVi

end TauCeti
