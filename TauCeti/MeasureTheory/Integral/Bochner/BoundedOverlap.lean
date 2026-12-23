/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integrals over sets of bounded overlap

If at most `K` members of a finite indexed family of measurable sets contain any given
point, summing the integrals of a nonnegative function over the sets costs at most `K`
times its integral. For sets of uniformly bounded measure, this also controls the sum of
powers of local `L¹` masses by a single global moment. In particular, one can count the
sets on which the integral of a product is large but one of its factors is bounded.
In particular, the right intervals at separated points have overlap at most one, so the sum of
their integrals is bounded by the integral over the enclosing interval
(`Finset.sum_integral_Ioc_add_le_of_nonneg`).

Conversely, the integral of a nonnegative function over a set covered by finitely many sets is
at most the sum of its integrals over them
(`MeasureTheory.setIntegral_le_sum_setIntegral_of_subset_biUnion`), without any disjointness or
measurability, and its average is at most the sum of its averages over them weighted by the ratios
of the measures (`MeasureTheory.setAverage_le_sum_div_mul_setAverage_of_subset_biUnion`). This is
how local estimates on the balls of a finite cover give a global one. For an additive Haar measure
and a ball covered by balls of a common radius, it bounds a power mean over the ball by the power
means over the cover (`MeasureTheory.setAverage_rpow_rpow_inv_le_of_subset_biUnion`).
-/

public section

open Finset Set
open scoped ENNReal NNReal

namespace Finset

open MeasureTheory

/-- The real integrals of a nonnegative integrable function over the right intervals at separated
points in `[a, b]` sum to at most its integral over `[a, b + δ]`. Nonnegativity and
integrability are only required on the latter interval. -/
theorem sum_integral_Ioc_add_le_of_nonneg {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {a b δ : ℝ} (hx : ∀ i ∈ s, x i ∈ Set.Icc a b)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i - x j|)
    {g : ℝ → ℝ} {μ : Measure ℝ} (hg : IntegrableOn g (Set.Icc a (b + δ)) μ)
    (hg₀ : 0 ≤ᵐ[μ.restrict (Set.Icc a (b + δ))] g) :
    ∑ i ∈ s, ∫ t in Set.Ioc (x i) (x i + δ), g t ∂μ ≤ ∫ t in Set.Icc a (b + δ), g t ∂μ := by
  have hsub (i) (hi : i ∈ s) : Set.Ioc (x i) (x i + δ) ⊆ Set.Icc a (b + δ) :=
    Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (hx i hi).1 (add_le_add_left (hx i hi).2 δ))
  have hnonneg (i) (hi : i ∈ s) := ae_restrict_of_ae_restrict_of_subset (hsub i hi) hg₀
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hg₀)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ integral_nonneg_of_ae (hnonneg i hi)),
    ofReal_integral_eq_lintegral_ofReal hg hg₀]
  refine (le_of_eq (sum_congr rfl fun i hi ↦ ?_)).trans (s.sum_lintegral_Ioc_add_le x hx hsep _)
  exact ofReal_integral_eq_lintegral_ofReal (hg.mono_set (hsub i hi)) (hnonneg i hi)

end Finset

namespace MeasureTheory

open Classical in
/-- The sum of the integrals over a finite indexed family of sets of multiplicity at most `K`
is bounded by `K` times the full integral. The multiplicity bound need only hold almost
everywhere, and distinct indices may specify the same set. -/
theorem sum_setIntegral_le_of_card_filter_le {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (s : Finset ι) (W : ι → Set α) (hW : ∀ i ∈ s, MeasurableSet (W i)) (K : ℕ)
    (hK : ∀ᵐ x ∂μ, ((s.filter fun i ↦ x ∈ W i).card) ≤ K) :
    ∑ i ∈ s, (∫ x in W i, f x ∂μ) ≤ K * ∫ x, f x ∂μ := by
  classical
  calc
    _ = ∑ i ∈ s, ∫ x, (W i).indicator f x ∂μ :=
      Finset.sum_congr rfl fun i hi ↦ (integral_indicator (hW i hi)).symm
    _ = ∫ x, ∑ i ∈ s, (W i).indicator f x ∂μ :=
      (integral_finsetSum s fun i hi ↦ hf.indicator (hW i hi)).symm
    _ ≤ ∫ x, (K : ℝ) * f x ∂μ := by
      refine integral_mono_ae (integrable_finsetSum _ fun i hi ↦ hf.indicator (hW i hi))
        (hf.const_mul _) ?_
      filter_upwards [hK, hf₀] with x hx hx₀
      simp only [Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) hx₀
    _ = _ := integral_const_mul _ _

/-- **Integrals over a finite cover.** If a set `s` is covered by finitely many sets `t i`, `f` is
integrable on each `t i` and nonnegative almost everywhere on their union, then
`∫_s f ≤ ∑ᵢ ∫_{t i} f`. The sets need not be disjoint or measurable. -/
theorem setIntegral_le_sum_setIntegral_of_subset_biUnion {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {s : Set α} {I : Finset ι} {t : ι → Set α}
    (hst : s ⊆ ⋃ i ∈ I, t i) (hf : ∀ i ∈ I, IntegrableOn f (t i) μ)
    (hf₀ : ∀ᵐ x ∂μ.restrict (⋃ i ∈ I, t i), 0 ≤ f x) :
    ∫ x in s, f x ∂μ ≤ ∑ i ∈ I, ∫ x in t i, f x ∂μ := by
  have hU : IntegrableOn f (⋃ i ∈ I, t i) μ := integrableOn_finset_iUnion.2 hf
  have hf₀' : ∀ i ∈ I, 0 ≤ᵐ[μ.restrict (t i)] f := fun i hi =>
    ae_restrict_of_ae_restrict_of_subset (fun x hx => Set.mem_iUnion₂.2 ⟨i, hi, hx⟩) hf₀
  calc ∫ x in s, f x ∂μ ≤ ∫ x in ⋃ i ∈ I, t i, f x ∂μ :=
        setIntegral_mono_set hU hf₀ (.of_forall hst)
    _ = (∫⁻ x in ⋃ i ∈ I, t i, ENNReal.ofReal (f x) ∂μ).toReal :=
        integral_eq_lintegral_of_nonneg_ae hf₀ hU.aestronglyMeasurable
    _ ≤ (∑ i ∈ I, ∫⁻ x in t i, ENNReal.ofReal (f x) ∂μ).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i hi => (hf i hi).lintegral_lt_top.ne)
          (TauCeti.lintegral_biUnion_finset_le I t _)
    _ = ∑ i ∈ I, ∫ x in t i, f x ∂μ := by
        rw [ENNReal.toReal_sum fun i hi => (hf i hi).lintegral_lt_top.ne]
        exact Finset.sum_congr rfl fun i hi =>
          (integral_eq_lintegral_of_nonneg_ae (hf₀' i hi) (hf i hi).aestronglyMeasurable).symm

/-- **Averages over a finite cover.** If a set `s` is covered by finitely many sets `t i` of
finite measure, `f` is integrable on each `t i` and nonnegative almost everywhere on their union,
then `⨍_s f ≤ ∑ᵢ (μ (t i) / μ s) ⨍_{t i} f`. -/
theorem setAverage_le_sum_div_mul_setAverage_of_subset_biUnion {α ι : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {s : Set α} {I : Finset ι} {t : ι → Set α}
    (hst : s ⊆ ⋃ i ∈ I, t i) (ht : ∀ i ∈ I, μ (t i) ≠ ∞) (hf : ∀ i ∈ I, IntegrableOn f (t i) μ)
    (hf₀ : ∀ᵐ x ∂μ.restrict (⋃ i ∈ I, t i), 0 ≤ f x) :
    ⨍ x in s, f x ∂μ ≤ ∑ i ∈ I, μ.real (t i) / μ.real s * ⨍ x in t i, f x ∂μ := by
  rw [setAverage_eq, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (setIntegral_le_sum_setIntegral_of_subset_biUnion hst hf hf₀)
    (inv_nonneg.2 measureReal_nonneg)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [setAverage_eq, smul_eq_mul]
  rcases eq_or_ne (μ (t i)) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  · have : μ.real (t i) ≠ 0 := (ENNReal.toReal_pos h0 (ht i hi)).ne'
    field_simp

section Haar

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Power means over a finite cover of a ball.** If a ball `B(x₀, R)` is covered by the balls
`B(z, ρ)`, `z ∈ Z`, on which `v ≥ 0` almost everywhere, `v^s` is integrable and
`(⨍_{B(z, ρ)} v^s)^{1/s} ≤ T`, then `(⨍_{B(x₀, R)} v^s)^{1/s} ≤ (#Z (ρ / R)ⁿ)^{1/s} T` for an
additive Haar measure in dimension `n`. -/
theorem setAverage_rpow_rpow_inv_le_of_subset_biUnion {v : E → ℝ} {x₀ : E} {R ρ s T : ℝ}
    {Z : Finset E} (hs : 0 < s) (hR : 0 < R)
    (hcov : ball x₀ R ⊆ ⋃ z ∈ Z, ball z ρ) (hv0 : ∀ z ∈ Z, ∀ᵐ y ∂μ.restrict (ball z ρ), 0 ≤ v y)
    (hint : ∀ z ∈ Z, IntegrableOn (fun y => v y ^ s) (ball z ρ) μ)
    (hle : ∀ z ∈ Z, (⨍ y in ball z ρ, v y ^ s ∂μ) ^ s⁻¹ ≤ T) :
    (⨍ y in ball x₀ R, v y ^ s ∂μ) ^ s⁻¹ ≤
      (Z.card * (ρ / R) ^ Module.finrank ℝ E) ^ s⁻¹ * T := by
  have hg0 : ∀ z ∈ Z, ∀ᵐ y ∂μ.restrict (ball z ρ), 0 ≤ v y ^ s := fun z hz =>
    (hv0 z hz).mono fun y hy => Real.rpow_nonneg hy s
  -- The centre `x₀` lies in some `B(z, ρ)`, so `ρ > 0`, and `T` bounds the mean over that ball.
  obtain ⟨z₀, hz₀, hx₀⟩ := Set.mem_iUnion₂.1 (hcov (mem_ball_self hR))
  have hρ : 0 < ρ := pos_of_mem_ball hx₀
  have hT : 0 ≤ T :=
    (Real.rpow_nonneg (average_nonneg_of_ae (hg0 z₀ hz₀)) _).trans (hle z₀ hz₀)
  have hU0 := (ae_restrict_biUnion_finset_iff _ _ _).2 hg0
  have hmean : ⨍ y in ball x₀ R, v y ^ s ∂μ ≤ Z.card * (ρ / R) ^ Module.finrank ℝ E * T ^ s := by
    refine (setAverage_le_sum_div_mul_setAverage_of_subset_biUnion hcov
      (fun z _ => measure_ball_lt_top.ne) hint hU0).trans ?_
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z hz => ?_
    have hA := average_nonneg_of_ae (hg0 z hz)
    rw [μ.addHaar_real_ball_div_addHaar_real_ball x₀ z hR hρ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ⨍ y in ball z ρ, v y ^ s ∂μ = ((⨍ y in ball z ρ, v y ^ s ∂μ) ^ s⁻¹) ^ s :=
          (Real.rpow_inv_rpow hA hs.ne').symm
      _ ≤ T ^ s := Real.rpow_le_rpow (Real.rpow_nonneg hA _) (hle z hz) hs.le
  calc (⨍ y in ball x₀ R, v y ^ s ∂μ) ^ s⁻¹
      ≤ (Z.card * (ρ / R) ^ Module.finrank ℝ E * T ^ s) ^ s⁻¹ :=
        Real.rpow_le_rpow (average_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hcov hU0))
          hmean (inv_nonneg.2 hs.le)
    _ = (Z.card * (ρ / R) ^ Module.finrank ℝ E) ^ s⁻¹ * T := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hT s), Real.rpow_rpow_inv hT hs.ne']

end Haar

/-- The power-mean inequality on a finite-measure set: the `(n + 1)`-st power of the local
`L¹` mass is bounded by the `n`-th power of the measure times the local `(n + 1)`-st moment. -/
theorem pow_setIntegral_norm_le_measureReal_pow_mul {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {n : ℕ} {W : Set α}
    (hf : IntegrableOn (fun x ↦ ‖f x‖ ^ (n + 1)) W μ) (hfin : μ W < ∞) :
    (∫ x in W, ‖f x‖ ∂μ) ^ (n + 1) ≤
      μ.real W ^ n * ∫ x in W, ‖f x‖ ^ (n + 1) ∂μ := by
  by_cases hz : μ W = 0
  · simp [Measure.restrict_eq_zero.mpr hz]
  have hb : 0 < μ.real W := ENNReal.toReal_pos hz hfin.ne
  have h := TauCeti.rpow_setAverage_norm_le_setAverage_norm_rpow
    (γ := (↑(n + 1) : ℝ)) (by exact_mod_cast Nat.succ_pos n)
    (by simpa only [Real.rpow_natCast] using hf)
  simp only [Real.rpow_natCast] at h
  simp only [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, div_pow] at h
  apply le_of_mul_le_mul_right _ hb
  calc
    _ ≤ (∫ x in W, ‖f x‖ ^ (n + 1) ∂μ) * μ.real W ^ (n + 1) :=
      (div_le_div_iff₀ (by positivity) hb).mp h
    _ = _ := by rw [pow_succ (μ.real W)]; ring

open Classical in
/-- A finite family of measurable sets of measure at most `B` and multiplicity at most `K`
has sum of local `L¹` masses to the power `n + 1` bounded by `B^n K` times the global moment. -/
theorem sum_pow_setIntegral_norm_le_of_card_filter_le {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {n : ℕ}
    (hf : MemLp f (↑(n + 1) : ℝ≥0∞) μ) (s : Finset ι) (W : ι → Set α)
    (hW : ∀ i ∈ s, MeasurableSet (W i)) (B : ℝ≥0) (hB : ∀ i ∈ s, μ (W i) ≤ (B : ℝ≥0∞))
    (K : ℕ) (hK : ∀ᵐ x ∂μ, (s.filter fun i ↦ x ∈ W i).card ≤ K) :
    ∑ i ∈ s, (∫ x in W i, ‖f x‖ ∂μ) ^ (n + 1) ≤
      (B : ℝ) ^ n * K * ∫ x, ‖f x‖ ^ (n + 1) ∂μ := by
  have hlocal (i : ι) (hi : i ∈ s) : (∫ x in W i, ‖f x‖ ∂μ) ^ (n + 1) ≤
      (B : ℝ) ^ n * ∫ x in W i, ‖f x‖ ^ (n + 1) ∂μ := by
    have hreal : μ.real (W i) ≤ (B : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top (hB i hi)
    exact (pow_setIntegral_norm_le_measureReal_pow_mul
      (hf.integrable_norm_pow (Nat.succ_ne_zero n)).integrableOn
      ((hB i hi).trans_lt ENNReal.coe_lt_top)).trans (by gcongr)
  calc
    _ ≤ ∑ i ∈ s, (B : ℝ) ^ n * ∫ x in W i, ‖f x‖ ^ (n + 1) ∂μ := Finset.sum_le_sum hlocal
    _ ≤ (B : ℝ) ^ n * (K * ∫ x, ‖f x‖ ^ (n + 1) ∂μ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_setIntegral_le_of_card_filter_le (hf.integrable_norm_pow (Nat.succ_ne_zero n))
          (.of_forall fun x ↦ by positivity) s W hW K hK) (by positivity)
    _ = _ := by ring

open Classical in
/-- Count the sets of a bounded-overlap family on which the product `f * g` has `L¹` mass at
least `c`, but `g` has norm at most `A`. The count is controlled by the global `(n + 1)`-st
moment of `f`, the measure bound `B` and the overlap bound `K`. -/
theorem card_mul_pow_le_of_setIntegral_norm_mul_ge {α ι E : Type*} [MeasurableSpace α]
    [NonUnitalNormedRing E] {μ : Measure α} {f g : α → E} {n : ℕ}
    (hf : MemLp f (↑(n + 1) : ℝ≥0∞) μ) (s : Finset ι) (W : ι → Set α)
    (hW : ∀ i ∈ s, MeasurableSet (W i)) (B : ℝ≥0) (hB : ∀ i ∈ s, μ (W i) ≤ (B : ℝ≥0∞))
    (K : ℕ) (hK : ∀ᵐ x ∂μ, (s.filter fun i ↦ x ∈ W i).card ≤ K) (A c : ℝ≥0)
    (hg : ∀ i ∈ s, ∀ᵐ x ∂μ.restrict (W i), ‖g x‖ ≤ A)
    (hc : ∀ i ∈ s, (c : ℝ) ≤ ∫ x in W i, ‖f x * g x‖ ∂μ) :
    (s.card : ℝ) * (c : ℝ) ^ (n + 1) ≤
      (A : ℝ) ^ (n + 1) * (B : ℝ) ^ n * K * ∫ x, ‖f x‖ ^ (n + 1) ∂μ := by
  have hm (i : ι) (hi : i ∈ s) : (c : ℝ) ≤ A * ∫ x in W i, ‖f x‖ ∂μ := by
    have : IsFiniteMeasure (μ.restrict (W i)) :=
      isFiniteMeasure_restrict.mpr ((hB i hi).trans_lt ENNReal.coe_lt_top).ne
    have hfi := ((hf.restrict (W i)).integrable (by exact_mod_cast Nat.succ_pos n)).norm
    refine (hc i hi).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hfi.const_mul _) ?_
    filter_upwards [hg i hi] with x hx
    exact (norm_mul_le _ _).trans (by
      rw [mul_comm (A : ℝ)]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  calc
    _ = ∑ _ ∈ s, (c : ℝ) ^ (n + 1) := by simp
    _ ≤ (A : ℝ) ^ (n + 1) * ∑ i ∈ s, (∫ x in W i, ‖f x‖ ∂μ) ^ (n + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ by
        rw [← mul_pow]
        exact pow_le_pow_left₀ c.coe_nonneg (hm i hi) _
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (sum_pow_setIntegral_norm_le_of_card_filter_le hf s W hW B hB K hK)
        (by positivity : 0 ≤ (A : ℝ) ^ (n + 1))

end MeasureTheory
