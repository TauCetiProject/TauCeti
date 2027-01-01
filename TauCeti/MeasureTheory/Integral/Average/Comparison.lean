/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Comparing averages

If `0 ≤ f ≤ k (g₁ + g₂)` almost everywhere on `s`, with `g₁` and `g₂` integrable on `s`, then
`⨍_s f ≤ k (⨍_s g₁ + ⨍_s g₂)` (`TauCeti.setAverage_le_mul_add_of_ae_le`). No integrability of
`f` is needed: the bound on `f` makes it integrable when `μ s < ∞`, and every average is `0`
otherwise. This passes pointwise estimates to averages.

A bound `b` on the average of `‖h‖ ^ k`, `k ≥ 0`, over a set of finite measure bounds the integral
of `‖h‖ₑ ^ k` there by `μ s · b`
(`TauCeti.setLIntegral_enorm_rpow_le_of_setAverage_le`).

The average of a nonnegative function integrable on `t` over a subset `s ⊆ t` is at most
`μ t / μ s` times its average over `t` (`TauCeti.setAverage_le_div_mul_setAverage_of_subset`), the
real-valued form of `TauCeti.setLAverage_le_div_mul_setLAverage_of_subset`.

A function `g` bounded below by `t ≥ 0` almost everywhere on a set `s` of positive finite measure,
with `g ^ p` integrable on `s`, has `p`-th power mean at least `t`:
`t ≤ (⨍_s g ^ p) ^ (1 / p)` for every `p > 0` (`TauCeti.le_setAverage_rpow_rpow_inv_of_ae_le`).
This is the inequality `ess inf_s g ≤ (⨍_s g ^ p) ^ (1 / p)` stated without an essential infimum.

An integral bound `∫_s f ≤ a ∫_t g` between sets with `μ t = k μ s`, `k > 0`, gives
`⨍_s f ≤ a k ⨍_t g` (`TauCeti.setAverage_le_mul_mul_setAverage_of_setIntegral_le`).

On a set of positive finite measure, adding a constant `c` to an integrable function adds `c` to
its average (`TauCeti.setAverage_const_add`, in `TauCeti.MeasureTheory.Integral.Average`), so
`⨍_s (c + g) ≤ m` exactly when `∫_s g ≤ (m - c) μ(s)` (`TauCeti.setAverage_const_add_le_iff`).

Splitting `f₂ = f - f₁` on `S` bounds `⨍_s ‖1_S f₂‖²` by `2 (⨍_s ‖1_S f‖² + G)` when
`⨍_s ‖1_S f₁‖² ≤ G` (`TauCeti.setAverage_norm_indicator_sq_le_two_mul_add`). In particular
`⨍_s ‖g‖² ≤ 2 (⨍_s ‖f‖² + ⨍_s ‖f - g‖²)` for `f` and `g` in `L²` on `s`
(`TauCeti.setAverage_norm_sq_le_two_mul_add`).

A bound `A ≥ 0` on the lower integral of the positive part of a real function `f` over a set of
positive finite measure gives a point of the set at which `f ≤ A / μ(s)`
(`TauCeti.exists_mem_le_div_of_setLIntegral_ofReal_le`).

Hölder's inequality with a weight `0 ≤ θ ≤ M m`, `M ≥ 1`, `m > 0`, and a reverse Hölder
(Meyers-type) bound `⨍_s ‖g‖^{2+ε} ≤ C (⨍_t ‖g‖²)^{(2+ε)/2}` bounds `⨍_s θ² ‖g‖²` by a power of
the normalized mean `⨍_s θ / m` times `⨍_t ‖g‖²`
(`TauCeti.setAverage_sq_mul_norm_sq_le_of_setAverage_rpow_le`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- **First moment method from an integral bound.** If the integral of the positive part of a real
function `f` over a set `s` of positive finite measure is at most `A ≥ 0`, then `f ≤ A / μ(s)` at
some point of `s`. -/
theorem exists_mem_le_div_of_setLIntegral_ofReal_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {f : X → ℝ} {A : ℝ} (h₀ : μ s ≠ 0) (hfin : μ s ≠ ∞)
    (hf : AEMeasurable f (μ.restrict s)) (hA : 0 ≤ A)
    (h : ∫⁻ x in s, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal A) : ∃ x ∈ s, f x ≤ A / μ.real s := by
  have hpos : 0 < μ.real s := ENNReal.toReal_pos h₀ hfin
  obtain ⟨x, hx, hle⟩ := exists_le_setLAverage h₀ hfin hf.ennreal_ofReal
  refine ⟨x, hx, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hle.trans ?_)⟩
  rw [setLAverage_eq, ENNReal.ofReal_div_of_pos hpos, ofReal_measureReal hfin]
  gcongr

/-- An average bounded pointwise by a multiple of a sum: if `0 ≤ f ≤ k (g₁ + g₂)` almost everywhere
on `s`, with `g₁` and `g₂` integrable on `s`, then `⨍_s f ≤ k (⨍_s g₁ + ⨍_s g₂)`. -/
theorem setAverage_le_mul_add_of_ae_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {f g₁ g₂ : X → ℝ} {k : ℝ} (hg₁ : IntegrableOn g₁ s μ) (hg₂ : IntegrableOn g₂ s μ)
    (hf0 : ∀ᵐ x ∂μ.restrict s, 0 ≤ f x) (h : ∀ᵐ x ∂μ.restrict s, f x ≤ k * (g₁ x + g₂ x)) :
    ⨍ x in s, f x ∂μ ≤ k * ((⨍ x in s, g₁ x ∂μ) + ⨍ x in s, g₂ x ∂μ) := by
  have hI := integral_mono_of_nonneg hf0 ((hg₁.add hg₂).const_mul k) h
  simp only [Pi.add_apply] at hI
  rw [integral_const_mul, integral_add hg₁ hg₂] at hI
  rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  calc (μ.real s)⁻¹ * ∫ x in s, f x ∂μ
      ≤ (μ.real s)⁻¹ * (k * ((∫ x in s, g₁ x ∂μ) + ∫ x in s, g₂ x ∂μ)) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.2 measureReal_nonneg)
    _ = _ := by ring

/-- On a set of positive finite measure, the average of `c + g` is at most `m` exactly when the
integral of `g` is at most `(m - c) μ(s)`. -/
theorem setAverage_const_add_le_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    {g : X → ℝ} {c m : ℝ} (hg : IntegrableOn g s μ) (h₀ : μ s ≠ 0) (hfin : μ s ≠ ∞) :
    ⨍ x in s, (c + g x) ∂μ ≤ m ↔ ∫ x in s, g x ∂μ ≤ (m - c) * μ.real s := by
  have hpos : 0 < μ.real s := ENNReal.toReal_pos h₀ hfin
  rw [setAverage_const_add c hg h₀ hfin, setAverage_eq, smul_eq_mul, ← le_sub_iff_add_le',
    inv_mul_le_iff₀ hpos, mul_comm]

/-- A bound `⨍_s ‖h‖ᵏ ≤ b` on the mean of `‖h‖ ^ k`, for `k ≥ 0` and `‖h‖ ^ k` integrable on a
set `s` of finite measure, bounds the integral of `‖h‖ₑ ^ k` over `s` by `μ s · b`. -/
theorem setLIntegral_enorm_rpow_le_of_setAverage_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {s : Set X} {h : X → E} {k b : ℝ}
    (hk : 0 ≤ k) (hs : μ s ≠ ∞) (hi : IntegrableOn (fun x => ‖h x‖ ^ k) s μ)
    (hb : ⨍ x in s, ‖h x‖ ^ k ∂μ ≤ b) :
    ∫⁻ x in s, ‖h x‖ₑ ^ k ∂μ ≤ μ s * ENNReal.ofReal b := by
  rw [← measure_mul_setLAverage _ hs, ← ofReal_setAverage_norm_rpow hk hi]
  gcongr

/-- The average of a nonnegative function integrable on `t` over a subset `s` of `t` is at most
`μ t / μ s` times its average over `t`. This is the real-valued form of
`TauCeti.setLAverage_le_div_mul_setLAverage_of_subset`; when `μ s = 0` both sides vanish. -/
theorem setAverage_le_div_mul_setAverage_of_subset {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} {g : X → ℝ} (hst : s ⊆ t) (ht : μ t ≠ ⊤)
    (hg : IntegrableOn g t μ) (hg0 : ∀ᵐ x ∂μ.restrict t, 0 ≤ g x) :
    ⨍ x in s, g x ∂μ ≤ μ.real t / μ.real s * ⨍ x in t, g x ∂μ := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  rcases eq_or_ne (μ.real t) 0 with ht0 | ht0
  · have hs0 : μ.real s = 0 :=
      le_antisymm (ht0 ▸ measureReal_mono hst ht) measureReal_nonneg
    simp [hs0, ht0]
  calc (μ.real s)⁻¹ * ∫ x in s, g x ∂μ ≤ (μ.real s)⁻¹ * ∫ x in t, g x ∂μ :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hg hg0 (.of_forall hst))
          (inv_nonneg.2 measureReal_nonneg)
    _ = μ.real t / μ.real s * ((μ.real t)⁻¹ * ∫ x in t, g x ∂μ) := by
        field_simp

/-- **A lower bound for a power mean.** If `0 ≤ t ≤ g` almost everywhere on a set `s` of positive
finite measure and `g ^ p` is integrable on `s` for some `p > 0`, then
`t ≤ (⨍_s g ^ p) ^ (1 / p)`. -/
theorem le_setAverage_rpow_rpow_inv_of_ae_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {g : X → ℝ} {t p : ℝ} (hp : 0 < p) (hs₀ : μ s ≠ 0) (hs : μ s ≠ ∞)
    (hg : IntegrableOn (fun x => g x ^ p) s μ) (ht : 0 ≤ t) (h : ∀ᵐ x ∂μ.restrict s, t ≤ g x) :
    t ≤ (⨍ x in s, g x ^ p ∂μ) ^ p⁻¹ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hmean : t ^ p ≤ ⨍ x in s, g x ^ p ∂μ :=
    calc t ^ p = ⨍ _ in s, t ^ p ∂μ := (setAverage_const hs₀ hs _).symm
      _ ≤ ⨍ x in s, g x ^ p ∂μ := average_mono_ae (integrable_const _) hg
          (h.mono fun x hx => Real.rpow_le_rpow ht hx hp.le)
  calc t = (t ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv ht hp.ne').symm
    _ ≤ (⨍ x in s, g x ^ p ∂μ) ^ p⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg ht p) hmean (inv_nonneg.2 hp.le)

/-- **Averages from an integral bound.** If `∫_s f ≤ a ∫_t g` and `μ t = k μ s` with `k > 0` and
`μ s > 0` (in real measure), then `⨍_s f ≤ a k ⨍_t g`. This turns integral estimates between
sets of comparable measure, such as images of a ball under a change of variables, into estimates
of averages. -/
theorem setAverage_le_mul_mul_setAverage_of_setIntegral_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} {f g : X → ℝ} {a k : ℝ} (hs : 0 < μ.real s) (hk : 0 < k)
    (ht : μ.real t = k * μ.real s) (h : ∫ x in s, f x ∂μ ≤ a * ∫ x in t, g x ∂μ) :
    ⨍ x in s, f x ∂μ ≤ a * k * ⨍ x in t, g x ∂μ := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ht]
  calc (μ.real s)⁻¹ * ∫ x in s, f x ∂μ ≤ (μ.real s)⁻¹ * (a * ∫ x in t, g x ∂μ) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hs.le)
    _ = _ := by field_simp

/-- **Removing a part of a field in mean square.** If `f₂ = f - f₁` almost everywhere on `S`, with
`1_S f` and `1_S f₁` square integrable, and `⨍_s ‖1_S f₁‖² ≤ G`, then
`⨍_s ‖1_S f₂‖² ≤ 2 (⨍_s ‖1_S f‖² + G)`. -/
theorem setAverage_norm_indicator_sq_le_two_mul_add {X F : Type*} [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup F] {S s : Set X} {f f₁ f₂ : X → F} {G : ℝ}
    (hf₂ : ∀ᵐ x ∂μ, x ∈ S → f₂ x = f x - f₁ x) (hf : MemLp (S.indicator f) 2 μ)
    (hf₁ : MemLp (S.indicator f₁) 2 μ) (hG : ⨍ x in s, ‖S.indicator f₁ x‖ ^ 2 ∂μ ≤ G) :
    ⨍ x in s, ‖S.indicator f₂ x‖ ^ 2 ∂μ ≤ 2 * ((⨍ x in s, ‖S.indicator f x‖ ^ 2 ∂μ) + G) := by
  refine (setAverage_le_mul_add_of_ae_le ((hf.restrict s).integrable_norm_pow two_ne_zero)
    ((hf₁.restrict s).integrable_norm_pow two_ne_zero) (.of_forall fun x => by positivity)
    ?_).trans (by gcongr)
  filter_upwards [ae_restrict_of_ae hf₂] with x hx
  by_cases hxS : x ∈ S
  · simp only [Set.indicator_of_mem hxS, hx hxS]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le
  · simp [hxS]

/-- The average of `‖g‖²` over `s` is at most `2 (⨍_s ‖f‖² + ⨍_s ‖f - g‖²)`, for `f` and `g` in
`L²` on `s`: the case `S = univ` of `TauCeti.setAverage_norm_indicator_sq_le_two_mul_add`. -/
theorem setAverage_norm_sq_le_two_mul_add {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {s : Set X} {f g : X → E} (hf : MemLp f 2 (μ.restrict s))
    (hg : MemLp g 2 (μ.restrict s)) :
    ⨍ x in s, ‖g x‖ ^ 2 ∂μ ≤
      2 * ((⨍ x in s, ‖f x‖ ^ 2 ∂μ) + ⨍ x in s, ‖f x - g x‖ ^ 2 ∂μ) := by
  simpa using setAverage_norm_indicator_sq_le_two_mul_add (μ := μ.restrict s) (S := Set.univ)
    (s := Set.univ) (f₁ := f - g) (G := ⨍ x in s, ‖f x - g x‖ ^ 2 ∂μ)
    (ae_of_all _ fun x _ => (sub_sub_cancel (f x) (g x)).symm) (by simpa using hf)
    (by simpa using hf.sub hg) (by simp)

/-- The power of the weight bound left by Hölder's inequality in
`TauCeti.setAverage_sq_mul_norm_sq_le_of_setAverage_rpow_le`: if `M ≥ 1`, `m > 0` and `s > 1`,
then `((M m)^{2s - 1} Θ)^{1/s} ≤ M² m² (Θ / m)^{1/s}`. -/
private theorem rpow_mul_rpow_le_sq_mul_sq_mul {Θ m M s : ℝ} (hΘ : 0 ≤ Θ) (hm : 0 < m)
    (hM : 1 ≤ M) (hs : 1 < s) :
    ((M * m) ^ (2 * s - 1) * Θ) ^ s⁻¹ ≤ M ^ 2 * m ^ 2 * (Θ / m) ^ s⁻¹ := by
  have hMm : 0 < M * m := by positivity
  calc ((M * m) ^ (2 * s - 1) * Θ) ^ s⁻¹
      = (M * m) ^ (2 : ℝ) * (Θ / (M * m)) ^ s⁻¹ := by
        have he : (2 * s - 1) * s⁻¹ = 2 - s⁻¹ := by field_simp
        rw [Real.mul_rpow (by positivity) hΘ, ← Real.rpow_mul hMm.le, he, Real.rpow_sub hMm,
          Real.div_rpow hΘ hMm.le]
        ring
    _ ≤ (M * m) ^ (2 : ℝ) * (Θ / m) ^ s⁻¹ := by
        gcongr
        nlinarith
    _ = M ^ 2 * m ^ 2 * (Θ / m) ^ s⁻¹ := by
        rw [Real.rpow_two, mul_pow]

/-- **Hölder's inequality with a Meyers-type bound.** Let `0 ≤ θ ≤ M m` almost everywhere on `s`,
with `M ≥ 1` and `m > 0`, and let `g ∈ L^{2+ε}(s)` satisfy
`⨍_s ‖g‖^{2+ε} ≤ C (⨍_t ‖g‖²)^{(2+ε)/2}`. With `q = (2 + ε)/2` and `q'` its conjugate exponent,
`⨍_s θ² ‖g‖² ≤ M² m² ((⨍_s θ) / m)^{1/q'} C^{1/q} ⨍_t ‖g‖²`. The scale `m` normalizes the mean
of the weight; for `M = 1` and `m = L` this is the bound
`(L^{2q' - 1} ⨍_s θ)^{1/q'} C^{1/q} ⨍_t ‖g‖²` for a weight `0 ≤ θ ≤ L`. -/
theorem setAverage_sq_mul_norm_sq_le_of_setAverage_rpow_le {X F : Type*}
    [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F] {s t : Set X} {θ : X → ℝ}
    {g : X → F} {ε C m M : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hm : 0 < m) (hM : 1 ≤ M)
    (hθm : AEStronglyMeasurable θ (μ.restrict s))
    (hθ : ∀ᵐ x ∂μ.restrict s, 0 ≤ θ x ∧ θ x ≤ M * m)
    (hg : MemLp g (ENNReal.ofReal (2 + ε)) (μ.restrict s))
    (hgt : ⨍ x in s, ‖g x‖ ^ (2 + ε) ∂μ ≤ C * (⨍ x in t, ‖g x‖ ^ 2 ∂μ) ^ ((2 + ε) / 2)) :
    ⨍ x in s, θ x ^ 2 * ‖g x‖ ^ 2 ∂μ ≤
      M ^ 2 * m ^ 2 * ((⨍ x in s, θ x ∂μ) / m) ^ ((2 + ε) / 2).conjExponent⁻¹ *
        (C ^ ((2 + ε) / 2)⁻¹ * ⨍ x in t, ‖g x‖ ^ 2 ∂μ) := by
  set q : ℝ := (2 + ε) / 2 with hq_def
  have hq : q.HolderConjugate q.conjExponent :=
    Real.HolderConjugate.conjExponent (by rw [hq_def]; linarith)
  have h2q : 2 * q = 2 + ε := by rw [hq_def]; ring
  have hHol := setAverage_rpow_mul_norm_rpow_le_of_ae_le (γ := 2) one_le_two hq hθm hθ
    (by rwa [h2q])
  simp only [Real.rpow_two, h2q] at hHol
  have hH0 : 0 ≤ ⨍ x in t, ‖g x‖ ^ 2 ∂μ := average_nonneg fun x => by positivity
  have hΘ0 : 0 ≤ ⨍ x in s, θ x ∂μ := average_nonneg_of_ae (hθ.mono fun x hx => hx.1)
  -- Meyers' bound, raised to the power `1/q`.
  have hgq : (⨍ x in s, ‖g x‖ ^ (2 + ε) ∂μ) ^ q⁻¹ ≤ C ^ q⁻¹ * ⨍ x in t, ‖g x‖ ^ 2 ∂μ := by
    refine (Real.rpow_le_rpow (average_nonneg fun x => by positivity) hgt
      (inv_nonneg.2 hq.pos.le)).trans_eq ?_
    rw [Real.mul_rpow hC (Real.rpow_nonneg hH0 _), Real.rpow_rpow_inv hH0 hq.pos.ne']
  exact hHol.trans (mul_le_mul (rpow_mul_rpow_le_sq_mul_sq_mul hΘ0 hm hM hq.symm.lt) hgq
    (Real.rpow_nonneg (average_nonneg fun x => by positivity) _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg hΘ0 hm.le) _)))


end TauCeti
