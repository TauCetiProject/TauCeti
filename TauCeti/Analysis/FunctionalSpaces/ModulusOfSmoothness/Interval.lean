/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Algebra.Group.ForwardDiff.Reflection
import TauCeti.Algebra.Order.Interval.Set.Monoid
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Moduli of smoothness on an interval

For a function `f : ℝ → F`, an exponent `p`, an order `r` and an interval `[a, b]`, the modulus of
smoothness of `f` on `[a, b]` is

`ω_r(f, t)_{p,[a,b]} = sup_{0 < h ≤ t} ‖Δ_h^r f‖_{Lᵖ[a, b - r h]}`,

where `Δ_h^r f = ∑_{k=0}^r (-1)^(r-k) C(r, k) f(· + k h)` is Mathlib's `fwdDiff` iterated `r`
times. The difference `Δ_h^r f (x)` involves the values of `f` at `x, x + h, …, x + r h`, so on
`[a, b - r h]` it only sees `f` on `[a, b]`; steps with `b - r h < a` contribute `0`. Unlike the
modulus `MeasureTheory.Measure.modulusOfSmoothness` on a whole group, no translation of `[a, b]`
stays inside `[a, b]`, and the bounds below rest instead on the fact that translating by `v ≥ 0`
carries `[a, c - v]` into `[a, c]`. This modulus measures the smoothness of functions on an
interval in `Lᵖ` for every `0 < p ≤ ∞`, which is how Besov spaces on an interval and the Jackson
and inverse inequalities for splines are stated.

This file proves the elementary properties of the interval modulus, with `ρ = min 1 p`: it vanishes
for `t ≤ 0`, is the `Lᵖ[a, b]` seminorm of `f` for the order `0` and `t > 0`, is monotone in `t`,
constant for `t ≥ (b - a) / r` when `r ≠ 0`, and only depends on the class of `f` almost everywhere
on `[a, b]`; its `ρ`-th power is subadditive in `f`; it is homogeneous;
`ω_{r+k}(f, t)_{p,[a,b]} ^ ρ ≤ 2 ^ k ω_r(f, t)_{p,[a,b]} ^ ρ` and
`ω_r(f, t)_{p,[a,b]} ^ ρ ≤ 2 ^ r ‖f‖_{Lᵖ[a,b]} ^ ρ`, together with their unpowered forms; and
`ω_r(f, m t)_{p,[a,b]} ^ ρ ≤ m ^ r ω_r(f, t)_{p,[a,b]} ^ ρ` for `m ≠ 0`. It is invariant under
the reflection `f ↦ f (a + b - ·)`, which carries `Δ_h^r f` on `[a, b - r h]` to `± Δ_h^r` of the
reflection on the same interval. It is bounded by the
modulus on `ℝ` both of `f` and of its extension by zero outside `[a, b]`, and for `p < ∞`, `r ≠ 0`
and `f ∈ Lᵖ[a, b]` it tends to zero with `t`.

## Main declarations

* `TauCeti.intervalModulus`: the modulus of smoothness `ω_r(f, t)_{p,[a,b]}` on `[a, b]`.
* `TauCeti.eLpNorm_fwdDiff_iter_restrict_Icc_rpow_min_le`: an iterated difference of order `k` with
  step `h ≥ 0` has `‖Δ_h^k g‖_{Lᵖ[a, c - k h]} ^ ρ ≤ 2 ^ k ‖g‖_{Lᵖ[a, c]} ^ ρ`.
* `MeasureTheory.AEStronglyMeasurable.fwdDiff_iter_restrict_Icc`: the iterated difference `Δ_h^k g`,
  `h ≥ 0`, is almost everywhere strongly measurable on `[a, c - k h]` when `g` is on `[a, c]`.
* `TauCeti.eLpNorm_fwdDiff_iter_nsmul_restrict_Icc_rpow_min_le`: for `h ≥ 0` and `p ≠ 0`, a
  difference with step `m • h` is a sum of `m ^ j` translates of the difference with step `h`, so
  `‖Δ_{m h}^j g‖_{Lᵖ[a, c]} ^ ρ ≤ m ^ j ‖Δ_h^j g‖_{Lᵖ[a, c + j (m - 1) h]} ^ ρ`.
* `TauCeti.eLpNorm_fwdDiff_iter_comp_sub_left_restrict_Icc`: differences of the reflection
  `g (c - ·)` on `[u, v]` are differences of `g` on `[c - k h - v, c - k h - u]`.
* `Filter.EventuallyEq.fwdDiff_iter_restrict_Icc`: the iterated differences `Δ_h^k f` and `Δ_h^k g`,
  `h ≥ 0`, agree almost everywhere on `[a, c - k h]` when `f` and `g` agree on `[a, c]`.
* `TauCeti.intervalModulus_congr_ae`: the modulus only depends on `f` almost everywhere on `[a, b]`.
* `TauCeti.intervalModulus_add_rpow_min_le`: `ρ`-subadditivity in `f`.
* `TauCeti.intervalModulus_comp_sub_left`: invariance under the reflection `f ↦ f (a + b - ·)`.
* `TauCeti.intervalModulus_order_add_rpow_min_le`,
  `TauCeti.intervalModulus_rpow_min_le_two_pow_mul`, `TauCeti.intervalModulus_order_add_le`,
  `TauCeti.intervalModulus_le_two_pow_rpow_inv_mul`: raising the order and the bound by the
  function.
* `TauCeti.intervalModulus_mul_rpow_min_le`: the dilation bound for integer factors.
* `TauCeti.intervalModulus_le_modulusOfSmoothness_indicator`,
  `TauCeti.tendsto_intervalModulus_zero`: comparison with the modulus on `ℝ` of the extension by
  zero, and the limit `ω_r(f, t)_{p,[a,b]} → 0` as `t → 0` for `p < ∞`, `r ≠ 0` and
  `f ∈ Lᵖ[a, b]`.

## References

* R. A. DeVore, G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 2, §7.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal fwdDiff

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}

section Differences

/-- An iterated difference of order `k` with step `h ≥ 0` of a function almost everywhere strongly
measurable on `[a, c]` is almost everywhere strongly measurable on `[a, c - k h]`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.fwdDiff_iter_restrict_Icc {g : ℝ → F} {a c : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Icc a c))) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    AEStronglyMeasurable (Δ_[h]^[k] g) (volume.restrict (Icc a (c - k * h))) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hc : c - ((k + 1 : ℕ) : ℝ) * h + h = c - k * h := by push_cast; ring
    exact (ih.comp_add_right_restrict_of_mapsTo (mapsTo_add_const_Icc hh hc.le)).sub
      (ih.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl (by linarith)) le_rfl))

/-- Iterated differences of order `k` with step `h ≥ 0` of functions equal almost everywhere on
`[a, c]` are equal almost everywhere on `[a, c - k h]`. -/
theorem _root_.Filter.EventuallyEq.fwdDiff_iter_restrict_Icc {G : Type*} [AddCommGroup G]
    {f g : ℝ → G} {a c : ℝ}
    (hfg : f =ᵐ[volume.restrict (Icc a c)] g) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    Δ_[h]^[k] f =ᵐ[volume.restrict (Icc a (c - k * h))] Δ_[h]^[k] g := by
  induction k with
  | zero => simpa using hfg
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hc : c - ((k + 1 : ℕ) : ℝ) * h + h = c - k * h := by push_cast; ring
    exact (ih.comp_add_right_restrict_of_mapsTo (mapsTo_add_const_Icc hh hc.le)).sub
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl (by linarith)) ih)

/-- A forward difference with step `h ≥ 0` at most doubles the `ρ`-th power, `ρ = min 1 p`, of the
`Lᵖ` seminorm, from `[a, c]` to `[a, c - h]`:
`‖Δ_h g‖_{Lᵖ[a, c - h]} ^ ρ ≤ 2 ‖g‖_{Lᵖ[a, c]} ^ ρ`. -/
theorem eLpNorm_fwdDiff_restrict_Icc_rpow_min_le (g : ℝ → F) {h : ℝ} (hh : 0 ≤ h) (a c : ℝ) :
    eLpNorm (Δ_[h] g) p (volume.restrict (Icc a (c - h))) ^ (min 1 p).toReal ≤
      2 * eLpNorm g p (volume.restrict (Icc a c)) ^ (min 1 p).toReal := by
  have hsplit : Δ_[h] g = (fun x ↦ g (x + h)) + -g := by
    ext x
    simp [fwdDiff, sub_eq_add_neg]
  rw [hsplit, two_mul]
  refine (eLpNorm_add_rpow_min_le _ _).trans (add_le_add ?_ ?_)
  · gcongr
    exact (measurePreserving_add_right volume h).eLpNorm_comp_restrict_le_of_mapsTo
      measurableSet_Icc (mapsTo_add_const_Icc hh (by linarith)) g p
  · rw [eLpNorm_neg]
    gcongr
    linarith

/-- An iterated forward difference of order `k` with step `h ≥ 0` multiplies the `ρ`-th power,
`ρ = min 1 p`, of the `Lᵖ` seminorm by at most `2 ^ k`, from `[a, c]` to `[a, c - k h]`:
`‖Δ_h^k g‖_{Lᵖ[a, c - k h]} ^ ρ ≤ 2 ^ k ‖g‖_{Lᵖ[a, c]} ^ ρ`. -/
theorem eLpNorm_fwdDiff_iter_restrict_Icc_rpow_min_le (g : ℝ → F) {h : ℝ} (hh : 0 ≤ h)
    (a c : ℝ) (k : ℕ) :
    eLpNorm (Δ_[h]^[k] g) p (volume.restrict (Icc a (c - k * h))) ^ (min 1 p).toReal ≤
      2 ^ k * eLpNorm g p (volume.restrict (Icc a c)) ^ (min 1 p).toReal := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : c - ((k + 1 : ℕ) : ℝ) * h = c - k * h - h := by push_cast; ring
    rw [Function.iterate_succ_apply', hc, pow_succ', mul_assoc]
    exact (eLpNorm_fwdDiff_restrict_Icc_rpow_min_le _ hh a _).trans (by gcongr)

/-- An iterated difference with step `m • h`, `h ≥ 0`, is a sum of `m ^ j` translates of the
difference with step `h` by at most `j (m - 1) h`, so that for `p ≠ 0` and `ρ = min 1 p`,
`‖Δ_{m h}^j g‖_{Lᵖ[a, c]} ^ ρ ≤ m ^ j ‖Δ_h^j g‖_{Lᵖ[a, c + j (m - 1) h]} ^ ρ`. -/
theorem eLpNorm_fwdDiff_iter_nsmul_restrict_Icc_rpow_min_le (hp : p ≠ 0) (g : ℝ → F) {h : ℝ}
    (hh : 0 ≤ h) (a c : ℝ) (m j : ℕ) :
    eLpNorm (Δ_[m • h]^[j] g) p (volume.restrict (Icc a c)) ^ (min 1 p).toReal ≤
      m ^ j * eLpNorm (Δ_[h]^[j] g) p
        (volume.restrict (Icc a (c + j * (m - 1) * h))) ^ (min 1 p).toReal := by
  have hsum : Δ_[m • h]^[j] g =
      ∑ i : Fin j → Fin m, fun x ↦ Δ_[h]^[j] g (x + (∑ l, (i l : ℕ)) • h) := by
    ext x
    rw [fwdDiff_iter_nsmul_eq_sum, Finset.sum_apply]
  rw [hsum]
  refine (eLpNorm_sum_rpow_min_le hp _ _).trans ?_
  -- translating by `s h` with `0 ≤ s ≤ j (m - 1)` carries `[a, c]` into `[a, c + j (m - 1) h]`
  have hterm (i : Fin j → Fin m) :
      eLpNorm (fun x ↦ Δ_[h]^[j] g (x + (∑ l, (i l : ℕ)) • h)) p
          (volume.restrict (Icc a c)) ^ (min 1 p).toReal ≤
        eLpNorm (Δ_[h]^[j] g) p
          (volume.restrict (Icc a (c + j * (m - 1) * h))) ^ (min 1 p).toReal := by
    have hs : ∑ l, ((i l : ℕ) + 1) ≤ ∑ _l : Fin j, m :=
      Finset.sum_le_sum fun l _ ↦ (i l).isLt
    rw [Finset.sum_add_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
    have hs' : ((∑ l, (i l : ℕ) : ℕ) : ℝ) ≤ j * (m - 1) := by
      have : ((∑ l, (i l : ℕ) : ℕ) : ℝ) + j ≤ j * m := by exact_mod_cast hs
      linarith
    refine ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg
    refine (measurePreserving_add_right volume _).eLpNorm_comp_restrict_le_of_mapsTo
      measurableSet_Icc (mapsTo_add_const_Icc (nsmul_nonneg hh _) ?_) _ p
    rw [nsmul_eq_mul]
    nlinarith
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hterm i).trans_eq ?_
  simp [Finset.card_univ, nsmul_eq_mul]

/-- **Differences of a reflected function**: the `Lᵖ` seminorm on `[u, v]` of the iterated
difference `Δ_h^k` of `x ↦ g (c - x)` is that of `Δ_h^k g` on the reflected interval
`[c - k h - v, c - k h - u]`, since `Δ_h^k (g (c - ·)) (x) = (-1) ^ k Δ_h^k g (c - k h - x)`. -/
theorem eLpNorm_fwdDiff_iter_comp_sub_left_restrict_Icc (g : ℝ → F) (c h : ℝ) (k : ℕ) (u v : ℝ) :
    eLpNorm (Δ_[h]^[k] fun x ↦ g (c - x)) p (volume.restrict (Icc u v)) =
      eLpNorm (Δ_[h]^[k] g) p (volume.restrict (Icc (c - k * h - v) (c - k * h - u))) := by
  set d := c - k * h
  have hΔ : (Δ_[h]^[k] fun x ↦ g (c - x)) = (-1 : ℤ) ^ k • ((Δ_[h]^[k] g) ∘ fun x ↦ d - x) := by
    funext x
    rw [fwdDiff_iter_comp_sub_left, Pi.smul_apply, Function.comp_apply, nsmul_eq_mul,
      sub_right_comm]
  have hpre : (fun x ↦ d - x) ⁻¹' Icc (d - v) (d - u) = Icc u v := by
    rw [preimage_const_sub_Icc, sub_sub_cancel, sub_sub_cancel]
  have hσ := (Measure.measurePreserving_sub_left volume d).eLpNorm_comp_restrict_preimage
    (MeasurableEquiv.subLeft d).measurableEmbedding (Δ_[h]^[k] g) p (Icc (d - v) (d - u))
  rw [hpre] at hσ
  rw [hΔ, ← hσ]
  rcases neg_one_pow_eq_or ℤ k with h1 | h1 <;> simp [h1, eLpNorm_neg]

end Differences

section Modulus

variable (p : ℝ≥0∞) (r : ℕ) (a b : ℝ) (f : ℝ → F) {t : ℝ}

/-- The **modulus of smoothness on an interval** `ω_r(f, t)_{p,[a,b]}` of order `r` of a function
`f : ℝ → F`: the supremum over the steps `0 < h ≤ t` of the `Lᵖ` seminorm on `[a, b - r h]` of the
iterated forward difference `Δ_h^r f = ∑_{k=0}^r (-1)^(r-k) C(r, k) f(· + k h)`. It only depends on
`f` on `[a, b]` and takes values in `ℝ≥0∞`. -/
def intervalModulus (t : ℝ) : ℝ≥0∞ :=
  ⨆ (h : ℝ) (_ : h ∈ Ioc 0 t), eLpNorm (Δ_[h]^[r] f) p (volume.restrict (Icc a (b - r * h)))

/-- The modulus on `[a, b]` is the supremum over the steps `0 < h ≤ t` of `‖Δ_h^r f‖_p` on
`[a, b - r h]`. -/
theorem intervalModulus_def (t : ℝ) :
    intervalModulus p r a b f t =
      ⨆ (h : ℝ) (_ : h ∈ Ioc 0 t), eLpNorm (Δ_[h]^[r] f) p (volume.restrict (Icc a (b - r * h))) :=
  (rfl)

variable {p r a b f}

/-- Each difference with a step `0 < h ≤ t` is bounded on `[a, b - r h]` by the modulus at `t`. -/
theorem eLpNorm_fwdDiff_iter_le_intervalModulus {h : ℝ} (hh : h ∈ Ioc 0 t) :
    eLpNorm (Δ_[h]^[r] f) p (volume.restrict (Icc a (b - r * h))) ≤
      intervalModulus p r a b f t :=
  le_iSup₂ (f := fun h (_ : h ∈ Ioc 0 t) ↦
    eLpNorm (Δ_[h]^[r] f) p (volume.restrict (Icc a (b - r * h)))) h hh

/-- The modulus at `t` is at most `c` exactly when every difference with a step `0 < h ≤ t` is, on
`[a, b - r h]`. -/
theorem intervalModulus_le_iff {c : ℝ≥0∞} :
    intervalModulus p r a b f t ≤ c ↔
      ∀ h ∈ Ioc 0 t, eLpNorm (Δ_[h]^[r] f) p (volume.restrict (Icc a (b - r * h))) ≤ c :=
  iSup₂_le_iff

/-- For `0 < s`, the `s`-th power of the modulus at `t` is at most `c` exactly when the `s`-th
power of every difference with a step `0 < h ≤ t` is, on `[a, b - r h]`. -/
theorem intervalModulus_rpow_le_iff {s : ℝ} (hs : 0 < s) {c : ℝ≥0∞} :
    intervalModulus p r a b f t ^ s ≤ c ↔
      ∀ h ∈ Ioc 0 t, eLpNorm (Δ_[h]^[r] f) p (volume.restrict (Icc a (b - r * h))) ^ s ≤ c := by
  simp only [intervalModulus, ENNReal.iSup_rpow_of_pos hs, iSup₂_le_iff]

/-- The modulus vanishes for `t ≤ 0`: there is no admissible step. -/
@[simp]
theorem intervalModulus_of_nonpos (ht : t ≤ 0) : intervalModulus p r a b f t = 0 :=
  le_antisymm (intervalModulus_le_iff.2 fun _ hh ↦ absurd (hh.1.trans_le hh.2) ht.not_gt) bot_le

/-- The modulus of order `0` at `t > 0` is the `Lᵖ` seminorm of `f` on `[a, b]`. -/
@[simp]
theorem intervalModulus_order_zero (ht : 0 < t) :
    intervalModulus p 0 a b f t = eLpNorm f p (volume.restrict (Icc a b)) := by
  refine le_antisymm (intervalModulus_le_iff.2 fun _ _ ↦ by simp) ?_
  simpa using eLpNorm_fwdDiff_iter_le_intervalModulus (r := 0) (a := a) (b := b) (f := f) (p := p)
    (h := t) ⟨ht, le_rfl⟩

/-- The modulus is monotone in `t`. -/
theorem intervalModulus_mono : Monotone (intervalModulus p r a b f) :=
  fun _ _ hst ↦ intervalModulus_le_iff.2 fun _ hh ↦
    eLpNorm_fwdDiff_iter_le_intervalModulus ⟨hh.1, hh.2.trans hst⟩

/-- The modulus of positive order is constant for `t ≥ (b - a) / r`, since the steps
`h > (b - a) / r` have the empty interval `[a, b - r h]`. -/
theorem intervalModulus_of_div_le (hr : r ≠ 0) (ht : (b - a) / r ≤ t) :
    intervalModulus p r a b f t = intervalModulus p r a b f ((b - a) / r) := by
  refine le_antisymm (intervalModulus_le_iff.2 fun h hh ↦ ?_) (intervalModulus_mono ht)
  rcases le_or_gt h ((b - a) / r) with hba | hba
  · exact eLpNorm_fwdDiff_iter_le_intervalModulus ⟨hh.1, hba⟩
  · have hr' : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.pos_of_ne_zero hr)
    rw [div_lt_iff₀ hr'] at hba
    rw [Icc_eq_empty (by linarith), Measure.restrict_empty, eLpNorm_measure_zero]
    exact bot_le

/-- The modulus on `[a, b]` only depends on `f` almost everywhere on `[a, b]`: the differences
`Δ_h^k f`, `h ≥ 0`, only see `f` on `[a, b]` from `[a, b - k h]`. -/
theorem intervalModulus_congr_ae {g : ℝ → F} (hfg : f =ᵐ[volume.restrict (Icc a b)] g) (t : ℝ) :
    intervalModulus p r a b f t = intervalModulus p r a b g t := by
  simp only [intervalModulus_def]
  exact iSup_congr fun h ↦ iSup_congr fun hh ↦
    eLpNorm_congr_ae (hfg.fwdDiff_iter_restrict_Icc hh.1.le r)

variable (f) in
/-- **`ρ`-subadditivity of the modulus**, `ρ = min 1 p`:
`ω_r(f + g, t)_{p,[a,b]} ^ ρ ≤ ω_r(f, t)_{p,[a,b]} ^ ρ + ω_r(g, t)_{p,[a,b]} ^ ρ`. -/
theorem intervalModulus_add_rpow_min_le (g : ℝ → F) (t : ℝ) :
    intervalModulus p r a b (f + g) t ^ (min 1 p).toReal ≤
      intervalModulus p r a b f t ^ (min 1 p).toReal +
        intervalModulus p r a b g t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine (intervalModulus_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦ ?_
  rw [fwdDiff_iter_add]
  refine (eLpNorm_add_rpow_min_le _ _).trans (add_le_add ?_ ?_) <;>
    gcongr <;> exact eLpNorm_fwdDiff_iter_le_intervalModulus hh

variable (f) in
/-- **Homogeneity of the modulus**: `ω_r(c • f, t)_{p,[a,b]} = ‖c‖ ω_r(f, t)_{p,[a,b]}`. -/
@[simp]
theorem intervalModulus_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] (c : 𝕜) (t : ℝ) :
    intervalModulus p r a b (c • f) t = ‖c‖ₑ * intervalModulus p r a b f t := by
  simp only [intervalModulus, fwdDiff_iter_const_smul, eLpNorm_const_smul, ENNReal.mul_iSup]

variable (f) in
/-- The modulus of `-f` on `[a, b]` is that of `f`. -/
@[simp]
theorem intervalModulus_neg (t : ℝ) :
    intervalModulus p r a b (-f) t = intervalModulus p r a b f t := by
  have hneg (h : ℝ) : Δ_[h]^[r] (-f) = -Δ_[h]^[r] f := by
    simpa using fwdDiff_iter_const_smul h (-1 : ℤ) f r
  simp only [intervalModulus, hneg, eLpNorm_neg]

variable (f) in
/-- **The modulus is invariant under reflection** about the midpoint of `[a, b]`:
`ω_r(f (a + b - ·), t)_{p,[a,b]} = ω_r(f, t)_{p,[a,b]}`. -/
@[simp]
theorem intervalModulus_comp_sub_left (t : ℝ) :
    intervalModulus p r a b (fun x ↦ f (a + b - x)) t = intervalModulus p r a b f t := by
  simp only [intervalModulus_def, eLpNorm_fwdDiff_iter_comp_sub_left_restrict_Icc,
    show ∀ h : ℝ, a + b - r * h - (b - r * h) = a from fun _ ↦ by ring,
    show ∀ h : ℝ, a + b - r * h - a = b - r * h from fun _ ↦ by ring]

variable (f) in
/-- **Raising the order of the modulus** by `k` multiplies its `ρ`-th power, `ρ = min 1 p`, by at
most `2 ^ k`: `ω_{r+k}(f, t)_{p,[a,b]} ^ ρ ≤ 2 ^ k ω_r(f, t)_{p,[a,b]} ^ ρ`. -/
theorem intervalModulus_order_add_rpow_min_le (r k : ℕ) (t : ℝ) :
    intervalModulus p (r + k) a b f t ^ (min 1 p).toReal ≤
      2 ^ k * intervalModulus p r a b f t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using one_le_pow₀ (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  refine (intervalModulus_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦ ?_
  have hc : b - ((r + k : ℕ) : ℝ) * h = b - r * h - k * h := by push_cast; ring
  rw [add_comm r k, Function.iterate_add_apply, add_comm k r, hc]
  refine (eLpNorm_fwdDiff_iter_restrict_Icc_rpow_min_le _ hh.1.le a _ k).trans ?_
  gcongr
  exact eLpNorm_fwdDiff_iter_le_intervalModulus hh

variable (f) in
/-- **The modulus is bounded by the function**:
`ω_r(f, t)_{p,[a,b]} ^ ρ ≤ 2 ^ r ‖f‖_{Lᵖ[a,b]} ^ ρ`, `ρ = min 1 p`. -/
theorem intervalModulus_rpow_min_le_two_pow_mul (r : ℕ) (t : ℝ) :
    intervalModulus p r a b f t ^ (min 1 p).toReal ≤
      2 ^ r * eLpNorm f p (volume.restrict (Icc a b)) ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using one_le_pow₀ (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  exact (intervalModulus_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦
    eLpNorm_fwdDiff_iter_restrict_Icc_rpow_min_le f hh.1.le a b r

variable (f) in
/-- **Raising the order of the modulus** by `k` costs at most a factor `2 ^ (k / ρ)`,
`ρ = min 1 p`: `ω_{r+k}(f, t)_{p,[a,b]} ≤ 2 ^ (k / ρ) ω_r(f, t)_{p,[a,b]}`. For `p = 0` the factor
`(2 ^ k) ^ ρ⁻¹` is `1`. -/
theorem intervalModulus_order_add_le (r k : ℕ) (t : ℝ) :
    intervalModulus p (r + k) a b f t ≤
      (2 ^ k) ^ (min 1 p).toReal⁻¹ * intervalModulus p r a b f t := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- for `p = 0` the seminorm only records measurability, which differences preserve
    simp only [_root_.min_zero, ENNReal.toReal_zero, inv_zero, ENNReal.rpow_zero, one_mul]
    refine intervalModulus_le_iff.2 fun h hh ↦ ?_
    by_cases hm : AEStronglyMeasurable (Δ_[h]^[r] f) (volume.restrict (Icc a (b - r * h)))
    · have hc : b - ((r + k : ℕ) : ℝ) * h = b - r * h - k * h := by push_cast; ring
      rw [add_comm r k, Function.iterate_add_apply, add_comm k r, hc,
        eLpNorm_exponent_zero (hm.fwdDiff_iter_restrict_Icc hh.1.le k)]
      exact bot_le
    · exact (eLpNorm_of_not_aestronglyMeasurable hm).symm.trans_le
        (eLpNorm_fwdDiff_iter_le_intervalModulus hh) |>.trans' le_top
  exact ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow (ENNReal.toReal_min_one_pos hp)
    (intervalModulus_order_add_rpow_min_le f r k t)

variable (f) in
/-- **The modulus is bounded by the function**:
`ω_r(f, t)_{p,[a,b]} ≤ 2 ^ (r / ρ) ‖f‖_{Lᵖ[a,b]}`, `ρ = min 1 p`. For `p = 0` the factor
`(2 ^ r) ^ ρ⁻¹` is `1`. -/
theorem intervalModulus_le_two_pow_rpow_inv_mul (r : ℕ) (t : ℝ) :
    intervalModulus p r a b f t ≤
      (2 ^ r) ^ (min 1 p).toReal⁻¹ * eLpNorm f p (volume.restrict (Icc a b)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- for `p = 0` the seminorm only records measurability, which differences preserve
    simp only [_root_.min_zero, ENNReal.toReal_zero, inv_zero, ENNReal.rpow_zero, one_mul]
    by_cases hm : AEStronglyMeasurable f (volume.restrict (Icc a b))
    · refine ((intervalModulus_le_iff (c := 0)).2 fun h hh ↦ ?_).trans bot_le
      exact (eLpNorm_exponent_zero
        (hm.fwdDiff_iter_restrict_Icc hh.1.le r)).le
    · rw [eLpNorm_of_not_aestronglyMeasurable hm]
      exact le_top
  exact ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow (ENNReal.toReal_min_one_pos hp)
    (intervalModulus_rpow_min_le_two_pow_mul f r t)

variable (f) in
/-- **The dilation bound** `ω_r(f, m t)_{p,[a,b]} ^ ρ ≤ m ^ r ω_r(f, t)_{p,[a,b]} ^ ρ`,
`ρ = min 1 p`, for `m ≠ 0`. -/
theorem intervalModulus_mul_rpow_min_le (r : ℕ) {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    intervalModulus p r a b f (m * t) ^ (min 1 p).toReal ≤
      m ^ r * intervalModulus p r a b f t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hm) : (1 : ℝ≥0∞) ≤ m)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  refine (intervalModulus_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h' hh' ↦ ?_
  -- write the step as `m • h` with `0 < h ≤ t`
  set h := h' / m with hh_def
  have hh : h ∈ Ioc 0 t :=
    ⟨div_pos hh'.1 hm', (div_le_iff₀ hm').2 (by rw [mul_comm]; exact hh'.2)⟩
  have hmh : h' = m • h := by rw [nsmul_eq_mul, hh_def, mul_div_cancel₀ _ hm'.ne']
  have hc : b - r * h' + r * (m - 1) * h = b - r * h := by rw [hmh, nsmul_eq_mul]; ring
  rw [hmh]
  refine (eLpNorm_fwdDiff_iter_nsmul_restrict_Icc_rpow_min_le hp f hh.1.le a _ m r).trans ?_
  rw [← hmh, hc]
  gcongr
  exact eLpNorm_fwdDiff_iter_le_intervalModulus hh

end Modulus

section Comparison

variable {r : ℕ} {a b : ℝ} {f : ℝ → F}

/-- The modulus on `[a, b]` is bounded by the modulus of `f` on `ℝ`:
`ω_r(f, t)_{p,[a,b]} ≤ ω_r(f, t)_p`. -/
theorem intervalModulus_le_modulusOfSmoothness (t : ℝ) :
    intervalModulus p r a b f t ≤ volume.modulusOfSmoothness p r f t :=
  intervalModulus_le_iff.2 fun _ hh ↦ Measure.eLpNorm_fwdDiff_iter_restrict_le_modulusOfSmoothness
    ((Real.norm_of_nonneg hh.1.le).trans_le hh.2) _

/-- The modulus on `[a, b]` is bounded by the modulus on `ℝ` of the extension of `f` by zero
outside `[a, b]`: `ω_r(f, t)_{p,[a,b]} ≤ ω_r(1_{[a,b]} f, t)_p`. -/
theorem intervalModulus_le_modulusOfSmoothness_indicator (t : ℝ) :
    intervalModulus p r a b f t ≤ volume.modulusOfSmoothness p r ((Icc a b).indicator f) t := by
  refine intervalModulus_le_iff.2 fun h hh ↦ ?_
  -- on `[a, b - r h]` the differences only see `[a, b]`, where `f` and its extension agree
  rw [eLpNorm_congr_ae ((indicator_ae_eq_restrict measurableSet_Icc.nullMeasurableSet).symm
    |>.fwdDiff_iter_restrict_Icc hh.1.le r)]
  exact Measure.eLpNorm_fwdDiff_iter_restrict_le_modulusOfSmoothness
    ((Real.norm_of_nonneg hh.1.le).trans_le hh.2) _

/-- **The modulus tends to zero**: for `p < ∞`, `f ∈ Lᵖ[a, b]` and an order `r ≠ 0`,
`ω_r(f, t)_{p,[a,b]} → 0` as `t → 0`. -/
theorem tendsto_intervalModulus_zero (hp : p ≠ ∞) (hr : r ≠ 0)
    (hf : MemLp f p (volume.restrict (Icc a b))) :
    Tendsto (intervalModulus p r a b f) (𝓝 0) (𝓝 0) := by
  have hg : MemLp ((Icc a b).indicator f) p volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 hf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Measure.tendsto_modulusOfSmoothness_zero hp hr hg) (fun _ ↦ bot_le)
    fun t ↦ intervalModulus_le_modulusOfSmoothness_indicator t

end Comparison

end TauCeti
