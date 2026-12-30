/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Gevrey.Basic
public import TauCeti.Analysis.Asymptotics.Gevrey.Sector
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Order.Floor.Div

/-!
# Ramification of Gevrey series and Gevrey asymptotics

The ramification `x = t ^ r`, `r > 0`, turns the series `∑ aₙ xⁿ` into `∑ aₙ t^(r n)`, whose
coefficients are `ramify r a` (`aₘ/ᵣ` when `r ∣ m`, and `0` otherwise). It divides Gevrey orders
by `r`: `ramify r a` is Gevrey of order `s / r` exactly when `a` is Gevrey of order `s`
(`TauCeti.isGevrey_ramify_iff`). In the logarithmic coordinates `x = exp ζ` and `t = exp ω` of
`TauCeti.logSector` the ramification is the dilation `ζ = r ω`, which maps the sector
`α / r < Im ω < β / r` onto `α < Im ζ < β`, and a function `f` is Gevrey asymptotic of order `s`
to `a` exactly when `ω ↦ f (r ω)` is Gevrey asymptotic of order `s / r` to `ramify r a`
(`TauCeti.IsGevreyAsymp.ramify`, `TauCeti.IsGevreyAsymp.of_ramify`).

The truncation of `∑ aₙ t^(r n)` after `m` terms in `t` is the truncation of `∑ aₙ xⁿ` after
`⌈m / r⌉` terms in `x` (`TauCeti.sum_range_ramify`), so the Gevrey bounds are compared through
`TauCeti.IsGevrey.comp_ceilDiv` and `TauCeti.IsGevrey.comp_mul`.

## Main definitions

* `TauCeti.ramify r a`: the coefficients of `∑ aₙ t^(r n)`.

## Main results

* `TauCeti.IsGevrey.ramify`, `TauCeti.isGevrey_ramify_iff`: ramification of Gevrey series.
* `TauCeti.IsGevreyAsymp.ramify`, `TauCeti.IsGevreyAsymp.of_ramify`: ramification of Gevrey
  asymptotic functions.
* `TauCeti.ramify_ramify`, `TauCeti.ramify_add`, `TauCeti.ramify_smul`,
  `TauCeti.ramify_sum_range_mul`: ramifications compose, and ramification is compatible with the
  operations on series.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Section 5.1.
-/

public section

open Set Complex Finset
open scoped Nat Real

namespace TauCeti

section Ramify

variable {M : Type*} [Zero M]

/-- The coefficients of the series `∑ aₙ t^(r n)` obtained from `∑ aₙ xⁿ` by the ramification
`x = t ^ r`: `ramify r a m` is `a (m / r)` when `r ∣ m` and `0` otherwise. -/
def ramify (r : ℕ) (a : ℕ → M) (m : ℕ) : M :=
  if r ∣ m then a (m / r) else 0

/-- Unfolding lemma for `ramify`. -/
theorem ramify_def (r : ℕ) (a : ℕ → M) (m : ℕ) :
    ramify r a m = if r ∣ m then a (m / r) else 0 :=
  (rfl)

/-- The coefficient of `t^(r n)` in the ramified series is `aₙ`. -/
@[simp]
theorem ramify_apply_mul {r : ℕ} (hr : 0 < r) (a : ℕ → M) (n : ℕ) :
    ramify r a (r * n) = a n := by
  simp [ramify_def, Nat.mul_div_cancel_left n hr]

/-- The coefficients of the ramified series vanish off the multiples of `r`. -/
theorem ramify_of_not_dvd {r m : ℕ} (a : ℕ → M) (h : ¬r ∣ m) : ramify r a m = 0 := by
  simp [ramify_def, h]

/-- Ramification preserves the constant coefficient. -/
@[simp]
theorem ramify_apply_zero (r : ℕ) (a : ℕ → M) : ramify r a 0 = a 0 := by
  simp [ramify_def]

/-- The ramification `x = t ^ 1` is the identity. -/
@[simp]
theorem ramify_one (a : ℕ → M) : ramify 1 a = a := by
  ext m
  simp [ramify_def]

/-- Ramifications compose: `x = u ^ q` and `u = t ^ r` give `x = t ^ (r q)`. -/
@[simp]
theorem ramify_ramify (r q : ℕ) (a : ℕ → M) : ramify r (ramify q a) = ramify (r * q) a := by
  ext m
  by_cases hr : r ∣ m
  · obtain ⟨n, rfl⟩ := hr
    obtain rfl | hr := Nat.eq_zero_or_pos r
    · simp
    · simp [ramify_def, Nat.mul_dvd_mul_iff_left hr, Nat.mul_div_mul_left _ _ hr,
        Nat.mul_div_cancel_left n hr]
  · rw [ramify_of_not_dvd _ hr, ramify_of_not_dvd _ fun h ↦ hr ((dvd_mul_right r q).trans h)]

/-- The ramification of the zero series is zero. -/
@[simp]
theorem ramify_zero (r : ℕ) : ramify r (0 : ℕ → M) = 0 := by
  ext m
  simp [ramify_def]

/-- Ramification commutes with scalar multiplication. -/
@[simp]
theorem ramify_smul {R : Type*} [SMulZeroClass R M] (r : ℕ) (c : R) (a : ℕ → M) :
    ramify r (c • a) = c • ramify r a := by
  ext m
  simp [ramify_def, smul_ite]

end Ramify

/-- Ramification commutes with addition. -/
@[simp]
theorem ramify_add {M : Type*} [AddZeroClass M] (r : ℕ) (a b : ℕ → M) :
    ramify r (a + b) = ramify r a + ramify r b := by
  ext m
  by_cases h : r ∣ m <;> simp [ramify_def, h]

/-- Ramification commutes with negation. -/
@[simp]
theorem ramify_neg {M : Type*} [NegZeroClass M] (r : ℕ) (a : ℕ → M) :
    ramify r (-a) = -ramify r a := by
  ext m
  by_cases h : r ∣ m <;> simp [ramify_def, h]

/-- Ramification commutes with subtraction. -/
@[simp]
theorem ramify_sub {M : Type*} [SubNegZeroMonoid M] (r : ℕ) (a b : ℕ → M) :
    ramify r (a - b) = ramify r a - ramify r b := by
  ext m
  by_cases h : r ∣ m <;> simp [ramify_def, h]

/-- The truncation of the ramified series after `m` terms in `t` is the truncation of the series
after `⌈m / r⌉` terms in `x`. -/
theorem sum_range_ramify {M : Type*} [AddCommMonoid M] {r : ℕ} (hr : 0 < r) (a : ℕ → M)
    (m : ℕ) : ∑ i ∈ range m, ramify r a i = ∑ n ∈ range (m ⌈/⌉ r), a n := by
  -- The terms added between `m` and `r ⌈m / r⌉` vanish.
  have hext : ∑ i ∈ range m, ramify r a i = ∑ i ∈ range (r * (m ⌈/⌉ r)), ramify r a i := by
    refine sum_subset (range_subset_range.2 (le_smul_ceilDiv hr)) fun i hi hi' ↦ ?_
    refine ramify_of_not_dvd a ?_
    rintro ⟨n, rfl⟩
    exact hi' (mem_range.2 ((gc_mul_ceilDiv hr).lt_iff_lt.1
      (lt_of_mul_lt_mul_left' (mem_range.1 hi))))
  rw [hext]
  simp only [ramify_def, sum_range_mul_ite_dvd (fun i ↦ a (i / r)) hr,
    Nat.mul_div_cancel_left _ hr]

/-- Ramification commutes with Cauchy products: it is the substitution `x = t ^ r`. -/
theorem ramify_sum_range_mul {R : Type*} [NonUnitalNonAssocSemiring R] (r : ℕ) (a b : ℕ → R) :
    ramify r (fun n ↦ ∑ i ∈ range (n + 1), a i * b (n - i)) =
      fun m ↦ ∑ i ∈ range (m + 1), ramify r a i * ramify r b (m - i) := by
  ext m
  by_cases hm : r ∣ m
  · obtain ⟨n, rfl⟩ := hm
    obtain rfl | hr := Nat.eq_zero_or_pos r
    · simp
    -- On `range (r n + 1)` the product of the ramified factors is the ramified product.
    rw [ramify_apply_mul hr, ← Nat.mul_add_one_ceilDiv hr n, ← sum_range_ramify hr]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : r ∣ i
    · obtain ⟨j, rfl⟩ := hi
      simp only [← Nat.mul_sub, ramify_apply_mul hr]
    · simp only [ramify_of_not_dvd _ hi, zero_mul]
  · rw [ramify_of_not_dvd _ hm]
    refine (sum_eq_zero fun i hi ↦ ?_).symm
    by_cases hi' : r ∣ i
    · rw [ramify_of_not_dvd b fun h ↦ hm ((Nat.dvd_sub_iff_left (mem_range_succ_iff.1 hi) hi').1 h),
        mul_zero]
    · rw [ramify_of_not_dvd a hi', zero_mul]

/-- The truncation of the ramified series after `m` terms at `t = exp ω` is the truncation of the
series after `⌈m / r⌉` terms at `x = exp (r ω)`. -/
theorem sum_range_cexp_mul_smul_ramify {M : Type*} [AddCommMonoid M] [SMulZeroClass ℂ M]
    {r : ℕ} (hr : 0 < r) (a : ℕ → M) (ω : ℂ) (m : ℕ) :
    ∑ i ∈ range m, cexp (i * ω) • ramify r a i =
      ∑ n ∈ range (m ⌈/⌉ r), cexp (n * (r * ω)) • a n := by
  rw [← sum_range_ramify hr]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : r ∣ i
  · obtain ⟨n, rfl⟩ := h
    simp only [ramify_apply_mul hr]
    push_cast
    ring_nf
  · simp only [ramify_of_not_dvd _ h, smul_zero]

/-- If `m ≤ r N ≤ m + r` and `|t| = exp x ≤ exp L` with `L ≥ 0`, then
`|t ^ r| ^ N ≤ exp (r L) |t| ^ m`. -/
private theorem exp_mul_pow_le {r m N : ℕ} {x L : ℝ} (hmN : m ≤ r * N) (hNm : r * N ≤ m + r)
    (hx : x ≤ L) (hL : 0 ≤ L) :
    Real.exp (r * x) ^ N ≤ Real.exp (r * L) * Real.exp (m * x) := by
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h₁ : (0 : ℝ) ≤ r * N - m := sub_nonneg.2 (by exact_mod_cast hmN)
  have h₂ : (r : ℝ) * N - m ≤ r := by
    rw [sub_le_iff_le_add, add_comm]
    exact_mod_cast hNm
  calc (N : ℝ) * (r * x) = m * x + (r * N - m) * x := by ring
    _ ≤ m * x + (r * N - m) * L := by gcongr
    _ ≤ m * x + r * L := by gcongr
    _ = r * L + m * x := by ring

section Gevrey

variable {F : Type*} [SeminormedAddGroup F] {s : ℝ} {a : ℕ → F} {r : ℕ}

/-- **Ramification of Gevrey series.** If `a` is Gevrey of order `s`, the ramified series
`ramify r a` is Gevrey of order `s / r`. (For `r = 0`, `ramify 0 a` is `a 0` at `0` and `0`
elsewhere, of order `s / 0 = 0`.) -/
theorem IsGevrey.ramify (h : IsGevrey s a) : IsGevrey (s / r) (TauCeti.ramify r a) := by
  refine h.comp_ceilDiv.of_norm_le fun m ↦ ?_
  by_cases hm : r ∣ m
  · obtain ⟨n, rfl⟩ := hm
    obtain rfl | hr := Nat.eq_zero_or_pos r
    · simp
    · rw [ramify_apply_mul hr, show r * n ⌈/⌉ r = n by simpa using smul_ceilDiv hr n]
  · simp [ramify_of_not_dvd _ hm]

/-- For `r > 0`, the ramified series `ramify r a` is Gevrey of order `s / r` exactly when `a` is
Gevrey of order `s`. -/
theorem isGevrey_ramify_iff (hr : 0 < r) : IsGevrey (s / r) (TauCeti.ramify r a) ↔ IsGevrey s a :=
  ⟨fun h ↦ by simpa only [ramify_apply_mul hr] using h.comp_mul hr, IsGevrey.ramify⟩

end Gevrey

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Ramification of Gevrey asymptotics.** If `f` is Gevrey asymptotic of order `s` to `∑ aₙ xⁿ`
on `logSector α β ρ`, then `ω ↦ f (r ω)`, the function in the coordinate `t = exp ω` with
`x = t ^ r`, is Gevrey asymptotic of order `s / r` to the ramified series `∑ aₙ t^(r n)` on
`logSector (α / r) (β / r) ρ₁` whenever `0 < ρ₁` and `ρ₁ ^ r ≤ ρ`. (For `r = 0` that sector is
empty.) -/
theorem IsGevreyAsymp.ramify {s α β ρ ρ₁ : ℝ} {a : ℕ → E} {f : ℂ → E} {r : ℕ}
    (h : IsGevreyAsymp s a f α β ρ) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ^ r ≤ ρ) :
    IsGevreyAsymp (s / r) (TauCeti.ramify r a) (fun ω ↦ f (r * ω)) (α / r) (β / r) ρ₁ := by
  obtain rfl | hr := Nat.eq_zero_or_pos r
  · simp only [Nat.cast_zero, div_zero]
    exact isGevreyAsymp_of_le le_rfl
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hre (ω : ℂ) : ((r : ℂ) * ω).re = r * ω.re := by simp
  have him (ω : ℂ) : ((r : ℂ) * ω).im = r * ω.im := by simp
  refine isGevreyAsymp_iff.2 ⟨?_, fun α' β' ρ' hα hβ hρ' hρ'₁ ↦ ?_⟩
  · -- `ω ↦ r ω` maps `logSector (α / r) (β / r) ρ₁` into `logSector α β ρ`.
    refine DifferentiableOn.comp (g := f) (f := fun ω : ℂ ↦ (r : ℂ) * ω) h.differentiableOn
      (by fun_prop) fun ω hω ↦ ?_
    rw [mem_logSector] at hω ⊢
    simp only [hre, him]
    refine ⟨?_, (div_lt_iff₀' hr').1 hω.2.1, (lt_div_iff₀' hr').1 hω.2.2⟩
    calc r * ω.re < r * Real.log ρ₁ := mul_lt_mul_of_pos_left hω.1 hr'
      _ = Real.log (ρ₁ ^ r) := (Real.log_pow ρ₁ r).symm
      _ ≤ Real.log ρ := Real.log_le_log (by positivity) hρ
  -- The proper subsector `(α', β', ρ')` maps into the proper subsector `(r α', r β', ρ' ^ r)`.
  obtain ⟨C, A, hC, hA, hCA⟩ := h.exists_bound_nonneg (α' := r * α') (β' := r * β')
    (ρ' := ρ' ^ r) ((div_lt_iff₀' hr').1 hα) ((lt_div_iff₀' hr').1 hβ) (by positivity)
    ((pow_lt_pow_left₀ hρ'₁ hρ'.le hr.ne').trans_le hρ)
  have hd : IsGevrey s fun N : ℕ ↦ C * A ^ N * (N ! : ℝ) ^ s :=
    isGevrey_iff.2 ⟨C, A, fun N ↦ (Real.norm_of_nonneg (by positivity)).le⟩
  obtain ⟨C', B, hdB⟩ := isGevrey_iff.1 hd.comp_ceilDiv
  set L := max (Real.log ρ') 0
  refine ⟨Real.exp (r * L) * C', B, fun m ω hωre hωim ↦ ?_⟩
  set N := m ⌈/⌉ r
  have hmN : m ≤ r * N := le_smul_ceilDiv hr
  have hNm : r * N ≤ m + r := by
    have : N * r - m < r := Nat.ceilDiv_mul_sub_lt hr
    rw [mul_comm]
    omega
  have hb := hCA N (r * ω) (by rw [hre, Real.log_pow]; exact mul_le_mul_of_nonneg_left hωre hr'.le)
    (by rw [him]; exact ⟨mul_le_mul_of_nonneg_left hωim.1 hr'.le,
      mul_le_mul_of_nonneg_left hωim.2 hr'.le⟩)
  have hdN := hdB m
  rw [Real.norm_of_nonneg (by positivity)] at hdN
  -- `|x| ^ N = |t| ^ (r N)` and `m ≤ r N ≤ m + r`, so `|x| ^ N ≤ exp (r L) |t| ^ m`.
  have hexp : Real.exp ((r : ℂ) * ω).re ^ N ≤ Real.exp (r * L) * Real.exp (m * ω.re) :=
    hre ω ▸ exp_mul_pow_le hmN hNm (hωre.trans (le_max_left _ _)) (le_max_right _ _)
  rw [sum_range_cexp_mul_smul_ramify hr]
  calc _ ≤ C * A ^ N * (N ! : ℝ) ^ s * Real.exp ((r : ℂ) * ω).re ^ N := hb
    _ ≤ C' * B ^ m * (m ! : ℝ) ^ (s / r) * (Real.exp (r * L) * Real.exp (m * ω.re)) :=
        mul_le_mul hdN hexp (by positivity) ((by positivity : (0 : ℝ) ≤ C * A ^ N * _).trans hdN)
    _ = _ := by ring

/-- **Gevrey asymptotics from the ramified series.** If `g` is Gevrey asymptotic of order `s / r`
to the ramified series `∑ aₙ t^(r n)` on `logSector α β ρ`, `ρ > 0`, in the coordinate
`t = exp ω`, then `ζ ↦ g (ζ / r)`, the function in the coordinate `x = t ^ r = exp ζ`, is Gevrey
asymptotic of order `s` to `∑ aₙ xⁿ` on `logSector (r α) (r β) (ρ ^ r)`. (For `r = 0` that
sector is empty.) -/
theorem IsGevreyAsymp.of_ramify {s α β ρ : ℝ} {a : ℕ → E} {g : ℂ → E} {r : ℕ}
    (h : IsGevreyAsymp (s / r) (TauCeti.ramify r a) g α β ρ) (hρ : 0 < ρ) :
    IsGevreyAsymp s a (fun ζ ↦ g (ζ / r)) (r * α) (r * β) (ρ ^ r) := by
  obtain rfl | hr := Nat.eq_zero_or_pos r
  · simp only [Nat.cast_zero, zero_mul]
    exact isGevreyAsymp_of_le le_rfl
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hre (ζ : ℂ) : (ζ / r).re = ζ.re / r := div_natCast_re ζ r
  have him (ζ : ℂ) : (ζ / r).im = ζ.im / r := div_natCast_im ζ r
  have hlog : Real.log (ρ ^ r) = r * Real.log ρ := Real.log_pow ρ r
  refine isGevreyAsymp_iff.2 ⟨?_, fun α' β' ρ' hα hβ hρ' hρ'₁ ↦ ?_⟩
  · -- `ζ ↦ ζ / r` maps `logSector (r α) (r β) (ρ ^ r)` into `logSector α β ρ`.
    refine DifferentiableOn.comp (g := g) (f := fun ζ : ℂ ↦ ζ / r) h.differentiableOn
      (by fun_prop) fun ζ hζ ↦ ?_
    rw [mem_logSector] at hζ ⊢
    simp only [hre, him, Set.mem_Ioo]
    rw [div_lt_iff₀ hr', lt_div_iff₀ hr', div_lt_iff₀ hr']
    rw [hlog] at hζ
    exact ⟨by linarith [hζ.1], by linarith [hζ.2.1], by linarith [hζ.2.2]⟩
  -- The proper subsector `(α', β', ρ')` maps into the proper subsector
  -- `(α' / r, β' / r, ρ' ^ (1 / r))`.
  set ρ₂ := ρ' ^ ((r : ℝ)⁻¹)
  have hρ₂ : 0 < ρ₂ := Real.rpow_pos_of_pos hρ' _
  have hρ₂r : ρ₂ ^ r = ρ' := Real.rpow_inv_natCast_pow hρ'.le hr.ne'
  have hρ₂ρ : ρ₂ < ρ := lt_of_pow_lt_pow_left₀ r hρ.le (hρ₂r ▸ hρ'₁)
  obtain ⟨C, A, hC, hA, hCA⟩ := h.exists_bound_nonneg (α' := α' / r) (β' := β' / r) (ρ' := ρ₂)
    ((lt_div_iff₀' hr').2 hα) ((div_lt_iff₀' hr').2 hβ) hρ₂ hρ₂ρ
  have hc : IsGevrey (s / r) fun m : ℕ ↦ C * A ^ m * (m ! : ℝ) ^ (s / r) :=
    isGevrey_iff.2 ⟨C, A, fun m ↦ (Real.norm_of_nonneg (by positivity)).le⟩
  obtain ⟨C', B, hcB⟩ := isGevrey_iff.1 (hc.comp_mul hr)
  refine ⟨C', B, fun N ζ hζre hζim ↦ ?_⟩
  have hb := hCA (r * N) (ζ / r)
    (by
      rw [hre, div_le_iff₀ hr', mul_comm, ← Real.log_pow, hρ₂r]
      exact hζre)
    (by rw [him]; exact ⟨div_le_div_of_nonneg_right hζim.1 hr'.le,
      div_le_div_of_nonneg_right hζim.2 hr'.le⟩)
  have hceil : r * N ⌈/⌉ r = N := by simpa using smul_ceilDiv hr N
  rw [sum_range_cexp_mul_smul_ramify hr, hceil, mul_div_cancel₀ ζ (by exact_mod_cast hr.ne')]
    at hb
  have hcN := hcB N
  rw [Real.norm_of_nonneg (by positivity)] at hcN
  -- `|t| ^ (r N) = |x| ^ N`.
  have hexp : Real.exp (ζ / r).re ^ (r * N) = Real.exp (N * ζ.re) := by
    rw [← Real.exp_natCast_mul, hre]
    congr 1
    push_cast
    field_simp
  calc _ ≤ C * A ^ (r * N) * ((r * N)! : ℝ) ^ (s / r) * Real.exp (ζ / r).re ^ (r * N) := hb
    _ ≤ C' * B ^ N * (N ! : ℝ) ^ s * Real.exp (N * ζ.re) := by
        rw [hexp]
        exact mul_le_mul_of_nonneg_right hcN (Real.exp_pos _).le

end TauCeti
