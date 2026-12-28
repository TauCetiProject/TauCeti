/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Summability.KSummable
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Algebra.Order.Floor.Div

/-!
# Ramification and `k`-summability

The ramification `x = t ^ r`, `r > 0`, turns the series `∑ aₙ xⁿ` into `∑ aₙ t^(r n)`, whose
coefficients are `ramify r a` (`aₘ/ᵣ` when `r ∣ m`, and `0` otherwise). In the logarithmic
coordinates `x = exp ζ` and `t = exp ω` of `TauCeti.logSector` it is the dilation `ζ = r ω`, which
maps the sector `α / r < Im ω < β / r` onto `α < Im ζ < β` and divides Gevrey orders by `r`: a
function `f` is Gevrey asymptotic of order `s` to `a` exactly when `ω ↦ f (r ω)` is Gevrey
asymptotic of order `s / r` to `ramify r a` (`TauCeti.IsGevreyAsymp.ramify`,
`TauCeti.IsGevreyAsymp.of_ramify`). Hence `f` is a `k`-sum of `a` on the closed arc `[α, β]`
exactly when `ω ↦ f (r ω)` is an `r k`-sum of `ramify r a` on `[α / r, β / r]`
(`TauCeti.isKSumOn_ramify_iff`), and `a` is `k`-summable on `[α, β]` exactly when `ramify r a` is
`r k`-summable on `[α / r, β / r]` (`TauCeti.isKSummableOn_ramify_iff`). Ramification is how
summability at one level is transported to another, and it is the first step of the definition of
multisummability.

The truncation of `∑ aₙ t^(r n)` after `m` terms in `t` is the truncation of `∑ aₙ xⁿ` after
`⌈m / r⌉` terms in `x` (`TauCeti.sum_range_ramify`), so the Gevrey bounds are compared through
`TauCeti.IsGevrey.comp_ceilDiv` and `TauCeti.IsGevrey.comp_mul`.

## Main definitions

* `TauCeti.ramify r a`: the coefficients of `∑ aₙ t^(r n)`.

## Main results

* `TauCeti.IsGevreyAsymp.ramify`, `TauCeti.IsGevreyAsymp.of_ramify`: ramification of Gevrey
  asymptotic functions.
* `TauCeti.isKSumOn_ramify_iff`, `TauCeti.isKSummableOn_ramify_iff`,
  `TauCeti.isKSummable_ramify_iff`: ramification of `k`-sums and of `k`-summability.
* `TauCeti.ramify_ramify`, `TauCeti.ramify_add`, `TauCeti.ramify_smul`,
  `TauCeti.ramify_sum_range_mul`: ramifications compose, and ramification is compatible with the
  operations on series.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Proposition 5.1.11, p. 138.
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
  have hmem (n : ℕ) : n < m ⌈/⌉ r ↔ r * n < m := (gc_mul_ceilDiv hr).lt_iff_lt
  have himage : {i ∈ range m | r ∣ i} = (range (m ⌈/⌉ r)).image (r * ·) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hi, n, rfl⟩
      exact ⟨n, (hmem n).2 hi, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨(hmem n).1 hn, dvd_mul_right r n⟩
  simp only [ramify_def]
  rw [← sum_filter, himage, sum_image fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hr h]
  simp only [Nat.mul_div_cancel_left _ hr]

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
  have hmN : m ≤ r * N := (ceilDiv_le_iff_le_mul hr).1 le_rfl
  have hNm : r * N ≤ m + r := by
    rw [mul_comm]
    exact ((Nat.le_ceilDiv_iff_mul_lt hr).1 le_rfl).le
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

/-- **Ramification of `k`-sums.** For `r > 0`, `ω ↦ f (r ω)` is an `r k`-sum of the ramified
series `∑ aₙ t^(r n)` on the closed arc `[α / r, β / r]` exactly when `f` is a `k`-sum of
`∑ aₙ xⁿ` on `[α, β]` (Loday-Richaud, Proposition 5.1.11). -/
theorem isKSumOn_ramify_iff {k α β : ℝ} {a : ℕ → E} {f : ℂ → E} {r : ℕ} (hr : 0 < r) :
    IsKSumOn (r * k) (α / r) (β / r) (ramify r a) (fun ω ↦ f (r * ω)) ↔ IsKSumOn k α β a f := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hw : π / (r * k) ≤ β / r - α / r ↔ π / k ≤ β - α := by
    rw [← sub_div, mul_comm, ← div_div, div_le_div_iff_of_pos_right hr']
  have hs : 1 / (r * k) = 1 / k / r := by rw [mul_comm, div_div]
  constructor
  · intro h
    obtain ⟨α₁, β₁, ρ₁, hα, hβ, hρ, hg⟩ := h.exists_isGevreyAsymp
    rw [hs] at hg
    have hf := hg.of_ramify hρ
    simp only [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hr.ne' : (r : ℂ) ≠ 0)] at hf
    exact hf.isKSumOn (hw.1 h.pi_div_le) ((lt_div_iff₀' hr').1 hα) ((div_lt_iff₀' hr').1 hβ)
      (pow_pos hρ r)
  · intro h
    obtain ⟨α₁, β₁, ρ₁, hα, hβ, hρ, hf⟩ := h.exists_isGevreyAsymp
    -- The radius `min ρ₁ 1` satisfies `(min ρ₁ 1) ^ r ≤ min ρ₁ 1 ≤ ρ₁`.
    have hρ₂ : 0 < min ρ₁ 1 := lt_min hρ one_pos
    have hg := hf.ramify hρ₂
      ((pow_le_of_le_one hρ₂.le (min_le_right _ _) hr.ne').trans (min_le_left _ _))
    rw [← hs] at hg
    exact hg.isKSumOn (hw.2 h.pi_div_le) (div_lt_div_of_pos_right hα hr')
      (div_lt_div_of_pos_right hβ hr') hρ₂

/-- **Ramification of `k`-summability.** For `r > 0`, the ramified series `∑ aₙ t^(r n)` is
`r k`-summable on the closed arc `[α / r, β / r]` exactly when `∑ aₙ xⁿ` is `k`-summable on
`[α, β]` (Loday-Richaud, Proposition 5.1.11). -/
theorem isKSummableOn_ramify_iff {k α β : ℝ} {a : ℕ → E} {r : ℕ} (hr : 0 < r) :
    IsKSummableOn (r * k) (α / r) (β / r) (ramify r a) ↔ IsKSummableOn k α β a := by
  simp only [isKSummableOn_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨fun ζ ↦ g (ζ / r), (isKSumOn_ramify_iff hr).1 ?_⟩,
    fun ⟨_, hf⟩ ↦ ⟨_, (isKSumOn_ramify_iff hr).2 hf⟩⟩
  have hgr : (fun ω ↦ g (r * ω / r)) = g :=
    funext fun ω ↦ by rw [mul_div_cancel_left₀ ω (Nat.cast_ne_zero.2 hr.ne')]
  rwa [hgr]

/-- **Ramification of `k`-summability in a direction.** For `r > 0`, the ramified series
`∑ aₙ t^(r n)` is `r k`-summable in the direction `θ / r` exactly when `∑ aₙ xⁿ` is `k`-summable
in the direction `θ` (Loday-Richaud, Proposition 5.1.11). -/
theorem isKSummable_ramify_iff {k θ : ℝ} {a : ℕ → E} {r : ℕ} (hr : 0 < r) :
    IsKSummable (r * k) (θ / r) (ramify r a) ↔ IsKSummable k θ a := by
  have h : π / (2 * (r * k)) = π / (2 * k) / r := by rw [div_div]; ring_nf
  rw [isKSummable_iff, isKSummable_iff, h, ← sub_div, ← add_div, isKSummableOn_ramify_iff hr]

end TauCeti
