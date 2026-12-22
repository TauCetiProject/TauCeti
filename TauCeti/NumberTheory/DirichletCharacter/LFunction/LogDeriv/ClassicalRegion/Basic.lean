/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
import Mathlib.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Meromorphic.FactorizedRational
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Local
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ZeroFreeRegion
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.Dirichlet

/-!
# The logarithmic derivative of a Dirichlet L-function in the classical zero-free region

Write `E_χ` for the entire L-function of a Dirichlet character `χ` modulo `q`
(`DirichletCharacter.entireLFunction`: `L(s, χ)`, times `s - 1` if `χ` is principal) and
`ℒ(s) = log (q (|Im s| + 3))`. There are absolute constants `c₁ > 0` and `C₁` such that, on the
region `Re s ≥ 1 - c₁ / ℒ(s)`, `E_χ` has no zero except possibly one real zero `β` of a real
nonprincipal `χ`, and `‖E_χ′/E_χ(s)‖ ≤ C₁ ℒ(s) ^ 2`, plus `1 / ‖s - β‖` when there is such a
zero. The primitive character inducing `χ` plays no role: the local expansion of `E_χ′/E_χ`
(`TauCeti.entireLFunction_local_logDeriv`) and the count of zeros in discs
(`DirichletCharacter.exists_sum_divisor_entireLFunction_le`) are uniform in the level, and the
classical zero-free region (`TauCeti.LFunctions.dirichletLFunction_zeroFreeRegion`) holds for
every character.

The proof writes `E_χ′/E_χ(s)`, for `Re s ≤ 2`, as the sum of `m(ρ) / (s - ρ)` over the zeros `ρ`
in the disc of radius `2` about `2 + i Im s`, up to `O(ℒ(s))`. There are `O(ℒ(s))` such zeros,
and every one of them except the exceptional zero lies left of the curve that bounds the classical
zero-free region, so at distance at least of order `1 / ℒ(s)` from `s`.

## Main results

* `TauCeti.div_six_mul_log_le_norm_sub`: a point left of the curve `Re ρ = 1 - c / ℒ(ρ)` is at
  distance at least `c / (6 ℒ(s))` from every `s` with `Re s ≥ 1 - (c / 3) / ℒ(s)` and
  `|Im s| ≥ |Im ρ| - 2`.
* `TauCeti.exists_norm_logDeriv_entireLFunction_le_log_sq_add_of_forall_eq`: if every zero of
  `E_χ` in the region of width `c` is `β`, then on the region of width `c / 3`,
  `‖E_χ′/E_χ(s)‖ ≤ C ℒ(s) ^ 2 + m(β) / ‖s - β‖`, with `m(β)` the order of `E_χ` at `β`.
* `TauCeti.exists_entireLFunction_ne_zero_and_norm_logDeriv_le_log_sq`: the bound in the
  classical region, with at most one exceptional zero.

## References

* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*
  (2007), Theorem 11.3 and Lemma 12.1.
* H. Davenport, *Multiplicative Number Theory*, 2nd edition (1980), Chapters 14 and 16.
-/

public section

open Complex DirichletCharacter Metric

namespace TauCeti

/-- **Separation from the zero-free curve.** Let `q ≥ 1` and `c` real, and write
`ℒ(z) = log (q (|Im z| + 3))`. If `Re s ≥ 1 - (c / 3) / ℒ(s)`, and `ρ` lies left of the curve
`Re ρ = 1 - c / ℒ(ρ)` with `|Im ρ| ≤ |Im s| + 2`, then `‖s - ρ‖ ≥ c / (6 ℒ(s))`. -/
theorem div_six_mul_log_le_norm_sub {q c : ℝ} (hq : 1 ≤ q) {s ρ : ℂ}
    (hs : 1 - c / 3 / Real.log (q * (|s.im| + 3)) ≤ s.re)
    (hρ : ρ.re < 1 - c / Real.log (q * (|ρ.im| + 3))) (him : |ρ.im| ≤ |s.im| + 2) :
    c / (6 * Real.log (q * (|s.im| + 3))) ≤ ‖s - ρ‖ := by
  set L := Real.log (q * (|s.im| + 3))
  have hL : 0 < L := Real.log_pos (by nlinarith [abs_nonneg s.im])
  rcases le_or_gt c 0 with hc | hc
  · exact (div_nonpos_of_nonpos_of_nonneg hc (by positivity)).trans (norm_nonneg _)
  -- `ℒ(ρ) ≤ 2 ℒ(s)`, as `q (|Im ρ| + 3) ≤ 3 q (|Im s| + 3) ≤ (q (|Im s| + 3)) ^ 2`.
  have hLρ : Real.log (q * (|ρ.im| + 3)) ≤ 2 * L := calc
    Real.log (q * (|ρ.im| + 3)) ≤ Real.log ((q * (|s.im| + 3)) ^ 2) :=
      Real.log_le_log (by nlinarith [abs_nonneg ρ.im]) (by
        have hX : 3 ≤ q * (|s.im| + 3) := by nlinarith [abs_nonneg s.im]
        have h₁ := mul_le_mul_of_nonneg_left him (by linarith : (0 : ℝ) ≤ q)
        nlinarith [abs_nonneg s.im])
    _ = 2 * L := by rw [Real.log_pow]; push_cast; rfl
  have hLρ0 : 0 < Real.log (q * (|ρ.im| + 3)) := Real.log_pos (by nlinarith [abs_nonneg ρ.im])
  have hcρ : c / (2 * L) ≤ c / Real.log (q * (|ρ.im| + 3)) :=
    div_le_div_of_nonneg_left hc.le hLρ0 hLρ
  have hsplit : c / (2 * L) = c / 3 / L + c / (6 * L) := by
    field_simp
    ring
  have := re_le_norm (s - ρ)
  rw [sub_re] at this
  linarith

/-- **The logarithmic derivative off the zeros of a region.** Let `0 < c ≤ log 3`. There is a
constant `C` such that for every Dirichlet character `χ` modulo `q ≥ 1` and every `β ∈ ℂ` such
that every zero `ρ` of `E_χ` with `Re ρ ≥ 1 - c / log (q (|Im ρ| + 3))` is `β`: at every `s` with
`Re s ≥ 1 - (c / 3) / ℒ(s)` and `E_χ(s) ≠ 0`, where `ℒ(s) = log (q (|Im s| + 3))`,
`‖E_χ′/E_χ(s)‖ ≤ C ℒ(s) ^ 2 + m / ‖s - β‖`, with `m` the order of `E_χ` at `β`. -/
theorem exists_norm_logDeriv_entireLFunction_le_log_sq_add_of_forall_eq {c : ℝ} (hc : 0 < c)
    (hc3 : c ≤ Real.log 3) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℂ),
      (∀ ρ : ℂ, 1 - c / Real.log (q * (|ρ.im| + 3)) ≤ ρ.re → χ.entireLFunction ρ = 0 →
        ρ = β) →
      ∀ s : ℂ, 1 - c / 3 / Real.log (q * (|s.im| + 3)) ≤ s.re → χ.entireLFunction s ≠ 0 →
        ‖logDeriv χ.entireLFunction s‖ ≤ C * Real.log (q * (|s.im| + 3)) ^ 2 +
          analyticOrderNatAt χ.entireLFunction β / ‖s - β‖ := by
  obtain ⟨A, hA⟩ := entireLFunction_local_logDeriv (σ₀ := 2) (r := 3 / 2) (r' := 2)
    one_lt_two (by norm_num)
  obtain ⟨B, hB⟩ := exists_sum_divisor_entireLFunction_le 2 2
  set K : ℝ := 1 - (logDeriv riemannZeta 2).re
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨|A| / Real.log 3 + 6 * |B| / c + |K| / Real.log 3 ^ 2,
    fun q _ χ β hβ s hs hEs ↦ ?_⟩
  set L := Real.log (q * (|s.im| + 3))
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  have hL3 : Real.log 3 ≤ L := Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg s.im])
  have hL : 0 < L := hlog3.trans_le hL3
  have hn : (0 : ℝ) ≤ analyticOrderNatAt χ.entireLFunction β / ‖s - β‖ := by positivity
  have hC₁ : 0 ≤ |A| / Real.log 3 := by positivity
  have hC₂ : 0 ≤ 6 * |B| / c := by positivity
  have hC₃ : 0 ≤ |K| / Real.log 3 ^ 2 := by positivity
  rcases le_or_gt 2 s.re with hs2 | hs2
  · -- On `Re s ≥ 2` the Dirichlet series bounds `E_χ′/E_χ` by an absolute constant.
    have hK : K ≤ |K| / Real.log 3 ^ 2 * L ^ 2 := calc
      K ≤ |K| := le_abs_self K
      _ = |K| / Real.log 3 ^ 2 * Real.log 3 ^ 2 := by field_simp
      _ ≤ |K| / Real.log 3 ^ 2 * L ^ 2 := by gcongr
    have := χ.norm_logDeriv_entireLFunction_le_of_two_le_re hs2
    rw [add_mul, add_mul]
    nlinarith [mul_nonneg hC₁ (sq_nonneg L), mul_nonneg hC₂ (sq_nonneg L)]
  -- Otherwise expand `E_χ′/E_χ` over the zeros in the disc of radius `2` about `s₀ = 2 + i Im s`.
  set s₀ : ℂ := 2 + s.im * I
  have hs₀ : s₀.re = 2 := by simp [s₀]
  have hs₀im : s₀.im = s.im := by simp [s₀]
  have hcL : c / 3 / L ≤ 1 / 3 := by
    rw [div_le_iff₀ hL]
    linarith
  have hss₀ : ‖s - s₀‖ = 2 - s.re := by
    have heq : s - s₀ = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [s₀]
    rw [heq, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
  have hsr : ‖s - s₀‖ ≤ 3 / 2 := by
    rw [hss₀]
    linarith
  set D := MeromorphicOn.divisor χ.entireLFunction (closedBall s₀ 2)
  have hloc := hA χ hs₀ hsr hEs
  have hcount := hB χ hs₀
  rw [hs₀im] at hloc hcount
  set L₂ := Real.log (q * (|s.im| + 2))
  have hL₂0 : 0 ≤ L₂ := Real.log_nonneg (by nlinarith [abs_nonneg s.im])
  have hL₂L : L₂ ≤ L := Real.log_le_log (by nlinarith [abs_nonneg s.im]) (by nlinarith)
  -- Every zero in the disc other than `β` is at distance at least `c / (6 L)` from `s`.
  have hDnn : 0 ≤ D :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg fun z _ ↦ χ.analyticAt_entireLFunction z
  have hfin := D.finiteSupport (isCompact_closedBall s₀ 2)
  have hδ : 0 < c / (6 * L) := by positivity
  have hsep (ρ : ℂ) (hDρ : D ρ ≠ 0) (hρβ : ρ ≠ β) : c / (6 * L) ≤ ‖s - ρ‖ := by
    have hmem : ρ ∈ closedBall s₀ 2 := by
      by_contra h
      exact hDρ (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ h)
    have hfar : ρ.re < 1 - c / Real.log (q * (|ρ.im| + 3)) := by
      by_contra h
      exact hρβ (hβ ρ (not_lt.mp h)
        ((χ.analyticAt_entireLFunction ρ).apply_eq_zero_of_divisor_ne_zero hDρ))
    have hρim : |ρ.im| ≤ |s.im| + 2 := by
      have h₁ : |ρ.im - s.im| ≤ 2 := by
        have := abs_im_le_norm (ρ - s₀)
        rw [sub_im, hs₀im] at this
        exact this.trans (mem_closedBall_iff_norm.mp hmem)
      have h₂ := abs_sub_abs_le_abs_sub ρ.im s.im
      linarith
    exact div_six_mul_log_le_norm_sub hq hs hfar hρim
  -- The term at `β` is at most `m / ‖s - β‖`: it is `m / (s - β)` if `β` lies in the disc.
  have hβterm : ‖(D β : ℂ) / (s - β)‖ ≤
      (analyticOrderNatAt χ.entireLFunction β : ℝ) / ‖s - β‖ := by
    by_cases hmem : β ∈ closedBall s₀ 2
    · rw [MeromorphicOn.divisor_eq_analyticOrderNatAt
        (fun z _ ↦ (χ.analyticAt_entireLFunction z).meromorphicAt)
        (χ.analyticAt_entireLFunction β) hmem, norm_div]
      simp
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hmem]
      simpa using hn
  have hcast : ((∑ᶠ ρ, D ρ : ℤ) : ℝ) = ∑ᶠ ρ, (D ρ : ℝ) := by
    simpa using map_finsum (Int.castAddHom ℝ) hfin
  have hsum : ‖∑ᶠ ρ, (D ρ : ℂ) / (s - ρ)‖ ≤ 6 * L / c * ((∑ᶠ ρ, D ρ : ℤ) : ℝ) +
      (analyticOrderNatAt χ.entireLFunction β : ℝ) / ‖s - β‖ := by
    have h := norm_finsum_div_sub_sub_div_sub_le (fun ρ ↦ hDnn ρ) hfin hδ hsep
    have htri := norm_le_norm_sub_add (∑ᶠ ρ, (D ρ : ℂ) / (s - ρ)) ((D β : ℂ) / (s - β))
    have he : (∑ᶠ ρ, (D ρ : ℝ)) / (c / (6 * L)) = 6 * L / c * ((∑ᶠ ρ, D ρ : ℤ) : ℝ) := by
      rw [hcast]
      field_simp
    linarith
  -- Collect the three contributions.
  have h₁ : A * L₂ ≤ |A| / Real.log 3 * L ^ 2 := calc
    A * L₂ ≤ |A| * L := mul_le_mul (le_abs_self A) hL₂L hL₂0 (abs_nonneg A)
    _ = |A| / Real.log 3 * (Real.log 3 * L) := by field_simp
    _ ≤ |A| / Real.log 3 * (L * L) := by gcongr
    _ = |A| / Real.log 3 * L ^ 2 := by ring
  have h₂ : 6 * L / c * ((∑ᶠ ρ, D ρ : ℤ) : ℝ) ≤ 6 * |B| / c * L ^ 2 := calc
    6 * L / c * ((∑ᶠ ρ, D ρ : ℤ) : ℝ) ≤ 6 * L / c * (B * L₂) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ ≤ 6 * L / c * (|B| * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self B) hL₂L hL₂0 (abs_nonneg B))
        (by positivity)
    _ = 6 * |B| / c * L ^ 2 := by ring
  have htri := norm_le_norm_sub_add (logDeriv χ.entireLFunction s)
    (∑ᶠ ρ, (D ρ : ℂ) / (s - ρ))
  rw [add_mul, add_mul]
  nlinarith [mul_nonneg hC₃ (sq_nonneg L)]

/-- **The logarithmic derivative in the classical zero-free region.** There are absolute
constants `c₁ > 0` and `C₁` such that for every Dirichlet character `χ` modulo `q ≥ 1`, with
`ℒ(s) = log (q (|Im s| + 3))`, one of the following holds.
* Every `s` with `Re s ≥ 1 - c₁ / ℒ(s)` has `E_χ(s) ≠ 0` and `‖E_χ′/E_χ(s)‖ ≤ C₁ ℒ(s) ^ 2`.
* `χ` is real and nonprincipal, and has a real zero `β` such that every `s ≠ β` with
  `Re s ≥ 1 - c₁ / ℒ(s)` has `E_χ(s) ≠ 0` and `‖E_χ′/E_χ(s)‖ ≤ C₁ ℒ(s) ^ 2 + 1 / ‖s - β‖`. -/
theorem exists_entireLFunction_ne_zero_and_norm_logDeriv_le_log_sq :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (∀ s : ℂ, 1 - c₁ / Real.log (q * (|s.im| + 3)) ≤ s.re →
        χ.entireLFunction s ≠ 0 ∧
          ‖logDeriv χ.entireLFunction s‖ ≤ C₁ * Real.log (q * (|s.im| + 3)) ^ 2) ∨
      ∃ β : ℝ, χ ^ 2 = 1 ∧ χ ≠ 1 ∧ χ.entireLFunction β = 0 ∧
        ∀ s : ℂ, 1 - c₁ / Real.log (q * (|s.im| + 3)) ≤ s.re → s ≠ β →
          χ.entireLFunction s ≠ 0 ∧
            ‖logDeriv χ.entireLFunction s‖ ≤
              C₁ * Real.log (q * (|s.im| + 3)) ^ 2 + 1 / ‖s - β‖ := by
  obtain ⟨c₀, hc₀, hc₀3, hZ⟩ := LFunctions.dirichletLFunction_zeroFreeRegion
  obtain ⟨C, hC⟩ := exists_norm_logDeriv_entireLFunction_le_log_sq_add_of_forall_eq hc₀
    (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)])
  refine ⟨c₀ / 3, C, by positivity, fun q _ χ ↦ ?_⟩
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  have hreg (s : ℂ) (hs : 1 - c₀ / 3 / Real.log (q * (|s.im| + 3)) ≤ s.re) :
      1 - c₀ / Real.log (q * (|s.im| + 3)) ≤ s.re := by
    have hL : 0 < Real.log (q * (|s.im| + 3)) := Real.log_pos (by nlinarith [abs_nonneg s.im])
    have : c₀ / 3 / Real.log (q * (|s.im| + 3)) ≤ c₀ / Real.log (q * (|s.im| + 3)) := by
      gcongr
      linarith
    linarith
  have hpos {ρ : ℂ} (h : χ.entireLFunction ρ = 0) : 0 < meromorphicOrderAt χ.LFunction ρ :=
    χ.meromorphicOrderAt_LFunction_pos_iff.2 (χ.entireLFunction_eq_zero_iff.1 h)
  by_cases hex : ∃ ρ : ℂ, 1 - c₀ / Real.log (q * (|ρ.im| + 3)) ≤ ρ.re ∧ χ.entireLFunction ρ = 0
  · obtain ⟨ρ, hρre, hρ⟩ := hex
    obtain ⟨him, hsq, hχ, hord⟩ := (hZ q χ).1 ρ hρre (hpos hρ)
    have hρβ : ρ = (ρ.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have huniq (ρ' : ℂ) (h' : 1 - c₀ / Real.log (q * (|ρ'.im| + 3)) ≤ ρ'.re)
        (hE : χ.entireLFunction ρ' = 0) : ρ' = ρ :=
      (hZ q χ).2 ρ' ρ h' hρre (hpos hE) (hpos hρ)
    have hn : analyticOrderNatAt χ.entireLFunction ρ = 1 := by
      rw [analyticOrderNatAt_entireLFunction]
      exact (χ.meromorphicOrderAt_LFunction_eq_natCast_iff one_ne_zero).1 (by simpa using hord)
    refine .inr ⟨ρ.re, hsq, hχ, by rwa [← hρβ], fun s hs hsβ ↦ ?_⟩
    have hEs : χ.entireLFunction s ≠ 0 := fun h ↦ hsβ ((huniq s (hreg s hs) h).trans hρβ)
    refine ⟨hEs, ?_⟩
    have h := hC q χ ρ huniq s hs hEs
    rw [hn, Nat.cast_one] at h
    rwa [← hρβ]
  · push Not at hex
    refine .inl fun s hs ↦ ?_
    have hEs : χ.entireLFunction s ≠ 0 := hex s (hreg s hs)
    refine ⟨hEs, ?_⟩
    simpa using hC q χ s (fun ρ h hE ↦ absurd hE (hex ρ h)) s hs hEs

end TauCeti
