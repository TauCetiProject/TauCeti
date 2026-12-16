/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.Periodic.Extension
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.DivSinPi

/-!
# Wielandt's theorem and the limit characterization of `Γ`

Two characterizations of the Gamma function by its functional equation `F(z + 1) = z F(z)`.

* **Wielandt's theorem.** A function `F` holomorphic on `Re z > 0` with `F(z + 1) = z F(z)` there
  and bounded on the strip `1 ≤ Re z < 2` is `F(1) Γ` on `Re z > 0`.
* **The limit characterization.** A function `f` with `f(1) = 1`, `f(x + 1) = x f(x)` for
  `x > 0` and `f(x + n)/(n^x f(n)) → 1` as `n → ∞` at a point `x > 0` has `f(x) = Γ(x)`.

For Wielandt's theorem we follow Remmert's proof. The quotient `w = F/Γ − F(1)` is holomorphic
and `1`-periodic on `Re z > 0`, so it extends to an entire `1`-periodic function `W`
(`Complex.exists_differentiable_periodic_eq`), which vanishes at the integers. The function
`H(z) = W(z) W(−z) / sin(πz)` is entire (its singularities at the integers are removable, with
value `0`, by `Complex.differentiable_mul_div_sin_pi_mul`), and on the strip `0 < Re z ≤ 1` it
equals `v(z) v(2 − z) / (π (1 − z))` for `v = F − F(1) Γ`, by the reflection formula. It changes
sign under `z ↦ z + 1` and the hypothesis bounds it on that strip, so it is bounded, hence
constant by Liouville's theorem, with value `H(1) = 0`. So `W(z) W(−z) = 0` everywhere, `W = 0`
by the identity theorem, and `F = F(1) Γ`.

The limit characterization follows from the functional equation, which gives
`f(x + n) = x (x + 1) ⋯ (x + n − 1) f(x)` and `f(n) = (n − 1)!`, and Euler's limit formula
`Real.GammaSeq_tendsto_Gamma`.

## Main results

* `Complex.eq_mul_Gamma_of_isBounded`: Wielandt's theorem.
* `Real.eq_Gamma_of_tendsto_ratio`: the limit characterization.

## References

* R. Remmert, *Classical Topics in Complex Function Theory*, Graduate Texts in Mathematics 172,
  Springer, 1998, Ch. 2, §2.4, pp. 43–44.
* R. Beals and R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press, 2010,
  Thm. 2.4.1, p. 28.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Thm. 1.9.4, p. 36.
-/

public section

open Filter Topology Set
open scoped Real

namespace Complex

/-- The vanishing step of Wielandt's theorem: an entire `1`-periodic function `W` that vanishes
at the integers, with `W(z) W(-z) / sin(πz)` bounded on `{0 < Re z ≤ 1, |Im z| ≥ 1}`, is `0`. -/
private theorem eq_zero_of_norm_mul_div_sin_le {W : ℂ → ℂ} (hWd : Differentiable ℂ W)
    (hWp : Function.Periodic W 1) (hWint : ∀ k : ℤ, W k = 0) {B : ℝ}
    (hB : ∀ z : ℂ, 0 < z.re → z.re ≤ 1 → 1 ≤ |z.im| → ‖W z * W (-z) / sin (π * z)‖ ≤ B)
    (u : ℂ) : W u = 0 := by
  set H : ℂ → ℂ := fun z => W z * W (-z) / sin (π * z)
  have hHd : Differentiable ℂ H := differentiable_mul_div_sin_pi_mul hWd
    (hWd.comp differentiable_neg) hWint fun k => by simpa using hWint (-k)
  -- `H` changes sign under `z ↦ z + 1`, so `‖H‖` is `1`-periodic
  have hneg : ∀ z, H (z + 1) = -H z := fun z => by
    have hW : W (-(z + 1)) = W (-z) := (hWp _).symm.trans (congrArg W (by ring))
    simp only [H, hWp z, hW, mul_add, mul_one, sin_add_pi, div_neg]
  have hper : Function.Periodic (fun z => ‖H z‖) 1 := fun z => by
    simp only [hneg, norm_neg]
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    ).exists_bound_of_continuousOn hHd.continuous.continuousOn
  have hall : ∀ z : ℂ, ‖H z‖ ≤ max C B := fun z => by
    rw [← hper.sub_int_mul_eq (⌈z.re⌉ - 1)]
    have h₁ := Int.ceil_lt_add_one z.re
    have h₂ := Int.le_ceil z.re
    set z' := z - ((⌈z.re⌉ - 1 : ℤ) : ℂ) * 1
    have hre : z'.re = z.re - ⌈z.re⌉ + 1 := by
      simp only [z', mul_one, Int.cast_sub, Int.cast_one, sub_re, intCast_re, one_re]
      ring
    rcases le_or_gt |z'.im| 1 with h | h
    · exact (hC z' (mem_reProdIm.2 ⟨⟨by rw [hre]; linarith, by rw [hre]; linarith⟩,
        abs_le.1 h⟩)).trans (le_max_left _ _)
    · exact (hB z' (by rw [hre]; linarith) (by rw [hre]; linarith) h.le).trans
        (le_max_right _ _)
  -- Liouville: `H = H 1 = 0`
  have hH0 : ∀ z, H z = 0 := fun z =>
    (hHd.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2
      ⟨_, by rintro _ ⟨u, rfl⟩; exact hall u⟩) z 1).trans
      (by simp [H])
  have hmul : ∀ z, W z * W (-z) = 0 := fun z => by
    by_cases hs : sin (π * z) = 0
    · obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ℂ) = z := not_not.1 fun hz => sin_pi_mul_ne_zero hz hs
      rw [hWint, zero_mul]
    · exact (div_eq_zero_iff.1 (hH0 z)).resolve_right hs
  -- the identity theorem: `W` or `W ∘ Neg.neg` vanishes identically
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := univ)
    (fun z _ => hWd.analyticAt z) (fun z _ => (hWd.comp differentiable_neg).analyticAt z)
    (fun z _ => hmul z) isPreconnected_univ with h | h
  · exact h u (mem_univ u)
  · simpa using h (-u) (mem_univ _)

/-- For `W = v / Γ` on `Re z > 0` and `W` `1`-periodic, `W(z) W(-z) / sin(πz)` equals
`v(z) v(2 - z) / (π (1 - z))` on the strip `0 < Re z < 2`, by the reflection formula (at `z = 1`
both sides are `0` by the convention for division by `0`). -/
private theorem mul_div_sin_eq {W v : ℂ → ℂ} (hWp : Function.Periodic W 1)
    (hWv : ∀ z : ℂ, 0 < z.re → W z = v z / Gamma z) {z : ℂ} (hz : 0 < z.re) (hz₂ : z.re < 2) :
    W z * W (-z) / sin (π * z) = v z * v (2 - z) / (π * (1 - z)) := by
  rcases eq_or_ne z 1 with rfl | hz1
  · simp
  have h1z : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  have hs : sin (π * z) ≠ 0 := fun h => by
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ℂ) = z := not_not.1 fun hz' => sin_pi_mul_ne_zero hz' h
    simp only [intCast_re] at hz hz₂
    have h0 : 0 < n := by exact_mod_cast hz
    have h1 : n < 2 := by exact_mod_cast hz₂
    exact hz1 (by rw [show n = 1 by omega]; simp)
  have hrefl := Gamma_mul_Gamma_one_sub z
  have hΓ : Gamma z * Gamma (1 - z) ≠ 0 := by
    rw [hrefl]
    exact div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hs
  have hΓ₁ := left_ne_zero_of_mul hΓ
  have hΓ₂ := right_ne_zero_of_mul hΓ
  have hW2 : W (-z) = W (2 - z) := by rw [show 2 - z = -z + 1 + 1 by ring, hWp, hWp]
  have hΓ2 : Gamma (2 - z) = (1 - z) * Gamma (1 - z) := by
    rw [← Gamma_add_one _ h1z]
    congr 1
    ring
  -- the reflection formula, solved for `sin (π z)`
  have hsin : sin (π * z) = π / (Gamma z * Gamma (1 - z)) := by
    rw [hrefl, div_div_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero)]
  rw [hW2, hWv z hz, hWv (2 - z) (by simp only [sub_re, re_ofNat]; linarith), hΓ2, hsin]
  field_simp

/-- The bound in Wielandt's theorem: for `F` as there and `W = F / Γ - F(1)` on `Re z > 0`,
`W(z) W(-z) / sin(πz)` is bounded on `{0 < Re z ≤ 1, |Im z| ≥ 1}`. -/
private theorem exists_norm_mul_div_sin_le {F W : ℂ → ℂ}
    (hb : Bornology.IsBounded (F '' {z | 1 ≤ z.re ∧ z.re < 2})) (hWp : Function.Periodic W 1)
    (hWeq : ∀ z : ℂ, 0 < z.re → W z = F z * (Gamma z)⁻¹ - F 1) :
    ∃ B : ℝ, ∀ z : ℂ, 0 < z.re → z.re ≤ 1 → 1 ≤ |z.im| → ‖W z * W (-z) / sin (π * z)‖ ≤ B := by
  set v : ℂ → ℂ := fun z => F z - F 1 * Gamma z
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have hvS : ∀ z : ℂ, 1 ≤ z.re → z.re < 2 → ‖v z‖ ≤ M + ‖F 1‖ := fun z h₁ h₂ => by
    have hΓ := norm_Gamma_le_one_of_re_mem_Icc ⟨h₁, h₂.le⟩
    calc ‖v z‖ ≤ ‖F z‖ + ‖F 1‖ * ‖Gamma z‖ := (norm_sub_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ M + ‖F 1‖ * 1 := by gcongr; exact hM _ ⟨z, ⟨h₁, h₂⟩, rfl⟩
      _ = M + ‖F 1‖ := by ring
  have hWv : ∀ z : ℂ, 0 < z.re → W z = v z / Gamma z := fun z hz => by
    rw [hWeq z hz]
    simp only [v]
    field_simp [Gamma_ne_zero_of_re_pos hz]
  refine ⟨(M + ‖F 1‖) * (M + ‖F 1‖), fun z hz hz₁ him => ?_⟩
  have h1 : ‖v z‖ ≤ M + ‖F 1‖ := by
    rcases hz₁.lt_or_eq with h | h
    · have hv := hvS (z + 1) (by simp only [add_re, one_re]; linarith)
        (by simp only [add_re, one_re]; linarith)
      have hz0 : z ≠ 0 := fun h => by simp [h] at hz
      -- the periodicity of `W = v / Γ` gives `v(z + 1) = z v(z)`
      have hrec : v (z + 1) = z * v z := by
        have h := hWp z
        rw [hWv z hz, hWv (z + 1) (by simp only [add_re, one_re]; linarith),
          Gamma_add_one z hz0, div_eq_div_iff (mul_ne_zero hz0 (Gamma_ne_zero_of_re_pos hz))
            (Gamma_ne_zero_of_re_pos hz)] at h
        exact mul_right_cancel₀ (Gamma_ne_zero_of_re_pos hz) (by rw [h]; ring)
      rw [hrec, norm_mul] at hv
      exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (him.trans (abs_im_le_norm z))) hv
    · exact hvS z h.ge (by linarith)
  have h2 : ‖v (2 - z)‖ ≤ M + ‖F 1‖ := hvS _ (by simp only [sub_re, re_ofNat]; linarith)
    (by simp only [sub_re, re_ofNat]; linarith)
  have h3 : 1 ≤ ‖(π : ℂ) * (1 - z)‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have : 1 ≤ ‖1 - z‖ := him.trans (by simpa using abs_im_le_norm (1 - z))
    nlinarith [Real.two_le_pi]
  rw [mul_div_sin_eq hWp hWv hz (by linarith), norm_div, norm_mul]
  exact (div_le_self (by positivity) h3).trans (mul_le_mul h1 h2 (norm_nonneg _)
    ((norm_nonneg _).trans h1))

/-- **Wielandt's theorem.** A function `F` holomorphic on `Re z > 0`, with `F(z + 1) = z F(z)`
there and bounded on the strip `1 ≤ Re z < 2`, is `F(1) Γ(z)` on `Re z > 0`. -/
theorem eq_mul_Gamma_of_isBounded {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | 0 < z.re})
    (hrec : ∀ z : ℂ, 0 < z.re → F (z + 1) = z * F z)
    (hb : Bornology.IsBounded (F '' {z | 1 ≤ z.re ∧ z.re < 2})) {z : ℂ} (hz : 0 < z.re) :
    F z = F 1 * Gamma z := by
  -- the periodic quotient `w = F / Γ - F 1` and its entire extension `W`
  obtain ⟨W, hWd, hWp, hWeq⟩ := exists_differentiable_periodic_eq
    (w := fun z => F z * (Gamma z)⁻¹ - F 1)
    ((hF.mul differentiable_one_div_Gamma.differentiableOn).sub_const _) fun z hz => by
      have hz0 : z ≠ 0 := fun h => by simp [h] at hz
      rw [hrec z hz, Gamma_add_one z hz0]
      field_simp
  have hWint : ∀ k : ℤ, W k = 0 := fun k => by
    have h := (hWp.int_mul (k - 1)) 1
    rw [show (1 : ℂ) + ((k - 1 : ℤ) : ℂ) * 1 = k by push_cast; ring] at h
    rw [h, hWeq 1 (by simp)]
    simp
  obtain ⟨B, hB⟩ := exists_norm_mul_div_sin_le hb hWp hWeq
  have h := hWeq z hz
  rw [eq_zero_of_norm_mul_div_sin_le hWd hWp hWint hB, eq_comm, sub_eq_zero,
    mul_inv_eq_iff_eq_mul₀ (Gamma_ne_zero_of_re_pos hz)] at h
  exact h

end Complex

namespace Real

open scoped Nat

/-- **The limit characterization of `Γ`.** If `f(1) = 1`, `f(y + 1) = y f(y)` for every `y > 0`,
and `f(x + n) / (n^x f(n)) → 1` as `n → ∞` at a point `x > 0`, then `f(x) = Γ(x)`. -/
theorem eq_Gamma_of_tendsto_ratio {f : ℝ → ℝ} (h₁ : f 1 = 1)
    (hrec : ∀ y : ℝ, 0 < y → f (y + 1) = y * f y) {x : ℝ}
    (hlim : Tendsto (fun n : ℕ => f (x + n) / ((n : ℝ) ^ x * f n)) atTop (𝓝 1)) (hx : 0 < x) :
    f x = Gamma x := by
  have hshift : ∀ n : ℕ, f (x + n) = f x * ∏ k ∈ Finset.range n, (x + k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, hrec _ (by positivity), ih, Finset.prod_range_succ]
      ring
  have hfact : ∀ n : ℕ, f (n + 1) = n ! := by
    intro n
    induction n with
    | zero => simpa using h₁
    | succ n ih =>
      rw [Nat.cast_succ, hrec _ (by positivity), ih, Nat.factorial_succ]
      push_cast
      ring
  -- `f(x + n + 1) / ((n + 1)^x f(n + 1)) * GammaSeq x (n + 1) / ((n + 1) / (n + 1 + x)) = f x`
  have key := (((tendsto_add_atTop_iff_nat 1).2 hlim).mul
    ((tendsto_add_atTop_iff_nat 1).2 (GammaSeq_tendsto_Gamma x))).div
    ((tendsto_add_atTop_iff_nat 1).2 (tendsto_natCast_div_add_atTop x)) one_ne_zero
  rw [one_mul, div_one] at key
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) key
  have hP : ∏ k ∈ Finset.range (n + 1), (x + k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => by positivity
  have hpow : ((n + 1 : ℕ) : ℝ) ^ x ≠ 0 := by positivity
  have hfac : (n ! : ℝ) ≠ 0 := by positivity
  simp only [GammaSeq, Pi.div_apply]
  rw [hshift (n + 1), Finset.prod_range_succ _ (n + 1), Nat.cast_succ n, hfact n,
    Nat.factorial_succ]
  push_cast at hpow ⊢
  field_simp
  ring

end Real
