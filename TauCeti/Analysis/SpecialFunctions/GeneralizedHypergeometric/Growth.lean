/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Shift
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Growth of the regularized `ₚF_p` on the complex plane

`Complex.norm_regularizedGeneralizedHypergeometric_le` bounds the regularized `ₚF_p` by a
polynomial in `‖w‖` times `exp (max w.re 0)`. Unlike a bound in terms of `exp ‖w‖`, this permits
integration of `ₚF_p(zt)` against a Laplace kernel `exp (-t)` whenever `Re z < 1`.

Starting from `₀F₀ = exp`, Euler's integral (DLMF 16.5.2) preserves the bound when adding a pair
`x, y` with `0 < Re x < Re y`, since its argument runs along the segment from `0` to `w`.
The two shifts of the regularized function remove these restrictions. In particular, to increase
`Re y - Re x` even for a single pair, combine the shifts so the two new pairs are `x, y + 1`
and `x + 1, y + 2`.
-/

public section

namespace Complex

/-- The induction invariant for the parameters of `ₚF_p`, with a natural polynomial degree. -/
private def HasHGrowth (a b : Multiset ℂ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ w : ℂ, ‖regularizedGeneralizedHypergeometric a b w‖ ≤
    C * (1 + ‖w‖) ^ k * Real.exp (max w.re 0)

/-- Each shift combines two bounds with at most one extra power of `1 + ‖w‖`. -/
private theorem HasHGrowth.of_shift {a b a₁ b₁ a₂ b₂ : Multiset ℂ}
    (h₁ : HasHGrowth a₁ b₁) (h₂ : HasHGrowth a₂ b₂) (c d : ℂ)
    (h : ∀ w, regularizedGeneralizedHypergeometric a b w =
      c * regularizedGeneralizedHypergeometric a₁ b₁ w +
        w * d * regularizedGeneralizedHypergeometric a₂ b₂ w) :
    HasHGrowth a b := by
  obtain ⟨C, m, hC, h₁⟩ := h₁
  obtain ⟨D, n, hD, h₂⟩ := h₂
  refine ⟨‖c‖ * C + ‖d‖ * D, max m (n + 1), by positivity, fun w => ?_⟩
  rw [h w]
  have hw : 1 ≤ 1 + ‖w‖ := le_add_of_nonneg_right (norm_nonneg w)
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, add_mul]
  apply add_le_add
  · calc
      _ ≤ ‖c‖ * (C * (1 + ‖w‖) ^ m * Real.exp (max w.re 0)) := by gcongr; exact h₁ w
      _ = ‖c‖ * C * (1 + ‖w‖) ^ m * Real.exp (max w.re 0) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc
      _ ≤ (1 + ‖w‖) * ‖d‖ * (D * (1 + ‖w‖) ^ n * Real.exp (max w.re 0)) := by
        gcongr
        · exact le_add_of_nonneg_left zero_le_one
        · exact h₂ w
      _ = ‖d‖ * D * (1 + ‖w‖) ^ (n + 1) * Real.exp (max w.re 0) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Adding an Euler pair preserves the degree of the bound. -/
private theorem HasHGrowth.eulerIntegral {a b : Multiset ℂ} (hg : HasHGrowth a b)
    (hab : a.card ≤ b.card) {x y : ℂ} (hx : 0 < x.re) (hy : x.re < y.re) :
    HasHGrowth (x ::ₘ a) (y ::ₘ b) := by
  obtain ⟨C, k, hC, hg⟩ := hg
  let B (t : ℝ) := (t : ℂ) ^ (x - 1) * (1 - (t : ℂ)) ^ (y - x - 1)
  have hB : IntervalIntegrable B MeasureTheory.volume 0 1 :=
    betaIntegral_convergent hx (by simpa using hy)
  have hI : 0 ≤ ∫ t in (0 : ℝ)..1, ‖B t‖ :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => norm_nonneg _
  refine ⟨‖(Gamma x * Gamma (y - x))⁻¹‖ * (∫ t in (0 : ℝ)..1, ‖B t‖) * C, k,
    by positivity, fun w => ?_⟩
  have h := Nat.lt_succ_of_le hab
  rw [regularizedGeneralizedHypergeometric_eq_eulerIntegral h.le hx hy (by simp [h.ne]), norm_mul]
  let M := C * (1 + ‖w‖) ^ k * Real.exp (max w.re 0)
  calc
    _ ≤ ‖(Gamma x * Gamma (y - x))⁻¹‖ * ∫ t in (0 : ℝ)..1, ‖B t‖ * M := by
      refine mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun t ht => ?_) (hB.norm.mul_const M)) (norm_nonneg _)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((hg _).trans ?_) (norm_nonneg _)
      have hn : ‖w * t‖ ≤ ‖w‖ := by
        rw [norm_mul, Complex.norm_of_nonneg ht.1.le]
        exact mul_le_of_le_one_right (norm_nonneg _) ht.2
      have hr : (w * t).re ≤ max w.re 0 := by
        simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1.le).trans
          (mul_le_of_le_one_right (le_max_right _ _) ht.2)
      dsimp only [M]
      gcongr C * (1 + ?_) ^ k * Real.exp ?_
      exact max_le hr (le_max_right _ _)
    _ = _ := by rw [intervalIntegral.integral_mul_const]; unfold M; ring

/-- Remove the real-part restrictions on a new pair. First shift `x` until its real part
is positive, then shift the gap `Re y - Re x` until Euler's integral applies. -/
private theorem hasHGrowth_cons_cons {q : ℕ}
    (ih : ∀ a b : Multiset ℂ, a.card = q → b.card = q → HasHGrowth a b)
    {a b : Multiset ℂ} (ha : a.card = q) (hb : b.card = q) {x y : ℂ} :
    HasHGrowth (x ::ₘ a) (y ::ₘ b) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-x.re)
  induction m generalizing a b x y with
  | succ m ihm =>
    have hx : -(x + 1).re < m := by push_cast at hm; simp only [add_re, one_re]; linarith
    have h₁ := ihm ha hb (y := y) hx
    have h₂ := ihm (a := a.map (· + 1)) (b := b.map (· + 1)) (y := y + 1)
      (by simp [ha]) (by simp [hb]) hx
    refine HasHGrowth.of_shift h₁ h₂ 1 (-a.prod) fun w => ?_
    rw [regularizedGeneralizedHypergeometric_shift_top (by simp [ha, hb]) (by simp [ha, hb])]
    ring
  | zero =>
    simp only [Nat.cast_zero, neg_lt_zero] at hm
    obtain ⟨n, hn⟩ := exists_nat_gt (x.re - y.re)
    induction n generalizing a b x y with
    | zero =>
      exact (ih a b ha hb).eulerIntegral (ha.trans hb.symm).le hm (by simpa using hn)
    | succ n ihn =>
      push_cast at hn
      have h₁ := ihn ha hb hm (y := y + 1) (by simp only [add_re, one_re]; linarith)
      have h₂ := ihn (a := a.map (· + 1)) (b := b.map (· + 1)) (x := x + 1) (y := y + 1 + 1)
        (by simp [ha]) (by simp [hb]) (by simp; linarith) (by simp only [add_re, one_re]; linarith)
      -- Eliminate the term with pair `x + 1, y + 1`, which would not improve the gap.
      refine HasHGrowth.of_shift h₁ h₂ y (x * a.prod) fun w => ?_
      have h : a.card ≤ b.card + 1 := by simp [ha, hb]
      have hz : a.card = b.card + 1 → 1 - w ∈ slitPlane := by simp [ha, hb]
      rw [regularizedGeneralizedHypergeometric_shift_bottom h hz]
      linear_combination -x * regularizedGeneralizedHypergeometric_shift_top
        (a₀ := x) (b₀ := y + 1) h hz

/-- For equal numbers of upper and lower parameters, the regularized `ₚF_p` is bounded
on the whole complex plane by a polynomial factor times `exp (max (Re w) 0)`.
There are no restrictions on the parameters. -/
theorem norm_regularizedGeneralizedHypergeometric_le {a b : Multiset ℂ} (h : a.card = b.card) :
    ∃ C K : ℝ, ∀ w : ℂ, ‖regularizedGeneralizedHypergeometric a b w‖ ≤
      C * (1 + ‖w‖) ^ K * Real.exp (max w.re 0) := by
  suffices ∀ q : ℕ, ∀ a b : Multiset ℂ, a.card = q → b.card = q → HasHGrowth a b by
    obtain ⟨C, k, _, hk⟩ := this _ a b h rfl
    exact ⟨C, k, by simpa only [Real.rpow_natCast] using hk⟩
  intro q
  induction q with
  | zero =>
    intro a b ha hb
    rw [Multiset.card_eq_zero.mp ha, Multiset.card_eq_zero.mp hb]
    refine ⟨1, 0, zero_le_one, fun w => ?_⟩
    rw [regularizedGeneralizedHypergeometric_of_card_ne (by simp)]
    simp [regularizedHGFun_zero_zero, norm_exp]
  | succ q ih =>
    intro a b ha hb
    obtain ⟨x, a, rfl, ha'⟩ := Multiset.card_eq_succ_iff.mp ha
    obtain ⟨y, b, rfl, hb'⟩ := Multiset.card_eq_succ_iff.mp hb
    exact hasHGrowth_cons_cons ih ha' hb'

end Complex
