/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Stability
import TauCeti.Analysis.Fourier.BooleanCube.TwoPoint
import TauCeti.Analysis.SpecialFunctions.Pow.PowSign
import TauCeti.Basic.Real.ConjExponents

/-!
# Hypercontractivity on the Boolean cube

This file proves the Bonami–Beckner hypercontractive inequality for the noise operator on the
Boolean cube `ι → ZMod 2`, together with its standard consequences: moment bounds for functions
of bounded Walsh degree, small-set noise sensitivity, and the level-`k` Fourier weight inequalities.

## Main results

* `TauCeti.expect_mul_noise_le_cubeNorm_mul_cubeNorm`: the two-function hypercontractive
  inequality `𝔼 x, f x * noise ρ g x ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g` for `0 ≤ r`,
  `0 ≤ s`, `|ρ| ≤ 1`, and `ρ ^ 2 ≤ r * s`.
* `TauCeti.cubeNorm_noise_le`: **Bonami–Beckner hypercontractivity** on the Boolean cube:
  for `p ≤ q` with `1 < q` and `ρ ^ 2 * (q - 1) ≤ p - 1`, `cubeNorm q (noise ρ f) ≤ cubeNorm p f`.
* `TauCeti.cubeNorm_le_of_degree_le`: for `2 ≤ q` and a function `f` of Walsh degree at most `k`,
  `cubeNorm q f ≤ (q - 1) ^ ((k : ℝ) / 2) * cubeNorm 2 f`.
* `TauCeti.cubeNorm_two_le_of_degree_le`: for `0 < p ≤ 2` and a function `f` of Walsh degree at
  most `k`, `cubeNorm 2 f ≤ Real.exp ((2 / p - 1) * k) * cubeNorm p f`.
* `TauCeti.noiseStability_le_rpow`: **small-set noise sensitivity**: for `0 ≤ ρ ≤ 1` and
  `∀ x, |f x| ≤ 1` (in particular for functions taking values in `{-1, 0, 1}` or `{0, 1}`),
  `noiseStability ρ f ≤ (𝔼 x, |f x|) ^ (2 / (1 + ρ))`.
* `TauCeti.sum_filter_card_le_sq_walshCoeff_le`: **level-`k` inequality**: for `∀ x, |f x| ≤ 1`
  and `(k : ℝ) ≤ 2 * Real.log (𝔼 x, |f x|)⁻¹`, the Fourier weight on sets of size at most `k` is
  at most `(2 * Real.exp 1 / k * Real.log (𝔼 x, |f x|)⁻¹) ^ k * (𝔼 x, |f x|) ^ 2`.

## Implementation notes

The proof of `cubeNorm_noise_le` proceeds via the two-function form on `Fin n → ZMod 2` by
induction on `n`, conditioning on the first coordinate (`TauCeti.expect_mul_noise_finSucc` and
`TauCeti.cubeNorm_finSucc`) and invoking the two-function Bonami two-point inequality
(`TauCeti.mul_add_mul_mul_le_twoPointNorm_mul_twoPointNorm`), then transporting to an arbitrary
finite index type `ι` via `Fintype.equivFin ι` (`TauCeti.noise_comp_equiv` and
`TauCeti.cubeNorm_comp_equiv`). Duality with the extremal dual function
`x ↦ |noise ρ f x| ^ (q - 1) * Real.sign (noise ρ f x)` (via `Real.abs_rpow_sub_one_mul_sign_mul`
and `Real.abs_abs_rpow_mul_sign`) recovers `cubeNorm_noise_le` directly for all `p ≤ q`, `1 < q`,
and `ρ ^ 2 * (q - 1) ≤ p - 1`, without splitting the sign of `ρ` or `p = 1`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Chapters 9 and 10: Theorems 9.21, 9.22, Section 9.4 (Two-Function
  Hypercontractivity Induction), Section 9.5 (Small-Set Expansion and Level-k Inequalities),
  Section 10.1 (Hypercontractivity and Two-Function Hypercontractivity, Proposition 10.4).
* R. de Wolf, *A Brief Introduction to Fourier Analysis on the Boolean Cube*, Theory of Computing
  Library, Graduate Surveys 1 (2008), Theorem 4.1 and Corollary 4.2.
* A. Bonami, *Étude des coefficients de Fourier des fonctions de `L^p(G)`*, Annales de
  l'Institut Fourier 20 (1970).
-/

public section

open Filter Finset Real Topology
open scoped BigOperators

namespace TauCeti

/-! ### Two-function hypercontractivity -/

-- proof-specific: Fin n induction step for expect_mul_noise_le_cubeNorm_mul_cubeNorm
/-- Two-function hypercontractivity on `Fin n → ZMod 2` for `0 ≤ r`, `0 ≤ s`, `|ρ| ≤ 1`,
and `ρ ^ 2 ≤ r * s`. -/
private lemma expect_mul_noise_le_fin {r s ρ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hρ₁ : |ρ| ≤ 1)
    (hρ : ρ ^ 2 ≤ r * s) : ∀ (n : ℕ) (f g : (Fin n → ZMod 2) → ℝ),
    𝔼 x, f x * noise ρ g x ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g
  | 0, f, g => by
    have hr0 : 0 < 1 + r := by linarith
    have hs0 : 0 < 1 + s := by linarith
    simp only [noise_of_isEmpty, cubeNorm_def, Fintype.expect_eq_sum_div_card,
      Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, div_one,
      rpow_rpow_inv (abs_nonneg _) hr0.ne', rpow_rpow_inv (abs_nonneg _) hs0.ne']
    exact (le_abs_self _).trans_eq (abs_mul _ _)
  | n + 1, f, g => by
    have h1 : 0 ≤ (1 + ρ) / 2 := by linarith [(abs_le.1 hρ₁).1]
    have h2 : 0 ≤ (1 - ρ) / 2 := by linarith [(abs_le.1 hρ₁).2]
    set f₀ : (Fin n → ZMod 2) → ℝ := fun y ↦ f (Fin.cons 0 y)
    set f₁ : (Fin n → ZMod 2) → ℝ := fun y ↦ f (Fin.cons 1 y)
    set g₀ : (Fin n → ZMod 2) → ℝ := fun y ↦ g (Fin.cons 0 y)
    set g₁ : (Fin n → ZMod 2) → ℝ := fun y ↦ g (Fin.cons 1 y)
    have ih00 := expect_mul_noise_le_fin hr hs hρ₁ hρ n f₀ g₀
    have ih01 := expect_mul_noise_le_fin hr hs hρ₁ hρ n f₀ g₁
    have ih10 := expect_mul_noise_le_fin hr hs hρ₁ hρ n f₁ g₀
    have ih11 := expect_mul_noise_le_fin hr hs hρ₁ hρ n f₁ g₁
    have hnorm (p : ℝ) (F : (Fin (n + 1) → ZMod 2) → ℝ) :
        twoPointNorm p
          ((cubeNorm p (fun y ↦ F (Fin.cons 0 y)) + cubeNorm p (fun y ↦ F (Fin.cons 1 y))) / 2)
          ((cubeNorm p (fun y ↦ F (Fin.cons 0 y)) - cubeNorm p (fun y ↦ F (Fin.cons 1 y))) / 2) =
          cubeNorm p F := by
      rw [twoPointNorm_add_div_two_sub_div_two, abs_of_nonneg (cubeNorm_nonneg _ _),
        abs_of_nonneg (cubeNorm_nonneg _ _), ← cubeNorm_finSucc]
    set u₀ := cubeNorm (1 + r) f₀
    set u₁ := cubeNorm (1 + r) f₁
    set v₀ := cubeNorm (1 + s) g₀
    set v₁ := cubeNorm (1 + s) g₁
    have hquad : ((1 + ρ) / 2 * (u₀ * v₀) + (1 - ρ) / 2 * (u₀ * v₁) +
        (1 - ρ) / 2 * (u₁ * v₀) + (1 + ρ) / 2 * (u₁ * v₁)) / 2 =
        (u₀ + u₁) / 2 * ((v₀ + v₁) / 2) + ρ * ((u₀ - u₁) / 2) * ((v₀ - v₁) / 2) := by ring
    calc 𝔼 x, f x * noise ρ g x
        ≤ ((1 + ρ) / 2 * (u₀ * v₀) + (1 - ρ) / 2 * (u₀ * v₁) +
            (1 - ρ) / 2 * (u₁ * v₀) + (1 + ρ) / 2 * (u₁ * v₁)) / 2 := by
          rw [expect_mul_noise_finSucc]
          gcongr
      _ ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g := by
          rw [hquad, ← hnorm (1 + r) f, ← hnorm (1 + s) g]
          exact mul_add_mul_mul_le_twoPointNorm_mul_twoPointNorm hr hs hρ₁ hρ _ _ _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The two-function hypercontractive inequality** on the Boolean cube. For `0 ≤ r`, `0 ≤ s`,
`|ρ| ≤ 1`, and `ρ ^ 2 ≤ r * s`,
`𝔼 x, f x * noise ρ g x ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g`. -/
theorem expect_mul_noise_le_cubeNorm_mul_cubeNorm {r s ρ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hρ₁ : |ρ| ≤ 1) (hρ : ρ ^ 2 ≤ r * s) (f g : (ι → ZMod 2) → ℝ) :
    𝔼 x, f x * noise ρ g x ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eC : (ι → ZMod 2) ≃ (Fin (Fintype.card ι) → ZMod 2) := e.arrowCongr (Equiv.refl (ZMod 2))
  let f' : (Fin (Fintype.card ι) → ZMod 2) → ℝ := fun y ↦ f (y ∘ e)
  let g' : (Fin (Fintype.card ι) → ZMod 2) → ℝ := fun y ↦ g (y ∘ e)
  have hL : 𝔼 x, f x * noise ρ g x = 𝔼 y, f' y * noise ρ g' y :=
    Fintype.expect_equiv eC _ _ fun x ↦ by
      have hx : eC x = x ∘ e.symm := funext fun _ ↦ by simp [eC, Equiv.arrowCongr_apply]
      have hcomp : (x ∘ e.symm) ∘ e = x := funext fun i ↦ by simp
      simp only [f', g', hx, hcomp, noise_comp_equiv]
  rw [hL, ← cubeNorm_comp_equiv (1 + r) e f, ← cubeNorm_comp_equiv (1 + s) e g]
  exact expect_mul_noise_le_fin hr hs hρ₁ hρ (Fintype.card ι) f' g'

/-! ### Bonami–Beckner hypercontractivity -/

/-- **Bonami–Beckner hypercontractivity** on the Boolean cube. For `p ≤ q` with `1 < q` and
`ρ ^ 2 * (q - 1) ≤ p - 1` (which forces `1 ≤ p` and `|ρ| ≤ 1`), the noise operator `noise ρ` is a
contraction from `L^p` to `L^q`: `cubeNorm q (noise ρ f) ≤ cubeNorm p f`. -/
theorem cubeNorm_noise_le {p q ρ : ℝ} (hpq : p ≤ q) (hq : 1 < q)
    (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) (f : (ι → ZMod 2) → ℝ) :
    cubeNorm q (noise ρ f) ≤ cubeNorm p f := by
  have hp : 1 ≤ p := one_le_of_sq_mul_le hq.le hρ
  have hρ₁ : |ρ| ≤ 1 := abs_le_one_of_sq_mul_le hpq hq hρ
  set L := cubeNorm q (noise ρ f)
  have hL0 : 0 ≤ L := cubeNorm_nonneg q (noise ρ f)
  rcases hL0.eq_or_lt with hL | hL
  · rw [← hL]
    exact cubeNorm_nonneg p f
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  set q' := Real.conjExponent q
  have hqq' : q.HolderConjugate q' := Real.HolderConjugate.conjExponent hq
  set h : (ι → ZMod 2) → ℝ := fun x ↦ |noise ρ f x| ^ (q - 1) * Real.sign (noise ρ f x)
  have hLq : L ^ q = 𝔼 x, |noise ρ f x| ^ q := cubeNorm_rpow q _
  have hinner : 𝔼 x, h x * noise ρ f x = L ^ (q - 1) * L := by
    simp_rw [h, abs_rpow_sub_one_mul_sign_mul hqq'.ne_zero]
    rw [← hLq, ← rpow_add_one hL.ne', sub_add_cancel]
  have hnorm : cubeNorm q' h = L ^ (q - 1) := by
    rw [cubeNorm_def]
    simp_rw [h, abs_abs_rpow_mul_sign hqq'.sub_one_ne_zero, ← rpow_mul (abs_nonneg _),
      hqq'.sub_one_mul_conj]
    rw [← hLq, ← rpow_mul hL.le, ← div_eq_mul_inv, hqq'.div_conj_eq_sub_one]
  have hr : 0 ≤ q' - 1 := sub_nonneg.2 hqq'.symm.lt.le
  have hρrs : ρ ^ 2 ≤ (q' - 1) * (p - 1) := by
    rw [Real.conjExponent_sub_one hq, le_inv_mul_iff₀' hq1]
    exact hρ
  have key : L ^ (q - 1) * L ≤ L ^ (q - 1) * cubeNorm p f := by
    rw [← hinner, ← hnorm]
    simpa only [add_sub_cancel] using
      expect_mul_noise_le_cubeNorm_mul_cubeNorm hr (sub_nonneg.2 hp) hρ₁ hρrs h f
  exact le_of_mul_le_mul_left key (rpow_pos_of_pos hL _)

/-! ### Moments of functions of bounded degree -/

/-- **Moment comparison for bounded-degree functions (`q ≥ 2`).** If every Walsh coefficient of `f`
on sets of size greater than `k` vanishes, then `cubeNorm q f ≤ (q - 1) ^ (k / 2) * cubeNorm 2 f`
for every `q ≥ 2`. -/
theorem cubeNorm_le_of_degree_le {q : ℝ} (hq : 2 ≤ q) (k : ℕ)
    {f : (ι → ZMod 2) → ℝ} (hf : ∀ S : Finset ι, k < #S → walshCoeff f S = 0) :
    cubeNorm q f ≤ (q - 1) ^ ((k : ℝ) / 2) * cubeNorm 2 f := by
  have hq1 : 1 ≤ q - 1 := by linarith
  have hq1pos : 0 < q - 1 := by linarith
  set r := √(q - 1)
  have hrpos : 0 < r := sqrt_pos.2 hq1pos
  have hr_sq : r ^ 2 = q - 1 := sq_sqrt hq1pos.le
  set g : (ι → ZMod 2) → ℝ := noise r f
  have hnoise : noise r⁻¹ g = f := by
    rw [noise_noise, inv_mul_cancel₀ hrpos.ne', noise_one_left]
  have hstep : cubeNorm q f ≤ cubeNorm 2 g := by
    rw [← hnoise]
    refine cubeNorm_noise_le hq (by linarith) ?_ g
    rw [inv_pow, hr_sq, inv_mul_cancel₀ hq1pos.ne']
    norm_num
  have hsq : cubeNorm 2 g ^ 2 ≤ ((q - 1) ^ ((k : ℝ) / 2) * cubeNorm 2 f) ^ 2 := by
    have hpow : ((q - 1) ^ ((k : ℝ) / 2)) ^ 2 = (q - 1) ^ k := by
      rw [← rpow_mul_natCast hq1pos.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, rpow_natCast]
    rw [mul_pow, hpow, cubeNorm_two_sq, cubeNorm_two_sq, expect_sq_eq_sum_sq_walshCoeff,
      expect_sq_eq_sum_sq_walshCoeff, mul_sum]
    refine sum_le_sum fun S _ ↦ ?_
    rw [walshCoeff_noise, mul_pow, pow_right_comm r #S 2, hr_sq]
    by_cases hS : #S ≤ k
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 hS) (sq_nonneg _)
    · rw [hf S (by omega)]
      simp
  exact hstep.trans
    (le_of_sq_le_sq hsq (mul_nonneg (rpow_nonneg hq1pos.le _) (cubeNorm_nonneg _ _)))

-- proof-specific: finite-q interpolation step for the limit in cubeNorm_two_le_of_degree_le
/-- Interpolation step for `cubeNorm_two_le_of_degree_le`: for `0 < p ≤ 2 < q` and `f` of degree
at most `k`, `cubeNorm 2 f ≤ (q - 1) ^ ((2 - p) * q * k / (2 * (q - 2) * p)) * cubeNorm p f`. -/
private lemma cubeNorm_two_le_rpow_mul {p q : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hq : 2 < q) (k : ℕ) {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ S : Finset ι, k < #S → walshCoeff f S = 0) :
    cubeNorm 2 f ≤ (q - 1) ^ ((2 - p) * q * k / (2 * (q - 2) * p)) * cubeNorm p f := by
  rcases (cubeNorm_nonneg 2 f).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (rpow_nonneg (by linarith) _) (cubeNorm_nonneg _ _)
  set θ := (q - 2) / (q - p)
  set η := (2 - p) / (q - p)
  have hqp : 0 < q - p := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith) hqp
  have hη0 : 0 ≤ η := div_nonneg (sub_nonneg.mpr hp₂) hqp.le
  have h1θ : 1 - θ = η := by simp only [θ, η]; field_simp [hqp.ne']; ring
  have hsum2 : θ * p + η * q = 2 := by simp only [θ, η]; field_simp [hqp.ne']; ring
  have hH : cubeNorm 2 f ^ 2 ≤ cubeNorm p f ^ (θ * p) * cubeNorm q f ^ (η * q) := by
    have hlyap := cubeNorm_rpow_le_rpow_mul_rpow hp.le (by linarith : 0 ≤ q) hθ0.le
      (by linarith [h1θ, hη0] : θ ≤ 1) f
    rw [h1θ, hsum2, rpow_two] at hlyap
    exact hlyap
  have hdeg := cubeNorm_le_of_degree_le hq.le k hf
  have hexp : (2 - p) * q * (k : ℝ) / (2 * (q - 2) * p) * (θ * p) = η * q * (k : ℝ) / 2 := by
    simp only [θ, η]
    have hq2 : q - 2 ≠ 0 := by linarith
    field_simp [hqp.ne', hq2, hp.ne']
  have hstep : cubeNorm 2 f ^ (θ * p) * cubeNorm 2 f ^ (η * q) ≤
      ((q - 1) ^ ((2 - p) * q * (k : ℝ) / (2 * (q - 2) * p)) * cubeNorm p f) ^ (θ * p) *
        cubeNorm 2 f ^ (η * q) := by
    rw [← rpow_add hpos, hsum2, rpow_two,
      mul_rpow (rpow_nonneg (by linarith) _) (cubeNorm_nonneg _ _),
      ← rpow_mul (by linarith), hexp]
    have h1 : cubeNorm q f ^ (η * q) ≤
        (q - 1) ^ (η * q * (k : ℝ) / 2) * cubeNorm 2 f ^ (η * q) := by
      calc cubeNorm q f ^ (η * q)
          ≤ ((q - 1) ^ ((k : ℝ) / 2) * cubeNorm 2 f) ^ (η * q) :=
            rpow_le_rpow (cubeNorm_nonneg _ _) hdeg (by positivity)
        _ = (q - 1) ^ (η * q * (k : ℝ) / 2) * cubeNorm 2 f ^ (η * q) := by
            rw [mul_rpow (rpow_nonneg (by linarith) _) hpos.le, ← rpow_mul (by linarith),
              mul_comm ((k : ℝ) / 2), mul_div_assoc]
    exact (hH.trans (mul_le_mul_of_nonneg_left h1 (rpow_nonneg (cubeNorm_nonneg _ _) _))).trans_eq
      (by ring)
  exact (rpow_le_rpow_iff hpos.le (mul_nonneg (rpow_nonneg (by linarith) _) (cubeNorm_nonneg _ _))
    (mul_pos hθ0 hp)).1 (le_of_mul_le_mul_right hstep (rpow_pos_of_pos hpos _))

/-- **Reverse moment comparison for bounded-degree functions (`0 < p ≤ 2`).** If every Walsh
coefficient of `f` on sets of size greater than `k` vanishes, then
`cubeNorm 2 f ≤ Real.exp ((2 / p - 1) * k) * cubeNorm p f`. In particular, for `p = 1`,
`cubeNorm 2 f ≤ Real.exp k * cubeNorm 1 f`. -/
theorem cubeNorm_two_le_of_degree_le {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (k : ℕ)
    {f : (ι → ZMod 2) → ℝ} (hf : ∀ S : Finset ι, k < #S → walshCoeff f S = 0) :
    cubeNorm 2 f ≤ Real.exp ((2 / p - 1) * k) * cubeNorm p f := by
  have htend : Tendsto (fun ε : ℝ ↦ Real.exp ((2 - p) * (2 + ε) * k / (2 * p)) * cubeNorm p f)
      (𝓝[>] 0) (𝓝 (Real.exp ((2 / p - 1) * k) * cubeNorm p f)) := by
    have heq : (2 - p) * (2 + 0) * (k : ℝ) / (2 * p) = (2 / p - 1) * k := by
      field_simp [hp₀.ne']
      ring
    rw [← heq]
    refine Continuous.tendsto ?_ 0 |>.mono_left nhdsWithin_le_nhds
    fun_prop
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : (0 : ℝ) < ε := hε
  have hqsub : 2 + ε - 1 = 1 + ε := by ring
  have hbase : cubeNorm 2 f ≤
      (1 + ε) ^ ((2 - p) * (2 + ε) * k / (2 * ε * p)) * cubeNorm p f := by
    simpa only [hqsub, add_sub_cancel_left] using
      cubeNorm_two_le_rpow_mul hp₀ hp₂ (lt_add_of_pos_right 2 hεpos) k hf
  have h1ε : (1 + ε) ^ ((2 - p) * (2 + ε) * (k : ℝ) / (2 * ε * p)) ≤
      Real.exp ((2 - p) * (2 + ε) * k / (2 * p)) := by
    have hexp_eq : ε * ((2 - p) * (2 + ε) * (k : ℝ) / (2 * ε * p)) =
        (2 - p) * (2 + ε) * k / (2 * p) := by field_simp [hεpos.ne', hp₀.ne']
    have hnonneg : 0 ≤ (2 - p) * (2 + ε) * (k : ℝ) / (2 * ε * p) := by
      have : 0 ≤ 2 - p := sub_nonneg.mpr hp₂
      positivity
    calc (1 + ε) ^ ((2 - p) * (2 + ε) * (k : ℝ) / (2 * ε * p))
        ≤ Real.exp ε ^ ((2 - p) * (2 + ε) * (k : ℝ) / (2 * ε * p)) :=
          rpow_le_rpow (by linarith) (by linarith [add_one_le_exp ε]) hnonneg
      _ = Real.exp ((2 - p) * (2 + ε) * k / (2 * p)) := by rw [← exp_mul, hexp_eq]
  exact hbase.trans (mul_le_mul_of_nonneg_right h1ε (cubeNorm_nonneg _ _))

/-! ### Small-set noise sensitivity and level-`k` inequalities -/

/-- **Small sets are noise sensitive.** For `0 ≤ ρ ≤ 1` and a function `f` with `|f x| ≤ 1`
everywhere (in particular, with values in `{-1, 0, 1}` or `{0, 1}`),
`noiseStability ρ f ≤ (𝔼 x, |f x|) ^ (2 / (1 + ρ))`. -/
theorem noiseStability_le_rpow {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    noiseStability ρ f ≤ (𝔼 x, |f x|) ^ (2 / (1 + ρ)) := by
  have h1ρ : 1 ≤ 1 + ρ := by linarith
  have hhc : cubeNorm 2 (noise √ρ f) ≤ cubeNorm (1 + ρ) f :=
    cubeNorm_noise_le (by linarith) one_lt_two (by rw [sq_sqrt hρ₀]; linarith) f
  have hpow : cubeNorm (1 + ρ) f ^ 2 = (𝔼 x, |f x| ^ (1 + ρ)) ^ (2 / (1 + ρ)) := by
    rw [cubeNorm_def, ← rpow_mul_natCast (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _)]
    congr 1
    push_cast
    ring
  calc noiseStability ρ f = cubeNorm 2 (noise √ρ f) ^ 2 :=
        noiseStability_eq_cubeNorm_sq (sq_sqrt hρ₀) f
    _ ≤ cubeNorm (1 + ρ) f ^ 2 :=
        pow_le_pow_left₀ (cubeNorm_nonneg _ _) hhc 2
    _ = (𝔼 x, |f x| ^ (1 + ρ)) ^ (2 / (1 + ρ)) := hpow
    _ ≤ (𝔼 x, |f x|) ^ (2 / (1 + ρ)) := by
        refine rpow_le_rpow (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _)
          (expect_le_expect fun x _ ↦ ?_) (by positivity)
        exact rpow_le_self_of_le_one (abs_nonneg (f x)) (hf x) h1ρ

/-- **Level-`k` inequality.** For `f` with `|f x| ≤ 1` everywhere (in particular, with values in
`{0, 1}` or `{-1, 0, 1}`) and `(k : ℝ) ≤ 2 * Real.log (𝔼 x, |f x|)⁻¹`, the Fourier weight on sets
of size at most `k` is at most
`(2 * Real.exp 1 / k * Real.log (𝔼 x, |f x|)⁻¹) ^ k * (𝔼 x, |f x|) ^ 2`. -/
theorem sum_filter_card_le_sq_walshCoeff_le {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (k : ℕ) (hkα : (k : ℝ) ≤ 2 * Real.log (𝔼 x, |f x|)⁻¹) :
    ∑ S with #S ≤ k, walshCoeff f S ^ 2 ≤
      (2 * Real.exp 1 / k * Real.log (𝔼 x, |f x|)⁻¹) ^ k * (𝔼 x, |f x|) ^ 2 := by
  set α := 𝔼 x, |f x|
  have hα0 : 0 ≤ α := expect_nonneg fun _ _ ↦ abs_nonneg _
  have hα1 : α ≤ 1 := (expect_le_expect fun x _ ↦ hf x).trans_eq (by simp [expect_const])
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hfilter : ({S : Finset ι | #S ≤ 0} : Finset (Finset ι)) = {∅} := by
      ext S
      simp
    rw [hfilter, sum_singleton, walshCoeff_empty, pow_zero, one_mul]
    exact sq_le_sq.2 (by rw [abs_of_nonneg hα0]; exact Finset.abs_expect_le univ f)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hlogpos : 0 < Real.log α⁻¹ := by linarith
  have hαpos : 0 < α := by
    rcases hα0.eq_or_lt with h | h
    · simp [← h] at hlogpos
    · exact h
  set ρ := (k : ℝ) / (2 * Real.log α⁻¹)
  have hρpos : 0 < ρ := div_pos hkpos (by linarith)
  have hρle : ρ ≤ 1 := (div_le_one (by linarith)).2 hkα
  have hstab : ρ ^ k * ∑ S with #S ≤ k, walshCoeff f S ^ 2 ≤ noiseStability ρ f := by
    rw [mul_sum, noiseStability_eq_sum]
    refine (sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hρpos.le hρle (mem_filter.1 hS).2) (sq_nonneg _)).trans
      (sum_le_univ_sum_of_nonneg fun S ↦ mul_nonneg (pow_nonneg hρpos.le _) (sq_nonneg _))
  have hrpow : α ^ (2 / (1 + ρ)) ≤ Real.exp k * α ^ 2 := by
    have hexp_le : 2 - 2 * ρ ≤ 2 / (1 + ρ) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg ρ]
    have hρlog : 2 * ρ * Real.log α⁻¹ = k := by
      simp only [ρ]
      rw [mul_right_comm, mul_div_cancel₀ _ (by positivity)]
    refine (rpow_le_rpow_of_exponent_ge hαpos hα1 hexp_le).trans_eq ?_
    rw [rpow_def_of_pos hαpos, sub_eq_neg_add, mul_add, exp_add]
    congr 1
    · rw [mul_neg, ← neg_mul, ← log_inv, mul_comm, hρlog]
    · rw [← rpow_def_of_pos hαpos, rpow_two]
  have hdiv : ∑ S with #S ≤ k, walshCoeff f S ^ 2 ≤ (ρ⁻¹) ^ k * (Real.exp k * α ^ 2) := by
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos hρpos k)]
    exact hstab.trans ((noiseStability_le_rpow hρpos.le hρle hf).trans hrpow)
  refine hdiv.trans_eq ?_
  rw [← mul_assoc, ← Real.exp_one_pow k, ← mul_pow]
  congr 2
  simp only [ρ]
  field_simp

end TauCeti
