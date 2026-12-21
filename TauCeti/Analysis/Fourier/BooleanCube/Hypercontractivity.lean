/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Basic
public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Stability
import TauCeti.Algebra.BigOperators.Expect
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Fourier.BooleanCube.TwoPoint
import TauCeti.Data.ZMod.Two

/-!
# The hypercontractive inequality on the Boolean cube

For `p ≤ q` with `1 < q` and a real `ρ` with `ρ ^ 2 * (q - 1) ≤ p - 1`, which forces `1 ≤ p`
and `|ρ| ≤ 1`, the noise operator `noise ρ` does not increase norms from `L^p` to `L^q` of the
cube: `cubeNorm q (noise ρ f) ≤ cubeNorm p f` for every real function `f` on `ι → ZMod 2`. As
`q` may exceed `p`, this is much stronger than the contraction of every `L^p` norm by
`noise ρ`: smoothing by the noise operator makes a function's large values rarer. Together with
Hölder's inequality it gives the two-function form
`𝔼 x, f x * noise ρ g x ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g` for `r, s ≥ 0` with
`r * s ≤ 1` and `ρ ^ 2 ≤ r * s`.

The inequality bounds the moments of functions of bounded degree, shows that small sets are
noise sensitive, and through these yields the level inequalities and the theorems of Kahn, Kalai
and Linial and of Friedgut on coordinates of large influence.

## Main results

* `TauCeti.cubeNorm_noise_le`: **the hypercontractive inequality**
  `cubeNorm q (noise ρ f) ≤ cubeNorm p f`.
* `TauCeti.expect_mul_noise_le_cubeNorm_mul_cubeNorm`: its two-function form.
* `TauCeti.cubeNorm_le_of_degree_le`, `TauCeti.cubeNorm_two_le_of_degree_le`: the moments of a
  function of degree at most `k` (O'Donnell, Theorems 9.21 and 9.22).
* `TauCeti.noiseStability_le_rpow`: small sets are noise sensitive (de Wolf, Corollary 4.2).
* `TauCeti.sum_pow_mul_sq_walshCoeff_le_influence_rpow`: for sign-valued functions and
  `0 ≤ ρ ≤ 1`, the damped Fourier weight above `i` is at most `influence i f ^ (2 / (1 + ρ))`.
* `TauCeti.sum_filter_card_le_sq_walshCoeff_le`: the level-`k` inequality (O'Donnell, §9.5).

## Implementation notes

The proof is by induction on the number of coordinates, the case of one coordinate being
Bonami's two-point inequality `TauCeti.twoPointNorm_mul_le`. Split the cube at a coordinate `i`
into the two faces `x i = 0` and `x i = 1`, and let `U` and `V` be the noise operator on the
remaining coordinates applied to the restrictions of `f` to these faces. At a point `y` of the
smaller cube, the values of `noise ρ f` on the two faces above `y` are `a + ρ d` and `a - ρ d`
with `a = (U y + V y) / 2` and `d = (U y - V y) / 2`, so the two-point inequality bounds their
mean `q`-th power by `((|U y| ^ p + |V y| ^ p) / 2) ^ (q / p)`. Minkowski's inequality in
`L^(q / p)` of the smaller cube, applied to the two functions `|U| ^ p` and `|V| ^ p`, followed by
the inequality on the smaller cube, bounds the mean of this over `y` by `(cubeNorm p f) ^ q`.
The sign of `ρ` plays no role, as the two-point inequality only involves `ρ ^ 2`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Corollaries 9.12 and 9.25, Sections 9.5 and 10.1, Theorems 9.21 and
  9.22, the Level-k Inequalities, the Hypercontractivity Theorem and the Two-Function
  Hypercontractivity Theorem.
* R. de Wolf, *A Brief Introduction to Fourier Analysis on the Boolean Cube*, Theory of
  Computing Library Graduate Surveys 1 (2008), Theorem 4.1 and Corollary 4.2.
* A. Bonami, *Étude des coefficients de Fourier des fonctions de `L^p(G)`*, Annales de
  l'Institut Fourier 20 (1970).
-/

public section

open Finset Real
open Filter Topology
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Splitting the cube at a coordinate -/

/-- The restriction of `f` to the face `{x | x i = b}` of the cube, as a function on the cube of
the remaining coordinates. -/
private noncomputable def cubeSlice (i : ι) (f : (ι → ZMod 2) → ℝ) (b : ZMod 2) :
    ({j // j ≠ i} → ZMod 2) → ℝ :=
  fun y ↦ f ((Equiv.funSplitAt i (ZMod 2)).symm (b, y))

/-- The noise kernel is the product of its factor at the coordinate `i` and the noise kernel of
the remaining coordinates. -/
private lemma noiseKernel_eq_mul_noiseKernel_subtype_ne (ρ : ℝ) (i : ι) (x y : ι → ZMod 2) :
    noiseKernel ρ x y = (1 + ρ * (-1) ^ (x i + y i).val) / 2 *
      noiseKernel ρ (fun j : {j // j ≠ i} ↦ x j) (fun j ↦ y j) := by
  rw [noiseKernel_def, noiseKernel_def, Fintype.prod_eq_mul_prod_subtype_ne _ i]

/-- Above a point `y` of the cube of the coordinates other than `i`, the noise operator is a
combination of the noise operator of the smaller cube applied to the two slices of `f`. -/
private lemma noise_funSplitAt_symm (ρ : ℝ) (i : ι) (f : (ι → ZMod 2) → ℝ) (b : ZMod 2)
    (y : {j // j ≠ i} → ZMod 2) :
    noise ρ f ((Equiv.funSplitAt i (ZMod 2)).symm (b, y)) =
      ∑ c : ZMod 2, (1 + ρ * (-1) ^ (b + c).val) / 2 * noise ρ (cubeSlice i f c) y := by
  simp_rw [noise_def, mul_sum]
  rw [← (Equiv.funSplitAt i (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun z _ ↦ ?_
  have hy (c : ZMod 2) (z : {j // j ≠ i} → ZMod 2) :
      (fun j : {j // j ≠ i} ↦ (Equiv.funSplitAt i (ZMod 2)).symm (c, z) j) = z := by
    funext j
    simp [j.property]
  rw [noiseKernel_eq_mul_noiseKernel_subtype_ne ρ i, hy, hy, cubeSlice]
  simp only [Equiv.funSplitAt_symm_apply, dite_true]
  ring

/-! ### The induction step -/

/-- The step of one coordinate: above each point `y` of the cube of the other coordinates, the
two-point inequality bounds the mean `q`-th power of `noise ρ f` over the coordinate `i` by a
power of the mean `p`-th power of the two values of the noise operator of the smaller cube
applied to the slices of `f`. -/
private lemma expect_abs_noise_funSplitAt_symm_rpow_le {p q ρ : ℝ} (hpq : p ≤ q) (hq : 1 < q)
    (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) (i : ι) (f : (ι → ZMod 2) → ℝ)
    (y : {j // j ≠ i} → ZMod 2) :
    𝔼 b : ZMod 2, |noise ρ f ((Equiv.funSplitAt i (ZMod 2)).symm (b, y))| ^ q ≤
      ((|noise ρ (cubeSlice i f 0) y| ^ p + |noise ρ (cubeSlice i f 1) y| ^ p) / 2) ^ (q / p) := by
  have hq0 : 0 < q := by linarith
  set U := noise ρ (cubeSlice i f 0) y
  set V := noise ρ (cubeSlice i f 1) y
  have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
  have h0 : noise ρ f ((Equiv.funSplitAt i (ZMod 2)).symm (0, y)) =
      (U + V) / 2 + ρ * ((U - V) / 2) := by
    rw [noise_funSplitAt_symm, ZMod.sum_univ_two]
    simp only [zero_add, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, U, V]
    ring
  have h1 : noise ρ f ((Equiv.funSplitAt i (ZMod 2)).symm (1, y)) =
      (U + V) / 2 - ρ * ((U - V) / 2) := by
    rw [noise_funSplitAt_symm, ZMod.sum_univ_two, h11]
    simp only [add_zero, ZMod.val_one, pow_zero, pow_one, U, V]
    ring
  have hG : 0 ≤ (|U| ^ p + |V| ^ p) / 2 := by positivity
  -- The mean `q`-th power over the coordinate `i` is the `q`-th power of a two-point norm.
  have hE : 𝔼 b : ZMod 2, |noise ρ f ((Equiv.funSplitAt i (ZMod 2)).symm (b, y))| ^ q =
      twoPointNorm q ((U + V) / 2) (ρ * ((U - V) / 2)) ^ q := by
    rw [twoPointNorm_def, rpow_inv_rpow (by positivity) hq0.ne', Fintype.expect_eq_sum_div_card,
      ZMod.sum_univ_two, h0, h1, ZMod.card, Nat.cast_ofNat]
  have hp' : twoPointNorm p ((U + V) / 2) ((U - V) / 2) = ((|U| ^ p + |V| ^ p) / 2) ^ p⁻¹ := by
    have hU : (U + V) / 2 + (U - V) / 2 = U := by ring
    have hV : (U + V) / 2 - (U - V) / 2 = V := by ring
    rw [twoPointNorm_def, hU, hV]
  rw [hE]
  calc twoPointNorm q ((U + V) / 2) (ρ * ((U - V) / 2)) ^ q
      ≤ twoPointNorm p ((U + V) / 2) ((U - V) / 2) ^ q :=
        rpow_le_rpow (twoPointNorm_nonneg _ _ _) (twoPointNorm_mul_le hpq hq hρ _ _) hq0.le
    _ = ((|U| ^ p + |V| ^ p) / 2) ^ (q / p) := by
        rw [hp', ← rpow_mul hG, inv_mul_eq_div]

/-- The step over the remaining coordinates: Minkowski's inequality in `L^(q / p)` of the
cube of the coordinates other than `i`, followed by the hypercontractive inequality there, bounds
the `L^(q / p)` norm of the mean of `|U| ^ p` and `|V| ^ p` by the mean of `|f| ^ p`, where `U`
and `V` are the noise operator of the smaller cube applied to the slices of `f`. -/
private lemma cubeNorm_div_abs_noise_cubeSlice_rpow_le {p q ρ : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (i : ι) (ih : ∀ g : ({j // j ≠ i} → ZMod 2) → ℝ, cubeNorm q (noise ρ g) ≤ cubeNorm p g)
    (f : (ι → ZMod 2) → ℝ) :
    cubeNorm (q / p) (fun y ↦
        (|noise ρ (cubeSlice i f 0) y| ^ p + |noise ρ (cubeSlice i f 1) y| ^ p) / 2) ≤
      𝔼 x, |f x| ^ p := by
  set U := noise ρ (cubeSlice i f 0)
  set V := noise ρ (cubeSlice i f 1)
  have hG : (fun y ↦ (|U y| ^ p + |V y| ^ p) / 2) =
      (1 / 2 : ℝ) • ((fun y ↦ |U y| ^ p) + fun y ↦ |V y| ^ p) := by
    funext y
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hih (b : ZMod 2) := rpow_le_rpow (cubeNorm_nonneg _ _) (ih (cubeSlice i f b)) hp.le
  calc cubeNorm (q / p) (fun y ↦ (|U y| ^ p + |V y| ^ p) / 2)
      ≤ |1 / 2| * (cubeNorm (q / p) (fun y ↦ |U y| ^ p) +
          cubeNorm (q / p) (fun y ↦ |V y| ^ p)) := by
        rw [hG, cubeNorm_smul (div_pos (hp.trans_le hpq) hp).ne']
        exact mul_le_mul_of_nonneg_left (cubeNorm_add_le ((one_le_div hp).2 hpq) _ _)
          (abs_nonneg _)
    _ = (cubeNorm q U ^ p + cubeNorm q V ^ p) / 2 := by
        rw [cubeNorm_abs_rpow, cubeNorm_abs_rpow, mul_div_cancel₀ q hp.ne',
          abs_of_pos one_half_pos]
        ring
    _ ≤ (cubeNorm p (cubeSlice i f 0) ^ p + cubeNorm p (cubeSlice i f 1) ^ p) / 2 := by
        linarith [hih 0, hih 1]
    _ = 𝔼 x, |f x| ^ p := by
        simp_rw [cubeNorm_rpow,
          expect_eq_expect_expect_funSplitAt i (fun x ↦ |f x| ^ p),
          Fintype.expect_eq_sum_div_card (ι := ZMod 2), ZMod.sum_univ_two, ZMod.card,
          Nat.cast_ofNat, ← expect_div, expect_add_distrib, cubeSlice]

/-- The induction step: if the hypercontractive inequality holds on the cube of the coordinates
other than `i`, it holds on the whole cube. -/
private lemma cubeNorm_noise_le_of_subtype_ne {p q ρ : ℝ} (hpq : p ≤ q) (hq : 1 < q)
    (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) (i : ι)
    (ih : ∀ g : ({j // j ≠ i} → ZMod 2) → ℝ, cubeNorm q (noise ρ g) ≤ cubeNorm p g)
    (f : (ι → ZMod 2) → ℝ) : cubeNorm q (noise ρ f) ≤ cubeNorm p f := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by nlinarith [sq_nonneg ρ]
  -- The mean of `|U| ^ p` and `|V| ^ p` for the two slices, a function on the smaller cube.
  set G : ({j // j ≠ i} → ZMod 2) → ℝ := fun y ↦
    (|noise ρ (cubeSlice i f 0) y| ^ p + |noise ρ (cubeSlice i f 1) y| ^ p) / 2
  have hGnn (y) : 0 ≤ G y := by positivity
  -- Above each point of the smaller cube, apply the two-point inequality.
  have h₁ : 𝔼 x, |noise ρ f x| ^ q ≤ cubeNorm (q / p) G ^ (q / p) := by
    rw [cubeNorm_rpow, expect_eq_expect_expect_funSplitAt i]
    refine expect_le_expect fun y _ ↦ ?_
    rw [abs_of_nonneg (hGnn y)]
    exact expect_abs_noise_funSplitAt_symm_rpow_le hpq hq hρ i f y
  have hA : 0 ≤ 𝔼 x, |noise ρ f x| ^ q := expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _
  calc cubeNorm q (noise ρ f) = (𝔼 x, |noise ρ f x| ^ q) ^ q⁻¹ := cubeNorm_def _ _
    _ ≤ (cubeNorm (q / p) G ^ (q / p)) ^ q⁻¹ := rpow_le_rpow hA h₁ (inv_nonneg.2 hq0.le)
    _ = cubeNorm (q / p) G ^ p⁻¹ := by
        rw [← rpow_mul (cubeNorm_nonneg _ _)]
        congr 1
        field_simp
    _ ≤ (𝔼 x, |f x| ^ p) ^ p⁻¹ := rpow_le_rpow (cubeNorm_nonneg _ _)
        (cubeNorm_div_abs_noise_cubeSlice_rpow_le hp0 hpq i ih f) (inv_nonneg.2 hp0.le)
    _ = cubeNorm p f := (cubeNorm_def _ _).symm

/-! ### The hypercontractive inequality -/

/-- **The hypercontractive inequality** on the Boolean cube, due to Bonami. For `p ≤ q` with
`1 < q` and a real `ρ` with `ρ ^ 2 * (q - 1) ≤ p - 1` (which forces `1 ≤ p`), the noise operator
does not increase norms from `L^p` to `L^q`: `cubeNorm q (noise ρ f) ≤ cubeNorm p f`. -/
theorem cubeNorm_noise_le {p q ρ : ℝ} (hpq : p ≤ q) (hq : 1 < q)
    (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) (f : (ι → ZMod 2) → ℝ) :
    cubeNorm q (noise ρ f) ≤ cubeNorm p f := by
  have hp0 : 0 < p := by nlinarith [sq_nonneg ρ]
  induction h : Fintype.card ι generalizing ι with
  | zero =>
    -- The cube of dimension `0` is a single point, where every norm is the absolute value.
    have := Fintype.card_eq_zero_iff.1 h
    have hpt (s : ℝ) (hs : s ≠ 0) : cubeNorm s f = |f 0| := by
      rw [cubeNorm_def, Fintype.expect_eq_sum_div_card, Fintype.sum_subsingleton _ 0,
        Fintype.card_unique, Nat.cast_one, div_one, rpow_rpow_inv (abs_nonneg _) hs]
    rw [noise_of_isEmpty, hpt q (by linarith), hpt p hp0.ne']
  | succ n ih =>
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    refine cubeNorm_noise_le_of_subtype_ne hpq hq hρ i (fun g ↦ ih g ?_) f
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, h, Nat.add_sub_cancel]

/-- **The two-function form of the hypercontractive inequality.** For `r, s ≥ 0` with
`r * s ≤ 1` and a real `ρ` with `ρ ^ 2 ≤ r * s`,
`𝔼 x, f x * noise ρ g x ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g`. -/
theorem expect_mul_noise_le_cubeNorm_mul_cubeNorm {r s ρ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : r * s ≤ 1) (hρ : ρ ^ 2 ≤ r * s) (f g : (ι → ZMod 2) → ℝ) :
    𝔼 x, f x * noise ρ g x ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g := by
  rcases hr.eq_or_lt with rfl | hr
  · -- For `r = 0` the parameter `ρ` vanishes and `noise 0 g` is the constant mean of `g`.
    obtain rfl : ρ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <|
      le_antisymm (by simpa using hρ) (sq_nonneg ρ)
    have h₁ (h : (ι → ZMod 2) → ℝ) : |𝔼 x, h x| ≤ cubeNorm 1 h := by
      simpa [cubeNorm_def] using abs_expect_le univ h
    rw [noise_zero_left, ← expect_mul, add_zero]
    calc (𝔼 x, f x) * 𝔼 x, g x ≤ |𝔼 x, f x| * |𝔼 x, g x| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ cubeNorm 1 f * cubeNorm (1 + s) g :=
          mul_le_mul (h₁ f) ((h₁ g).trans (cubeNorm_le_cubeNorm one_pos (by linarith) g))
            (abs_nonneg _) (cubeNorm_nonneg _ _)
  -- Otherwise apply Hölder's inequality for the conjugate exponents `1 + r` and `1 + r⁻¹`.
  have hH : (1 + r).HolderConjugate (1 + r⁻¹) := by
    rw [holderConjugate_iff_eq_conjExponent (by linarith), add_sub_cancel_left, add_div,
      div_self hr.ne', one_div, add_comm]
  calc 𝔼 x, f x * noise ρ g x ≤ cubeNorm (1 + r) f * cubeNorm (1 + r⁻¹) (noise ρ g) :=
        expect_mul_le_cubeNorm_mul_cubeNorm hH f _
    _ ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g := by
        refine mul_le_mul_of_nonneg_left (cubeNorm_noise_le ?_ ?_ ?_ g) (cubeNorm_nonneg _ _)
        · rw [add_le_add_iff_left, ← one_div, le_div_iff₀ hr]
          linarith
        · exact lt_add_of_pos_right 1 (inv_pos.2 hr)
        · rw [add_sub_cancel_left, add_sub_cancel_left, ← div_eq_mul_inv, div_le_iff₀ hr]
          linarith

/-! ### Moments of functions of bounded degree -/

/-- **Moments of functions of bounded degree.** If the Walsh coefficients of `f` vanish at every
set of more than `k` coordinates, then `cubeNorm q f ≤ (q - 1) ^ (k / 2) * cubeNorm 2 f` for
every `2 ≤ q`. -/
theorem cubeNorm_le_of_degree_le {q : ℝ} (hq : 2 ≤ q) (k : ℕ) {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ S : Finset ι, k < #S → walshCoeff f S = 0) :
    cubeNorm q f ≤ (q - 1) ^ ((k : ℝ) / 2) * cubeNorm 2 f := by
  have hq1 : 0 < q - 1 := by linarith
  set σ := √(q - 1)
  have hσ : σ ^ 2 = q - 1 := sq_sqrt hq1.le
  -- `f` is the noise operator at `σ⁻¹` applied to `noise σ f`, whose `L^2` norm is controlled.
  have hstep : cubeNorm q f ≤ cubeNorm 2 (noise σ f) := by
    have h := cubeNorm_noise_le hq (by linarith) (ρ := σ⁻¹) ?_ (noise σ f)
    · rwa [noise_noise, inv_mul_cancel₀ (sqrt_pos.2 hq1).ne', noise_one_left] at h
    rw [inv_pow, hσ, inv_mul_cancel₀ hq1.ne']
    norm_num
  have hsq : cubeNorm 2 (noise σ f) ^ 2 ≤ ((q - 1) ^ ((k : ℝ) / 2) * cubeNorm 2 f) ^ 2 := by
    -- Noise stability gives the weighted Walsh sum on the left. Use Parseval on the right.
    rw [← noiseStability_eq_cubeNorm_sq hσ, noiseStability_eq_sum]
    rw [mul_pow, rpow_div_two_sq hq1.le, rpow_natCast, cubeNorm_two_sq,
      expect_sq_eq_sum_sq_walshCoeff, mul_sum]
    refine sum_le_sum fun S _ ↦ ?_
    rcases le_or_gt #S k with hS | hS
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hS) (sq_nonneg _)
    · simp [hf S hS]
  exact hstep.trans (pow_le_pow_iff_left₀ (cubeNorm_nonneg _ _)
    (mul_nonneg (rpow_nonneg hq1.le _) (cubeNorm_nonneg _ _)) two_ne_zero |>.1 hsq)

-- proof-specific: the bound at a finite exponent `q`, whose limit `q → 2` gives the theorem below
/-- For `0 < p ≤ 2 < q` and `f` of degree at most `k`,
`cubeNorm 2 f ≤ (q - 1) ^ ((2 - p) * q * k / (2 * (q - 2) * p)) * cubeNorm p f`. -/
private lemma cubeNorm_two_le_rpow_mul {p q : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hq : 2 < q)
    (k : ℕ) {f : (ι → ZMod 2) → ℝ} (hf : ∀ S : Finset ι, k < #S → walshCoeff f S = 0) :
    cubeNorm 2 f ≤ (q - 1) ^ ((2 - p) * q * k / (2 * (q - 2) * p)) * cubeNorm p f := by
  rcases (cubeNorm_nonneg 2 f).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (rpow_nonneg (by linarith) _) (cubeNorm_nonneg _ _)
  -- Interpolate `2 = θ * p + (1 - θ) * q` with `θ = (q - 2) / (q - p)`.
  set θ := (q - 2) / (q - p)
  have hq1 : 0 ≤ q - 1 := by linarith
  have hqp : 0 < q - p := by linarith
  have hθ : 0 < θ := div_pos (by linarith) hqp
  have hθ₁ : θ ≤ 1 := (div_le_one hqp).2 (by linarith)
  have h2 : θ * p + (1 - θ) * q = 2 := by
    simp only [θ]
    field_simp
    ring
  set c := (2 - p) * q * (k : ℝ) / (2 * (q - 2) * p)
  have hc : (k : ℝ) / 2 * ((1 - θ) * q) = c * (θ * p) := by
    simp only [θ, c]
    field_simp [(by linarith : q - 2 ≠ 0)]
    ring
  have hL := cubeNorm_rpow_le_rpow_mul_rpow (q := q) hp.le (by linarith) hθ.le hθ₁ f
  rw [h2] at hL
  -- Bound `cubeNorm q f` by the first moment inequality and cancel `cubeNorm 2 f ^ ((1 - θ) * q)`.
  have hq' : cubeNorm q f ^ ((1 - θ) * q) ≤
      (q - 1) ^ (c * (θ * p)) * cubeNorm 2 f ^ ((1 - θ) * q) := by
    rw [← hc, rpow_mul hq1, ← mul_rpow (rpow_nonneg hq1 _) hpos.le]
    exact rpow_le_rpow (cubeNorm_nonneg _ _) (cubeNorm_le_of_degree_le hq.le k hf)
      (mul_nonneg (sub_nonneg.2 hθ₁) (by linarith))
  have key : cubeNorm 2 f ^ (θ * p) * cubeNorm 2 f ^ ((1 - θ) * q) ≤
      ((q - 1) ^ c * cubeNorm p f) ^ (θ * p) * cubeNorm 2 f ^ ((1 - θ) * q) := by
    rw [← rpow_add hpos, h2, mul_rpow (rpow_nonneg hq1 _) (cubeNorm_nonneg _ _),
      ← rpow_mul hq1]
    exact hL.trans ((mul_le_mul_of_nonneg_left hq' (rpow_nonneg (cubeNorm_nonneg _ _) _)).trans_eq
      (by ring))
  exact (rpow_le_rpow_iff hpos.le (mul_nonneg (rpow_nonneg hq1 _) (cubeNorm_nonneg _ _))
    (mul_pos hθ hp)).1 (le_of_mul_le_mul_right key (rpow_pos_of_pos hpos _))

/-- **Moments of functions of bounded degree, below `2`.** If the Walsh coefficients of `f`
vanish at every set of more than `k` coordinates, then
`cubeNorm 2 f ≤ exp ((2 / p - 1) * k) * cubeNorm p f` for every `0 < p ≤ 2`. -/
theorem cubeNorm_two_le_of_degree_le {p : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (k : ℕ)
    {f : (ι → ZMod 2) → ℝ} (hf : ∀ S : Finset ι, k < #S → walshCoeff f S = 0) :
    cubeNorm 2 f ≤ exp ((2 / p - 1) * k) * cubeNorm p f := by
  -- Let `q = 2 + ε` tend to `2` in the bound at `q`, using `(1 + ε) ^ (1 / ε) ≤ exp 1`.
  set a := (2 - p) * k / (2 * p)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (by linarith) k.cast_nonneg) (by positivity)
  have hlim : Tendsto (fun ε : ℝ ↦ exp (a * (2 + ε)) * cubeNorm p f) (𝓝[>] 0)
      (𝓝 (exp ((2 / p - 1) * k) * cubeNorm p f)) := by
    have h : a * (2 + 0) = (2 / p - 1) * k := by
      simp only [a]
      field_simp
      ring
    rw [← h]
    exact (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
  have h := cubeNorm_two_le_rpow_mul hp hp₂ (lt_add_of_pos_right 2 hε) k hf
  have he : (2 - p) * (2 + ε) * k / (2 * (2 + ε - 2) * p) = a * (2 + ε) / ε := by
    simp only [a, add_sub_cancel_left]
    field_simp
  rw [he, (by ring : 2 + ε - 1 = 1 + ε)] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (cubeNorm_nonneg _ _))
  calc (1 + ε) ^ (a * (2 + ε) / ε) ≤ exp ε ^ (a * (2 + ε) / ε) :=
        rpow_le_rpow (by linarith) (by linarith [add_one_le_exp ε])
          (div_nonneg (mul_nonneg ha (by linarith)) hε.le)
    _ = exp (a * (2 + ε)) := by rw [← exp_mul, mul_div_cancel₀ _ hε.ne']

/-! ### Small sets and the level inequalities -/

/-- **Small sets are noise sensitive.** For `0 ≤ ρ ≤ 1` and `f` with `|f x| ≤ 1` everywhere (for
instance with values in `{-1, 0, 1}`), `noiseStability ρ f ≤ (𝔼 x, |f x|) ^ (2 / (1 + ρ))`. -/
theorem noiseStability_le_rpow {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) : noiseStability ρ f ≤ (𝔼 x, |f x|) ^ (2 / (1 + ρ)) := by
  have hE : 0 ≤ 𝔼 x, |f x| ^ (1 + ρ) := expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _
  calc noiseStability ρ f = cubeNorm 2 (noise √ρ f) ^ 2 :=
        noiseStability_eq_cubeNorm_sq (sq_sqrt hρ₀) f
    _ ≤ cubeNorm (1 + ρ) f ^ 2 := pow_le_pow_left₀ (cubeNorm_nonneg _ _)
        (cubeNorm_noise_le (by linarith) one_lt_two (by rw [sq_sqrt hρ₀]; linarith) f) 2
    _ = (𝔼 x, |f x| ^ (1 + ρ)) ^ (2 / (1 + ρ)) := by
        rw [cubeNorm_def, ← rpow_natCast, ← rpow_mul hE, Nat.cast_ofNat, inv_mul_eq_div]
    -- Since `|f x| ≤ 1`, `|f x| ^ (1 + ρ) ≤ |f x|`.
    _ ≤ (𝔼 x, |f x|) ^ (2 / (1 + ρ)) := rpow_le_rpow hE
        (expect_le_expect fun x _ ↦ rpow_le_self_of_le_one (abs_nonneg _) (hf x) (by linarith))
        (by positivity)

/-- For sign-valued `f` and `0 ≤ ρ ≤ 1`, the Fourier weight on sets containing `i`, damped by `ρ`
for each other coordinate, is at most the influence of `i` raised to the power `2 / (1 + ρ)`. -/
theorem sum_pow_mul_sq_walshCoeff_le_influence_rpow {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) (i : ι) :
    ∑ S with i ∈ S, ρ ^ (#S - 1) * walshCoeff f S ^ 2 ≤
      influence i f ^ (2 / (1 + ρ)) := by
  rw [← noiseStability_cubeDeriv, ← expect_abs_cubeDeriv i hf]
  refine noiseStability_le_rpow hρ₀ hρ₁ (abs_cubeDeriv_le i ?_)
  intro x
  rcases hf x with h | h <;> simp [h]

/-- **The level-`k` inequality.** Let `f` satisfy `|f x| ≤ 1` everywhere (for instance with
values in `{0, 1}`), let `α = 𝔼 x, |f x|`, and let `k` be a natural number with
`k ≤ 2 * log α⁻¹`. Then the Fourier weight of `f` on the sets of at most `k` coordinates is at
most `(2 * exp 1 / k * log α⁻¹) ^ k * α ^ 2`. -/
theorem sum_filter_card_le_sq_walshCoeff_le {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (k : ℕ) (hk : (k : ℝ) ≤ 2 * log (𝔼 x, |f x|)⁻¹) :
    ∑ S with #S ≤ k, walshCoeff f S ^ 2 ≤
      (2 * exp 1 / k * log (𝔼 x, |f x|)⁻¹) ^ k * (𝔼 x, |f x|) ^ 2 := by
  set α := 𝔼 x, |f x|
  have hα0 : 0 ≤ α := expect_nonneg fun _ _ ↦ abs_nonneg _
  rcases k.eq_zero_or_pos with rfl | hk0
  · -- For `k = 0` the left side is the squared mean of `f`.
    have h : ({S : Finset ι | #S ≤ 0} : Finset (Finset ι)) = {∅} := by ext; simp
    rw [h, sum_singleton, walshCoeff_empty, pow_zero, one_mul]
    exact sq_le_sq.2 (by rw [abs_of_nonneg hα0]; exact abs_expect_le univ f)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  have hden : 0 < 2 * log α⁻¹ := hk'.trans_le hk
  have hα : 0 < α := hα0.lt_of_ne fun h ↦ by simp [← h] at hden
  have hα1 : α ≤ 1 := (expect_le_expect fun x _ ↦ hf x).trans_eq (by simp [expect_const])
  -- Compare with the noise stability at `ρ = k / (2 * log α⁻¹)`.
  set ρ := (k : ℝ) / (2 * log α⁻¹)
  have hρ : 0 < ρ := div_pos hk' hden
  have hρ₁ : ρ ≤ 1 := (div_le_one hden).2 hk
  have hstab : ρ ^ k * ∑ S with #S ≤ k, walshCoeff f S ^ 2 ≤ noiseStability ρ f := by
    rw [mul_sum, noiseStability_eq_sum]
    refine (sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hρ.le hρ₁ (mem_filter.1 hS).2) (sq_nonneg _)).trans
      (sum_le_univ_sum_of_nonneg fun S ↦ mul_nonneg (pow_nonneg hρ.le _) (sq_nonneg _))
  -- As `2 - 2 * ρ ≤ 2 / (1 + ρ)`, the noise stability is at most `α ^ (2 - 2 * ρ) = exp k * α ^ 2`.
  have hpow : α ^ (2 / (1 + ρ)) ≤ exp k * α ^ 2 := by
    have h : 2 - 2 * ρ ≤ 2 / (1 + ρ) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hρk : 2 * ρ * log α⁻¹ = k := by
      rw [mul_comm 2 ρ, mul_assoc]
      exact div_mul_cancel₀ _ hden.ne'
    -- The choice of `ρ` makes `α ^ (-(2 * ρ))` equal to `exp k`.
    have hexp : α ^ (-(2 * ρ)) = exp k := by
      rw [rpow_def_of_pos hα, ← hρk, log_inv]
      congr 1
      ring
    refine (rpow_le_rpow_of_exponent_ge hα hα1 h).trans_eq ?_
    rw [rpow_sub hα, rpow_two, div_eq_mul_inv, ← rpow_neg hα.le, hexp]
    exact mul_comm _ _
  have h := (hstab.trans (noiseStability_le_rpow hρ.le hρ₁ hf)).trans hpow
  rw [← le_inv_mul_iff₀ (pow_pos hρ k), ← inv_pow] at h
  refine h.trans_eq ?_
  rw [← mul_assoc, ← exp_one_pow k, ← mul_pow]
  congr 2
  simp only [ρ]
  rw [inv_div]
  ring

end TauCeti
