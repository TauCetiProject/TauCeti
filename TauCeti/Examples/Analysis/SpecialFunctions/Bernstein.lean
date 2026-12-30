/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Module.ModulusOfContinuity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Bernstein
import TauCeti.Data.Nat.Choose.Unimodal

/-!
# Bernstein polynomials of `|x - 1/2|` and Popoviciu's estimate

For the model function `f(x) = |x - 1/2|` on `[0, 1]`, the modulus of continuity is
`ω(f, δ) = min δ (1 / 2)` for `δ ≥ 0`, and the Bernstein approximation `Bₙ f` attains its largest
error at the corner `x = 1 / 2`, with exact value

`‖Bₙ f - f‖ = C(2⌊n/2⌋, ⌊n/2⌋) / 2 ^ (2⌊n/2⌋ + 1)`

for every natural number `n`. In particular:

* for `n = 1`, `B₁ f(x) = 1 / 2`, `‖B₁ f - f‖ = 1 / 2`, `ω(f, 1) = 1 / 2`, and Popoviciu's bound
  `3 / 2 * ω(f, 1)` is `3 / 4`;
* for `n = 2`, `B₂ f(x) = 1 / 2 - x + x ^ 2`, `‖B₂ f - f‖ = 1 / 4` (attained at `x = 1 / 2`),
  `ω(f, 1 / √2) = 1 / 2`, and Popoviciu's bound is again `3 / 4`;
* for every `n ≥ 1`, `‖Bₙ f - f‖ ≤ (3 / 2) ω(f, 1 / √n) ≤ 3 / (2 √n)`.

The exact error follows from three facts: `f ≤ Bₙ f` on `[0, 1]` (by the triangle inequality),
`Bₙ f` is symmetric about `1 / 2`, and on `[1 / 2, 1]` the difference `Bₙ f - f` has nonpositive
derivative because `f` is `1`-Lipschitz and hence `|(Bₙ f)'| ≤ 1`
(`LipschitzOnWith.abs_eval_derivative_sum_smul_bernsteinPolynomial_le`). The value at `1 / 2`
reduces via `Nat.sum_range_choose_mul_abs_two_mul_sub` to the middle binomial coefficient.

## Main declarations

* `TauCeti.Examples.Bernstein.absSubHalf`: the continuous map `x ↦ |x - 1 / 2|` on `[0, 1]`.
* `TauCeti.Examples.Bernstein.modulusOfContinuity_absSubHalf`: `ω(f, δ) = min δ (1 / 2)` for
  `0 ≤ δ`.
* `TauCeti.Examples.Bernstein.bernsteinApproximation_absSubHalf_one`,
  `TauCeti.Examples.Bernstein.bernsteinApproximation_absSubHalf_two`: explicit formulas for `B₁ f`
  and `B₂ f`.
* `TauCeti.Examples.Bernstein.bernsteinApproximation_absSubHalf_half`:
  `Bₙ f(1 / 2) = C(2⌊n/2⌋, ⌊n/2⌋) / 2 ^ (2⌊n/2⌋ + 1)`.
* `TauCeti.Examples.Bernstein.norm_bernsteinApproximation_absSubHalf_sub`: the exact uniform error
  `‖Bₙ f - f‖ = C(2⌊n/2⌋, ⌊n/2⌋) / 2 ^ (2⌊n/2⌋ + 1)`.
-/

public section

open Finset Real
open scoped unitInterval

namespace TauCeti.Examples.Bernstein

/-- The model function `x ↦ |x - 1 / 2|` on `[0, 1]`. -/
noncomputable def absSubHalf : C(I, ℝ) :=
  ⟨fun x ↦ |(x : ℝ) - 1 / 2|, by fun_prop⟩

@[simp]
theorem absSubHalf_apply (x : I) : absSubHalf x = |(x : ℝ) - 1 / 2| :=
  (rfl)

theorem absSubHalf_symm (x : I) : absSubHalf (unitInterval.symm x) = absSubHalf x := by
  simp only [absSubHalf_apply, unitInterval.coe_symm_eq]
  rw [show 1 - (x : ℝ) - 1 / 2 = -((x : ℝ) - 1 / 2) by ring, abs_neg]

/-- On `[0, 1]`, the modulus of continuity of `x ↦ |x - 1 / 2|` is `min δ (1 / 2)` for
`δ ≥ 0`. -/
theorem modulusOfContinuity_absSubHalf {δ : ℝ} (hδ : 0 ≤ δ) :
    modulusOfContinuity absSubHalf δ = min δ (1 / 2) := by
  refine le_antisymm ?_ ?_
  · refine modulusOfContinuity_le (by positivity) fun x y hxy ↦ ?_
    rw [Real.dist_eq, absSubHalf_apply, absSubHalf_apply]
    refine le_min ?_ ?_
    · rw [Subtype.dist_eq, Real.dist_eq] at hxy
      exact ((abs_abs_sub_abs_le _ _).trans_eq (by ring_nf)).trans hxy
    · rw [abs_le]
      have hx : |(x : ℝ) - 1 / 2| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
      have hy : |(y : ℝ) - 1 / 2| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [y.property.1], by linarith [y.property.2]⟩
      constructor <;> linarith [abs_nonneg ((x : ℝ) - 1 / 2), abs_nonneg ((y : ℝ) - 1 / 2)]
  · let t : I := ⟨min δ (1 / 2), ⟨by positivity, (min_le_right _ _).trans (by norm_num)⟩⟩
    have hdist : dist (0 : I) t ≤ δ := by
      rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, zero_sub, abs_neg,
        abs_of_nonneg t.property.1]
      exact min_le_left _ _
    refine le_of_eq_of_le ?_ (dist_le_modulusOfContinuity absSubHalf hdist)
    rw [Real.dist_eq, absSubHalf_apply, absSubHalf_apply, Set.Icc.coe_zero]
    have ht : (t : ℝ) = min δ (1 / 2) := (rfl)
    have hle : min δ (1 / 2) ≤ 1 / 2 := min_le_right _ _
    rw [ht, abs_of_nonpos (show min δ (1 / 2) - 1 / 2 ≤ 0 by linarith),
      abs_of_nonpos (by norm_num : (0 : ℝ) - 1 / 2 ≤ 0),
      show -(0 - 1 / 2 : ℝ) - -(min δ (1 / 2) - 1 / 2) = min δ (1 / 2) by ring,
      abs_of_nonneg (by positivity)]

/-! ### Explicit formulas for `n = 1` and `n = 2` -/

/-- The first Bernstein approximation of `x ↦ |x - 1 / 2|` is the constant `1 / 2`. -/
theorem bernsteinApproximation_absSubHalf_one (x : I) :
    bernsteinApproximation 1 absSubHalf x = 1 / 2 := by
  rw [bernsteinApproximation.apply, Fin.sum_univ_two]
  simp only [smul_eq_mul, bernstein_apply, bernstein.z, absSubHalf_apply]
  norm_num
  ring

/-- The second Bernstein approximation of `x ↦ |x - 1 / 2|` is `1 / 2 - x + x ^ 2`. -/
theorem bernsteinApproximation_absSubHalf_two (x : I) :
    bernsteinApproximation 2 absSubHalf x = 1 / 2 - (x : ℝ) + (x : ℝ) ^ 2 := by
  rw [bernsteinApproximation.apply, Fin.sum_univ_three]
  simp only [smul_eq_mul, bernstein_apply, bernstein.z, absSubHalf_apply]
  norm_num [Nat.choose]
  ring

/-! ### Symmetry, lower bound, and maximum at `x = 1 / 2` -/

/-- The Bernstein approximations of `x ↦ |x - 1 / 2|` are symmetric about `1 / 2`. -/
theorem bernsteinApproximation_absSubHalf_symm (n : ℕ) (x : I) :
    bernsteinApproximation n absSubHalf (unitInterval.symm x) =
      bernsteinApproximation n absSubHalf x := by
  simp only [bernsteinApproximation.apply, smul_eq_mul]
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (sum_congr rfl fun k _ ↦ ?_)
  have hsub : n - (n - (k : ℕ)) = k := Nat.sub_sub_self (Nat.le_of_lt_succ k.isLt)
  have hchoose : n.choose (n - (k : ℕ)) = n.choose k :=
    Nat.choose_symm (Nat.le_of_lt_succ k.isLt)
  have hbern : bernstein n k.rev (unitInterval.symm x) = bernstein n k x := by
    simp only [bernstein_apply, Fin.val_rev, unitInterval.coe_symm_eq, sub_sub_cancel]
    rw [show n + 1 - ((k : ℕ) + 1) = n - k by omega, hsub, hchoose]
    ring
  have hf : absSubHalf (bernstein.z k.rev) = absSubHalf (bernstein.z k) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Fin.eq_zero]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hz : (bernstein.z k.rev : ℝ) = 1 - (bernstein.z k : ℝ) := by
      simp only [bernstein.z, Fin.val_rev]
      rw [show n + 1 - ((k : ℕ) + 1) = n - k by omega,
        Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
      field_simp
    have hsymm : bernstein.z k.rev = unitInterval.symm (bernstein.z k) := Subtype.ext hz
    rw [hsymm, absSubHalf_symm]
  simp only [Fin.revPerm_apply, hbern, hf]

/-- Because `x ↦ |x - 1 / 2|` is convex, it lies below every Bernstein approximation on `[0, 1]`. -/
theorem absSubHalf_le_bernsteinApproximation (n : ℕ) (x : I) :
    absSubHalf x ≤ bernsteinApproximation n absSubHalf x := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [bernsteinApproximation.apply, Fin.sum_univ_one]
    simp only [smul_eq_mul, bernstein_apply, bernstein.z, absSubHalf_apply]
    norm_num [abs_le]
    exact ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
  have hmean : ∑ k : Fin (n + 1), bernstein n k x * ((bernstein.z k : ℝ) - 1 / 2) =
      (x : ℝ) - 1 / 2 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, bernstein.probability, one_mul]
    congr 1
    have h := congrArg (Polynomial.eval (x : ℝ)) (bernsteinPolynomial.sum_smul ℝ n)
    simp only [Polynomial.eval_finsetSum, nsmul_eq_mul, Polynomial.eval_mul,
      Polynomial.eval_natCast, Polynomial.eval_X, ← Fin.sum_univ_eq_sum_range] at h
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsum : ∑ k : Fin (n + 1), bernstein n k x * (k : ℝ) = n * (x : ℝ) := by
      refine (sum_congr rfl fun k _ ↦ ?_).trans h
      rw [bernstein_apply_eq_eval, mul_comm]
    calc ∑ k : Fin (n + 1), bernstein n k x * (bernstein.z k : ℝ)
        = (∑ k : Fin (n + 1), bernstein n k x * (k : ℝ)) / n := by
          rw [Finset.sum_div]
          exact sum_congr rfl fun k _ ↦ by simp only [bernstein.z]; ring
      _ = x := by rw [hsum, mul_div_cancel_left₀ _ hn']
  rw [absSubHalf_apply, ← hmean, bernsteinApproximation.apply]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun k _ ↦ ?_)
  rw [smul_eq_mul, abs_mul, abs_of_nonneg bernstein_nonneg, absSubHalf_apply]

/-- The error `Bₙ f - f` of `f(x) = |x - 1 / 2|` attains its maximum on `[0, 1]` at `x = 1 / 2`. -/
theorem bernsteinApproximation_absSubHalf_sub_le_half (n : ℕ) (x : I) :
    bernsteinApproximation n absSubHalf x - absSubHalf x ≤
      bernsteinApproximation n absSubHalf ⟨1 / 2, by norm_num⟩ := by
  -- It suffices to treat `x ∈ [1 / 2, 1]`, where `Bₙ f - f` is antitone.
  suffices ∀ y : I, (1 / 2 : ℝ) ≤ y →
      bernsteinApproximation n absSubHalf y - absSubHalf y ≤
        bernsteinApproximation n absSubHalf ⟨1 / 2, by norm_num⟩ by
    rcases le_total (1 / 2 : ℝ) x with hx | hx
    · exact this x hx
    · have h := this (unitInterval.symm x) (by simp only [unitInterval.coe_symm_eq]; linarith)
      rwa [bernsteinApproximation_absSubHalf_symm, absSubHalf_symm] at h
  intro y hy
  set f : ℝ → ℝ := fun t ↦ |t - 1 / 2|
  set p : Polynomial ℝ := ∑ ν ∈ range (n + 1), f (ν / n) • bernsteinPolynomial ℝ n ν
  have hlip : LipschitzOnWith 1 f (Set.Icc (0 : ℝ) 1) :=
    LipschitzOnWith.of_dist_le_mul fun s _ t _ ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, f]
      exact (abs_abs_sub_abs_le _ _).trans_eq (by ring_nf)
  have hB (z : I) : bernsteinApproximation n absSubHalf z = p.eval (z : ℝ) := by
    rw [← eval_bernsteinPoly_eq_bernsteinApproximation n (f := f) (fun _ ↦ rfl),
      bernsteinPoly_eq_sum_smul]
  set g : ℝ → ℝ := fun t ↦ p.eval t - (t - 1 / 2)
  have hanti : AntitoneOn g (Set.Icc (1 / 2 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop)
      ((p.differentiable.sub (differentiable_id.sub_const _)).differentiableOn) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : deriv g t = p.derivative.eval t - 1 :=
      ((p.hasDerivAt t).sub ((hasDerivAt_id t).sub_const _)).deriv
    have hbd := hlip.abs_eval_derivative_sum_smul_bernsteinPolynomial_le n
      ⟨by linarith [ht.1], ht.2.le⟩
    rw [NNReal.coe_one] at hbd
    rw [hd]
    linarith [(abs_le.mp hbd).2]
  have hle := hanti ⟨le_rfl, by norm_num⟩ ⟨hy, y.property.2⟩ hy
  have hgy : g y = bernsteinApproximation n absSubHalf y - absSubHalf y := by
    rw [hB, absSubHalf_apply, abs_of_nonneg (sub_nonneg.mpr hy)]
  have hg_half : g (1 / 2) = bernsteinApproximation n absSubHalf ⟨1 / 2, by norm_num⟩ := by
    rw [hB]
    simp [g]
  rwa [hgy, hg_half] at hle

/-! ### Exact value at `x = 1 / 2` and uniform error -/

/-- The value of the `n`-th Bernstein approximation of `x ↦ |x - 1 / 2|` at `x = 1 / 2` is
`C(2⌊n/2⌋, ⌊n/2⌋) / 2 ^ (2⌊n/2⌋ + 1)`. -/
theorem bernsteinApproximation_absSubHalf_half (n : ℕ) :
    bernsteinApproximation n absSubHalf ⟨1 / 2, by norm_num⟩ =
      ((n / 2).centralBinom : ℝ) / 2 ^ (2 * (n / 2) + 1) := by
  rcases n with _ | r
  · rw [bernsteinApproximation.apply, Fin.sum_univ_one]
    simp only [smul_eq_mul, bernstein_apply, bernstein.z, absSubHalf_apply]
    norm_num
  have hsum : ∑ k ∈ range (r + 2), ((r + 1).choose k : ℝ) * |2 * (k : ℝ) - (r + 1)| =
      2 * (r + 1) * r.choose (r / 2) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right] using
      (by exact_mod_cast Nat.sum_range_choose_mul_abs_two_mul_sub (r + 1) :
        ∑ k ∈ range (r + 2), ((r + 1).choose k : ℝ) * |2 * (k : ℝ) - ((r + 1 : ℕ) : ℝ)| =
          2 * ((r + 1 : ℕ) : ℝ) * (((r + 1 - 1).choose ((r + 1 - 1) / 2) : ℕ) : ℝ))
  have hB : bernsteinApproximation (r + 1) absSubHalf ⟨1 / 2, by norm_num⟩ =
      (∑ k ∈ range (r + 2), ((r + 1).choose k : ℝ) * |2 * (k : ℝ) - (r + 1)|) /
        ((r + 1 : ℝ) * 2 ^ (r + 2)) := by
    rw [bernsteinApproximation.apply, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [smul_eq_mul, bernstein_apply, bernstein.z, absSubHalf_apply]
    have hpow : (1 / 2 : ℝ) ^ (k : ℕ) * (1 - 1 / 2) ^ (r + 1 - k) = 1 / 2 ^ (r + 1) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add,
        Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt), one_div_pow]
    have hfrac : |((k : ℝ) / (r + 1 : ℕ)) - 1 / 2| =
        |2 * (k : ℝ) - (r + 1)| / (2 * (r + 1)) := by
      rw [show ((k : ℝ) / (r + 1 : ℕ)) - 1 / 2 = (2 * (k : ℝ) - (r + 1)) / (2 * (r + 1)) by
        push_cast; field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (r + 1))]
    rw [mul_assoc ((r + 1).choose (k : ℕ) : ℝ), hpow, hfrac]
    field_simp
    ring
  rw [hB, hsum]
  obtain ⟨m, rfl | rfl⟩ := r.even_or_odd'
  · rw [show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega,
      ← Nat.centralBinom_eq_two_mul_choose]
    field_simp
    ring
  · have hcb : 2 * ((2 * m + 1).choose m) = (m + 1).centralBinom := by
      have h1 := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
      rw [show 2 * m + 1 - m = m + 1 by omega] at h1
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Nat.choose_succ_succ, h1]
      omega
    have hcb' : 2 * ((2 * m + 1).choose m : ℝ) = (m + 1).centralBinom := by exact_mod_cast hcb
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
      show 2 * (m + 1) + 1 = 2 * m + 3 by ring, show 2 * m + 1 + 2 = 2 * m + 3 by ring]
    field_simp
    linarith [hcb']

/-- **Exact Bernstein error for `x ↦ |x - 1 / 2|`**: for every natural number `n`,
`‖Bₙ f - f‖ = C(2⌊n/2⌋, ⌊n/2⌋) / 2 ^ (2⌊n/2⌋ + 1)`, attained at `x = 1 / 2`. -/
theorem norm_bernsteinApproximation_absSubHalf_sub (n : ℕ) :
    ‖bernsteinApproximation n absSubHalf - absSubHalf‖ =
      ((n / 2).centralBinom : ℝ) / 2 ^ (2 * (n / 2) + 1) := by
  rw [← bernsteinApproximation_absSubHalf_half n]
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (by
      have h := bernsteinApproximation_absSubHalf_sub_le_half n ⟨1 / 2, by norm_num⟩
      have h0 := absSubHalf_le_bernsteinApproximation n ⟨1 / 2, by norm_num⟩
      linarith)).mpr fun x ↦ ?_
    rw [sub_apply, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (absSubHalf_le_bernsteinApproximation n x))]
    exact bernsteinApproximation_absSubHalf_sub_le_half n x
  · have h := (bernsteinApproximation n absSubHalf - absSubHalf).norm_coe_le_norm
      ⟨1 / 2, by norm_num⟩
    have h' : |bernsteinApproximation n absSubHalf ⟨1 / 2, by norm_num⟩| ≤
        ‖bernsteinApproximation n absSubHalf - absSubHalf‖ := by
      simpa [sub_apply, Real.norm_eq_abs] using h
    exact (le_abs_self _).trans h'

/-! ### Comparison with Popoviciu's bound and sharpness of `n ≥ 1` -/

/-- For `n = 1` and `f(x) = |x - 1 / 2|`, the exact error is `1 / 2`, the modulus `ω(f, 1)` is
`1 / 2`, and Popoviciu's bound is `3 / 4`. -/
example :
    ‖bernsteinApproximation 1 absSubHalf - absSubHalf‖ = 1 / 2 ∧
      modulusOfContinuity absSubHalf (1 / √(1 : ℕ)) = 1 / 2 ∧
      3 / 2 * modulusOfContinuity absSubHalf (1 / √(1 : ℕ)) = 3 / 4 := by
  rw [norm_bernsteinApproximation_absSubHalf_sub, modulusOfContinuity_absSubHalf (by positivity)]
  norm_num

/-- For `n = 2` and `f(x) = |x - 1 / 2|`, the exact error is `1 / 4` (attained at `x = 1 / 2`),
the modulus `ω(f, 1 / √2)` is `1 / 2`, and Popoviciu's bound is `3 / 4`. -/
example :
    ‖bernsteinApproximation 2 absSubHalf - absSubHalf‖ = 1 / 4 ∧
      modulusOfContinuity absSubHalf (1 / √(2 : ℕ)) = 1 / 2 ∧
      3 / 2 * modulusOfContinuity absSubHalf (1 / √(2 : ℕ)) = 3 / 4 := by
  have hsqrt : (1 / 2 : ℝ) ≤ (√(2 : ℝ))⁻¹ := by
    rw [one_div, inv_le_inv₀ two_pos (sqrt_pos.mpr two_pos)]
    calc √(2 : ℝ) ≤ √(2 ^ 2 : ℝ) := sqrt_le_sqrt (by norm_num)
      _ = 2 := sqrt_sq (by norm_num)
  rw [norm_bernsteinApproximation_absSubHalf_sub, modulusOfContinuity_absSubHalf (by positivity)]
  norm_num [Nat.centralBinom_eq_two_mul_choose, Nat.choose, min_eq_right hsqrt]

/-- For every `n ≥ 1`, Popoviciu's estimate bounds `‖Bₙ f - f‖` by `3 / (2 √n)`. -/
example {n : ℕ} (hn : n ≠ 0) :
    ‖bernsteinApproximation n absSubHalf - absSubHalf‖ ≤ 3 / (2 * √n) := by
  refine (norm_bernsteinApproximation_sub_le absSubHalf hn).trans ?_
  rw [modulusOfContinuity_absSubHalf (by positivity)]
  calc 3 / 2 * min (1 / √(n : ℝ)) (1 / 2)
      ≤ 3 / 2 * (1 / √(n : ℝ)) := by gcongr; exact min_le_left _ _
    _ = 3 / (2 * √n) := by ring

/-- The hypothesis `n ≥ 1` in Popoviciu's estimate is necessary: for `f(x) = x` on `[0, 1]` and
`n = 0`, `‖B₀ f - f‖ = 1` while `1 / √0 = 0` and `ω(f, 0) = 0`. -/
example :
    ¬ ‖bernsteinApproximation 0 (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)) -
        ⟨Subtype.val, continuous_subtypeVal⟩‖ ≤
      3 / 2 * modulusOfContinuity (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))
        (1 / √(0 : ℕ)) := by
  rw [Nat.cast_zero, sqrt_zero, div_zero, modulusOfContinuity_zero, mul_zero]
  intro h
  have h1 := (bernsteinApproximation 0 (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)) -
    ⟨Subtype.val, continuous_subtypeVal⟩).norm_coe_le_norm 1
  rw [sub_apply, bernsteinApproximation.apply, Fin.sum_univ_one] at h1
  simp only [smul_eq_mul, bernstein_apply, bernstein.z, ContinuousMap.coe_mk,
    Set.Icc.coe_one, Real.norm_eq_abs] at h1
  norm_num at h1
  linarith

end TauCeti.Examples.Bernstein
