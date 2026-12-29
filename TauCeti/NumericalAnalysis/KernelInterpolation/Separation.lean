/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Growth
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Separation distance and the spectral infimum

The *separation distance* `separationDistance x` of a family `x : ι → α` in a pseudometric space
is half the infimum of the distances between centres at distinct indices. For a finite family
with at least two indices this gives `q_X = ½ min_{i ≠ j} dist (x i) (x j)` (Wendland,
Definition 4.6). With fewer than two indices the value is `0`.

For a real function `Φ` on a finite-dimensional real inner product space, `fourierInfOnBall Φ R`
is the infimum of the real part of the Fourier transform `𝓕Φ` over the closed ball of radius `R`
about `0`, written as the `sInf` of the image of the ball. The Fourier transform is bounded by
`∫ ‖Φ‖`, so this infimum is a lower bound of `Re 𝓕Φ` on the ball for every `Φ`; for `R < 0` the
ball is empty and the value is the junk `0`.

Finally we bound the constant `12 (π Γ(d/2 + 1)²/9)^{1/(d+1)}` in Wendland's lower
bound for the smallest eigenvalue of an interpolation matrix by `6.38 d`, for every dimension
`d ≥ 1` (Wendland, (12.3)).

## Main definitions

* `TauCeti.separationDistance x`: half the infimum of distances over distinct indices.
* `TauCeti.fourierInfOnBall Φ R`: the infimum of `Re 𝓕Φ` over the closed ball of radius `R`.

## Main results

* `TauCeti.separationDistance_def`, `TauCeti.separationDistance_nonneg`,
  `TauCeti.separationDistance_of_subsingleton`: the defining infimum, nonnegativity, and the junk
  value `0` for at most one index.
* `TauCeti.separationDistance_le`, `TauCeti.le_separationDistance_iff`: for at least two indices,
  the separation distance is the largest `q` with `2q ≤ dist (x i) (x j)` for all `i ≠ j`.
* `TauCeti.exists_dist_eq_two_mul_separationDistance`: for finitely many indices, at least two,
  the minimum is attained. `Function.Injective.separationDistance_pos` gives positivity for
  distinct centres in a metric space.
* `TauCeti.fourierInfOnBall_def`, `TauCeti.fourierInfOnBall_of_neg`: the defining infimum, and the
  junk value `0` for a negative radius.
* `TauCeti.fourierInfOnBall_le`, `TauCeti.le_fourierInfOnBall_iff`: `fourierInfOnBall Φ R` is the
  largest lower bound of `Re 𝓕Φ` on the closed ball, for `0 ≤ R`;
  `TauCeti.fourierInfOnBall_anti`: it decreases as the radius grows.
* `TauCeti.twelve_mul_pi_mul_Gamma_sq_div_nine_rpow_le`:
  `12 (π Γ(d/2 + 1)²/9)^{1/(d+1)} ≤ 6.38 d` for `d ≥ 1`.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2005, Definition 4.6
  and Theorem 12.3.
-/

public section

open MeasureTheory Set
open scoped FourierTransform Real

namespace TauCeti

section Separation

variable {ι α : Type*} [PseudoMetricSpace α]

/-- Half the infimum of the distances `dist (x i) (x j)` over distinct indices `i ≠ j`.
With fewer than two indices the separation distance is `0`. -/
noncomputable def separationDistance (x : ι → α) : ℝ :=
  sInf ((fun p : ι × ι ↦ dist (x p.1) (x p.2)) '' {p | p.1 ≠ p.2}) / 2

/-- The defining infimum of `separationDistance`. -/
theorem separationDistance_def (x : ι → α) :
    separationDistance x =
      sInf ((fun p : ι × ι ↦ dist (x p.1) (x p.2)) '' {p | p.1 ≠ p.2}) / 2 := by
  rw [separationDistance]

/-- The pairwise distances between centres at distinct indices are bounded below by `0`. -/
private theorem bddBelow_dist_image (x : ι → α) :
    BddBelow ((fun p : ι × ι ↦ dist (x p.1) (x p.2)) '' {p | p.1 ≠ p.2}) :=
  ⟨0, by rintro _ ⟨p, -, rfl⟩; exact dist_nonneg⟩

/-- The separation distance is nonnegative. -/
@[simp]
theorem separationDistance_nonneg (x : ι → α) : 0 ≤ separationDistance x := by
  rw [separationDistance_def]
  exact div_nonneg (Real.sInf_nonneg (by rintro _ ⟨p, -, rfl⟩; exact dist_nonneg)) zero_le_two

/-- With at most one index the separation distance is the junk value `0`. -/
@[simp]
theorem separationDistance_of_subsingleton [Subsingleton ι] (x : ι → α) :
    separationDistance x = 0 := by
  have h : {p : ι × ι | p.1 ≠ p.2} = ∅ :=
    eq_empty_of_forall_notMem fun p hp => hp (Subsingleton.elim _ _)
  rw [separationDistance_def, h, image_empty, Real.sInf_empty, zero_div]

/-- The separation distance is at most half the distance between centres at distinct indices. -/
theorem separationDistance_le (x : ι → α) {i j : ι} (hij : i ≠ j) :
    separationDistance x ≤ dist (x i) (x j) / 2 := by
  rw [separationDistance_def]
  gcongr
  exact csInf_le (bddBelow_dist_image x) ⟨(i, j), hij, rfl⟩

/-- For at least two indices, `c ≤ q_X` exactly when `2c` is at most the distance between any two
centres at distinct indices. -/
theorem le_separationDistance_iff [Nontrivial ι] (x : ι → α) {c : ℝ} :
    c ≤ separationDistance x ↔ ∀ i j, i ≠ j → 2 * c ≤ dist (x i) (x j) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  rw [separationDistance_def, le_div_iff₀ zero_lt_two, mul_comm,
    le_csInf_iff (bddBelow_dist_image x) ⟨_, (i, j), hij, rfl⟩]
  simp only [Set.forall_mem_image, Prod.forall, Set.mem_ofPred_eq]

/-- For finitely many indices, at least two, the minimum in the separation distance is attained. -/
theorem exists_dist_eq_two_mul_separationDistance [Finite ι] [Nontrivial ι] (x : ι → α) :
    ∃ i j, i ≠ j ∧ dist (x i) (x j) = 2 * separationDistance x := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨p, hp, hpeq⟩ := ((Set.toFinite {p : ι × ι | p.1 ≠ p.2}).image
    fun p : ι × ι ↦ dist (x p.1) (x p.2)).isCompact.sInf_mem ⟨_, (i, j), hij, rfl⟩
  refine ⟨p.1, p.2, hp, ?_⟩
  rw [separationDistance_def, ← hpeq]
  ring

/-- For an injective family, separation distance is half the infimum separation of its range.
Repeated centres force `separationDistance` to vanish, while `Set.infsep` ignores repetitions. -/
theorem _root_.Function.Injective.separationDistance_eq_infsep {x : ι → α}
    (hx : Function.Injective x) : separationDistance x = (range x).infsep / 2 := by
  cases subsingleton_or_nontrivial ι with
  | inl h => rw [separationDistance_of_subsingleton, (subsingleton_range x).infsep_zero, zero_div]
  | inr h =>
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    have hr : (range x).Nontrivial := ⟨_, mem_range_self i, _, mem_range_self j, hx.ne hij⟩
    apply eq_of_forall_le_iff
    intro c
    rw [le_separationDistance_iff, le_div_iff₀ zero_lt_two, mul_comm, hr.le_infsep_iff]
    simp only [Set.forall_mem_range, ne_eq, hx.eq_iff]

/-- Finitely many distinct centres, at least two, have positive separation distance. -/
theorem _root_.Function.Injective.separationDistance_pos {β : Type*} [MetricSpace β]
    [Finite ι] [Nontrivial ι] {x : ι → β} (hx : Function.Injective x) :
    0 < separationDistance x := by
  rw [hx.separationDistance_eq_infsep]
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact half_pos ((finite_range x).infsep_pos_iff_nontrivial.mpr
    ⟨_, mem_range_self i, _, mem_range_self j, hx.ne hij⟩)

end Separation

section FourierInf

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The infimum of the real part of the Fourier transform of `Φ` over the closed ball of radius
`R` about `0`; it is the junk value `0` for `R < 0`, where the ball is empty. -/
noncomputable def fourierInfOnBall (Φ : V → ℝ) (R : ℝ) : ℝ :=
  sInf ((fun ξ ↦ (𝓕 (fun x ↦ (Φ x : ℂ)) ξ).re) '' Metric.closedBall 0 R)

/-- The defining infimum of `fourierInfOnBall`. -/
theorem fourierInfOnBall_def (Φ : V → ℝ) (R : ℝ) :
    fourierInfOnBall Φ R =
      sInf ((fun ξ ↦ (𝓕 (fun x ↦ (Φ x : ℂ)) ξ).re) '' Metric.closedBall 0 R) := by
  rw [fourierInfOnBall]

/-- For a negative radius the ball is empty and `fourierInfOnBall` is the junk value `0`. -/
@[simp]
theorem fourierInfOnBall_of_neg (Φ : V → ℝ) {R : ℝ} (hR : R < 0) : fourierInfOnBall Φ R = 0 := by
  rw [fourierInfOnBall_def, Metric.closedBall_eq_empty.2 hR, image_empty, Real.sInf_empty]

/-- `fourierInfOnBall Φ R` is at most `Re 𝓕Φ(ξ)` for every `ξ` with `‖ξ‖ ≤ R`. -/
theorem fourierInfOnBall_le (Φ : V → ℝ) {R : ℝ} {ξ : V} (hξ : ‖ξ‖ ≤ R) :
    fourierInfOnBall Φ R ≤ (𝓕 (fun x ↦ (Φ x : ℂ)) ξ).re := by
  rw [fourierInfOnBall_def]
  exact csInf_le (bddBelow_fourier_re_image (fun x ↦ (Φ x : ℂ)) _)
    ⟨ξ, mem_closedBall_zero_iff.2 hξ, rfl⟩

/-- For `0 ≤ R`, `c ≤ fourierInfOnBall Φ R` exactly when `c ≤ Re 𝓕Φ(ξ)` for every `‖ξ‖ ≤ R`. -/
theorem le_fourierInfOnBall_iff (Φ : V → ℝ) {R c : ℝ} (hR : 0 ≤ R) :
    c ≤ fourierInfOnBall Φ R ↔ ∀ ξ : V, ‖ξ‖ ≤ R → c ≤ (𝓕 (fun x ↦ (Φ x : ℂ)) ξ).re := by
  rw [fourierInfOnBall_def, le_csInf_iff (bddBelow_fourier_re_image (fun x ↦ (Φ x : ℂ)) _)
    ⟨_, 0, Metric.mem_closedBall_self hR, rfl⟩]
  simp only [Set.forall_mem_image, mem_closedBall_zero_iff]

/-- `fourierInfOnBall Φ` is antitone on `[0, ∞)`: a larger ball has a smaller infimum. -/
theorem fourierInfOnBall_anti (Φ : V → ℝ) {R R' : ℝ} (hR : 0 ≤ R) (hRR' : R ≤ R') :
    fourierInfOnBall Φ R' ≤ fourierInfOnBall Φ R :=
  (le_fourierInfOnBall_iff Φ hR).2 fun _ hξ => fourierInfOnBall_le Φ (hξ.trans hRR')

end FourierInf

/-- The `(d + 1)`-th power form of Wendland's threshold bound: `π Γ(d/2 + 1)²/9 ≤ (r d)^{d+1}`
with `r = 6.38/12 = 319/600`, for `d ≥ 1`. -/
private theorem pi_mul_Gamma_sq_div_nine_le {d : ℕ} (hd : 1 ≤ d) :
    π * Real.Gamma (d / 2 + 1) ^ 2 / 9 ≤ (319 / 600 * d) ^ (d + 1) := by
  rcases hd.eq_or_lt with rfl | hd₂
  · -- `d = 1`: `Γ(3/2) = √π/2`, and `π²/36 ≤ (319/600)²` since `π < 3.15`.
    have hΓ : Real.Gamma ((1 : ℕ) / 2 + 1) ^ 2 = π / 4 := by
      rw [show ((1 : ℕ) : ℝ) / 2 + 1 = 3 / 2 by norm_num, Real.Gamma_three_halves,
        div_pow, Real.sq_sqrt Real.pi_pos.le]
      norm_num
    rw [hΓ]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  -- `d ≥ 2`: `Γ(d/2 + 1)² ≤ 4 dᵈ e^{-d}` by the Stirling-type upper bound, and
  -- `4π/9 ≤ r d (r e)ᵈ` with `r = 319/600`, since `(r e)ᵈ ≥ (r e)² ≥ 2`.
  have hd0 : (0 : ℝ) < d := by positivity
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd₂
  have hΓ := Real.Gamma_add_one_le_mul_rpow_mul_exp_neg one_lt_two (x := (d : ℝ) / 2)
    (by positivity)
  rw [show 2 * ((d : ℝ) / 2) = d by ring, show (2 : ℝ) / (2 - 1) = 2 by norm_num] at hΓ
  have h₁ : ((d : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (d : ℝ) ^ d := by
    rw [Real.rpow_div_two_sq hd0.le, Real.rpow_natCast]
  have h₂ : Real.exp (-((d : ℝ) / 2)) ^ 2 = (Real.exp 1 ^ d)⁻¹ := by
    rw [Real.exp_neg, inv_pow, ← Real.exp_one_rpow, Real.rpow_div_two_sq (Real.exp_pos 1).le,
      Real.rpow_natCast]
  have hsq : Real.Gamma (d / 2 + 1) ^ 2 ≤ 4 * ((d : ℝ) ^ d / Real.exp 1 ^ d) := by
    calc Real.Gamma (d / 2 + 1) ^ 2
        ≤ (2 * ((d : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-((d : ℝ) / 2)))) ^ 2 :=
          pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by positivity)).le hΓ 2
      _ = 4 * ((d : ℝ) ^ d / Real.exp 1 ^ d) := by
        rw [mul_pow, mul_pow, h₁, h₂]
        ring
  have he : 36 / 25 ≤ 319 / 600 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hre : 2 ≤ (319 / 600 * Real.exp 1) ^ d :=
    calc (2 : ℝ) ≤ (319 / 600 * Real.exp 1) ^ 2 := by nlinarith
      _ ≤ (319 / 600 * Real.exp 1) ^ d := pow_le_pow_right₀ (by linarith) hd₂
  have hkey : π * 4 / 9 ≤ 319 / 600 * d * (319 / 600 * Real.exp 1) ^ d := by
    nlinarith [Real.pi_lt_d2, mul_le_mul hd2 hre (by norm_num) hd0.le]
  calc π * Real.Gamma (d / 2 + 1) ^ 2 / 9 ≤ π * 4 / 9 * ((d : ℝ) ^ d / Real.exp 1 ^ d) := by
        nlinarith [Real.pi_pos]
    _ ≤ 319 / 600 * d * (319 / 600 * Real.exp 1) ^ d * ((d : ℝ) ^ d / Real.exp 1 ^ d) := by
        gcongr
    _ = (319 / 600 * d) ^ (d + 1) := by
        rw [mul_pow, pow_succ]
        field_simp
        ring

/-- **Wendland's threshold** (Wendland, Theorem 12.3, (12.3)): for every dimension `d ≥ 1`,
`12 (π Γ(d/2 + 1)²/9)^{1/(d+1)} ≤ 6.38 d`. -/
theorem twelve_mul_pi_mul_Gamma_sq_div_nine_rpow_le {d : ℕ} (hd : 1 ≤ d) :
    12 * (π * Real.Gamma (d / 2 + 1) ^ 2 / 9) ^ (1 / ((d : ℝ) + 1)) ≤ 6.38 * d := by
  -- Take `(d + 1)`-th roots in `pi_mul_Gamma_sq_div_nine_le`.
  have hexp : 1 / ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ)⁻¹ := by push_cast; ring
  have h := Real.rpow_le_rpow (by positivity) (pi_mul_Gamma_sq_div_nine_le hd)
    (by positivity : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at h
  rw [hexp]
  linarith

end TauCeti
