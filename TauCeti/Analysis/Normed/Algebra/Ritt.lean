/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Cycle
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.Poisson.InverseSquare
import TauCeti.Analysis.Normed.Operator.PowerBounded
import TauCeti.Analysis.Normed.Operator.Restrict

/-!
# The Ritt resolvent condition and power boundedness

An element `a` of a complex Banach algebra `A` satisfies the *Ritt resolvent condition* with
constant `C` if `z1 - a` is invertible for every `|z| > 1` and

`‖(z1 - a)⁻¹‖ ≤ C / |z - 1|` for `|z| > 1`.

The **Tadmor–Ritt theorem**, proved by Lyubich and by Nagy and Zemánek, says that such an element
is power bounded. Here it comes with the explicit bound `‖aⁿ‖ ≤ 3 C²` for every `n`
(`TauCeti.norm_pow_le_of_norm_resolvent_le`). For every radius `R > 1` the resolvent integrals of
the holomorphic calculus give, after an integration by parts,

`aⁿ = (2πi (n + 1))⁻¹ ∮_{|z| = R} zⁿ⁺¹ (z1 - a)⁻² dz`

(`TauCeti.circleIntegral_pow_succ_smul_resolvent_sq`). Estimating the squared resolvent by the
Ritt condition and computing the circle mean of `|z - 1|⁻²`, which is `(R² - 1)⁻¹` because the
Poisson kernel has mean one, gives

`‖aⁿ‖ ≤ C² Rⁿ⁺² / ((n + 1) (R² - 1))`

(`TauCeti.norm_pow_le_of_norm_resolvent_le_of_one_lt`, which needs only the spectrum in the open
disc of radius `R` and the bound on the circle `|z| = R`), and the radius `R = 1 + 1 / (n + 1)`
gives the uniform bound. No normalization `‖1‖ = 1` is assumed; in a nonzero algebra the case
`n = 0` shows `‖1‖ ≤ 3 C²`.

The invertibility of `z1 - a` for `|z| > 1` need not be assumed. Off the resolvent set the
resolvent is `0`, so the bound holds there trivially, but near a spectral point `w` the resolvent
is at least `‖1‖⁻¹ / |z - w|` (`spectrum.one_le_norm_resolvent_mul_norm_sub`); at a spectral
point of maximal modulus `|w| > 1` this contradicts the bound
(`TauCeti.spectrum_subset_closedBall_of_norm_resolvent_le`). So the Tadmor–Ritt theorem and its
consequences below assume only the bound.

The Ritt condition and the power bound are stable under similarity: for a unit `u`, the
resolvent of `u a u⁻¹` is `u (z1 - a)⁻¹ u⁻¹` (`spectrum.resolvent_units_conjugate`), so
`u a u⁻¹` satisfies the Ritt condition with constant `C ‖u‖ ‖u⁻¹‖`
(`TauCeti.norm_resolvent_units_conjugate_le_of_norm_resolvent_le`), and its powers are bounded by
`3 C² ‖u‖ ‖u⁻¹‖` (`TauCeti.norm_pow_units_conjugate_le_of_norm_resolvent_le`).

The resolvent bound and the power bound also pass to invariant subspaces of a bounded operator `T`
on a complex Banach space. For every `T`-invariant subspace `F`, closed or not, the resolvent of the
restriction `T|_F` has norm at most `C / |z - 1|` for `|z| > 1`: wherever `z1 - T|_F` is invertible
its inverse is the restriction of `(z1 - T)⁻¹`, and elsewhere the resolvent of `T|_F` is `0`
(`ContinuousLinearMap.norm_resolvent_restrict_le`,
`TauCeti.norm_resolvent_restrict_le_of_norm_resolvent_le`). If `F` is closed, then `z1 - T|_F` is
invertible for every `|z| > 1`, so `T|_F` satisfies the Ritt condition with the same constant. If
`F` is not closed, invertibility can fail. Since `‖(T|_F)ⁿ‖ ≤ ‖Tⁿ‖`, the powers
of `T|_F` are bounded by `3 C²` (`TauCeti.norm_pow_restrict_le_of_norm_resolvent_le`). For a
closed `F` the same comparison of powers and Gelfand's formula bound the spectral radius of `T|_F`
by that of `T`, so the spectrum of `T|_F` lies in the closed unit disc whenever the spectrum of `T`
does (`ContinuousLinearMap.spectralRadius_restrict_le` and
`ContinuousLinearMap.spectrum_restrict_subset_closedBall_of_spectrum_subset`).

The denominator `|z - 1|` is essential: the *Kreiss condition* `‖(z1 - a)⁻¹‖ ≤ C / (|z| - 1)` is
weaker, and on general Banach spaces does not imply a power bound uniform in `n`.

## References

* Yu. Lyubich, *Spectral localization, power boundedness and invariant subspaces under Ritt's
  type condition*, Studia Math. **134** (1999), 153–167.
* B. Nagy and J. Zemánek, *A resolvent condition implying power boundedness*, Studia Math.
  **134** (1999), 143–151.
* F. L. Schwenninger, *Functional calculus estimates for Tadmor–Ritt operators*, J. Math. Anal.
  Appl. **439** (2016), 103–124, arXiv:1507.00049, §1.1 (the history of the theorem and the
  comparison with the Kreiss condition).
* E. Tadmor, *The resolvent condition and uniform power boundedness*, Linear Algebra Appl. **80**
  (1986), 250–252 (on the growth of the powers under the Kreiss condition; see Schwenninger,
  §1.1).
-/

public section

noncomputable section

open Complex Metric Real Set

namespace TauCeti

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {a : A} {C : ℝ}

/-- If the spectrum of `a` lies in the open disc of radius `R > 0`, then the circle average of
`zⁿ⁺² (z1 - a)⁻²` over the circle of radius `R` is `(n + 1) aⁿ`. -/
private theorem circleAverage_pow_smul_resolvent_sq {R : ℝ} (hR : 0 < R)
    (hball : spectrum ℂ a ⊆ ball 0 R) (n : ℕ) :
    circleAverage (fun z ↦ z ^ (n + 2) • resolvent a z ^ 2) 0 R = (n + 1 : ℂ) • a ^ n := by
  have hcongr : EqOn (fun z : ℂ ↦ (z - 0)⁻¹ • z ^ (n + 2) • resolvent a z ^ 2)
      (fun z ↦ z ^ (n + 1) • resolvent a z ^ 2) (sphere 0 R) := fun z hz ↦ by
    have hz0 : z ≠ 0 := ne_zero_of_mem_sphere hR.ne' ⟨z, hz⟩
    dsimp only
    rw [sub_zero, smul_smul, pow_succ' z (n + 1), ← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
  rw [circleAverage_eq_circleIntegral hR.ne', circleIntegral.integral_congr hR.le hcongr,
    circleIntegral_pow_succ_smul_resolvent_sq hball, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]

omit [CompleteSpace A] in
/-- If `‖(z1 - a)⁻¹‖ ≤ C / |z - 1|` at a point `z` of the circle of radius `R`, then there the
integrand `zⁿ⁺² (z1 - a)⁻²` has norm at most `C² Rⁿ⁺² |z - 1|⁻²`. -/
private theorem norm_pow_smul_resolvent_sq_le {R : ℝ} (n : ℕ) {z : ℂ} (hz : ‖z‖ = R)
    (hres : ‖resolvent a z‖ ≤ C / ‖z - 1‖) :
    ‖z ^ (n + 2) • resolvent a z ^ 2‖ ≤ (R ^ (n + 2) * C ^ 2) • (‖z - 1‖ ^ 2)⁻¹ := by
  calc ‖z ^ (n + 2) • resolvent a z ^ 2‖ ≤ ‖z‖ ^ (n + 2) * ‖resolvent a z‖ ^ 2 := by
        rw [norm_smul, norm_pow]
        gcongr
        exact norm_pow_le' _ two_pos
    _ ≤ R ^ (n + 2) * (C / ‖z - 1‖) ^ 2 := by
        rw [hz]
        gcongr
        exact pow_nonneg (hz ▸ norm_nonneg z) _
    _ = (R ^ (n + 2) * C ^ 2) • (‖z - 1‖ ^ 2)⁻¹ := by
        rw [smul_eq_mul, div_pow, div_eq_mul_inv, mul_assoc]

/-- **The Ritt resolvent condition places the spectrum in the closed unit disc.** If
`‖(z1 - a)⁻¹‖ ≤ C / |z - 1|` for `|z| > 1`, where `resolvent a z = 0` off the resolvent set, then
`z1 - a` is invertible for every `|z| > 1`: near a spectral point `w` of maximal modulus the
resolvent grows like `‖1‖⁻¹ / |z - w|`, which the bound rules out when `|w| > 1`. -/
theorem spectrum_subset_closedBall_of_norm_resolvent_le
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent a z‖ ≤ C / ‖z - 1‖) :
    spectrum ℂ a ⊆ closedBall 0 1 := by
  intro w hw
  rw [mem_closedBall_zero_iff]
  by_contra! hw1
  -- A spectral point `w₀` of maximal modulus `ρ > 1`.
  obtain ⟨w₀, hw₀, hmax⟩ :=
    (spectrum.isCompact (𝕜 := ℂ) a).exists_isMaxOn ⟨w, hw⟩ continuous_norm.continuousOn
  set ρ := ‖w₀‖
  have hρ : 1 < ρ := hw1.trans_le (isMaxOn_iff.1 hmax w hw)
  have htw (t : ℝ) (ht : 1 < t) : ‖t • w₀‖ = t * ρ := norm_smul_of_nonneg (by linarith) w₀
  -- For `t > 1`, `z = t w₀` lies in the resolvent set, at distance `(t - 1) ρ` from `w₀`.
  have key (t : ℝ) (ht : 1 < t) : 1 ≤ C / ‖t • w₀ - 1‖ * ((t - 1) * ρ * ‖(1 : A)‖) :=
    (spectrum.one_le_norm_resolvent_mul_of_isMaxOn hw₀ hmax (norm_pos_iff.1 (by linarith)) ht).trans
      (mul_le_mul_of_nonneg_right (hres _ (by rw [htw t ht]; nlinarith))
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (norm_nonneg _)))
  -- The right side of `key` is `O(t - 1)`: letting `t → 1⁺` gives a contradiction.
  have hz1 (t : ℝ) (ht : 1 < t) : ρ - 1 ≤ ‖t • w₀ - 1‖ := by
    have := norm_sub_norm_le (t • w₀) 1
    rw [htw t ht, norm_one] at this
    nlinarith
  have hC : 0 ≤ C := by
    by_contra! hC
    have := key 2 one_lt_two
    have : C / ‖(2 : ℝ) • w₀ - 1‖ * ((2 - 1) * ρ * ‖(1 : A)‖) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hC.le (norm_nonneg _))
        (by positivity)
    linarith
  set K := ρ * ‖(1 : A)‖ * C
  have hK : 0 ≤ K := by positivity
  set δ := (ρ - 1) / (2 * (K + 1))
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have h1 : C / ‖(1 + δ) • w₀ - 1‖ ≤ C / (ρ - 1) :=
    div_le_div_of_nonneg_left hC (by linarith) (hz1 _ (by linarith))
  have h2 : C / (ρ - 1) * ((1 + δ - 1) * ρ * ‖(1 : A)‖) = K / (2 * (K + 1)) := by
    have : ρ - 1 ≠ 0 := by linarith
    simp only [δ, K]
    field_simp
    ring
  have h3 : K / (2 * (K + 1)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have := (key (1 + δ) (by linarith)).trans (mul_le_mul_of_nonneg_right h1
    (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (norm_nonneg _)))
  linarith

/-- **Power bounds from the Ritt resolvent condition, at a fixed radius.** Let `R > 1`, suppose
the spectrum of `a` lies in the open disc of radius `R`, and `‖(z1 - a)⁻¹‖ ≤ C / |z - 1|` on the
circle `|z| = R`. Then for every `n`, `‖aⁿ‖ ≤ C² Rⁿ⁺² / ((n + 1) (R² - 1))`. -/
theorem norm_pow_le_of_norm_resolvent_le_of_one_lt {R : ℝ} (hR : 1 < R)
    (hball : spectrum ℂ a ⊆ ball 0 R) (hres : ∀ z : ℂ, ‖z‖ = R → ‖resolvent a z‖ ≤ C / ‖z - 1‖)
    (n : ℕ) : ‖a ^ n‖ ≤ C ^ 2 * R ^ (n + 2) / ((n + 1) * (R ^ 2 - 1)) := by
  have hR0 : 0 < R := one_pos.trans hR
  have hnorm : ∀ z ∈ sphere (0 : ℂ) |R|, ‖z‖ = R := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm.mp hz, abs_of_pos hR0]
  have hne : ∀ z ∈ sphere (0 : ℂ) |R|, z - 1 ≠ 0 := fun z hz h ↦ by
    have hz := hnorm z hz
    rw [sub_eq_zero.mp h, norm_one] at hz
    exact hR.ne hz
  -- Both sides of the comparison of circle averages are continuous on the circle.
  have hcont : ContinuousOn (fun z ↦ ‖z ^ (n + 2) • resolvent a z ^ 2‖) (sphere (0 : ℂ) |R|) :=
    ((continuous_pow (n + 2)).continuousOn.smul (((spectrum.differentiableOn_resolvent a).mono
      (spectrum.sphere_subset_resolventSet hball (le_abs_self R))).continuousOn.pow 2)).norm
  have hcont' : ContinuousOn (fun z : ℂ ↦ (R ^ (n + 2) * C ^ 2) • (‖z - 1‖ ^ 2)⁻¹)
      (sphere (0 : ℂ) |R|) :=
    (ContinuousOn.fun_inv₀ (by fun_prop) fun z hz ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne z hz))).fun_const_smul _
  -- The circle mean of `|z - 1|⁻²` is `(R² - 1)⁻¹`: the Poisson kernel has mean one.
  have hmean : circleAverage (fun z : ℂ ↦ (‖z - 1‖ ^ 2)⁻¹) 0 R = (R ^ 2 - 1)⁻¹ := by
    rw [circleAverage_inv_norm_sub_sq_of_mem_ball (by simpa [abs_of_pos hR0] using hR),
      sub_zero, norm_one, one_pow]
  have hkey : (n + 1) * ‖a ^ n‖ ≤ R ^ (n + 2) * C ^ 2 * (R ^ 2 - 1)⁻¹ := by
    calc (n + 1) * ‖a ^ n‖ = ‖circleAverage (fun z ↦ z ^ (n + 2) • resolvent a z ^ 2) 0 R‖ := by
          rw [circleAverage_pow_smul_resolvent_sq hR0 hball, norm_smul]
          norm_cast
      _ ≤ circleAverage (fun z ↦ ‖z ^ (n + 2) • resolvent a z ^ 2‖) 0 R :=
          norm_circleAverage_le_circleAverage_norm
      _ ≤ circleAverage (fun z : ℂ ↦ (R ^ (n + 2) * C ^ 2) • (‖z - 1‖ ^ 2)⁻¹) 0 R :=
          circleAverage_mono hcont.circleIntegrable' hcont'.circleIntegrable' fun z hz ↦
            norm_pow_smul_resolvent_sq_le n (hnorm z hz) (hres z (hnorm z hz))
      _ = R ^ (n + 2) * C ^ 2 * (R ^ 2 - 1)⁻¹ := by
          rw [circleAverage_fun_smul, hmean, smul_eq_mul]
  have hR2 : 0 < R ^ 2 - 1 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc ‖a ^ n‖ * ((n + 1) * (R ^ 2 - 1)) = (n + 1) * ‖a ^ n‖ * (R ^ 2 - 1) := by ring
    _ ≤ R ^ (n + 2) * C ^ 2 * (R ^ 2 - 1)⁻¹ * (R ^ 2 - 1) := by gcongr
    _ = C ^ 2 * R ^ (n + 2) := by field_simp

/-- **The Tadmor–Ritt theorem.** Suppose the Ritt resolvent condition
`‖(z1 - a)⁻¹‖ ≤ C / |z - 1|` holds for `|z| > 1`. Then `‖aⁿ‖ ≤ 3 C²` for every `n`. No separate
hypothesis that `z1 - a` is invertible for `|z| > 1` is needed: the bound forces it
(`TauCeti.spectrum_subset_closedBall_of_norm_resolvent_le`). -/
theorem norm_pow_le_of_norm_resolvent_le
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent a z‖ ≤ C / ‖z - 1‖) (n : ℕ) :
    ‖a ^ n‖ ≤ 3 * C ^ 2 := by
  set m : ℝ := n + 1 with hm
  have hm0 : 0 < m := by positivity
  set R : ℝ := 1 + 1 / m with hR_def
  have hR : 1 < R := by
    rw [hR_def]
    linarith [one_div_pos.mpr hm0]
  refine (norm_pow_le_of_norm_resolvent_le_of_one_lt hR
    ((spectrum_subset_closedBall_of_norm_resolvent_le hres).trans (closedBall_subset_ball hR))
    (fun z hz ↦ hres z (hz ▸ hR)) n).trans ?_
  -- With `R = 1 + 1 / (n + 1)`, `(n + 1) (R² - 1) = R + 1` and `Rⁿ⁺¹ ≤ e < 3`.
  have hden : m * (R ^ 2 - 1) = R + 1 := by
    rw [hR_def]
    field_simp
    ring
  have hexp : R ^ (n + 1) ≤ Real.exp 1 := by
    calc R ^ (n + 1) ≤ Real.exp (1 / m) ^ (n + 1) := by
          gcongr
          rw [hR_def, add_comm]
          exact Real.add_one_le_exp _
      _ = Real.exp 1 := by
          rw [← Real.exp_natCast_mul]
          congr 1
          rw [hm]
          push_cast
          field_simp
  rw [hden, div_le_iff₀ (by positivity)]
  calc C ^ 2 * R ^ (n + 2) = C ^ 2 * (R ^ (n + 1) * R) := by ring
    _ ≤ C ^ 2 * (3 * R) := by
        gcongr
        exact hexp.trans Real.exp_one_lt_three.le
    _ ≤ 3 * C ^ 2 * (R + 1) := by nlinarith [sq_nonneg C]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
/-- **The Ritt condition under similarity.** If `‖(z1 - a)⁻¹‖ ≤ C / |z - 1|` at a point `z`, then
the conjugate `u a u⁻¹` by a unit `u` satisfies the same bound at `z` with constant
`C ‖u‖ ‖u⁻¹‖`; so it satisfies the Ritt condition with that constant if `a` does. Its spectrum
is that of `a` (`spectrum.units_conjugate`). -/
theorem norm_resolvent_units_conjugate_le_of_norm_resolvent_le [Algebra ℂ A] (u : Aˣ) {z : ℂ}
    (hres : ‖resolvent a z‖ ≤ C / ‖z - 1‖) :
    ‖resolvent (↑u * a * ↑u⁻¹) z‖ ≤ C * ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ / ‖z - 1‖ := by
  rw [spectrum.resolvent_units_conjugate]
  calc ‖↑u * resolvent a z * ↑u⁻¹‖ ≤ ‖(u : A)‖ * ‖resolvent a z‖ * ‖((u⁻¹ : Aˣ) : A)‖ :=
        norm_mul₃_le
    _ ≤ ‖(u : A)‖ * (C / ‖z - 1‖) * ‖((u⁻¹ : Aˣ) : A)‖ := by gcongr
    _ = C * ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ / ‖z - 1‖ := by ring

/-- **The Tadmor–Ritt bound under similarity.** If `a` satisfies the Ritt resolvent condition with
constant `C`, then the powers of the conjugate `u a u⁻¹` by a unit `u` are bounded by
`3 C² ‖u‖ ‖u⁻¹‖`. -/
theorem norm_pow_units_conjugate_le_of_norm_resolvent_le (u : Aˣ)
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent a z‖ ≤ C / ‖z - 1‖) (n : ℕ) :
    ‖(↑u * a * ↑u⁻¹) ^ n‖ ≤ 3 * C ^ 2 * ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ := by
  rw [Units.conj_pow]
  calc ‖↑u * a ^ n * ↑u⁻¹‖ ≤ ‖(u : A)‖ * ‖a ^ n‖ * ‖((u⁻¹ : Aˣ) : A)‖ := norm_mul₃_le
    _ ≤ ‖(u : A)‖ * (3 * C ^ 2) * ‖((u⁻¹ : Aˣ) : A)‖ := by
        gcongr
        exact norm_pow_le_of_norm_resolvent_le hres n
    _ = 3 * C ^ 2 * ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ := by ring

section RittRestriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E}
  {F : Submodule ℂ E}

/-- **The Ritt resolvent bound passes to invariant subspaces.** If a bounded operator `T` on a
complex Banach space satisfies the Ritt resolvent condition with constant `C` and `F` is a
`T`-invariant subspace, closed or not, then the resolvent of the restriction of `T` to `F` has norm
at most `C / |z - 1|` for `|z| > 1`. Where `z1 - T|_F` is invertible, its inverse is the restriction
of `(z1 - T)⁻¹`; elsewhere the resolvent of `T|_F` is `0`. The theorem does not say that `z1 - T|_F`
is invertible for `|z| > 1`, which can fail when `F` is not closed. -/
theorem norm_resolvent_restrict_le_of_norm_resolvent_le (hT : ∀ x ∈ F, T x ∈ F)
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent T z‖ ≤ C / ‖z - 1‖) (z : ℂ) (hz : 1 < ‖z‖) :
    ‖resolvent (T.restrict hT) z‖ ≤ C / ‖z - 1‖ := by
  have hzT : z ∈ resolventSet ℂ T := spectrum.notMem_iff.1 fun h ↦
    (mem_closedBall_zero_iff.1 (spectrum_subset_closedBall_of_norm_resolvent_le hres h)).not_gt hz
  exact (T.norm_resolvent_restrict_le hT hzT).trans (hres z hz)

/-- **The Tadmor–Ritt bound on invariant subspaces.** If a bounded operator `T` on a complex Banach
space satisfies the Ritt resolvent condition with constant `C`, then the powers of its restriction
to any `T`-invariant subspace are bounded by `3 C²`. -/
theorem norm_pow_restrict_le_of_norm_resolvent_le (hT : ∀ x ∈ F, T x ∈ F)
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent T z‖ ≤ C / ‖z - 1‖) (n : ℕ) :
    ‖T.restrict hT ^ n‖ ≤ 3 * C ^ 2 := by
  rw [T.pow_restrict n hT]
  exact ((T ^ n).opNorm_restrict_le _).trans (norm_pow_le_of_norm_resolvent_le hres n)

end RittRestriction

end TauCeti
