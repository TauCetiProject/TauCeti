/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Cycle
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.Poisson.InverseSquare

/-!
# The Ritt resolvent condition and power boundedness

An element `a` of a complex Banach algebra `A` satisfies the *Ritt resolvent condition* with
constant `C` if `z1 - a` is invertible for every `|z| > 1` and

`‖(z1 - a)⁻¹‖ ≤ C / |z - 1|` for `|z| > 1`.

The **Tadmor–Ritt theorem** says that such an element is power bounded:
`‖aⁿ‖ ≤ 3 C²` for every `n` (`TauCeti.norm_pow_le_of_norm_resolvent_le`). For every radius
`R > 1` the resolvent integrals of the holomorphic calculus give, after an integration by parts,

`aⁿ = (2πi (n + 1))⁻¹ ∮_{|z| = R} zⁿ⁺¹ (z1 - a)⁻² dz`

(`TauCeti.circleIntegral_pow_succ_smul_resolvent_sq`). Estimating the squared resolvent by the
Ritt condition and computing the circle mean of `|z - 1|⁻²`, which is `(R² - 1)⁻¹` because the
Poisson kernel has mean one, gives

`‖aⁿ‖ ≤ C² Rⁿ⁺² / ((n + 1) (R² - 1))`

(`TauCeti.norm_pow_le_of_norm_resolvent_le_of_one_lt`), and the radius `R = 1 + 1 / (n + 1)`
gives the uniform bound. No normalization `‖1‖ = 1` is assumed; in a nonzero algebra the case
`n = 0` shows `‖1‖ ≤ 3 C²`.

The Ritt condition and the power bound are stable under similarity: for a unit `u`, the
resolvent of `u a u⁻¹` is `u (z1 - a)⁻¹ u⁻¹` (`spectrum.resolvent_units_conjugate`), so
`u a u⁻¹` satisfies the Ritt condition with constant `C ‖u‖ ‖u⁻¹‖`
(`TauCeti.norm_resolvent_units_conjugate_le_of_norm_resolvent_le`), and its powers are bounded by
`3 C² ‖u‖ ‖u⁻¹‖` (`TauCeti.norm_pow_units_conjugate_le_of_norm_resolvent_le`).

They also pass to closed invariant subspaces of a bounded operator `T` on a complex Banach space.
If the powers of `T` are bounded, then for `|z| > 1` the resolvent of `T` is the sum of the Neumann
series `∑ z⁻⁽ⁿ⁺¹⁾ Tⁿ` (`spectrum.hasSum_resolvent_of_norm_pow_le`), so it maps every closed
`T`-invariant subspace `F` into itself, `z` lies in the resolvent set of the restriction `T|_F`
(`TauCeti.mem_resolventSet_restrict_of_norm_pow_le`), and the resolvent of `T|_F` is the
restriction of the resolvent of `T` (`TauCeti.resolvent_restrict_of_norm_pow_le`). By the
Tadmor–Ritt theorem this applies to every `T` satisfying the Ritt condition, and then `T|_F`
satisfies the Ritt condition with the same constant
(`TauCeti.norm_resolvent_restrict_le_of_norm_resolvent_le`); its powers are bounded by `3 C²`
(`TauCeti.norm_pow_restrict_le_of_norm_resolvent_le`).

The denominator `|z - 1|` is essential: the *Kreiss condition* `‖(z1 - a)⁻¹‖ ≤ C / (|z| - 1)` is
weaker, and on general Banach spaces does not imply a power bound uniform in `n`.

## References

* E. Tadmor, *The resolvent condition and uniform power boundedness*, Linear Algebra Appl. **80**
  (1986), 250–252.
* F. L. Schwenninger, *On functional calculus estimates*, PhD thesis, University of Twente
  (2015), §1.1.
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
/-- Under the Ritt resolvent condition, on the circle of radius `R > 1` the integrand
`zⁿ⁺² (z1 - a)⁻²` has norm at most `C² Rⁿ⁺² |z - 1|⁻²`. -/
private theorem norm_pow_smul_resolvent_sq_le
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent a z‖ ≤ C / ‖z - 1‖) {R : ℝ} (hR : 1 < R) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ = R) :
    ‖z ^ (n + 2) • resolvent a z ^ 2‖ ≤ (R ^ (n + 2) * C ^ 2) • (‖z - 1‖ ^ 2)⁻¹ := by
  calc ‖z ^ (n + 2) • resolvent a z ^ 2‖ ≤ ‖z‖ ^ (n + 2) * ‖resolvent a z‖ ^ 2 := by
        rw [norm_smul, norm_pow]
        gcongr
        exact norm_pow_le' _ two_pos
    _ ≤ R ^ (n + 2) * (C / ‖z - 1‖) ^ 2 := by
        rw [hz]
        gcongr
        exact hres z (hz ▸ hR)
    _ = (R ^ (n + 2) * C ^ 2) • (‖z - 1‖ ^ 2)⁻¹ := by
        rw [smul_eq_mul, div_pow, div_eq_mul_inv, mul_assoc]

/-- **Power bounds from the Ritt resolvent condition, at a fixed radius.** Suppose the spectrum
of `a` lies in the closed unit disc and `‖(z1 - a)⁻¹‖ ≤ C / |z - 1|` for `|z| > 1`. Then for every
`R > 1` and every `n`, `‖aⁿ‖ ≤ C² Rⁿ⁺² / ((n + 1) (R² - 1))`. -/
theorem norm_pow_le_of_norm_resolvent_le_of_one_lt (hσ : spectrum ℂ a ⊆ closedBall 0 1)
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent a z‖ ≤ C / ‖z - 1‖) {R : ℝ} (hR : 1 < R) (n : ℕ) :
    ‖a ^ n‖ ≤ C ^ 2 * R ^ (n + 2) / ((n + 1) * (R ^ 2 - 1)) := by
  have hR0 : 0 < R := one_pos.trans hR
  have hball : spectrum ℂ a ⊆ ball 0 R := hσ.trans (closedBall_subset_ball hR)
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
            norm_pow_smul_resolvent_sq_le hres hR n (hnorm z hz)
      _ = R ^ (n + 2) * C ^ 2 * (R ^ 2 - 1)⁻¹ := by
          rw [circleAverage_fun_smul, hmean, smul_eq_mul]
  have hR2 : 0 < R ^ 2 - 1 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc ‖a ^ n‖ * ((n + 1) * (R ^ 2 - 1)) = (n + 1) * ‖a ^ n‖ * (R ^ 2 - 1) := by ring
    _ ≤ R ^ (n + 2) * C ^ 2 * (R ^ 2 - 1)⁻¹ * (R ^ 2 - 1) := by gcongr
    _ = C ^ 2 * R ^ (n + 2) := by field_simp

/-- **The Tadmor–Ritt theorem.** Suppose the spectrum of `a` lies in the closed unit disc, that is,
`z1 - a` is invertible for every `|z| > 1`, and the Ritt resolvent condition
`‖(z1 - a)⁻¹‖ ≤ C / |z - 1|` holds for `|z| > 1`. Then `‖aⁿ‖ ≤ 3 C²` for every `n`. -/
theorem norm_pow_le_of_norm_resolvent_le (hσ : spectrum ℂ a ⊆ closedBall 0 1)
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent a z‖ ≤ C / ‖z - 1‖) (n : ℕ) :
    ‖a ^ n‖ ≤ 3 * C ^ 2 := by
  set m : ℝ := n + 1 with hm
  have hm0 : 0 < m := by positivity
  set R : ℝ := 1 + 1 / m with hR_def
  have hR : 1 < R := by
    rw [hR_def]
    linarith [one_div_pos.mpr hm0]
  refine (norm_pow_le_of_norm_resolvent_le_of_one_lt hσ hres hR n).trans ?_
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

omit [CompleteSpace A] in
/-- **The Ritt condition under similarity.** If `‖(z1 - a)⁻¹‖ ≤ C / |z - 1|` for `|z| > 1`, then
the conjugate `u a u⁻¹` by a unit `u` satisfies the same condition with constant
`C ‖u‖ ‖u⁻¹‖`. Its spectrum is that of `a` (`spectrum.units_conjugate`). -/
theorem norm_resolvent_units_conjugate_le_of_norm_resolvent_le (u : Aˣ)
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent a z‖ ≤ C / ‖z - 1‖) (z : ℂ) (hz : 1 < ‖z‖) :
    ‖resolvent (↑u * a * ↑u⁻¹) z‖ ≤ C * ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ / ‖z - 1‖ := by
  rw [spectrum.resolvent_units_conjugate]
  calc ‖↑u * resolvent a z * ↑u⁻¹‖ ≤ ‖(u : A)‖ * ‖resolvent a z‖ * ‖((u⁻¹ : Aˣ) : A)‖ :=
        norm_mul₃_le
    _ ≤ ‖(u : A)‖ * (C / ‖z - 1‖) * ‖((u⁻¹ : Aˣ) : A)‖ := by gcongr; exact hres z hz
    _ = C * ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ / ‖z - 1‖ := by ring

/-- **The Tadmor–Ritt bound under similarity.** If `a` satisfies the Ritt resolvent condition with
constant `C`, then the powers of the conjugate `u a u⁻¹` by a unit `u` are bounded by
`3 C² ‖u‖ ‖u⁻¹‖`. -/
theorem norm_pow_units_conjugate_le_of_norm_resolvent_le (u : Aˣ)
    (hσ : spectrum ℂ a ⊆ closedBall 0 1)
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent a z‖ ≤ C / ‖z - 1‖) (n : ℕ) :
    ‖(↑u * a * ↑u⁻¹) ^ n‖ ≤ 3 * C ^ 2 * ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ := by
  rw [Units.conj_pow]
  calc ‖↑u * a ^ n * ↑u⁻¹‖ ≤ ‖(u : A)‖ * ‖a ^ n‖ * ‖((u⁻¹ : Aˣ) : A)‖ := norm_mul₃_le
    _ ≤ ‖(u : A)‖ * (3 * C ^ 2) * ‖((u⁻¹ : Aˣ) : A)‖ := by
        gcongr
        exact norm_pow_le_of_norm_resolvent_le hσ hres n
    _ = 3 * C ^ 2 * ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ := by ring

section Restriction

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {T : E →L[𝕜] E} {F : Submodule 𝕜 E} {M : ℝ}

/-- If the powers of a bounded operator `T` are bounded, then for `‖z‖ > 1` its resolvent
`(z - T)⁻¹` maps every closed `T`-invariant subspace `F` into itself: it is the sum of the Neumann
series `∑ z⁻⁽ⁿ⁺¹⁾ Tⁿ`, each of whose partial sums preserves `F`. -/
theorem resolvent_apply_mem_of_norm_pow_le (hF : IsClosed (F : Set E)) (hT : ∀ x ∈ F, T x ∈ F)
    (hM : ∀ n : ℕ, ‖T ^ n‖ ≤ M) {z : 𝕜} (hz : 1 < ‖z‖) {x : E} (hx : x ∈ F) :
    resolvent T z x ∈ F := by
  have hpow : ∀ n : ℕ, (T ^ n) x ∈ F := fun n ↦ by
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa [pow_succ'] using hT _ ih
  have hs := (spectrum.hasSum_resolvent_of_norm_pow_le hM hz).mapL
    (ContinuousLinearMap.apply 𝕜 E x)
  refine hF.mem_of_tendsto hs.tendsto_sum_nat (Filter.Eventually.of_forall fun N ↦
    F.sum_mem fun n _ ↦ ?_)
  simpa using F.smul_mem (z⁻¹ ^ (n + 1)) (hpow n)

/-- If the powers of a bounded operator `T` are bounded, `F` is a closed `T`-invariant subspace
and `‖z‖ > 1`, then `z - T|_F` is a unit whose inverse is the restriction of the resolvent of
`T`. -/
private theorem exists_units_restrict_of_norm_pow_le (hF : IsClosed (F : Set E))
    (hT : ∀ x ∈ F, T x ∈ F) (hM : ∀ n : ℕ, ‖T ^ n‖ ≤ M) {z : 𝕜} (hz : 1 < ‖z‖) :
    ∃ u : (F →L[𝕜] F)ˣ, (u : F →L[𝕜] F) = algebraMap 𝕜 (F →L[𝕜] F) z - T.restrict hT ∧
      ((u⁻¹ : (F →L[𝕜] F)ˣ) : F →L[𝕜] F) =
        (resolvent T z).restrict fun _ hx ↦ resolvent_apply_mem_of_norm_pow_le hF hT hM hz hx := by
  have hu : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) z - T) :=
    spectrum.mem_resolventSet_iff.mp (spectrum.mem_resolventSet_of_norm_pow_le hM hz)
  have h₁ := Ring.mul_inverse_cancel _ hu
  have h₂ := Ring.inverse_mul_cancel _ hu
  refine ⟨⟨algebraMap 𝕜 (F →L[𝕜] F) z - T.restrict hT,
    (resolvent T z).restrict fun _ hx ↦ resolvent_apply_mem_of_norm_pow_le hF hT hM hz hx,
    ?_, ?_⟩, rfl, rfl⟩
  · ext x
    simpa [resolvent] using congr($h₁ x)
  · ext x
    simpa [resolvent] using congr($h₂ x)

/-- If the powers of a bounded operator `T` are bounded and `F` is a closed `T`-invariant
subspace, then every `‖z‖ > 1` lies in the resolvent set of the restriction of `T` to `F`. -/
theorem mem_resolventSet_restrict_of_norm_pow_le (hF : IsClosed (F : Set E))
    (hT : ∀ x ∈ F, T x ∈ F) (hM : ∀ n : ℕ, ‖T ^ n‖ ≤ M) {z : 𝕜} (hz : 1 < ‖z‖) :
    z ∈ resolventSet 𝕜 (T.restrict hT) := by
  obtain ⟨u, hu, -⟩ := exists_units_restrict_of_norm_pow_le hF hT hM hz
  exact spectrum.mem_resolventSet_iff.mpr (hu ▸ u.isUnit)

/-- If the powers of a bounded operator `T` are bounded and `F` is a closed `T`-invariant
subspace, then for `‖z‖ > 1` the resolvent of the restriction of `T` to `F` is the restriction of
the resolvent of `T`. -/
theorem resolvent_restrict_of_norm_pow_le (hF : IsClosed (F : Set E)) (hT : ∀ x ∈ F, T x ∈ F)
    (hM : ∀ n : ℕ, ‖T ^ n‖ ≤ M) {z : 𝕜} (hz : 1 < ‖z‖) :
    resolvent (T.restrict hT) z =
      (resolvent T z).restrict fun _ hx ↦ resolvent_apply_mem_of_norm_pow_le hF hT hM hz hx := by
  obtain ⟨u, hu, hu'⟩ := exists_units_restrict_of_norm_pow_le hF hT hM hz
  rw [resolvent, ← hu, Ring.inverse_unit, hu']

end Restriction

section RittRestriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E}
  {F : Submodule ℂ E}

/-- If a bounded operator `T` on a complex Banach space satisfies the Ritt resolvent condition and
`F` is a closed `T`-invariant subspace, then the spectrum of the restriction of `T` to `F` lies in
the closed unit disc. -/
theorem spectrum_restrict_subset_closedBall_of_norm_resolvent_le (hF : IsClosed (F : Set E))
    (hT : ∀ x ∈ F, T x ∈ F) (hσ : spectrum ℂ T ⊆ closedBall 0 1)
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent T z‖ ≤ C / ‖z - 1‖) :
    spectrum ℂ (T.restrict hT) ⊆ closedBall 0 1 := fun z hz ↦ by
  by_contra h
  rw [mem_closedBall_zero_iff, not_le] at h
  exact spectrum.notMem_iff.mpr
    (mem_resolventSet_restrict_of_norm_pow_le hF hT (norm_pow_le_of_norm_resolvent_le hσ hres) h) hz

/-- **The Ritt condition passes to closed invariant subspaces.** If a bounded operator `T` on a
complex Banach space satisfies the Ritt resolvent condition with constant `C` and `F` is a closed
`T`-invariant subspace, then the restriction of `T` to `F` satisfies the Ritt resolvent condition
with the same constant `C`. -/
theorem norm_resolvent_restrict_le_of_norm_resolvent_le (hF : IsClosed (F : Set E))
    (hT : ∀ x ∈ F, T x ∈ F) (hσ : spectrum ℂ T ⊆ closedBall 0 1)
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent T z‖ ≤ C / ‖z - 1‖) (z : ℂ) (hz : 1 < ‖z‖) :
    ‖resolvent (T.restrict hT) z‖ ≤ C / ‖z - 1‖ := by
  rw [resolvent_restrict_of_norm_pow_le hF hT (norm_pow_le_of_norm_resolvent_le hσ hres) hz]
  refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (resolvent T z)) fun x ↦ ?_).trans
    (hres z hz)
  rw [← Submodule.norm_coe, ContinuousLinearMap.coe_restrict_apply]
  exact (resolvent T z).le_opNorm x

/-- **The Tadmor–Ritt bound on invariant subspaces.** If a bounded operator `T` on a complex Banach
space satisfies the Ritt resolvent condition with constant `C`, then the powers of its restriction
to any `T`-invariant subspace are bounded by `3 C²`. -/
theorem norm_pow_restrict_le_of_norm_resolvent_le (hT : ∀ x ∈ F, T x ∈ F)
    (hσ : spectrum ℂ T ⊆ closedBall 0 1)
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent T z‖ ≤ C / ‖z - 1‖) (n : ℕ) :
    ‖T.restrict hT ^ n‖ ≤ 3 * C ^ 2 := by
  have hpow : ∀ x : F, (((T.restrict hT) ^ n) x : E) = (T ^ n) x := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, ih]
  refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T ^ n)) fun x ↦ ?_).trans
    (norm_pow_le_of_norm_resolvent_le hσ hres n)
  rw [← Submodule.norm_coe, hpow]
  exact (T ^ n).le_opNorm x

end RittRestriction

end TauCeti
