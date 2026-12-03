/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import TauCeti.MeasureTheory.Integral.Radial.SphereArea
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The Abel transform of real hyperbolic space

On real hyperbolic space `ℍ^{m+1}` in horospherical coordinates `(s, v) ∈ ℝ × ℝ^m`, a point at
height `s` and horocyclic coordinate `v` lies at distance `t` from the base point with
`cosh t = cosh s + |v|² e^{-s} / 2`, and the invariant volume is `e^{-ms} dv ds`. Integrating a
radial function `F(t)` over the horocycle at height `s`, normalized by `e^{-ms/2}`, gives the
**Abel transform**

`𝒜F(s) = e^{-ms/2} ∫_{ℝ^m} F(arcosh(cosh s + |v|² e^{-s} / 2)) dv` (`TauCeti.abelTransform`).

The spherical transform of `ℍ^{m+1}` is the Euclidean Fourier transform of `𝒜F`, and this is how
the Paley–Wiener theorem and the inversion of the spherical transform reduce to Euclidean
statements on the line. The definition only involves `F` on `[0, ∞)`, since `arcosh` takes values
there.

This file proves that `𝒜F` is even (`TauCeti.abelTransform_neg`), by the substitution
`v ↦ e^{-s} v`, and computes it in closed form for `m ≥ 1`. Polar coordinates in `v`, followed
by the substitution `u = cosh s + r² e^{-s} / 2`, give

`𝒜F(s) = ω_{m-1} 2^{m/2-1} ∫_{cosh s}^∞ F(arcosh u) (u - cosh s)^{m/2-1} du`,

with `ω_{m-1}` the area of the unit sphere of `ℝ^m` (`TauCeti.sphereArea`); in the radial
variable `u = cosh t` this is

`𝒜F(s) = ω_{m-1} 2^{m/2-1} ∫_{|s|}^∞ F(t) (cosh t - cosh s)^{m/2-1} sinh t dt`.

In `u = cosh s` the Abel transform is therefore a Weyl fractional integral of order `m/2` of
`u ↦ F(arcosh u)`. In particular a function `F` vanishing beyond `R` has `𝒜F` vanishing on
`|s| > R` (`TauCeti.abelTransform_eq_zero_of_lt_abs`). For the hyperbolic plane (`m = 1`) and
for hyperbolic three-space (`m = 2`) the closed forms are

`𝒜F(s) = √2 ∫_{|s|}^∞ F(t) (cosh t - cosh s)^{-1/2} sinh t dt` and
`𝒜F(s) = 2π ∫_{cosh s}^∞ F(arcosh u) du`,

and on `ℍ³` the function `e^{-cosh t}` has Abel transform `2π e^{-cosh s}`.

All identities hold for every `F`, without integrability hypotheses: each step is a change of
variables, which preserves the junk value `0` of a non-integrable Bochner integral.

## Main statements

* `TauCeti.abelTransform_neg`: `𝒜F(-s) = 𝒜F(s)`.
* `TauCeti.abelTransform_eq_integral_Ioi_cosh`: the closed form in `u = cosh t`.
* `TauCeti.abelTransform_eq_integral_Ioi_abs`: the closed form in the radius `t`.
* `TauCeti.abelTransform_eq_zero_of_lt_abs`, `TauCeti.support_abelTransform_subset`: support.
* `TauCeti.abelTransform_one`, `TauCeti.abelTransform_two`: the cases `ℍ²` and `ℍ³`.

## References

* G. Heckman, H. Schlichtkrull, *Harmonic Analysis and Special Functions on Symmetric Spaces*,
  Perspectives in Mathematics 16, Academic Press (1994), Part I, §5.4 (5.4.2)–(5.4.5),
  Theorem 5.4.2 and Proposition 5.4.3.
* J. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel (1984), §18.7 (18.7.12).
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer (1993), §9.1.5 (16)–(18) (horospherical coordinates).
-/

public section

noncomputable section

open MeasureTheory Real Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Abel transform** of real hyperbolic space `ℍ^{m+1}`: the integral of the radial function
`F` over the horocycle at height `s`, normalized by `e^{-ms/2}`,
`𝒜F(s) = e^{-ms/2} ∫_{ℝ^m} F(arcosh(cosh s + |v|² e^{-s} / 2)) dv`. -/
def abelTransform (m : ℕ) (F : ℝ → E) (s : ℝ) : E :=
  exp (-(m * s / 2)) • ∫ v : Fin m → ℝ, F (arcosh (cosh s + (∑ i, v i ^ 2) * exp (-s) / 2))

theorem abelTransform_def (m : ℕ) (F : ℝ → E) (s : ℝ) :
    abelTransform m F s =
      exp (-(m * s / 2)) • ∫ v : Fin m → ℝ, F (arcosh (cosh s + (∑ i, v i ^ 2) * exp (-s) / 2)) :=
  (rfl)

/-- **The Abel transform is even**: `𝒜F(-s) = 𝒜F(s)`. -/
theorem abelTransform_neg (m : ℕ) (F : ℝ → E) (s : ℝ) :
    abelTransform m F (-s) = abelTransform m F s := by
  set g : (Fin m → ℝ) → E := fun v ↦ F (arcosh (cosh s + (∑ i, v i ^ 2) * exp s / 2))
  have hsq : exp (-s) ^ 2 * exp s = exp (-s) := by
    rw [sq, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hscale : (∫ v : Fin m → ℝ, F (arcosh (cosh s + (∑ i, v i ^ 2) * exp (-s) / 2))) =
      ∫ v : Fin m → ℝ, g (exp (-s) • v) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [show (exp (-s) ^ 2 * ∑ i, v i ^ 2) * exp s = (∑ i, v i ^ 2) * exp (-s) by
      linear_combination (∑ i, v i ^ 2) * hsq]
  have hexp : |((exp (-s)) ^ m)⁻¹| = exp (m * s) := by
    rw [← exp_natCast_mul, ← exp_neg, abs_of_pos (exp_pos _)]
    ring_nf
  rw [abelTransform_def, abelTransform_def, hscale, Measure.integral_comp_smul,
    Module.finrank_fin_fun, hexp, smul_smul, ← exp_add, cosh_neg, neg_neg]
  congr 2
  ring

/-- The substitution `u = c + r² k / 2` in a radial integral of degree `m - 1`. -/
private theorem integral_Ioi_pow_smul_comp_add_sq {m : ℕ} (hm : m ≠ 0) {k : ℝ} (hk : 0 < k)
    (c : ℝ) (g : ℝ → E) :
    ∫ r in Ioi (0 : ℝ), r ^ (m - 1) • g (c + r ^ 2 * k / 2) =
      ((k / 2) ^ ((m : ℝ) / 2 - 1) * k)⁻¹ •
        ∫ u in Ioi c, (u - c) ^ ((m : ℝ) / 2 - 1) • g u := by
  set a : ℝ := (m : ℝ) / 2 - 1
  set φ : ℝ → ℝ := fun r ↦ c + r ^ 2 * k / 2
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (r * k) (Ioi 0) r := fun r _ ↦ by
    have := (((hasDerivAt_pow 2 r).mul_const k).div_const 2).const_add c
    convert this.hasDerivWithinAt using 1
    ring
  have hinj : InjOn φ (Ioi 0) := fun r hr r' hr' h ↦ by
    have : r ^ 2 = r' ^ 2 := by
      have := congrArg (fun u ↦ (u - c) * 2 / k) h
      simpa [φ, hk.ne'] using this
    exact (pow_left_inj₀ (le_of_lt hr) (le_of_lt hr') two_ne_zero).1 this
  have himage : φ '' Ioi 0 = Ioi c := by
    ext u
    refine ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨r, hr, rfl⟩
      have : 0 < r ^ 2 * k / 2 := by have := hr.out; positivity
      exact lt_add_of_pos_right c this
    · have hu' : 0 < 2 * (u - c) / k := by have := sub_pos.2 hu.out; positivity
      refine ⟨√(2 * (u - c) / k), Real.sqrt_pos.2 hu', ?_⟩
      simp only [φ, Real.sq_sqrt hu'.le]
      field_simp
      ring
  have hpt : ∀ r ∈ Ioi (0 : ℝ), |r * k| • ((φ r - c) ^ a • g (φ r)) =
      ((k / 2) ^ a * k) • (r ^ (m - 1) • g (φ r)) := fun r hr ↦ by
    have hr : 0 < r := hr
    have hφ : φ r - c = r ^ 2 * (k / 2) := by simp only [φ]; ring
    have hm1 : (((m - 1 : ℕ) : ℝ)) = 2 * a + 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hm)]; simp only [a]; ring
    rw [smul_smul, smul_smul, hφ, abs_of_pos (by positivity), mul_rpow (by positivity)
      (by positivity), ← rpow_natCast r 2, ← rpow_mul hr.le, ← rpow_natCast r (m - 1), hm1,
      rpow_add_one hr.ne']
    congr 1
    push_cast
    ring
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    setIntegral_congr_fun measurableSet_Ioi hpt, integral_smul, inv_smul_smul₀]
  positivity

/-- **The Abel transform in closed form**, in the variable `u = cosh t`: for `m ≥ 1`,
`𝒜F(s) = ω_{m-1} 2^{m/2-1} ∫_{cosh s}^∞ (u - cosh s)^{m/2-1} F(arcosh u) du`. -/
theorem abelTransform_eq_integral_Ioi_cosh {m : ℕ} (hm : m ≠ 0) (F : ℝ → E) (s : ℝ) :
    abelTransform m F s = (sphereArea m * 2 ^ ((m : ℝ) / 2 - 1)) •
      ∫ u in Ioi (cosh s), (u - cosh s) ^ ((m : ℝ) / 2 - 1) • F (arcosh u) := by
  have hk : (exp (-s) / 2) ^ ((m : ℝ) / 2 - 1) * exp (-s) =
      exp (-(m * s / 2)) / 2 ^ ((m : ℝ) / 2 - 1) := by
    rw [div_rpow (exp_pos _).le zero_le_two, ← exp_mul, div_mul_eq_mul_div, ← exp_add]
    congr 2
    ring
  rw [abelTransform_def, integral_fun_sum_sq hm
      (fun q ↦ F (arcosh (cosh s + q * exp (-s) / 2))),
    integral_Ioi_pow_smul_comp_add_sq hm (exp_pos (-s)) (cosh s) (fun u ↦ F (arcosh u)), hk,
    smul_smul, smul_smul]
  congr 1
  have : exp (-(m * s / 2)) ≠ 0 := (exp_pos _).ne'
  field_simp

/-- **The Abel transform in closed form**, in the radius `t`: for `m ≥ 1`,
`𝒜F(s) = ω_{m-1} 2^{m/2-1} ∫_{|s|}^∞ (cosh t - cosh s)^{m/2-1} sinh t F(t) dt`. -/
theorem abelTransform_eq_integral_Ioi_abs {m : ℕ} (hm : m ≠ 0) (F : ℝ → E) (s : ℝ) :
    abelTransform m F s = (sphereArea m * 2 ^ ((m : ℝ) / 2 - 1)) •
      ∫ t in Ioi |s|, ((cosh t - cosh s) ^ ((m : ℝ) / 2 - 1) * sinh t) • F t := by
  have himage : cosh '' Ioi |s| = Ioi (cosh s) := by
    ext u
    refine ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨t, ht, rfl⟩
      have ht : |s| < t := ht
      exact cosh_lt_cosh.2 (by rwa [abs_of_pos ((abs_nonneg s).trans_lt ht)])
    · have hu : cosh s < u := hu
      have h1 : 1 ≤ u := (one_le_cosh s).trans hu.le
      refine ⟨arcosh u, ?_, cosh_arcosh h1⟩
      rw [mem_Ioi, ← arcosh_cosh (abs_nonneg s), cosh_abs]
      exact (arcosh_lt_arcosh (cosh_pos s) (zero_lt_one.trans_le h1)).2 hu
  have hderiv : ∀ t ∈ Ioi |s|, HasDerivWithinAt cosh (sinh t) (Ioi |s|) t :=
    fun t _ ↦ (hasDerivAt_cosh t).hasDerivWithinAt
  have hinj : InjOn cosh (Ioi |s|) :=
    cosh_injOn.mono fun t ht ↦ (abs_nonneg s).trans (le_of_lt ht)
  rw [abelTransform_eq_integral_Ioi_cosh hm, ← himage,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht : 0 < t := (abs_nonneg s).trans_lt ht
  rw [abs_of_pos (sinh_pos_iff.2 ht), arcosh_cosh ht.le, smul_smul, mul_comm (sinh t)]

/-- An `F` vanishing beyond `R` has Abel transform vanishing on `|s| > R`. -/
theorem abelTransform_eq_zero_of_lt_abs {F : ℝ → E} {R : ℝ} (hF : ∀ t, R < t → F t = 0)
    (m : ℕ) {s : ℝ} (hs : R < |s|) : abelTransform m F s = 0 := by
  have h0 : (fun v : Fin m → ℝ ↦ F (arcosh (cosh s + (∑ i, v i ^ 2) * exp (-s) / 2))) =
      fun _ ↦ 0 := funext fun v ↦ by
    refine hF _ (hs.trans_le ?_)
    have hq : 0 ≤ (∑ i, v i ^ 2) * exp (-s) / 2 := by positivity
    rw [← arcosh_cosh (abs_nonneg s), cosh_abs]
    exact (arcosh_le_arcosh (cosh_pos s) (by positivity)).2 (le_add_of_nonneg_right hq)
  rw [abelTransform_def, h0, integral_zero, smul_zero]

/-- **Support of the Abel transform**: if `F` vanishes beyond `R`, then `𝒜F` is supported in
`[-R, R]`. -/
theorem support_abelTransform_subset {F : ℝ → E} {R : ℝ} (hF : Function.support F ⊆ Iic R)
    (m : ℕ) : Function.support (abelTransform m F) ⊆ Icc (-R) R := fun s hs ↦ by
  rw [mem_Icc, ← abs_le]
  by_contra h
  refine hs (abelTransform_eq_zero_of_lt_abs (fun t ht ↦ ?_) m (not_le.1 h))
  by_contra hFt
  exact not_le.2 ht (hF hFt)

/-- **The Abel transform of the hyperbolic plane** (`m = 1`):
`𝒜F(s) = √2 ∫_{|s|}^∞ (cosh t - cosh s)^{-1/2} sinh t F(t) dt`. -/
theorem abelTransform_one (F : ℝ → E) (s : ℝ) :
    abelTransform 1 F s =
      √2 • ∫ t in Ioi |s|, ((cosh t - cosh s) ^ (-(1 / 2) : ℝ) * sinh t) • F t := by
  have ha : ((1 : ℕ) : ℝ) / 2 - 1 = -(1 / 2) := by norm_num
  have h2 : sphereArea 1 * 2 ^ (-(1 / 2) : ℝ) = √2 := by
    rw [sphereArea_one, rpow_neg zero_le_two, ← sqrt_eq_rpow]
    have h := Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
    have hs : √2 ≠ 0 := by positivity
    field_simp
    linarith
  rw [abelTransform_eq_integral_Ioi_abs one_ne_zero, ha, h2]

/-- **The Abel transform of hyperbolic three-space** (`m = 2`):
`𝒜F(s) = 2π ∫_{cosh s}^∞ F(arcosh u) du`. -/
theorem abelTransform_two (F : ℝ → E) (s : ℝ) :
    abelTransform 2 F s = (2 * π) • ∫ u in Ioi (cosh s), F (arcosh u) := by
  have ha : ((2 : ℕ) : ℝ) / 2 - 1 = 0 := by norm_num
  simp_rw [abelTransform_eq_integral_Ioi_cosh two_ne_zero, ha, rpow_zero, one_smul, mul_one,
    sphereArea_two]

/-- On `ℍ³` the radial function `e^{-cosh t}` has Abel transform `2π e^{-cosh s}`. -/
theorem abelTransform_two_exp_neg_cosh (s : ℝ) :
    abelTransform 2 (fun t ↦ exp (-cosh t)) s = 2 * π * exp (-cosh s) := by
  rw [abelTransform_two, smul_eq_mul, ← integral_exp_neg_Ioi]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [cosh_arcosh ((one_le_cosh s).trans (le_of_lt hu))]

end TauCeti
