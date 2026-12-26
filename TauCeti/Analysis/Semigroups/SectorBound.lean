/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sectorial resolvent bounds from a gap estimate

Let `S t`, `t ≥ 0`, be contractions of a complex normed space, thought of as `S t = exp (-t A)`.
A vector `x` in the domain of `A`, with `y = A x`, enters only through its orbit: `S 0 x = x` and
the derivative of `t ↦ S t x` at `t ≥ 0` is `-S t y`. This file bounds `x` by `z x - A x`, that is,
it bounds the resolvent `(z - A)⁻¹` from above, for `z` outside a sector about the positive real
axis.

* `neg_re_mul_norm_le_norm_smul_sub`: contractivity alone gives
  `-Re z * ‖x‖ ≤ ‖z x - y‖`.
* `abs_mul_norm_le_of_forall_norm_le_mul_norm_add`: if in addition `‖x‖ ≤ M ‖x + S t x‖` for all
  `t ≥ 0`, then `|s| * ‖x‖ ≤ π M ‖i s x - y‖` for real `s`. The orbit rotated by `exp (i s t)`
  reaches `-S t x` at time `t = π / |s|`, and the gap estimate bounds its distance to `x` from
  below.
* `sin_arctan_mul_norm_mul_norm_le_of_forall_norm_le_mul_norm_add`: with `L = π M`
  and `θ = arctan (2 L)`, the estimate `sin θ * ‖z‖ * ‖x‖ ≤ 2 L ‖z x - y‖` holds for
  `θ ≤ |arg z|`.

The gap estimate thus makes `A` sectorial of angle less than `π / 2`, which is how analyticity of
the semigroup is obtained. The two bounds on the half-plane and on the imaginary axis fit
together with no loss, since `1 / cos θ = 2 L / sin θ`, so no maximum principle is used and the
space need not be complete.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.26–7.4.27, pp. 127–128.
* T. Kato, *A characterization of holomorphic semigroups*, Proc. Amer. Math. Soc. 25 (1970),
  495–498.
-/

public section

open Complex Set
open scoped Real

namespace TauCeti.Semigroups

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {S : ℝ → F →ₗ[ℂ] F} {x y : F}

/-- The rotated orbit `t ↦ exp (t z) S t x` has derivative `exp (t z) S t (z x - y)`, so its
distance to `x` is at most `‖z x - y‖` times the integral of `exp (t * Re z)`. -/
private theorem norm_exp_smul_apply_sub_le (hS : ∀ t, 0 ≤ t → ∀ v, ‖S t v‖ ≤ ‖v‖)
    (hS0 : S 0 x = x)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun u ↦ S u x) (-S t y) (Ici 0) t) (z : ℂ)
    {B : ℝ → ℝ} (hB0 : B 0 = 0) (hB : ∀ t, HasDerivAt B (Real.exp (t * z.re)) t)
    {t : ℝ} (ht : 0 ≤ t) : ‖exp (t * z) • S t x - x‖ ≤ B t * ‖z • x - y‖ := by
  have hderiv (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (fun u : ℝ ↦ exp (u * z) • S u x - x)
        (exp (u * z) • S u (z • x - y)) (Ici 0) u := by
    have he : HasDerivAt (fun u : ℝ ↦ exp (u * z)) (exp (u * z) * z) u := by
      simpa using ((hasDerivAt_id' u).ofReal_comp.mul_const z).cexp
    refine ((he.hasDerivWithinAt.smul (hd u hu)).sub_const x).congr_deriv ?_
    simp only [map_sub, map_smul, smul_sub, smul_neg, smul_smul]
    abel
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (fun u hu ↦ (hderiv u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu ↦ (hderiv u hu.1).mono (Ici_subset_Ici.2 hu.1)) (by simp [hS0, hB0])
    (fun u ↦ (hB u).mul_const _) (fun u hu ↦ ?_) ⟨ht, le_rfl⟩
  rw [norm_smul, norm_exp, re_ofReal_mul]
  gcongr
  exact hS u hu.1 _

/-- **Contractive semigroups in the left half-plane.** If the operators `S t`, `t ≥ 0`, are
contractions and the orbit of `x` has derivative `-S t y`, then `-Re z * ‖x‖ ≤ ‖z x - y‖`. For
`S t = exp (-t A)` and `y = A x` this is the bound `1 / |Re z|` for the resolvent of `A` at `z`
with `Re z < 0`. -/
theorem neg_re_mul_norm_le_norm_smul_sub (hS : ∀ t, 0 ≤ t → ∀ v, ‖S t v‖ ≤ ‖v‖)
    (hS0 : S 0 x = x)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun u ↦ S u x) (-S t y) (Ici 0) t) (z : ℂ) :
    -z.re * ‖x‖ ≤ ‖z • x - y‖ := by
  rcases le_or_gt 0 z.re with hz | hz
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hz) (norm_nonneg x)).trans
      (norm_nonneg _)
  -- Compare the rotated orbit at times zero and one.
  have hB (t : ℝ) : HasDerivAt (fun t ↦ (Real.exp (t * z.re) - 1) / z.re)
      (Real.exp (t * z.re)) t := by
    have h := ((((hasDerivAt_id t).mul_const z.re).exp).sub_const 1).div_const z.re
    simpa [mul_div_assoc, div_self hz.ne] using h
  have h := norm_exp_smul_apply_sub_le hS hS0 hd z (by simp) hB zero_le_one
  have hexp : Real.exp z.re < 1 := Real.exp_lt_one_iff.2 hz
  have hone : ‖exp z • S 1 x‖ ≤ Real.exp z.re * ‖x‖ := by
    rw [norm_smul, norm_exp]
    gcongr
    exact hS 1 zero_le_one x
  have htri : ‖x‖ ≤ ‖exp z • S 1 x‖ + ‖exp z • S 1 x - x‖ := by
    simpa using norm_sub_le (exp z • S 1 x) (exp z • S 1 x - x)
  simp only [ofReal_one, one_mul] at h
  have hmain : (1 - Real.exp z.re) * ‖x‖ ≤ (1 - Real.exp z.re) * (‖z • x - y‖ / -z.re) := by
    calc (1 - Real.exp z.re) * ‖x‖ ≤ (Real.exp z.re - 1) / z.re * ‖z • x - y‖ := by linarith
      _ = _ := by field_simp; ring
  have hle := le_of_mul_le_mul_left hmain (sub_pos.2 hexp)
  rwa [le_div_iff₀ (neg_pos.2 hz), mul_comm] at hle

/-- **The imaginary axis.** Let `S t`, `t ≥ 0`, be contractions such that the orbit of `x` has
derivative `-S t y`. If `‖x‖ ≤ M ‖x + S t x‖` for all `t ≥ 0`, then
`|s| * ‖x‖ ≤ π M ‖i s x - y‖` for every real `s`. For `S t = exp (-t A)` and `y = A x` this is
the bound `π M / |s|` for the resolvent of `A` at `i s`. -/
theorem abs_mul_norm_le_of_forall_norm_le_mul_norm_add
    (hS : ∀ t, 0 ≤ t → ∀ v, ‖S t v‖ ≤ ‖v‖) (hS0 : S 0 x = x)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun u ↦ S u x) (-S t y) (Ici 0) t) {M : ℝ}
    (hM : 0 ≤ M) (hgap : ∀ t, 0 ≤ t → ‖x‖ ≤ M * ‖x + S t x‖) (s : ℝ) :
    |s| * ‖x‖ ≤ π * M * ‖(s * I) • x - y‖ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [abs_zero, zero_mul]
    positivity
  have hs' : |s| ≠ 0 := abs_ne_zero.2 hs
  have ht : 0 ≤ π / |s| := by positivity
  -- At time `π / |s|` the rotation factor is `-1`.
  have hexp : exp ((π / |s| : ℝ) * (s * I)) = -1 := by
    rcases abs_cases s with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, ← mul_assoc, ← ofReal_mul, div_mul_cancel₀ _ hs, exp_pi_mul_I]
    · rw [h, ← mul_assoc, ← ofReal_mul, div_neg, neg_mul, div_mul_cancel₀ _ hs, ofReal_neg,
        neg_mul, exp_neg, exp_pi_mul_I, inv_neg, inv_one]
  have h := norm_exp_smul_apply_sub_le hS hS0 hd (s * I) (B := fun t ↦ t) rfl
    (fun t ↦ by simpa using hasDerivAt_id' t) ht
  have hnorm : ‖x + S (π / |s|) x‖ ≤ π / |s| * ‖(s * I) • x - y‖ := by
    rwa [hexp, neg_one_smul, ← neg_add', norm_neg, add_comm] at h
  calc |s| * ‖x‖ ≤ |s| * (M * (π / |s| * ‖(s * I) • x - y‖)) := by
        gcongr
        exact (hgap _ ht).trans (by gcongr)
    _ = |s| / |s| * (π * M * ‖(s * I) • x - y‖) := by ring
    _ = π * M * ‖(s * I) • x - y‖ := by rw [div_self hs', one_mul]

/-- **The sector.** Let `S t`, `t ≥ 0`, be contractions such that the orbit of `x` has derivative
`-S t y`, and let `‖x‖ ≤ M ‖x + S t x‖` for all `t ≥ 0`. With `L = π M` and `θ = arctan (2 L)`,
`sin θ * ‖z‖ * ‖x‖ ≤ 2 L ‖z x - y‖` whenever `θ ≤ |arg z|`. For `S t = exp (-t A)` and `y = A x`
this is the bound `2 L / (sin θ ‖z‖)` for the resolvent of `A` outside the open sector of
half-angle `θ` about the positive real axis. -/
theorem sin_arctan_mul_norm_mul_norm_le_of_forall_norm_le_mul_norm_add
    (hS : ∀ t, 0 ≤ t → ∀ v, ‖S t v‖ ≤ ‖v‖) (hS0 : S 0 x = x)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun u ↦ S u x) (-S t y) (Ici 0) t) {M : ℝ}
    (hM : 0 ≤ M) (hgap : ∀ t, 0 ≤ t → ‖x‖ ≤ M * ‖x + S t x‖) {z : ℂ}
    (hz : Real.arctan (2 * (π * M)) ≤ |z.arg|) :
    Real.sin (Real.arctan (2 * (π * M))) * ‖z‖ * ‖x‖ ≤ 2 * (π * M) * ‖z • x - y‖ := by
  set L : ℝ := π * M
  have hL : 0 ≤ L := by positivity
  set θ : ℝ := Real.arctan (2 * L)
  have hcos : 0 < Real.cos θ := Real.cos_arctan_pos _
  have hsin : Real.sin θ = 2 * L * Real.cos θ := by
    rw [← Real.tan_arctan (2 * L), Real.tan_mul_cos hcos.ne']
  have hre : z.re ≤ ‖z‖ * Real.cos θ := by
    rw [← norm_mul_cos_arg z, ← Real.cos_abs z.arg]
    gcongr
    exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.arctan_nonneg.2 (by positivity))
      (abs_arg_le_pi z) hz
  rcases le_total (‖z‖ * Real.cos θ) (-z.re) with hneg | hneg
  · -- Close to the negative real axis contractivity suffices, because `sin θ = 2 L cos θ`.
    calc Real.sin θ * ‖z‖ * ‖x‖ = 2 * L * (‖z‖ * Real.cos θ * ‖x‖) := by rw [hsin]; ring
      _ ≤ 2 * L * ‖z • x - y‖ := by
        gcongr
        exact (mul_le_mul_of_nonneg_right hneg (norm_nonneg x)).trans
          (neg_re_mul_norm_le_norm_smul_sub hS hS0 hd z)
  · -- Otherwise perturb the bound at `i Im z` by the real part of `z`.
    have habs : |z.re| ≤ ‖z‖ * Real.cos θ := abs_le'.2 ⟨hre, hneg⟩
    have him : Real.sin θ * ‖z‖ ≤ |z.im| := by
      refine le_of_sq_le_sq ?_ (abs_nonneg _)
      have hre2 : z.re ^ 2 ≤ (‖z‖ * Real.cos θ) ^ 2 := sq_le_sq.2 (habs.trans (le_abs_self _))
      calc (Real.sin θ * ‖z‖) ^ 2 = ‖z‖ ^ 2 - (‖z‖ * Real.cos θ) ^ 2 := by
            rw [mul_pow, Real.sin_sq]; ring
        _ ≤ ‖z‖ ^ 2 - z.re ^ 2 := by linarith
        _ = |z.im| ^ 2 := by rw [sq_norm_sub_sq_re, sq_abs]
    have haxis := abs_mul_norm_le_of_forall_norm_le_mul_norm_add hS hS0 hd hM hgap z.im
    have hshift : ‖(z.im * I) • x - y‖ ≤ ‖z • x - y‖ + |z.re| * ‖x‖ := by
      have heq : (z.im * I) • x - y = (z • x - y) - (z.re : ℂ) • x := by
        conv_rhs => enter [1, 1, 1]; rw [← re_add_im z]
        rw [add_smul]
        abel
      rw [heq]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul, norm_real, Real.norm_eq_abs]
    have hbound : Real.sin θ * ‖z‖ * ‖x‖ ≤
        L * ‖z • x - y‖ + Real.sin θ * ‖z‖ * ‖x‖ / 2 := by
      calc Real.sin θ * ‖z‖ * ‖x‖ ≤ |z.im| * ‖x‖ := by gcongr
        _ ≤ L * (‖z • x - y‖ + ‖z‖ * Real.cos θ * ‖x‖) := by
          refine haxis.trans (mul_le_mul_of_nonneg_left (hshift.trans ?_) hL)
          gcongr
        _ = L * ‖z • x - y‖ + Real.sin θ * ‖z‖ * ‖x‖ / 2 := by rw [hsin]; ring
    linarith

end TauCeti.Semigroups
