/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.WeylFractionalIntegral
public import TauCeti.Geometry.Hyperbolic.AbelTransform
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Inversion of the Abel transform of real hyperbolic space

Read in the variable `u = cosh s`, the Abel transform `TauCeti.abelTransform m F` of
`ℍ^{m+1}` is a Weyl fractional integral: with `G(u) = F(arcosh u)` and
`W^a G(c) = Γ(a)⁻¹ ∫_c^∞ (w - c)^{a-1} G(w) dw` (`TauCeti.weylFractionalIntegral`),
`𝒜F(s) = (2π)^{m/2} W^{m/2} G(cosh s)`, since `ω_{m-1} Γ(m/2) = 2π^{m/2}` for the area
`ω_{m-1}` of the unit sphere `S^{m-1}`.

The semigroup law `W^a W^b = W^{a+b}` and the inversion `(-d/du)^k W^k = id` of `W^k` for a
natural number `k` then invert the Abel transform without the Paley–Wiener theorem. For even
`m = 2k` (odd dimension `n = m + 1`), `k` derivatives invert `𝒜`; for odd `m = 2k + 1` (even
dimension), one further Weyl integral of order `1/2` and `k + 1` derivatives invert it, which for
`m = 1` is Abel's inversion formula.

## Main results

* `TauCeti.abelTransform_eq_weylFractionalIntegral`: `𝒜F(s) = (2π)^{m/2} W^{m/2} G(cosh s)`.
* `TauCeti.abelTransform_inversion_even`: `F(t) = (-1)^k (2π)^{-k} (d/du)^k 𝒜F` at `u = cosh t`
  for `m = 2k`.
* `TauCeti.abelTransform_inversion_odd`:
  `F(t) = (-1)^{k+1} (2π)^{-m/2} (d/du)^{k+1} W^{1/2} 𝒜F` at `u = cosh t` for `m = 2k + 1`.

Here `𝒜F` is read as a function of `u = cosh s` on `[1, ∞)`, and `F` is continuous on `[0, ∞)`
and vanishes beyond some `R`.

## References

* G. Heckman, H. Schlichtkrull, *Harmonic Analysis and Special Functions on Symmetric Spaces*,
  Academic Press, 1994, Part I §5.4, (5.4.2)–(5.4.5), Theorem 5.4.2 and Proposition 5.4.3,
  pp. 83–84.
-/

public section

noncomputable section

open MeasureTheory Real Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Abel transform is a Weyl fractional integral**: for `m ≥ 1`, in the variable
`u = cosh s`, `𝒜F(s) = (2π)^{m/2} W^{m/2} G(cosh s)` with `G(u) = F(arcosh u)`. -/
theorem abelTransform_eq_weylFractionalIntegral {m : ℕ} (hm : m ≠ 0) (F : ℝ → E) (s : ℝ) :
    abelTransform m F s = (2 * π) ^ ((m : ℝ) / 2) •
      weylFractionalIntegral ((m : ℝ) / 2) (fun u ↦ F (arcosh u)) (cosh s) := by
  have hm' : (((m - 1 : ℕ) : ℝ) + 1) / 2 = (m : ℝ) / 2 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hm)]
    ring
  have hΓ : Gamma ((m : ℝ) / 2) ≠ 0 :=
    (Gamma_pos_of_pos (by have := Nat.pos_of_ne_zero hm; positivity)).ne'
  rw [abelTransform_eq_integral_Ioi_cosh hm, weylFractionalIntegral_def, smul_smul,
    roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, hm']
  congr 1
  rw [mul_rpow zero_le_two pi_pos.le, rpow_sub zero_lt_two, rpow_one]
  field_simp

omit [NormedSpace ℝ E] in
/-- `G(u) = F(arcosh u)` is continuous on `[1, ∞)` for `F` continuous on `[0, ∞)`. -/
private theorem continuousOn_comp_arcosh {F : ℝ → E} (hF : ContinuousOn F (Ici 0)) :
    ContinuousOn (fun u ↦ F (arcosh u)) (Ici 1) :=
  hF.comp continuousOn_arcosh fun _ hu ↦ arcosh_nonneg hu

omit [NormedSpace ℝ E] in
/-- `G(u) = F(arcosh u)` vanishes beyond `cosh R` when `F` vanishes beyond `R`. -/
private theorem comp_arcosh_eq_zero {F : ℝ → E} {R : ℝ} (hFR : ∀ t, R < t → F t = 0) (w : ℝ)
    (hw : cosh R < w) : F (arcosh w) = 0 := by
  refine hFR _ ((le_abs_self R).trans_lt ?_)
  rw [← arcosh_cosh (abs_nonneg R), cosh_abs,
    arcosh_lt_arcosh (cosh_pos R) ((cosh_pos R).trans hw)]
  exact hw

/-- On `[1, ∞)`, the Abel transform read in `u = cosh s` is `(2π)^{m/2} W^{m/2} G`. -/
private theorem eqOn_abelTransform_arcosh {m : ℕ} (hm : m ≠ 0) (F : ℝ → E) :
    EqOn (fun u ↦ abelTransform m F (arcosh u))
      ((2 * π) ^ ((m : ℝ) / 2) • weylFractionalIntegral ((m : ℝ) / 2) (fun u ↦ F (arcosh u)))
      (Ici 1) := fun u hu ↦ by
  simp only [Pi.smul_apply, abelTransform_eq_weylFractionalIntegral hm, cosh_arcosh hu]

/-- **Inversion of the Abel transform in odd dimension** `n = m + 1 = 2k + 1` (even `m = 2k`,
`k ≥ 1`): for `F` continuous on `[0, ∞)` and vanishing beyond some `R`,
`F(t) = (-1)^k (2π)^{-k} (d/du)^k 𝒜F` at `u = cosh t`, with `𝒜F` read as a function of
`u = cosh s` on `[1, ∞)`. For `k = 0` this is `𝒜F(s) = F(|s|)` on `ℍ¹`. -/
theorem abelTransform_inversion_even [CompleteSpace E] (k : ℕ) {F : ℝ → E} {R : ℝ}
    (hF : ContinuousOn F (Ici 0)) (hFR : ∀ t, R < t → F t = 0) {t : ℝ} (ht : 0 ≤ t) :
    F t = ((-1) ^ k * (2 * π) ^ (-(k : ℝ))) •
      iteratedDerivWithin k (fun u ↦ abelTransform (2 * k) F (arcosh u)) (Ici 1) (cosh t) := by
  have hc : cosh t ∈ Ici 1 := one_le_cosh t
  rcases eq_or_ne k 0 with rfl | hk
  · simp [arcosh_cosh ht, abs_of_nonneg ht]
  have hk2 : (((2 * k : ℕ) : ℝ) / 2) = k := by push_cast; ring
  have h := iteratedDerivWithin_congr (n := k)
    (eqOn_abelTransform_arcosh (by omega : 2 * k ≠ 0) F) hc
  rw [h, hk2, iteratedDerivWithin_const_smul_field,
    iteratedDerivWithin_weylFractionalIntegral_natCast hk (continuousOn_comp_arcosh hF)
      (comp_arcosh_eq_zero hFR) hc, arcosh_cosh ht, smul_smul, smul_smul]
  have h2π : (2 * π) ^ (-(k : ℝ)) * (2 * π) ^ (k : ℝ) = 1 := by
    rw [← rpow_add (by positivity), neg_add_cancel, rpow_zero]
  have h1 : (-1 : ℝ) ^ k * (2 * π) ^ (-(k : ℝ)) * (2 * π) ^ (k : ℝ) * (-1) ^ k = 1 := by
    rw [show (-1 : ℝ) ^ k * (2 * π) ^ (-(k : ℝ)) * (2 * π) ^ (k : ℝ) * (-1) ^ k =
      ((-1) ^ k * (-1) ^ k) * ((2 * π) ^ (-(k : ℝ)) * (2 * π) ^ (k : ℝ)) by ring, h2π, ← mul_pow]
    norm_num
  rw [h1, one_smul]

/-- **Inversion of the Abel transform in even dimension** `n = m + 1 = 2k + 2` (odd
`m = 2k + 1`): for `F` continuous on `[0, ∞)` and vanishing beyond some `R`, one further Weyl
integral of order `1/2` and `k + 1` derivatives invert `𝒜`,
`F(t) = (-1)^{k+1} (2π)^{-m/2} (d/du)^{k+1} W^{1/2} 𝒜F` at `u = cosh t`, with `𝒜F` read as a
function of `u = cosh s` on `[1, ∞)`. For `m = 1` this is Abel's inversion formula. -/
theorem abelTransform_inversion_odd [CompleteSpace E] (k : ℕ) {F : ℝ → E} {R : ℝ}
    (hF : ContinuousOn F (Ici 0)) (hFR : ∀ t, R < t → F t = 0) {t : ℝ} (ht : 0 ≤ t) :
    F t = ((-1) ^ (k + 1) * (2 * π) ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2))) •
      iteratedDerivWithin (k + 1) (weylFractionalIntegral (1 / 2)
        (fun u ↦ abelTransform (2 * k + 1) F (arcosh u))) (Ici 1) (cosh t) := by
  set m := 2 * k + 1 with hm
  have hc : cosh t ∈ Ici 1 := one_le_cosh t
  have hG := continuousOn_comp_arcosh hF
  have hGM := comp_arcosh_eq_zero hFR
  have hW : EqOn (weylFractionalIntegral (1 / 2) fun u ↦ abelTransform m F (arcosh u))
      ((2 * π) ^ ((m : ℝ) / 2) • weylFractionalIntegral ((k + 1 : ℕ) : ℝ)
        (fun u ↦ F (arcosh u))) (Ici 1) := fun c hc' ↦ by
    have hcongr := weylFractionalIntegral_congr (c := c)
      (fun w hw ↦ eqOn_abelTransform_arcosh (by omega : m ≠ 0) F
        (mem_Ici.2 ((mem_Ici.1 hc').trans hw.le))) (1 / 2)
    rw [hcongr, weylFractionalIntegral_smul, weylFractionalIntegral_weylFractionalIntegral
      (by norm_num) (by positivity) hG hGM hc', Pi.smul_apply]
    congr 2
    rw [hm]
    push_cast
    ring
  rw [iteratedDerivWithin_congr hW hc, iteratedDerivWithin_const_smul_field,
    iteratedDerivWithin_weylFractionalIntegral_natCast (Nat.succ_ne_zero k) hG hGM hc,
    arcosh_cosh ht, smul_smul, smul_smul]
  have h2π : (2 * π) ^ (-((m : ℝ) / 2)) * (2 * π) ^ ((m : ℝ) / 2) = 1 := by
    rw [← rpow_add (by positivity), neg_add_cancel, rpow_zero]
  have h1 : (-1 : ℝ) ^ (k + 1) * (2 * π) ^ (-((m : ℝ) / 2)) * (2 * π) ^ ((m : ℝ) / 2) *
      (-1) ^ (k + 1) = 1 := by
    rw [show (-1 : ℝ) ^ (k + 1) * (2 * π) ^ (-((m : ℝ) / 2)) * (2 * π) ^ ((m : ℝ) / 2) *
      (-1) ^ (k + 1) = ((-1) ^ (k + 1) * (-1) ^ (k + 1)) *
        ((2 * π) ^ (-((m : ℝ) / 2)) * (2 * π) ^ ((m : ℝ) / 2)) by ring, h2π, ← mul_pow]
    norm_num
  rw [h1, one_smul]

end TauCeti
