/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Generalized
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Analysis.Asymptotics.Expansion.LogCoordinate
import TauCeti.Analysis.Asymptotics.Expansion.Subsequence
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LargeArgument
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.RayIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# Auxiliary functions of the generalized sine and cosine integrals

The auxiliary functions of DLMF §8.21(vii),

`f(a, z) = si(a, z) cos z − ci(a, z) sin z` and `g(a, z) = si(a, z) sin z + ci(a, z) cos z`,

for complex `a` and `z`. They separate the oscillation of `si(a, z)` and `ci(a, z)` from the
algebraic behaviour for large `z`. All results come from

`g(a, z) ± i f(a, z) = e^{∓iz} e^{±πia/2} Γ(a, z e^{∓πi/2})`

and the properties of the incomplete Gamma function `Γ(a, ·)` on the logarithmic plane: its
derivative gives the integrals over `(0, ∞)` with the kernels `sin t` and `cos t`, its Laplace
integral along the rays `arg t = ±π/2` gives the integrals with the kernel `e^{−zt}`, and its
expansion for large argument in the sector `|ph| ≤ 3π/2 − δ` gives the expansions in
`|ph z| ≤ π − δ`.

## Main definitions

* `TauCeti.generalizedSinIntegralAuxF`, `TauCeti.generalizedSinIntegralAuxG`: the functions
  `f(a, z)` and `g(a, z)` (DLMF 8.21.18–8.21.19).

## Main results

* `TauCeti.generalizedSinIntegralTail_eq_aux`, `TauCeti.generalizedCosIntegralTail_eq_aux`:
  DLMF 8.21.20–8.21.21, `si` and `ci` in terms of `f` and `g`.
* `TauCeti.generalizedSinIntegralAuxG_add_I_mul_auxF`,
  `TauCeti.generalizedSinIntegralAuxG_sub_I_mul_auxF`: the relation with `Γ(a, ·)` above.
* `TauCeti.generalizedSinIntegralAuxF_one_left`, `TauCeti.generalizedSinIntegralAuxG_one_left` and
  `TauCeti.generalizedSinIntegralAuxF_zero_left`, `TauCeti.generalizedSinIntegralAuxG_zero_left`:
  the values at `a = 1`, which are `1` and `0`, and at `a = 0`, in terms of `Ci(z)` and `si(z)`.
* `TauCeti.tendsto_integral_sin_mul_add_cpow_generalizedSinIntegralAuxF`,
  `TauCeti.tendsto_integral_cos_mul_add_cpow_generalizedSinIntegralAuxG`: DLMF 8.21.22–8.21.23,
  `f(a, z) = ∫₀^∞ sin t (t + z)^{a−1} dt` and `g(a, z) = ∫₀^∞ cos t (t + z)^{a−1} dt` as improper
  integrals, for `z ∈ slitPlane` and `Re a < 1`.
* `TauCeti.generalizedSinIntegralAuxF_eq_integral`,
  `TauCeti.generalizedSinIntegralAuxG_eq_integral`: DLMF 8.21.24–8.21.25, for `Re z > 0`.
* `TauCeti.hasAsymptoticExpansion_generalizedSinIntegralAuxF`,
  `TauCeti.hasAsymptoticExpansion_generalizedSinIntegralAuxG`: DLMF 8.21.26–8.21.27, as `z → ∞` in
  `|ph z| ≤ π − δ`.

## References

* *NIST Digital Library of Mathematical Functions*, §8.21(vii)–(viii),
  <https://dlmf.nist.gov/8.21.vii>.

The definitions and the statements follow B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/IncompleteGamma/SineCosine/SphericalParts.lean` and
`DLMF/IncompleteGamma/SineCosine/SphericalSeries.lean`; the proofs are written for Tau Ceti's
incomplete Gamma API.
-/

public section

noncomputable section

open Asymptotics Bornology Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-! ### Definitions -/

/-- The auxiliary function `f(a, z) = si(a, z) cos z − ci(a, z) sin z` (DLMF 8.21.18). -/
def generalizedSinIntegralAuxF (a z : ℂ) : ℂ :=
  generalizedSinIntegralTail a z * Complex.cos z - generalizedCosIntegralTail a z * Complex.sin z

/-- The defining formula DLMF 8.21.18. -/
theorem generalizedSinIntegralAuxF_def (a z : ℂ) :
    generalizedSinIntegralAuxF a z =
      generalizedSinIntegralTail a z * Complex.cos z -
        generalizedCosIntegralTail a z * Complex.sin z :=
  (rfl)

/-- The auxiliary function `g(a, z) = si(a, z) sin z + ci(a, z) cos z` (DLMF 8.21.19). -/
def generalizedSinIntegralAuxG (a z : ℂ) : ℂ :=
  generalizedSinIntegralTail a z * Complex.sin z + generalizedCosIntegralTail a z * Complex.cos z

/-- The defining formula DLMF 8.21.19. -/
theorem generalizedSinIntegralAuxG_def (a z : ℂ) :
    generalizedSinIntegralAuxG a z =
      generalizedSinIntegralTail a z * Complex.sin z +
        generalizedCosIntegralTail a z * Complex.cos z :=
  (rfl)

/-- **DLMF 8.21.20**: `si(a, z) = f(a, z) cos z + g(a, z) sin z`. -/
theorem generalizedSinIntegralTail_eq_aux (a z : ℂ) :
    generalizedSinIntegralTail a z =
      generalizedSinIntegralAuxF a z * Complex.cos z +
        generalizedSinIntegralAuxG a z * Complex.sin z := by
  rw [generalizedSinIntegralAuxF_def, generalizedSinIntegralAuxG_def]
  linear_combination -generalizedSinIntegralTail a z * Complex.sin_sq_add_cos_sq z

/-- **DLMF 8.21.21**: `ci(a, z) = −f(a, z) sin z + g(a, z) cos z`. -/
theorem generalizedCosIntegralTail_eq_aux (a z : ℂ) :
    generalizedCosIntegralTail a z =
      -generalizedSinIntegralAuxF a z * Complex.sin z +
        generalizedSinIntegralAuxG a z * Complex.cos z := by
  rw [generalizedSinIntegralAuxF_def, generalizedSinIntegralAuxG_def]
  linear_combination -generalizedCosIntegralTail a z * Complex.sin_sq_add_cos_sq z

/-- `f(a, ·)` and `g(a, ·)` through `Γ(a, ·)`, upper sign:
`g(a, z) + i f(a, z) = e^{−iz} e^{πia/2} Γ(a, z e^{−πi/2})`. -/
theorem generalizedSinIntegralAuxG_add_I_mul_auxF (a z : ℂ) :
    generalizedSinIntegralAuxG a z + I * generalizedSinIntegralAuxF a z =
      cexp (-(I * z)) *
        (cexp (π * I * a / 2) * upperIncompleteGammaLog a (Complex.log z - π * I / 2)) := by
  rw [← generalizedCosIntegralTail_add_I_mul_generalizedSinIntegralTail,
    generalizedSinIntegralAuxF_def, generalizedSinIntegralAuxG_def,
    show -(I * z) = -z * I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  linear_combination generalizedSinIntegralTail a z * Complex.sin z * I_sq

/-- `f(a, ·)` and `g(a, ·)` through `Γ(a, ·)`, lower sign:
`g(a, z) − i f(a, z) = e^{iz} e^{−πia/2} Γ(a, z e^{πi/2})`. -/
theorem generalizedSinIntegralAuxG_sub_I_mul_auxF (a z : ℂ) :
    generalizedSinIntegralAuxG a z - I * generalizedSinIntegralAuxF a z =
      cexp (I * z) *
        (cexp (-(π * I * a / 2)) * upperIncompleteGammaLog a (Complex.log z + π * I / 2)) := by
  rw [← generalizedCosIntegralTail_sub_I_mul_generalizedSinIntegralTail,
    generalizedSinIntegralAuxF_def, generalizedSinIntegralAuxG_def,
    mul_comm I z, Complex.exp_mul_I]
  linear_combination generalizedSinIntegralTail a z * Complex.sin z * I_sq

/-! ### The orders `0` and `1` -/

/-- `f(1, z) = 1` for `z ≠ 0`. -/
theorem generalizedSinIntegralAuxF_one_left {z : ℂ} (hz : z ≠ 0) :
    generalizedSinIntegralAuxF 1 z = 1 := by
  rw [generalizedSinIntegralAuxF_def, generalizedSinIntegralTail_one_left hz,
    generalizedCosIntegralTail_one_left hz]
  linear_combination Complex.sin_sq_add_cos_sq z

/-- `g(1, z) = 0` for `z ≠ 0`. -/
theorem generalizedSinIntegralAuxG_one_left {z : ℂ} (hz : z ≠ 0) :
    generalizedSinIntegralAuxG 1 z = 0 := by
  rw [generalizedSinIntegralAuxG_def, generalizedSinIntegralTail_one_left hz,
    generalizedCosIntegralTail_one_left hz]
  ring

/-- `f(0, z) = Ci(z) sin z − si(z) cos z` for `z ≠ 0`: at `a = 0`, `f(a, z)` is the auxiliary
function `f(z)` of the sine and cosine integrals (DLMF 6.2.17). -/
theorem generalizedSinIntegralAuxF_zero_left {z : ℂ} (hz : z ≠ 0) :
    generalizedSinIntegralAuxF 0 z =
      cosIntegral z * Complex.sin z - sinIntegralTail z * Complex.cos z := by
  rw [generalizedSinIntegralAuxF_def, generalizedSinIntegralTail_zero_left hz,
    generalizedCosIntegralTail_zero_left hz]
  ring

/-- `g(0, z) = −Ci(z) cos z − si(z) sin z` for `z ≠ 0`: at `a = 0`, `g(a, z)` is the auxiliary
function `g(z)` of the sine and cosine integrals (DLMF 6.2.18). -/
theorem generalizedSinIntegralAuxG_zero_left {z : ℂ} (hz : z ≠ 0) :
    generalizedSinIntegralAuxG 0 z =
      -(cosIntegral z * Complex.cos z) - sinIntegralTail z * Complex.sin z := by
  rw [generalizedSinIntegralAuxG_def, generalizedSinIntegralTail_zero_left hz,
    generalizedCosIntegralTail_zero_left hz]
  ring

/-! ### The combinations `g ± i f`

Both signs are treated together, as the combination `g + s i f` with `s = 1` or `s = −1`. -/

/-- The point `w = log z − s πi/2` of the logarithmic plane, for `s = ±1`. -/
private def rotatedLog (s : ℝ) (z : ℂ) : ℂ :=
  Complex.log z - s * (π / 2 * I)

private theorem exp_sign_mul_pi_div_two_mul_I {s : ℝ} (hs : s = 1 ∨ s = -1) :
    cexp (s * (π / 2 * I)) = s * I := by
  rcases hs with rfl | rfl
  · simp [exp_pi_div_two_mul_I]
  · rw [ofReal_neg, ofReal_one, neg_one_mul, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
    ring

private theorem abs_sign {s : ℝ} (hs : s = 1 ∨ s = -1) : |s| = 1 := by
  rcases hs with rfl | rfl <;> simp

private theorem abs_sign_mul_pi_div_two_lt {s : ℝ} (hs : s = 1 ∨ s = -1) : |s * (π / 2)| < π := by
  rw [abs_mul, abs_sign hs, one_mul, abs_of_pos Real.pi_div_two_pos]
  linarith [Real.pi_pos]

private theorem exp_ofReal_sign_mul_pi_div_two_mul_I {s : ℝ} (hs : s = 1 ∨ s = -1) :
    cexp ((s * (π / 2) : ℝ) * I) = s * I := by
  rw [← exp_sign_mul_pi_div_two_mul_I hs]
  push_cast
  ring_nf

private theorem sign_mul_self {s : ℝ} (hs : s = 1 ∨ s = -1) : (s : ℂ) * s = 1 := by
  rcases hs with rfl | rfl <;> simp

private theorem exp_rotatedLog {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℂ} (hz : z ≠ 0) :
    cexp (rotatedLog s z) = -(s * I * z) := by
  rw [rotatedLog, Complex.exp_sub, Complex.exp_log hz, exp_sign_mul_pi_div_two_mul_I hs,
    div_eq_iff (mul_ne_zero (left_ne_zero_of_mul_eq_one (sign_mul_self hs)) I_ne_zero)]
  linear_combination z * (s * s) * I_sq - z * sign_mul_self hs

/-- `g + s i f = e^{−siz} e^{sπia/2} Γ(a, z e^{−sπi/2})`. -/
private theorem auxG_add_sign_mul_auxF {s : ℝ} (hs : s = 1 ∨ s = -1) (a z : ℂ) :
    generalizedSinIntegralAuxG a z + s * I * generalizedSinIntegralAuxF a z =
      cexp (-(s * I * z)) *
        (cexp (a * (s * (π / 2 * I))) * upperIncompleteGammaLog a (rotatedLog s z)) := by
  rcases hs with rfl | rfl
  · have h := generalizedSinIntegralAuxG_add_I_mul_auxF a z
    rw [rotatedLog]
    convert h using 3 <;> (try congr 1) <;> push_cast <;> ring
  · have h := generalizedSinIntegralAuxG_sub_I_mul_auxF a z
    rw [rotatedLog]
    convert h using 3 <;> (try congr 1) <;> push_cast <;> ring

/-- `g + s i f = s i z^{a−1} (e^{(1−a)w + e^w} Γ(a, e^w))` at `w = log z − s πi/2`. -/
private theorem auxG_add_sign_mul_auxF_eq_cpow_mul {s : ℝ} (hs : s = 1 ∨ s = -1) (a : ℂ) {z : ℂ}
    (hz : z ≠ 0) :
    generalizedSinIntegralAuxG a z + s * I * generalizedSinIntegralAuxF a z =
      s * I * z ^ (a - 1) * (cexp ((1 - a) * rotatedLog s z + cexp (rotatedLog s z)) *
        upperIncompleteGammaLog a (rotatedLog s z)) := by
  have h : cexp (-(s * I * z)) * cexp (a * (s * (π / 2 * I))) = cexp (s * (π / 2 * I)) *
      cexp (Complex.log z * (a - 1)) * cexp ((1 - a) * rotatedLog s z + -(s * I * z)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, rotatedLog]
    ring_nf
  rw [exp_sign_mul_pi_div_two_mul_I hs] at h
  rw [auxG_add_sign_mul_auxF hs, exp_rotatedLog hs hz, cpow_def_of_ne_zero hz]
  linear_combination upperIncompleteGammaLog a (rotatedLog s z) * h

/-! ### Integrals with trigonometric kernels -/

/-- An antiderivative of `e^{siu} u^{a−1}` on `slitPlane` is `−e^{sπia/2} Γ(a, u e^{−sπi/2})`. -/
private theorem hasDerivAt_upperIncompleteGammaLog_rotatedLog {s : ℝ} (hs : s = 1 ∨ s = -1)
    (a : ℂ) {u : ℂ} (hu : u ∈ slitPlane) :
    HasDerivAt (fun u ↦ -(cexp (a * (s * (π / 2 * I))) *
      upperIncompleteGammaLog a (rotatedLog s u))) (cexp (s * I * u) * u ^ (a - 1)) u := by
  have hu0 := slitPlane_ne_zero hu
  have hlog : HasDerivAt (rotatedLog s) u⁻¹ u := (hasStrictDerivAt_log hu).hasDerivAt.sub_const _
  refine (((hasDerivAt_upperIncompleteGammaLog a _).comp u hlog).const_mul _).neg.congr_deriv ?_
  rw [exp_rotatedLog hs hu0, cpow_sub _ _ hu0, cpow_one, cpow_def_of_ne_zero hu0, sub_neg_eq_add]
  have h : cexp (a * (s * (π / 2 * I))) * cexp (a * rotatedLog s u + s * I * u) =
      cexp (s * I * u) * cexp (Complex.log u * a) := by
    rw [← Complex.exp_add, ← Complex.exp_add, rotatedLog]
    ring_nf
  linear_combination u⁻¹ * h

/-- The expansion of `e^{(1−a)w + e^w} Γ(a, e^w)` at `w = log z − s πi/2`, as `z → ∞` in
`|ph z| ≤ π − δ`. -/
private theorem hasAsymptoticExpansion_rotatedLog {s : ℝ} (hs : s = 1 ∨ s = -1) (a : ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}) (fun k z ↦ (z ^ k)⁻¹)
      (fun k ↦ (s * I) ^ k * (descPochhammer ℂ k).eval (a - 1))
      (fun z ↦ cexp ((1 - a) * rotatedLog s z + cexp (rotatedLog s z)) *
        upperIncompleteGammaLog a (rotatedLog s z)) := by
  have hre (v : ℂ) : (v - s * (π / 2 * I)).re = v.re := by simp
  have him (v : ℂ) : (v - s * (π / 2 * I)).im = v.im - s * (π / 2) := by simp
  -- the shift `v ↦ v − s πi/2` maps the strip `|Im v| ≤ π − δ` into `|Im w| ≤ 3π/2 − δ`
  have hshift : Tendsto (fun v : ℂ ↦ v - s * (π / 2 * I))
      (comap re atTop ⊓ 𝓟 {v | |v.im| ≤ π - δ})
      (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ}) := by
    refine Tendsto.inf (tendsto_comap_iff.2 ?_) (tendsto_principal_principal.2 fun v hv ↦ ?_)
    · simpa only [Function.comp_def, hre] using tendsto_comap
    · rw [mem_ofPred_eq] at hv ⊢
      rw [him]
      have h := abs_sub v.im (s * (π / 2))
      rw [abs_mul, abs_sign hs, one_mul, abs_of_pos Real.pi_div_two_pos] at h
      linarith
  have h := ((Complex.hasAsymptoticExpansion_upperIncompleteGammaLog a hδ).comp_tendsto
    hshift).smul_scale (ψ := fun k v ↦ cexp (-(k * v))) (κ := fun k ↦ (s * I) ^ k) fun k ↦
      .of_forall fun v ↦ by
        dsimp only
        rw [← exp_sign_mul_pi_div_two_mul_I hs, ← Complex.exp_natCast_mul, ← Complex.exp_add]
        ring_nf
  exact h.comp_log (T := {z | |arg z| ≤ π - δ}) fun z hz ↦ by
    simpa only [mem_ofPred_eq, log_im] using hz

/-- For `Re a < 1`, `e^{sπia/2} Γ(a, u e^{−sπi/2}) → 0` along every horizontal ray
`u = z + t`, `t → ∞`. -/
private theorem tendsto_upperIncompleteGammaLog_rotatedLog {s : ℝ} (hs : s = 1 ∨ s = -1) {a : ℂ}
    (ha : a.re < 1) (z : ℂ) :
    Tendsto (fun t : ℝ ↦ cexp (a * (s * (π / 2 * I))) *
      upperIncompleteGammaLog a (rotatedLog s (t + z))) atTop (𝓝 0) := by
  have hcob : Tendsto (fun t : ℝ ↦ (t : ℂ) + z) atTop (cobounded ℂ) :=
    (tendsto_add_const_cobounded z).comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ)
  have hre : ∀ᶠ t : ℝ in atTop, 0 < ((t : ℂ) + z).re := by
    filter_upwards [eventually_gt_atTop (-z.re)] with t ht
    rw [add_re, ofReal_re]
    linarith
  have hsec : Tendsto (fun t : ℝ ↦ (t : ℂ) + z) atTop
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - π / 2}) :=
    tendsto_inf.2 ⟨hcob, tendsto_principal.2 <| hre.mono fun t ht ↦ by
      rw [mem_ofPred_eq, sub_half]
      exact abs_arg_le_pi_div_two_iff.2 ht.le⟩
  have hpow : Tendsto (fun t : ℝ ↦ ((t : ℂ) + z) ^ (a - 1)) atTop (𝓝 0) := by
    refine (isBigO_cpow_rpow (f := fun t : ℝ ↦ (t : ℂ) + z) (g := fun _ ↦ a - 1)
      isBoundedUnder_const).trans_tendsto ?_
    simpa only [sub_re, one_re, neg_sub, Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.2 ha)).comp
        (tendsto_norm_cobounded_atTop.comp hcob)
  have hG := (((hasAsymptoticExpansion_rotatedLog hs a Real.pi_div_two_pos).congr_scale fun k ↦
    .of_forall fun z ↦ (inv_pow z k).symm).tendsto_coeff_zero_of_pow
      (tendsto_inv₀_cobounded.mono_left inf_le_left)).comp hsec
  have hlim := ((hpow.mul hG).norm).const_mul (Real.exp (-(s * z.im)))
  rw [zero_mul, norm_zero, mul_zero] at hlim
  refine tendsto_zero_iff_norm_tendsto_zero.2 (hlim.congr' ?_)
  filter_upwards [hre] with t ht
  have ht0 : (t : ℂ) + z ≠ 0 := fun h ↦ by simp [h] at ht
  have h := (auxG_add_sign_mul_auxF hs a _).symm.trans (auxG_add_sign_mul_auxF_eq_cpow_mul hs a ht0)
  have hP : cexp (a * (s * (π / 2 * I))) * upperIncompleteGammaLog a (rotatedLog s (t + z)) =
      cexp (s * I * (t + z)) * (s * I) * (((t : ℂ) + z) ^ (a - 1) *
        (cexp ((1 - a) * rotatedLog s (t + z) + cexp (rotatedLog s (t + z))) *
          upperIncompleteGammaLog a (rotatedLog s (t + z)))) := by
    have he : cexp (s * I * (t + z)) * cexp (-(s * I * (t + z))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination cexp (s * I * (t + z)) * h -
      cexp (a * (s * (π / 2 * I))) * upperIncompleteGammaLog a (rotatedLog s (t + z)) * he
  rw [hP, norm_mul (cexp _ * _), norm_mul (cexp _), norm_mul (s : ℂ), norm_I, norm_real,
    Real.norm_eq_abs, abs_sign hs, norm_exp]
  simp [mul_assoc]

/-- The integrand `e^{sit} (t + z)^{a−1}` is integrable on bounded intervals. -/
private theorem intervalIntegrable_exp_mul_add_cpow (s : ℝ) (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun t : ℝ ↦ cexp (s * I * t) * (t + z) ^ (a - 1)) volume 0 R := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  exact ContinuousAt.mul (by fun_prop) (ContinuousAt.cpow (by fun_prop) continuousAt_const
    (ofReal_add_mem_slitPlane hz ((uIcc_of_le hR).le ht).1))

/-- `∫₀^∞ e^{sit} (t + z)^{a−1} dt = g(a, z) + s i f(a, z)` as an improper integral, for
`z ∈ slitPlane` and `Re a < 1`. -/
private theorem tendsto_integral_exp_mul_add_cpow {s : ℝ} (hs : s = 1 ∨ s = -1) {a z : ℂ}
    (ha : a.re < 1) (hz : z ∈ slitPlane) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, cexp (s * I * t) * (t + z) ^ (a - 1)) atTop
      (𝓝 (generalizedSinIntegralAuxG a z + s * I * generalizedSinIntegralAuxF a z)) := by
  have hlim := ((tendsto_upperIncompleteGammaLog_rotatedLog hs ha z).const_sub
    (cexp (a * (s * (π / 2 * I))) * upperIncompleteGammaLog a (rotatedLog s z))).const_mul
      (cexp (-(s * I * z)))
  rw [sub_zero, ← auxG_add_sign_mul_auxF hs] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have hmem (t : ℝ) (ht : t ∈ uIcc 0 R) : (t : ℂ) + z ∈ slitPlane :=
    ofReal_add_mem_slitPlane hz ((uIcc_of_le hR).le ht).1
  have hderiv (t : ℝ) (ht : t ∈ uIcc 0 R) := ((hasDerivAt_upperIncompleteGammaLog_rotatedLog hs a
    (hmem t ht)).comp_add_const (t : ℂ) z).comp_ofReal.const_mul (cexp (-(s * I * z)))
  have hker (t : ℝ) : cexp (-(s * I * z)) * (cexp (s * I * (t + z)) * (t + z) ^ (a - 1)) =
      cexp (s * I * t) * (t + z) ^ (a - 1) := by
    rw [← mul_assoc, ← Complex.exp_add]
    ring_nf
  simp only [hker] at hderiv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_exp_mul_add_cpow s a hz hR), ofReal_zero, zero_add]
  ring

/-- **DLMF 8.21.22**: `f(a, z) = ∫₀^∞ sin t (t + z)^{a−1} dt` for `z ∈ slitPlane` and `Re a < 1`,
as the limit of the integrals over `[0, R]`, with the principal power. -/
theorem tendsto_integral_sin_mul_add_cpow_generalizedSinIntegralAuxF {a z : ℂ} (ha : a.re < 1)
    (hz : z ∈ slitPlane) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Complex.sin t * (t + z) ^ (a - 1)) atTop
      (𝓝 (generalizedSinIntegralAuxF a z)) := by
  have h := ((tendsto_integral_exp_mul_add_cpow (.inl rfl) ha hz).sub
    (tendsto_integral_exp_mul_add_cpow (.inr rfl) ha hz)).div_const (2 * I)
  convert h.congr' ?_ using 2
  · field_simp
    push_cast
    ring
  · filter_upwards [eventually_ge_atTop 0] with R hR
    rw [← intervalIntegral.integral_sub (intervalIntegrable_exp_mul_add_cpow 1 a hz hR)
      (intervalIntegrable_exp_mul_add_cpow (-1) a hz hR), ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Complex.sin, ofReal_one, ofReal_neg]
    field_simp
    ring_nf
    simp only [I_sq]
    ring_nf

/-- **DLMF 8.21.23**: `g(a, z) = ∫₀^∞ cos t (t + z)^{a−1} dt` for `z ∈ slitPlane` and `Re a < 1`,
as the limit of the integrals over `[0, R]`, with the principal power. -/
theorem tendsto_integral_cos_mul_add_cpow_generalizedSinIntegralAuxG {a z : ℂ} (ha : a.re < 1)
    (hz : z ∈ slitPlane) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Complex.cos t * (t + z) ^ (a - 1)) atTop
      (𝓝 (generalizedSinIntegralAuxG a z)) := by
  have h := ((tendsto_integral_exp_mul_add_cpow (.inl rfl) ha hz).add
    (tendsto_integral_exp_mul_add_cpow (.inr rfl) ha hz)).div_const 2
  convert h.congr' ?_ using 2
  · push_cast
    ring
  · filter_upwards [eventually_ge_atTop 0] with R hR
    rw [← intervalIntegral.integral_add (intervalIntegrable_exp_mul_add_cpow 1 a hz hR)
      (intervalIntegrable_exp_mul_add_cpow (-1) a hz hR), ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Complex.cos, ofReal_one, ofReal_neg]
    ring_nf

/-! ### Laplace integrals -/

/-- For `Re z > 0`, `e^{−zt} (1 + s i t)^{a−1}` is integrable on `(0, ∞)`. -/
private theorem integrableOn_exp_neg_mul_one_add_cpow {s : ℝ} (hs : s = 1 ∨ s = -1) (a : ℂ) {z : ℂ}
    (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(z * t)) * (1 + s * I * t) ^ (a - 1)) (Ioi 0) := by
  have hθ := abs_sign_mul_pi_div_two_lt hs
  have hrot := exp_ofReal_sign_mul_pi_div_two_mul_I hs
  have hz' : -(s * I * z) * (s * I) = z := by
    linear_combination (-z * (s * s)) * I_sq + z * sign_mul_self hs
  refine (integrableOn_exp_neg_mul_mul_exp_mul_I_mul_pow_mul_one_add_cpow_Ioi 0 (a - 1)
    (z := -(s * I * z)) hθ (by rwa [hrot, hz'])).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [hrot, pow_zero, mul_one]
  rw [show - -(s * I * z) * (t * (s * I)) = -(z * t) by linear_combination (-(t : ℂ)) * hz',
    mul_comm (t : ℂ)]

/-- `g(a, z) + s i f(a, z) = s i z^a ∫₀^∞ e^{−zt} (1 + s i t)^{a−1} dt` for `Re z > 0`. -/
private theorem auxG_add_sign_mul_auxF_eq_integral {s : ℝ} (hs : s = 1 ∨ s = -1) (a : ℂ) {z : ℂ}
    (hz : 0 < z.re) :
    generalizedSinIntegralAuxG a z + s * I * generalizedSinIntegralAuxF a z =
      s * I * z ^ a * ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * (1 + s * I * t) ^ (a - 1) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hθ := abs_sign_mul_pi_div_two_lt hs
  have hrot := exp_ofReal_sign_mul_pi_div_two_mul_I hs
  have hsum : rotatedLog s z + (s * (π / 2) : ℝ) * I = Complex.log z := by
    rw [rotatedLog]
    push_cast
    ring
  have him : |(rotatedLog s z).im + s * (π / 2)| < π / 2 := by
    have h := congrArg Complex.im hsum
    simp only [add_im, im_ofReal_mul, I_im, mul_one, log_im] at h
    rw [h]
    exact abs_arg_lt_pi_div_two_iff.2 (.inl hz)
  rw [auxG_add_sign_mul_auxF hs, upperIncompleteGammaLog_eq_exp_mul_rayLaplace a hθ him,
    rayLaplace_def, hsum, Complex.exp_log hz0, exp_rotatedLog hs hz0, hrot,
    cpow_def_of_ne_zero hz0]
  have hE : cexp (-(s * I * z)) * (cexp (a * (s * (π / 2 * I))) *
      cexp (a * rotatedLog s z - -(s * I * z))) = cexp (Complex.log z * a) := by
    rw [← Complex.exp_add, ← Complex.exp_add, rotatedLog]
    ring_nf
  simp only [smul_eq_mul, mul_comm _ (s * I : ℂ)]
  rw [← hE]
  ring

/-- **DLMF 8.21.24**: `f(a, z) = (z^a/2) ∫₀^∞ ((1 + it)^{a−1} + (1 − it)^{a−1}) e^{−zt} dt` for
`Re z > 0`. -/
theorem generalizedSinIntegralAuxF_eq_integral (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    generalizedSinIntegralAuxF a z =
      z ^ a / 2 * ∫ t in Ioi (0 : ℝ),
        ((1 + I * t) ^ (a - 1) + (1 - I * t) ^ (a - 1)) * cexp (-(z * t)) := by
  have h₁ := auxG_add_sign_mul_auxF_eq_integral (.inl rfl) a hz
  have h₂ := auxG_add_sign_mul_auxF_eq_integral (.inr rfl) a hz
  have hint := integral_add (integrableOn_exp_neg_mul_one_add_cpow (.inl rfl) a hz)
    (integrableOn_exp_neg_mul_one_add_cpow (.inr rfl) a hz)
  have hcongr : ∫ t in Ioi (0 : ℝ),
      ((1 + I * t) ^ (a - 1) + (1 - I * t) ^ (a - 1)) * cexp (-(z * t)) =
      ∫ t in Ioi (0 : ℝ), (cexp (-(z * t)) * (1 + (1 : ℝ) * I * t) ^ (a - 1) +
        cexp (-(z * t)) * (1 + (-1 : ℝ) * I * t) ^ (a - 1)) := by
    congr 1 with t
    push_cast
    ring_nf
  rw [hcongr, hint]
  push_cast at h₁ h₂ ⊢
  linear_combination (-I / 2) * (h₁ - h₂) + (generalizedSinIntegralAuxF a z -
    z ^ a / 2 * ((∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * (1 + 1 * I * t) ^ (a - 1)) +
      ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * (1 + -1 * I * t) ^ (a - 1))) * I_sq

/-- **DLMF 8.21.25**: `g(a, z) = (z^a/(2i)) ∫₀^∞ ((1 − it)^{a−1} − (1 + it)^{a−1}) e^{−zt} dt` for
`Re z > 0`. -/
theorem generalizedSinIntegralAuxG_eq_integral (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    generalizedSinIntegralAuxG a z =
      z ^ a / (2 * I) * ∫ t in Ioi (0 : ℝ),
        ((1 - I * t) ^ (a - 1) - (1 + I * t) ^ (a - 1)) * cexp (-(z * t)) := by
  have h₁ := auxG_add_sign_mul_auxF_eq_integral (.inl rfl) a hz
  have h₂ := auxG_add_sign_mul_auxF_eq_integral (.inr rfl) a hz
  have hint := integral_sub (integrableOn_exp_neg_mul_one_add_cpow (.inr rfl) a hz)
    (integrableOn_exp_neg_mul_one_add_cpow (.inl rfl) a hz)
  have hcongr : ∫ t in Ioi (0 : ℝ),
      ((1 - I * t) ^ (a - 1) - (1 + I * t) ^ (a - 1)) * cexp (-(z * t)) =
      ∫ t in Ioi (0 : ℝ), (cexp (-(z * t)) * (1 + (-1 : ℝ) * I * t) ^ (a - 1) -
        cexp (-(z * t)) * (1 + (1 : ℝ) * I * t) ^ (a - 1)) := by
    congr 1 with t
    push_cast
    ring_nf
  rw [hcongr, hint, mul_comm 2 I, ← div_div, div_I]
  push_cast at h₁ h₂ ⊢
  linear_combination (h₁ + h₂) / 2

/-! ### Expansions for large `z` -/

/-- `z^{1−a} f(a, z)` and `z^{1−a} g(a, z)` through `e^{(1−a)w + e^w} Γ(a, e^w)` at
`w = log z ∓ πi/2`. -/
private theorem cpow_mul_aux_eq (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (1 - a) * generalizedSinIntegralAuxF a z =
        ((cexp ((1 - a) * rotatedLog 1 z + cexp (rotatedLog 1 z)) *
          upperIncompleteGammaLog a (rotatedLog 1 z)) +
        (cexp ((1 - a) * rotatedLog (-1) z + cexp (rotatedLog (-1) z)) *
          upperIncompleteGammaLog a (rotatedLog (-1) z))) / 2 ∧
      z ^ (1 - a) * generalizedSinIntegralAuxG a z =
        I * ((cexp ((1 - a) * rotatedLog 1 z + cexp (rotatedLog 1 z)) *
          upperIncompleteGammaLog a (rotatedLog 1 z)) -
        (cexp ((1 - a) * rotatedLog (-1) z + cexp (rotatedLog (-1) z)) *
          upperIncompleteGammaLog a (rotatedLog (-1) z))) / 2 := by
  have h₁ := auxG_add_sign_mul_auxF_eq_cpow_mul (.inl rfl) a hz
  have h₂ := auxG_add_sign_mul_auxF_eq_cpow_mul (.inr rfl) a hz
  have hpow : z ^ (1 - a) * z ^ (a - 1) = 1 := by
    rw [← cpow_add _ _ hz, sub_add_sub_cancel', sub_self, cpow_zero]
  set N₁ := cexp ((1 - a) * rotatedLog 1 z + cexp (rotatedLog 1 z)) *
    upperIncompleteGammaLog a (rotatedLog 1 z)
  set N₂ := cexp ((1 - a) * rotatedLog (-1) z + cexp (rotatedLog (-1) z)) *
    upperIncompleteGammaLog a (rotatedLog (-1) z)
  push_cast at h₁ h₂
  constructor
  · linear_combination (-I / 2 * z ^ (1 - a)) * (h₁ - h₂) + (N₁ + N₂) / 2 * hpow +
      z ^ (1 - a) * (generalizedSinIntegralAuxF a z - z ^ (a - 1) * (N₁ + N₂) / 2) * I_sq
  · linear_combination (z ^ (1 - a) / 2) * (h₁ + h₂) + I * (N₁ - N₂) / 2 * hpow

/-- `(a − 1)(a − 2)⋯(a − k) = (−1)^k (1 − a)_k`. -/
private theorem descPochhammer_eval_sub_one (a : ℂ) (k : ℕ) :
    (descPochhammer ℂ k).eval (a - 1) = (-1) ^ k * (ascPochhammer ℂ k).eval (1 - a) := by
  rw [← neg_sub a 1, ascPochhammer_eval_neg_eq_descPochhammer, ← mul_assoc, ← mul_pow]
  simp

/-- **DLMF 8.21.26**: `f(a, z) ∼ z^{a−1} ∑ (−1)^k (1 − a)_{2k} / z^{2k}` as `z → ∞` in
`|ph z| ≤ π − δ`. -/
theorem hasAsymptoticExpansion_generalizedSinIntegralAuxF (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}) (fun k z ↦ (z ^ (2 * k))⁻¹)
      (fun k ↦ (-1) ^ k * (ascPochhammer ℂ (2 * k)).eval (1 - a))
      (fun z ↦ z ^ (1 - a) * generalizedSinIntegralAuxF a z) := by
  have h := ((hasAsymptoticExpansion_rotatedLog (.inl rfl) a hδ).add
    (hasAsymptoticExpansion_rotatedLog (.inr rfl) a hδ)).const_smul (1 / 2 : ℂ)
  have h' := (h.comp_strictMono (g := fun k ↦ 2 * k) (fun m n hmn ↦ by dsimp only; omega)
    fun n hn ↦ ?_).congr_coeff (b := fun k ↦ (-1) ^ k * (ascPochhammer ℂ (2 * k)).eval (1 - a))
      fun k ↦ ?_
  · refine h'.congr' ?_
    filter_upwards [mem_inf_of_left (eventually_ne_cobounded 0)] with z hz
    rw [(cpow_mul_aux_eq a hz).1]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  · have hodd : Odd n := Nat.not_even_iff_odd.1 fun ⟨k, hk⟩ ↦ hn ⟨k, by dsimp only; omega⟩
    simp [hodd.neg_pow]
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, descPochhammer_eval_sub_one, ofReal_one,
      ofReal_neg, one_mul, neg_one_mul, pow_mul, neg_sq, I_sq, one_pow]
    ring

/-- **DLMF 8.21.27**: `g(a, z) ∼ z^{a−1} ∑ (−1)^k (1 − a)_{2k+1} / z^{2k+1}` as `z → ∞` in
`|ph z| ≤ π − δ`. -/
theorem hasAsymptoticExpansion_generalizedSinIntegralAuxG (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ})
      (fun k z ↦ (z ^ (2 * k + 1))⁻¹)
      (fun k ↦ (-1) ^ k * (ascPochhammer ℂ (2 * k + 1)).eval (1 - a))
      (fun z ↦ z ^ (1 - a) * generalizedSinIntegralAuxG a z) := by
  have h := ((hasAsymptoticExpansion_rotatedLog (.inl rfl) a hδ).sub
    (hasAsymptoticExpansion_rotatedLog (.inr rfl) a hδ)).const_smul (I / 2 : ℂ)
  have h' := (h.comp_strictMono (g := fun k ↦ 2 * k + 1) (fun m n hmn ↦ by dsimp only; omega)
    fun n hn ↦ ?_).congr_coeff
      (b := fun k ↦ (-1) ^ k * (ascPochhammer ℂ (2 * k + 1)).eval (1 - a)) fun k ↦ ?_
  · refine h'.congr' ?_
    filter_upwards [mem_inf_of_left (eventually_ne_cobounded 0)] with z hz
    rw [(cpow_mul_aux_eq a hz).2]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · have heven : Even n := Nat.not_odd_iff_even.1 fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    simp [heven.neg_pow]
  · have hI : I ^ (2 * k + 1) = (-1) ^ k * I := by rw [pow_succ, pow_mul, I_sq]
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, descPochhammer_eval_sub_one, ofReal_one,
      ofReal_neg, one_mul, neg_one_mul, hodd.neg_pow I, hodd.neg_one_pow, hI]
    linear_combination (-(-1) ^ k * (ascPochhammer ℂ (2 * k + 1)).eval (1 - a)) * I_sq

end TauCeti
