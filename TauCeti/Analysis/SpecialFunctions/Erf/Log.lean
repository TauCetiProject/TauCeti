/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.SpecialFunctions.Complex.Log.NearZero
import TauCeti.Analysis.SpecialFunctions.Erf.IntegralRepresentation
import TauCeti.Analysis.SpecialFunctions.Erf.LargeArgument
import TauCeti.Analysis.SpecialFunctions.Erf.Voigt
import TauCeti.Topology.MetricSpace.CoboundedImage

/-!
# The logarithm of the complementary error function in the right half-plane

The complementary error function has no zeros in the closed right half-plane, so it has a
holomorphic logarithm there. Since `erfc z = e^{−z²} w(iz)` for the Faddeeva function `w`, and
`Re w > 0` on the closed upper half-plane, the branch that is real on the positive axis is

`logErfc z = −z² + log w(iz)`

with the principal logarithm. This file shows that `logErfc` is injective on the closed right
half-plane, and that on the open first quadrant it takes every value `v` with `Im v < −π/2`. For
`c > 0` the solutions of `erfc z = c` in the open first quadrant are therefore exactly the points
`zₙ` with `logErfc zₙ = log c − 2πi(n + 1)`, `n = 0, 1, 2, …`. Their moduli are strictly increasing
in `n`. The cases `c = 1` and `c = 2` describe the zeros of `erf` and of `erfc`.

## Main definitions

* `Complex.logErfc`: the holomorphic branch of `log erfc` on the right half-plane.

## Main results

* `TauCeti.Complex.exp_logErfc`, `TauCeti.Complex.hasDerivAt_logErfc`,
  `TauCeti.Complex.logErfc_conj`: the basic properties of the branch.
* `TauCeti.Complex.logErfc_zero`, `TauCeti.Complex.logErfc_ofReal`: the normalization of the branch,
  which is the real logarithm of `erfc` on the real axis.
* `TauCeti.Complex.erfc_eq_iff_exists_logErfc_eq`: the equation `erfc z = c` through `logErfc`.
* `TauCeti.Complex.tendsto_logErfc_cobounded`: `logErfc z → ∞` as `z → ∞`.
* `TauCeti.Complex.injOn_logErfc`: `logErfc` is injective on the closed right half-plane.
* `TauCeti.Complex.existsUnique_logErfc_eq`: every `v` with `Im v < −π/2` is the value of `logErfc`
  at exactly one point of the open first quadrant.
* `TauCeti.Complex.exists_erfc_eq_enumeration`: the solutions of `erfc z = c` in the open first
  quadrant, in order of strictly increasing modulus.
* `TauCeti.Complex.logErfc_eq_of_range_eq`: the value of `logErfc` at the `n`-th solution, for every
  enumeration by nondecreasing modulus.

## Implementation notes

The derivative of `logErfc` is `−2/(√π w(iz))`, whose real part is negative, so injectivity is the
Noshiro–Warschawski criterion. For surjectivity, `logErfc z ∼ −z²` as `z → ∞`, and
`|Im logErfc z| < π/2` on the two axes. Hence the part of the image of the open first quadrant in
the half-plane `Im v < −π/2` is nonempty, open and relatively closed there. The modulus of the
solution increases as `v` moves down a vertical line, because `Im (conj z · w(iz)) < 0` in the open
first quadrant.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.7(i)](https://dlmf.nist.gov/7.7.i) and
  [§7.13(i)–(ii)](https://dlmf.nist.gov/7.13).
-/

public section

noncomputable section

open Asymptotics Bornology Complex Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace TauCeti.Complex

/-- The branch `−z² + log w(iz)` of `log erfc z` on the closed right half-plane, where `w` is the
Faddeeva function. -/
def _root_.Complex.logErfc (z : ℂ) : ℂ :=
  -z ^ 2 + log (faddeeva (I * z))

/-- `logErfc z = −z² + log w(iz)`. -/
theorem _root_.Complex.logErfc_def (z : ℂ) : logErfc z = -z ^ 2 + log (faddeeva (I * z)) := (rfl)

/-- `Re w(iz) > 0` in the closed right half-plane. -/
private theorem faddeeva_I_mul_re_pos {z : ℂ} (hz : 0 ≤ z.re) : 0 < (faddeeva (I * z)).re :=
  faddeeva_re_pos (by simpa using hz)

private theorem faddeeva_I_mul_ne_zero {z : ℂ} (hz : 0 ≤ z.re) : faddeeva (I * z) ≠ 0 :=
  Complex.ne_zero_of_re_pos (faddeeva_I_mul_re_pos hz)

/-- `logErfc` is a logarithm of `erfc` in the closed right half-plane. -/
@[simp]
theorem exp_logErfc {z : ℂ} (hz : 0 ≤ z.re) : cexp (logErfc z) = erfc z := by
  rw [logErfc_def, Complex.exp_add, exp_log (faddeeva_I_mul_ne_zero hz), faddeeva_I_mul,
    ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- The branch is normalized by `logErfc 0 = 0`. -/
@[simp]
theorem logErfc_zero : logErfc 0 = 0 := by simp [logErfc_def]

/-- On the whole real axis `logErfc` is the real logarithm of the real function `erfc`. -/
@[simp]
theorem logErfc_ofReal (x : ℝ) : logErfc x = (Real.log (TauCeti.Real.erfc x) : ℂ) := by
  have h := TauCeti.Real.erfc_pos x
  rw [logErfc_def, faddeeva_I_mul_ofReal, ← ofReal_mul, ← ofReal_log (by positivity),
    Real.log_mul (Real.exp_pos _).ne' h.ne', Real.log_exp]
  push_cast
  ring

/-- `logErfc` commutes with complex conjugation in the closed right half-plane. -/
theorem logErfc_conj {z : ℂ} (hz : 0 ≤ z.re) : logErfc (conj z) = conj (logErfc z) := by
  have h : I * conj z = -conj (I * z) := by simp
  have harg : arg (faddeeva (I * z)) ≠ π :=
    (mem_slitPlane_iff_arg.1 (.inl (faddeeva_I_mul_re_pos hz))).1
  rw [logErfc_def, logErfc_def, h, faddeeva_neg_conj, log_conj _ harg, map_add, map_neg, map_pow]

/-- `logErfc′(z) = −2/(√π w(iz))` in the closed right half-plane. -/
theorem hasDerivAt_logErfc {z : ℂ} (hz : 0 ≤ z.re) :
    HasDerivAt logErfc (-2 / (√π * faddeeva (I * z))) z := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hw := faddeeva_I_mul_ne_zero hz
  have h := (hasDerivAt_pow 2 z).fun_neg.add
    (((hasDerivAt_faddeeva (I * z)).comp z ((hasDerivAt_id z).const_mul I)).clog
      (.inl (faddeeva_I_mul_re_pos hz)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall logErfc_def)
  simp only [Function.comp_apply]
  field_simp
  push_cast
  linear_combination (2 - 2 * z * faddeeva (I * z) * √π) * I_sq

/-- The imaginary part of `logErfc z` differs from that of `−z²` by less than `π/2`. -/
theorem abs_im_logErfc_add_lt {z : ℂ} (hz : 0 ≤ z.re) :
    |(logErfc z).im + 2 * z.re * z.im| < π / 2 := by
  have h : (logErfc z).im + 2 * z.re * z.im = arg (faddeeva (I * z)) := by
    rw [logErfc_def, add_im, neg_im, sq, mul_im, log_im]
    ring
  rw [h]
  exact abs_arg_lt_pi_div_two_iff.2 (.inl (faddeeva_I_mul_re_pos hz))

/-- `logErfc` is injective on the closed right half-plane. -/
theorem injOn_logErfc : InjOn logErfc {z | 0 ≤ z.re} := by
  refine (convex_halfSpace_re_ge 0).injOn_of_re_mul_deriv_pos (-1) fun z hz ↦ ?_
  have hw := faddeeva_I_mul_re_pos hz
  have hw0 := normSq_pos.2 (faddeeva_I_mul_ne_zero hz)
  have h : -1 * (-2 / (√π * faddeeva (I * z))) = ((2 / √π : ℝ) : ℂ) * (faddeeva (I * z))⁻¹ := by
    push_cast
    field_simp
  rw [(hasDerivAt_logErfc hz).deriv, h, RCLike.re_eq_complex_re, re_ofReal_mul, inv_re]
  positivity

/-- For `c ≠ 0` and `Re z ≥ 0`, the equation `erfc z = c` says that `logErfc z` is one of the
logarithms of `c`. -/
theorem erfc_eq_iff_exists_logErfc_eq {c z : ℂ} (hc : c ≠ 0) (hz : 0 ≤ z.re) :
    erfc z = c ↔ ∃ k : ℤ, logErfc z = log c + k * (2 * π * I) := by
  rw [← exp_logErfc hz, ← Complex.exp_eq_exp_iff_exists_int, exp_log hc]

/-- `logErfc z → ∞` as `z → ∞` in the closed right half-plane. -/
theorem tendsto_logErfc_cobounded :
    Tendsto logErfc (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.re}) (cobounded ℂ) := by
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hnorm : Tendsto (fun z : ℂ ↦ ‖z‖) (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.re}) atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have hlog : Tendsto (fun z : ℂ ↦ Real.log ‖√π * z * faddeeva (I * z)‖)
      (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.re}) (𝓝 0) := by
    simpa using tendsto_mul_faddeeva_I_mul_cobounded.norm.log (by simp)
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-(1 + |Real.log √π| + π))
    (hnorm.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-1) hnorm)))
  filter_upwards [hlog.abs.eventually_lt_const (by simp : |(0 : ℝ)| < 1),
    hnorm.eventually_gt_atTop 1, mem_inf_of_right (mem_principal_self _)] with z h1 h2 hz
  have hw := norm_pos_iff.2 (faddeeva_I_mul_ne_zero hz)
  have hz0 : 0 < ‖z‖ := one_pos.trans h2
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hπ.le, Real.log_mul (by positivity) hw.ne',
    Real.log_mul hπ.ne' hz0.ne'] at h1
  -- `‖log w(iz)‖` is at most `‖z‖` plus a constant
  have h3 : ‖log (faddeeva (I * z))‖ ≤ 1 + |Real.log √π| + ‖z‖ + π := by
    refine (Complex.norm_log_le_abs_log_norm_add_pi _).trans ?_
    have h4 := Real.log_le_self hz0.le
    have h5 := Real.log_nonneg h2.le
    have h7 : |Real.log ‖faddeeva (I * z)‖| ≤ 1 + |Real.log √π| + ‖z‖ := by
      rw [abs_le] at *
      constructor <;> linarith [abs_lt.1 h1, neg_abs_le (Real.log √π), le_abs_self (Real.log √π)]
    linarith
  have h8 : ‖z‖ ^ 2 ≤ ‖logErfc z‖ + ‖log (faddeeva (I * z))‖ := by
    rw [← norm_pow, ← norm_neg (z ^ 2), show -z ^ 2 = logErfc z - log (faddeeva (I * z)) by
      rw [logErfc_def, add_sub_cancel_right]]
    exact norm_sub_le _ _
  linarith

/-! ### Values in the open first quadrant -/

private theorem differentiableOn_logErfc : DifferentiableOn ℂ logErfc {z | 0 < z.re ∧ 0 < z.im} :=
  fun _ hz ↦ (hasDerivAt_logErfc hz.1.le).differentiableAt.differentiableWithinAt

private theorem injOn_logErfc_firstQuadrant : InjOn logErfc {z | 0 < z.re ∧ 0 < z.im} :=
  injOn_logErfc.mono fun _ hz ↦ le_of_lt hz.1

/-- The image of the open first quadrant under `logErfc` contains the half-plane `Im v < −π/2`. -/
private theorem setOf_im_lt_subset_image_logErfc :
    {v : ℂ | v.im < -(π / 2)} ⊆ logErfc '' {z | 0 < z.re ∧ 0 < z.im} := by
  refine (convex_halfSpace_im_lt _).isPreconnected.subset_of_closure_inter_subset
    (isOpen_image_of_differentiableOn_of_injOn (isOpen_Ioi.reProdIm isOpen_Ioi)
      differentiableOn_logErfc injOn_logErfc_firstQuadrant) ?_ ?_
  · refine ⟨logErfc (2 + 2 * I), ?_, 2 + 2 * I, by simp, rfl⟩
    have h := abs_lt.1 (abs_im_logErfc_add_lt (z := 2 + 2 * I) (by simp))
    simp only [add_re, re_ofNat, mul_re, I_re, im_ofNat, I_im, add_im, mul_im] at h
    rw [Set.mem_ofPred_eq]
    linarith [Real.pi_lt_d2]
  · rintro v ⟨hv, hvim⟩
    rw [Set.mem_ofPred_eq] at hvim
    -- a point of the closed quadrant with value `v`, since the image of that quadrant is closed
    have hquad : IsClosed {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} :=
      (isClosed_le continuous_const continuous_re).inter
        (isClosed_le continuous_const continuous_im)
    have hcont : ContinuousOn logErfc {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} := fun z hz ↦
      (hasDerivAt_logErfc hz.1).continuousAt.continuousWithinAt
    have himage : IsClosed (logErfc '' {z | 0 ≤ z.re ∧ 0 ≤ z.im}) :=
      isClosed_image_of_tendsto_cobounded hquad hcont <| by
        rw [← Metric.cobounded_eq_cocompact]
        exact tendsto_logErfc_cobounded.mono_left
          (inf_le_inf_left _ (principal_mono.2 fun _ hz ↦ hz.1))
    -- it is not on the axes, where `|Im logErfc| < π/2`
    have hsub : {z : ℂ | 0 < z.re ∧ 0 < z.im} ⊆ {z | 0 ≤ z.re ∧ 0 ≤ z.im} :=
      fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩
    obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono hsub) himage hv
    have h := abs_lt.1 (abs_im_logErfc_add_lt hz.1)
    refine ⟨z, ⟨hz.1.lt_of_ne fun h0 ↦ ?_, hz.2.lt_of_ne fun h0 ↦ ?_⟩, rfl⟩ <;>
    · rw [← h0] at h
      linarith

/-- Every complex number `v` with `Im v < −π/2` is the value of `logErfc` at exactly one point of
the open first quadrant. -/
theorem existsUnique_logErfc_eq {v : ℂ} (hv : v.im < -(π / 2)) :
    ∃! z : ℂ, (0 < z.re ∧ 0 < z.im) ∧ logErfc z = v := by
  obtain ⟨z, hz, rfl⟩ := setOf_im_lt_subset_image_logErfc hv
  exact ⟨z, ⟨hz, rfl⟩, fun y hy ↦ injOn_logErfc_firstQuadrant hy.1 hz hy.2⟩

/-- Among points of the open first quadrant at which `logErfc` has the same real part, the modulus
increases as the imaginary part of `logErfc` decreases below `−π/2`. -/
private theorem norm_lt_norm_of_logErfc {z w : ℂ} (hz : 0 < z.re ∧ 0 < z.im)
    (hw : 0 < w.re ∧ 0 < w.im) (hre : (logErfc z).re = (logErfc w).re)
    (hzim : (logErfc z).im < -(π / 2)) (him : (logErfc w).im < (logErfc z).im) : ‖z‖ < ‖w‖ := by
  set Q : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}
  set a := (logErfc z).re
  -- follow the inverse of `logErfc` down the vertical line through the two values
  set g : ℝ → ℂ := fun t ↦ Function.invFunOn logErfc Q (a - t * I)
  have hmem {t : ℝ} (ht : t ∈ Ioi (π / 2)) : (a - t * I : ℂ) ∈ logErfc '' Q :=
    setOf_im_lt_subset_image_logErfc (by simpa using ht)
  have hgQ {t : ℝ} (ht : t ∈ Ioi (π / 2)) : g t ∈ Q := Function.invFunOn_mem (hmem ht)
  have hgL {t : ℝ} (ht : t ∈ Ioi (π / 2)) : logErfc (g t) = a - t * I :=
    Function.invFunOn_eq (hmem ht)
  have hgv {u : ℂ} (hu : u ∈ Q) (hua : (logErfc u).re = a) : g (-(logErfc u).im) = u := by
    have h : (a - (-(logErfc u).im : ℝ) * I : ℂ) = logErfc u := by
      apply Complex.ext <;> simp [hua]
    simp only [g, h]
    exact injOn_logErfc_firstQuadrant.leftInvOn_invFunOn hu
  have hderiv {t : ℝ} (ht : t ∈ Ioi (π / 2)) :
      HasDerivAt g (I * √π / 2 * faddeeva (I * g t)) t := by
    have h := hasDerivAt_invFunOn differentiableOn_logErfc (isOpen_Ioi.reProdIm isOpen_Ioi)
      injOn_logErfc_firstQuadrant (hgQ ht)
    rw [hgL ht, (hasDerivAt_logErfc (hgQ ht).1.le).deriv] at h
    refine (h.comp t (((hasDerivAt_id t).ofReal_comp.mul_const I).const_sub (a : ℂ))).congr_deriv ?_
    rw [inv_div]
    simp only [ofReal_one]
    ring
  have hmono : StrictMonoOn (fun t ↦ ‖g t‖ ^ 2) (Ioi (π / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun t ht ↦ (hderiv ht).norm_sq.continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    rw [(hderiv ht).norm_sq.deriv, Complex.inner]
    have h := im_conj_mul_faddeeva_I_mul_neg (hgQ ht).1.le (hgQ ht).2
    have h2 : I * √π / 2 * faddeeva (I * g t) * conj (g t) =
        ((√π / 2 : ℝ) : ℂ) * (I * (conj (g t) * faddeeva (I * g t))) := by
      push_cast
      ring
    rw [h2, re_ofReal_mul, I_mul_re]
    have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    nlinarith
  have h := hmono (show -(logErfc z).im ∈ Ioi (π / 2) by rw [mem_Ioi]; linarith)
    (show -(logErfc w).im ∈ Ioi (π / 2) by rw [mem_Ioi]; linarith) (neg_lt_neg him)
  simp only [hgv hz rfl, hgv hw hre.symm] at h
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg w) h

/-! ### The solutions of `erfc z = c` -/

/-- In the open first quadrant, `logErfc` takes none of the values `log c + 2πik` with `k ≥ 0`, for
real `c > 0`. -/
private theorem lt_zero_of_logErfc_eq {c : ℝ} {ζ : ℂ} (hre : 0 < ζ.re) (him : 0 < ζ.im) {k : ℤ}
    (hk : logErfc ζ = Real.log c + k * (2 * π * I)) : k < 0 := by
  have hkim : (logErfc ζ).im = 2 * π * k := by
    rw [hk]
    simp
    ring
  -- `k ≥ 1` is excluded by the sign of `Im ζ²`, and `k = 0` by injectivity
  have h := abs_lt.1 (abs_im_logErfc_add_lt hre.le)
  rw [hkim] at h
  have hk1 : k < 1 := by
    have : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, mul_pos hre him]
    exact_mod_cast this
  refine (Int.lt_add_one_iff.1 hk1).lt_of_ne fun hk0 ↦ ?_
  have hreal : conj (logErfc ζ) = logErfc ζ := by
    rw [conj_eq_iff_im, hkim, hk0, Int.cast_zero, mul_zero]
  have := injOn_logErfc (show 0 ≤ (conj ζ).re by simpa using hre.le) hre.le
    ((logErfc_conj hre.le).trans hreal)
  exact him.ne' (conj_eq_iff_im.1 this)

/-- **The solutions of `erfc z = c` in the open first quadrant**, for real `c > 0`. They form a
sequence `z₀, z₁, …` with strictly increasing moduli, and `zₙ` is the solution with
`logErfc zₙ = log c − 2πi(n + 1)`. -/
theorem exists_erfc_eq_enumeration {c : ℝ} (hc : 0 < c) :
    ∃ z : ℕ → ℂ, StrictMono (fun n ↦ ‖z n‖) ∧
      range z = {ζ : ℂ | erfc ζ = c ∧ 0 < ζ.re ∧ 0 < ζ.im} ∧
      ∀ n, logErfc (z n) = Real.log c - 2 * π * (n + 1) * I := by
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hv (n : ℕ) : (Real.log c - 2 * π * (n + 1) * I : ℂ).im = -(2 * π * (n + 1)) := by
    simp
  have hv' (n : ℕ) : (Real.log c - 2 * π * (n + 1) * I : ℂ).im < -(π / 2) := by
    rw [hv]
    nlinarith [Real.pi_pos, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  choose z hz hzuniq using fun n ↦ existsUnique_logErfc_eq (hv' n)
  refine ⟨z, strictMono_nat_of_lt_succ fun n ↦ ?_, Subset.antisymm ?_ fun ζ hζ ↦ ?_,
    fun n ↦ (hz n).2⟩
  · refine norm_lt_norm_of_logErfc (hz n).1 (hz (n + 1)).1 ?_ ?_ ?_
    · simp [(hz _).2]
    · rw [(hz n).2]
      exact hv' n
    · rw [(hz n).2, (hz (n + 1)).2, hv, hv]
      push_cast
      linarith [Real.pi_pos]
  · rintro _ ⟨n, rfl⟩
    refine ⟨(erfc_eq_iff_exists_logErfc_eq hc0 (hz n).1.1.le).2 ⟨-(n + 1), ?_⟩, (hz n).1⟩
    rw [(hz n).2, ofReal_log hc.le]
    push_cast
    ring
  · obtain ⟨hζc, hre, him⟩ := hζ
    obtain ⟨k, hk⟩ := (erfc_eq_iff_exists_logErfc_eq hc0 hre.le).1 hζc
    rw [← ofReal_log hc.le] at hk
    have hk0 := lt_zero_of_logErfc_eq hre him hk
    obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -(n + 1) := ⟨(-k - 1).toNat, by omega⟩
    refine ⟨n, (hzuniq n ζ ⟨⟨hre, him⟩, ?_⟩).symm⟩
    rw [hk, hn]
    push_cast
    ring

/-- If a sequence lists the solutions of `erfc z = c` in the open first quadrant, for real `c > 0`,
without repetitions and with nondecreasing moduli, then `logErfc zₙ = log c − 2πi(n + 1)`. In
particular there is only one such sequence. -/
theorem logErfc_eq_of_range_eq {c : ℝ} (hc : 0 < c) {z : ℕ → ℂ} (hinj : Function.Injective z)
    (hmono : Monotone fun n ↦ ‖z n‖)
    (hrange : range z = {ζ : ℂ | erfc ζ = c ∧ 0 < ζ.re ∧ 0 < ζ.im}) (n : ℕ) :
    logErfc (z n) = Real.log c - 2 * π * (n + 1) * I := by
  obtain ⟨w, hw, hwr, hwL⟩ := exists_erfc_eq_enumeration hc
  -- the norm is injective on the common range, so both sequences of norms are strictly increasing
  have hnorm := Function.Injective.injOn_range (f := w) (g := fun ζ : ℂ ↦ ‖ζ‖) hw.injective
  rw [hwr, ← hrange] at hnorm
  have hz : StrictMono fun n ↦ ‖z n‖ :=
    hmono.strictMono_of_injective ((hnorm.injective_iff _ Subset.rfl).2 hinj)
  have h : (fun n ↦ ‖z n‖) = fun n ↦ ‖w n‖ := (hz.range_inj_of_wellFoundedLT hw).1 (by
    rw [range_comp' (fun ζ : ℂ ↦ ‖ζ‖) z, range_comp' (fun ζ : ℂ ↦ ‖ζ‖) w, hrange, hwr])
  rw [hnorm (mem_range_self n) (by rw [hrange, ← hwr]; exact mem_range_self n) (congrFun h n), hwL]

end TauCeti.Complex
