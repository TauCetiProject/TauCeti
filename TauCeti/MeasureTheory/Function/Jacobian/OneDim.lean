/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Topology.Order.Interval.Basic

/-!
# Change of variables on an interval with a nonvanishing derivative

Mathlib's one-dimensional change of variables formula
`MeasureTheory.integral_image_eq_integral_abs_deriv_smul` asks for `f` to be injective on the set
of integration. If the derivative never vanishes in the interior of a convex subset `s` of
`ℝ`, Darboux's theorem and the mean value theorem give injectivity on the interior.
The endpoints and their images are negligible, so endpoint values can be arbitrary.
Hence the integral of `g` over `f '' s` is the integral of `|f'| • g ∘ f` over `s`
(`MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero`). No continuity of the
derivative is needed.

A monotone function needs no differentiability hypothesis at all once it maps null sets to null
sets: then `∫_{range f} g = ∫ f' · g ∘ f` for every `g : ℝ → [0, ∞]`
(`MeasureTheory.setLIntegral_range_eq_lintegral_deriv_mul_of_monotone`), since `f` is
differentiable almost everywhere and maps the null set where it is not to a null set. Monotone
Lipschitz surjections satisfy this, with `∫ g = ∫ f' · g ∘ f`
(`MeasureTheory.lintegral_eq_lintegral_deriv_mul_of_monotone`).

For `t₁ ≤ t₂`, suppose `f` is continuous on `[t₁, t₂]` with nonvanishing derivative `f'`
on `(t₁, t₂)`. If its endpoint values are `a` and `b` in either order and its interior
values lie in `(a, b)`, then `f` maps `(t₁, t₂)` onto `(a, b)`. The integral of `g` from
`a` to `b` is the integral of `|f'| • g ∘ f` over `(t₁, t₂)`
(`intervalIntegral.integral_eq_integral_Ioo_abs_deriv_smul_of_ne_zero`). This is the step
`dt = dx / |x'|` of the time quadratures of one-dimensional motions.

On nonnegative rays, the substitution `u = r^p` for `p > 0` transports integrability with
weight `r^(p - 1)` (`MeasureTheory.integrableOn_Ioi_comp_rpow_iff_of_pos`). Squaring gives
the radial weight `r` (`MeasureTheory.integrableOn_Ioi_comp_sq_iff`).

Three explicit substitutions in lower integrals over intervals are recorded as well: `s = ρ²`
turns a radial integral against `ρ dρ` over `(0, √c)` into half an integral over `(0, c)`
(`MeasureTheory.setLIntegral_Ioo_ofReal_mul_comp_sq`), the decreasing affine substitution
`s = (c - a t) / b` exchanges `(0, c / a)` and `(0, c / b)` at the cost of the factor `b / a`
(`MeasureTheory.setLIntegral_Ioo_comp_sub_mul_div`), and `t = √(r² + q)` turns `dt` over
`(√q, ∞)` into `r dr / √(r² + q)` over `(0, ∞)`
(`MeasureTheory.setLIntegral_Ioi_sqrt_eq_setLIntegral_Ioi_comp_sqrt_sq_add`). The first two are the
radial steps of computing areas in polar coordinates. In Bochner integrals, the substitution
`p = r (r + u)` turns `dr` into `dp / √(u² + 4p)`
(`MeasureTheory.setIntegral_Ioi_comp_self_mul_self_add`), and `x = e^{ct} - 1` with `c > 0` maps
`(0, ∞)` onto itself (`MeasureTheory.setIntegral_Ioi_comp_exp_mul_sub_one`,
`MeasureTheory.integrableOn_Ioi_comp_exp_mul_sub_one_iff`).

The substitution `u = c / t` exchanges `(a, b)` and `(c / b, c / a)` on an interval not
containing `0`, with `du = -c dt / t²`
(`intervalIntegral.integral_div_sq_smul_comp_const_div`). It needs no assumption on the
integrand, so it applies to step functions such as summatory functions at `c / t`.

The substitution `t = cos θ` on `[0, 1]` is also provided for functions into any real normed
space by `intervalIntegral.integral_zero_one_eq_integral_sin_smul_comp_cos`. It is adapted from
`integral_unit_eq_integral_cos` in `DLMF/Struve/Poisson.lean` of lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Filter Set
open scoped ENNReal NNReal

namespace MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set ℝ} {f f' : ℝ → ℝ}

/-- Integrability under a positive power substitution on a nonnegative ray.
The constant factor `p` in the Jacobian does not affect integrability. -/
theorem integrableOn_Ioi_comp_rpow_iff_of_pos (g : ℝ → F) {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) :
    IntegrableOn (fun x ↦ x ^ (p - 1) • g (x ^ p)) (Ioi (c ^ p⁻¹)) ↔ IntegrableOn g (Ioi c) := by
  have ha := Real.rpow_nonneg hc p⁻¹
  have hi := (Real.strictMonoOn_rpow_Ici_of_exponent_pos hp).mono (Ici_subset_Ici.mpr ha)
  have him : (fun x : ℝ ↦ x ^ p) '' Ioi (c ^ p⁻¹) = Ioi c := by
    rw [(Real.continuous_rpow_const hp.le).continuousOn.image_Ioi_of_strictMonoOn hi
      (tendsto_rpow_atTop hp), Real.rpow_inv_rpow hc hp.ne']
  have hd : ∀ x ∈ Ioi (c ^ p⁻¹),
      HasDerivWithinAt (fun r : ℝ ↦ r ^ p) (p * x ^ (p - 1)) (Ioi (c ^ p⁻¹)) x :=
    fun _ hx ↦ (Real.hasDerivAt_rpow_const (.inl (ha.trans_lt hx).ne')).hasDerivWithinAt
  rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    (hi.injOn.mono Ioi_subset_Ici_self)]
  refine (integrable_fun_smul_iff hp.ne' _).symm.trans ?_
  refine integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  rw [abs_of_pos (mul_pos hp (Real.rpow_pos_of_pos (ha.trans_lt hx) _)), mul_smul]

/-- Squaring on a nonnegative ray transports integrability with radial weight `r`. -/
theorem integrableOn_Ioi_comp_sq_iff (g : ℝ → F) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun r ↦ r • g (r ^ 2)) (Ioi a) ↔ IntegrableOn g (Ioi (a ^ 2)) := by
  have h := integrableOn_Ioi_comp_rpow_iff_of_pos g two_pos (Real.rpow_nonneg ha 2)
  rw [Real.rpow_rpow_inv ha two_ne_zero] at h
  simpa only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using h

/-- **Change of variables for a derivative nonvanishing in the interior.** If `f` has
nonvanishing derivative `f'` in the interior of an interval `s`, then the integral of `g` over
`f '' s` is the integral of `|f'| • g ∘ f` over `s`. Endpoint values are arbitrary. -/
theorem integral_image_eq_integral_abs_deriv_smul_of_ne_zero (hs : Convex ℝ s)
    (hf' : ∀ x ∈ interior s, HasDerivWithinAt f (f' x) (interior s) x)
    (hf'0 : ∀ x ∈ interior s, f' x ≠ 0) (g : ℝ → F) :
    ∫ x in f '' s, g x = ∫ x in s, |f' x| • g (f x) := by
  have hinj := hs.interior.injOn_of_hasDerivWithinAt_ne_zero
    (fun x hx ↦ (hf' x hx).continuousWithinAt)
    (fun x hx ↦ (hf' x (interior_subset hx)).mono interior_subset)
    (fun x hx ↦ hf'0 x (interior_subset hx))
  have him (p : ℝ → ℝ) : p '' s =ᵐ[volume] p '' interior s := by
    simpa only [sdiff_sdiff_cancel_left interior_subset] using
      (hs.ordConnected.finite_sdiff_interior.countable.image_sdiff_ae_eq p s volume).symm
  have he : s =ᵐ[volume] interior s := by simpa using him id
  rw [setIntegral_congr_set (him f), setIntegral_congr_set he]
  exact integral_image_eq_integral_abs_deriv_smul isOpen_interior.measurableSet hf' hinj g

/-- **Change of variables along a monotone map with Lusin's property `(N)`.** If `f : ℝ → ℝ` is
monotone and maps null sets to null sets, then `∫_{range f} g = ∫ f' · g ∘ f` for every
`g : ℝ → [0, ∞]`, with `f'` the derivative `deriv f`, which exists almost everywhere. -/
theorem setLIntegral_range_eq_lintegral_deriv_mul_of_monotone (hmono : Monotone f)
    (hn : TauCeti.HasLusinN f univ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in range f, g y = ∫⁻ x, ENNReal.ofReal (deriv f x) * g (f x) := by
  set D : Set ℝ := {x | DifferentiableAt ℝ f x}
  have hfD : range f =ᵐ[volume] f '' D := by
    rw [← image_univ]
    exact (hn.image_ae_eq_image_of_subset (subset_univ D)
      (ae_eq_univ.mpr (ae_iff.mp hmono.ae_differentiableAt))).symm
  calc ∫⁻ y in range f, g y = ∫⁻ y in f '' D, g y := setLIntegral_congr hfD
    _ = ∫⁻ x in D, ENNReal.ofReal (deriv f x) * g (f x) :=
        lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
          (measurableSet_of_differentiableAt ℝ f)
          (fun x hx ↦ hx.hasDerivAt.hasDerivWithinAt) (hmono.monotoneOn D) g
    _ = ∫⁻ x, ENNReal.ofReal (deriv f x) * g (f x) := by
        rw [Measure.restrict_eq_self_of_ae_mem hmono.ae_differentiableAt]

/-- **Change of variables along a monotone Lipschitz surjection.** If `f : ℝ → ℝ` is monotone,
Lipschitz and surjective, then `∫ g = ∫ f' · g ∘ f` for every `g : ℝ → [0, ∞]`, with `f'` the
derivative `deriv f`, which exists almost everywhere. -/
theorem lintegral_eq_lintegral_deriv_mul_of_monotone {K : ℝ≥0} (hmono : Monotone f)
    (hlip : LipschitzWith K f) (hsurj : Function.Surjective f) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y, g y = ∫⁻ x, ENNReal.ofReal (deriv f x) * g (f x) := by
  rw [← setLIntegral_univ, ← hsurj.range_eq]
  exact setLIntegral_range_eq_lintegral_deriv_mul_of_monotone hmono
    hlip.lipschitzOnWith.hasLusinN g

/-- **The substitution `s = ρ²` in a radial integral against `ρ dρ`.** For any `J : ℝ → [0, ∞]`,
`∫_0^√c J(ρ²) ρ dρ = (1 / 2) ∫_0^c J(s) ds`. -/
theorem setLIntegral_Ioo_ofReal_mul_comp_sq (c : ℝ) (J : ℝ → ℝ≥0∞) :
    ∫⁻ ρ in Ioo 0 √c, ENNReal.ofReal ρ * J (ρ ^ 2) = 2⁻¹ * ∫⁻ s in Ioo 0 c, J s := by
  have himage : (fun ρ : ℝ ↦ ρ ^ 2) '' Ioo 0 √c = Ioo 0 c := by
    ext s
    constructor
    · rintro ⟨ρ, ⟨hρ, hρc⟩, rfl⟩
      exact ⟨by positivity, (Real.lt_sqrt hρ.le).1 hρc⟩
    · rintro ⟨hs, hsc⟩
      exact ⟨√s, ⟨Real.sqrt_pos.2 hs, Real.sqrt_lt_sqrt hs.le hsc⟩, Real.sq_sqrt hs.le⟩
  have hinj : InjOn (fun ρ : ℝ ↦ ρ ^ 2) (Ioo 0 √c) := fun x hx y hy hxy ↦
    (pow_left_inj₀ hx.1.le hy.1.le two_ne_zero).1 hxy
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun ρ _ ↦ (hasDerivAt_pow 2 ρ).hasDerivWithinAt) hinj, ← lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.2 two_ne_zero)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
  have hderiv : ENNReal.ofReal |(2 : ℕ) * ρ ^ (2 - 1)| = 2 * ENNReal.ofReal ρ := by
    simp [abs_of_pos hρ.1, ENNReal.ofReal_mul]
  rw [hderiv, mul_assoc, ENNReal.inv_mul_cancel_left two_ne_zero ENNReal.ofNat_ne_top]

/-- **The affine substitution `s = (c - a t) / b`**, which maps `(0, c / a)` onto `(0, c / b)`
reversing orientation: for `a, b > 0` and any `J : ℝ → [0, ∞]`,
`∫_0^(c/a) J((c - a t) / b) dt = (b / a) ∫_0^(c/b) J(s) ds`. -/
theorem setLIntegral_Ioo_comp_sub_mul_div {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (J : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo 0 (c / a), J ((c - a * t) / b) =
      ENNReal.ofReal (b / a) * ∫⁻ s in Ioo 0 (c / b), J s := by
  have himage : (fun s : ℝ ↦ (c - b * s) / a) '' Ioo 0 (c / b) = Ioo 0 (c / a) := by
    ext t
    constructor
    · rintro ⟨s, ⟨hs, hsc⟩, rfl⟩
      rw [lt_div_iff₀ hb] at hsc
      refine ⟨div_pos (by linarith) ha, div_lt_div_of_pos_right (by nlinarith) ha⟩
    · rintro ⟨ht, htc⟩
      rw [lt_div_iff₀ ha] at htc
      refine ⟨(c - a * t) / b, ⟨div_pos (by linarith) hb, div_lt_div_of_pos_right
        (by nlinarith) hb⟩, ?_⟩
      field_simp
      ring
  have hinj : InjOn (fun s : ℝ ↦ (c - b * s) / a) (Ioo 0 (c / b)) := fun x _ y _ hxy ↦ by
    simp only at hxy
    field_simp at hxy
    nlinarith
  have hderiv : ∀ s, HasDerivAt (fun s : ℝ ↦ (c - b * s) / a) (-b / a) s := fun s ↦ by
    simpa using (((hasDerivAt_id s).const_mul b).const_sub c).div_const a
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hinj, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  congr 1
  · rw [neg_div, abs_neg, abs_of_pos (div_pos hb ha)]
  · congr 1
    field_simp
    ring

/-- **The substitution `t = √(r² + q)`**: for every real `q` and any `J : ℝ → [0, ∞]`,
`∫_(√q)^∞ J(t) dt = ∫_0^∞ J(√(r² + q)) r / √(r² + q) dr`. For `q < 0` the lower limit `√q` is `0`,
and the integrand on the right is `0` where `r² + q ≤ 0`. -/
theorem setLIntegral_Ioi_sqrt_eq_setLIntegral_Ioi_comp_sqrt_sq_add (q : ℝ) (J : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi √q, J t =
      ∫⁻ r in Ioi 0, ENNReal.ofReal (r / √(r ^ 2 + q)) * J √(r ^ 2 + q) := by
  -- the substitution is injective where `r² + q > 0`, that is, on `(√(-q), ∞)`
  have hpos {r : ℝ} (hr : r ∈ Ioi √(-q)) : 0 < r ^ 2 + q := by
    linarith [(Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hr)).1 hr]
  have himage : (fun r : ℝ ↦ √(r ^ 2 + q)) '' Ioi √(-q) = Ioi √q := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr0 : 0 < r := (Real.sqrt_nonneg _).trans_lt hr
      exact Real.sqrt_lt_sqrt_iff_of_pos (hpos hr) |>.2 (by linarith [pow_pos hr0 2])
    · intro ht
      have ht0 : 0 < t := (Real.sqrt_nonneg _).trans_lt ht
      have hq : q < t ^ 2 := (Real.sqrt_lt' ht0).1 ht
      refine ⟨√(t ^ 2 - q), Real.sqrt_lt_sqrt_iff_of_pos (sub_pos.2 hq) |>.2
        (by linarith [pow_pos ht0 2]), ?_⟩
      simp only [Real.sq_sqrt (sub_pos.2 hq).le, sub_add_cancel, Real.sqrt_sq ht0.le]
  -- the integrand on the right vanishes on the rest of `(0, ∞)`
  have hzero : ∫⁻ r in Ioi 0 \ Ioi √(-q), ENNReal.ofReal (r / √(r ^ 2 + q)) * J √(r ^ 2 + q) = 0 :=
    setLIntegral_eq_zero (measurableSet_Ioi.diff measurableSet_Ioi) fun r hr ↦ by
      have h : r ^ 2 + q ≤ 0 := by linarith [(Real.le_sqrt' hr.1).1 (not_lt.1 hr.2)]
      simp [Real.sqrt_eq_zero_of_nonpos h]
  rw [← lintegral_inter_add_sdiff _ (Ioi 0) (measurableSet_Ioi (a := √(-q))), hzero, add_zero,
    inter_eq_right.2 (Ioi_subset_Ioi (Real.sqrt_nonneg _)), ← himage]
  refine lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    (fun r hr ↦ ?_) (fun r hr s _ hrs ↦ ?_) J
  · have h := ((hasDerivAt_pow 2 r).add_const q).sqrt (hpos hr).ne'
    refine (h.congr_deriv ?_).hasDerivWithinAt
    rw [Nat.cast_ofNat, pow_one, mul_div_mul_left _ _ two_ne_zero]
  · have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans (mem_Ioi.1 hr).le
    exact Real.sqrt_le_sqrt (by gcongr)

/-- **The substitution `p = r (r + u)`**, which maps the half-line where `r > 0` and `r + u > 0`
onto `(0, ∞)`: `∫_{r > 0, r + u > 0} g (r (r + u)) dr = ∫_0^∞ g(p) / √(u² + 4p) dp`. -/
theorem setIntegral_Ioi_comp_self_mul_self_add (g : ℝ → F) (u : ℝ) :
    ∫ r in Ioi (max 0 (-u)), g (r * (r + u)) = ∫ p in Ioi 0, (√(u ^ 2 + 4 * p))⁻¹ • g p := by
  have hmem {r : ℝ} (hr : r ∈ Ioi (max 0 (-u))) : 0 < r ∧ 0 < r + u := by
    obtain ⟨h₁, h₂⟩ := max_lt_iff.1 (mem_Ioi.1 hr)
    exact ⟨h₁, by linarith⟩
  have hmono : StrictMonoOn (fun r : ℝ ↦ r * (r + u)) (Ici (max 0 (-u))) := by
    intro r hr s _ (hrs : r < s)
    obtain ⟨h₁, h₂⟩ := max_le_iff.1 (mem_Ici.1 hr)
    exact mul_lt_mul'' hrs (by linarith) h₁ (by linarith)
  have himage : (fun r : ℝ ↦ r * (r + u)) '' Ioi (max 0 (-u)) = Ioi 0 := by
    rw [ContinuousOn.image_Ioi_of_strictMonoOn (by fun_prop) hmono
      (tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ u tendsto_id))]
    rcases max_choice 0 (-u) with h | h <;> simp [h]
  rw [← himage, integral_image_eq_integral_abs_deriv_smul (f' := fun r ↦ r + u + r)
    measurableSet_Ioi (fun r _ ↦ ?_) (hmono.injOn.mono Ioi_subset_Ici_self)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hpos : 0 < r + u + r := by linarith [(hmem hr).1, (hmem hr).2]
    rw [show u ^ 2 + 4 * (r * (r + u)) = (r + u + r) ^ 2 by ring, Real.sqrt_sq hpos.le,
      abs_of_pos hpos, smul_inv_smul₀ hpos.ne']
  · simpa using ((hasDerivAt_id' r).fun_mul ((hasDerivAt_id' r).add_const u)).hasDerivWithinAt

/-- **The substitution `x = e^{ct} - 1`**, which maps `(0, ∞)` onto itself for `c > 0`:
`∫_0^∞ c e^{ct} g(e^{ct} - 1) dt = ∫_0^∞ g(x) dx`. -/
theorem setIntegral_Ioi_comp_exp_mul_sub_one {c : ℝ} (hc : 0 < c) (g : ℝ → F) :
    ∫ t in Ioi 0, (c * Real.exp (c * t)) • g (Real.exp (c * t) - 1) = ∫ x in Ioi 0, g x := by
  have h := integral_comp_mul_left_Ioi' (fun y ↦ Real.exp y • g (Real.exp y + -1)) 0 hc
  rw [integral_comp_exp_Ioi (fun y ↦ g (y + -1)), TauCeti.integral_comp_add_right_Ioi] at h
  simpa [mul_smul, integral_smul, sub_eq_add_neg] using h

/-- For `c > 0`, the integrand `c e^{ct} g(e^{ct} - 1)` of the substitution `x = e^{ct} - 1` is
integrable on `(0, ∞)` if and only if `g` is. -/
theorem integrableOn_Ioi_comp_exp_mul_sub_one_iff {c : ℝ} (hc : 0 < c) (g : ℝ → F) :
    IntegrableOn (fun t ↦ (c * Real.exp (c * t)) • g (Real.exp (c * t) - 1)) (Ioi 0) ↔
      IntegrableOn g (Ioi 0) := by
  have h := integrableOn_Ioi_comp_mul_left_iff (fun y ↦ Real.exp y • g (Real.exp y + -1)) 0 hc
  rw [integrableOn_comp_exp_Ioi (fun y ↦ g (y + -1)),
    TauCeti.integrableOn_Ioi_comp_add_right_iff] at h
  simp only [mul_smul, sub_eq_add_neg]
  rw [IntegrableOn, integrable_fun_smul_iff hc.ne']
  simpa [IntegrableOn] using h

end MeasureTheory

namespace intervalIntegral

open MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' : ℝ → ℝ} {a b t₁ t₂ : ℝ}

/-- **Change of variables along a monotone passage.** Let `t₁ ≤ t₂` and let `f` be continuous
on `[t₁, t₂]` with nonvanishing derivative `f'` on `(t₁, t₂)`. If `f` takes the endpoint values
`a` and `b` in either order and maps `(t₁, t₂)` into `(a, b)`, then the integral of `g` from `a` to
`b` is the integral of `|f'| • g ∘ f` over `(t₁, t₂)`. -/
theorem integral_eq_integral_Ioo_abs_deriv_smul_of_ne_zero (ht : t₁ ≤ t₂)
    (hf : ContinuousOn f (Icc t₁ t₂))
    (hf' : ∀ t ∈ Ioo t₁ t₂, HasDerivWithinAt f (f' t) (Ioo t₁ t₂) t)
    (hf'0 : ∀ t ∈ Ioo t₁ t₂, f' t ≠ 0) (hends : f t₁ = a ∧ f t₂ = b ∨ f t₁ = b ∧ f t₂ = a)
    (hmaps : MapsTo f (Ioo t₁ t₂) (Ioo a b)) (g : ℝ → F) :
    ∫ x in a..b, g x = ∫ t in Ioo t₁ t₂, |f' t| • g (f t) := by
  have himage : f '' Ioo t₁ t₂ = Ioo a b := by
    refine hmaps.image_subset.antisymm ?_
    rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simpa only [h₁, h₂] using intermediate_value_Ioo ht hf
    · simpa only [h₁, h₂] using intermediate_value_Ioo' ht hf
  have hab : a ≤ b := by
    rcases ht.eq_or_lt with rfl | ht'
    · rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [← h₁, ← h₂]
    · obtain ⟨h₁, h₂⟩ := hmaps ⟨left_lt_add_div_two.2 ht', add_div_two_lt_right.2 ht'⟩
      exact (h₁.trans h₂).le
  rw [integral_of_le hab, integral_Ioc_eq_integral_Ioo, ← himage,
    integral_image_eq_integral_abs_deriv_smul_of_ne_zero (convex_Ioo t₁ t₂)
      (by rwa [isOpen_Ioo.interior_eq]) (by rwa [isOpen_Ioo.interior_eq]) g]

/-- **The substitution `u = c / t`.** On an interval not containing `0`,
`∫_a^b (c / t²) g(c / t) dt = ∫_{c/b}^{c/a} g(u) du`, for every real `c` and every `g`. Taking
`a = 1` and `b = c > 0` gives `∫_1^c (c / t²) g(c / t) dt = ∫_1^c g(u) du`. -/
theorem integral_div_sq_smul_comp_const_div (c : ℝ) (h : (0 : ℝ) ∉ uIcc a b) (g : ℝ → F) :
    ∫ t in a..b, (c / t ^ 2) • g (c / t) = ∫ u in c / b..c / a, g u := by
  have hne : ∀ t ∈ Ioo (min a b) (max a b), t ≠ 0 := fun t ht h₀ ↦
    h (h₀ ▸ Ioo_subset_Icc_self ht)
  have hcont : ContinuousOn (fun t ↦ c / t) (uIcc a b) :=
    continuousOn_const.div continuousOn_id fun t ht h₀ ↦ h (h₀ ▸ ht)
  have hderiv : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt (fun t ↦ c / t) (-(c / t ^ 2)) t :=
    fun t ht ↦ by simpa [div_eq_mul_inv] using (hasDerivAt_inv (hne t ht)).const_mul c
  have key : -∫ t in a..b, (c / t ^ 2) • g (c / t) = ∫ u in c / a..c / b, g u := by
    rcases le_or_gt 0 c with hc | hc
    · have h' := integral_deriv_smul_comp_of_deriv_nonpos (g := g) hcont hderiv
        fun t _ ↦ neg_nonpos.mpr (div_nonneg hc (sq_nonneg t))
      simpa only [Function.comp_apply, neg_smul, integral_neg] using h'
    · have h' := integral_deriv_smul_comp_of_deriv_nonneg (g := g) hcont hderiv
        fun t _ ↦ neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg t))
      simpa only [Function.comp_apply, neg_smul, integral_neg] using h'
  rw [integral_symm (c / a), ← key, neg_neg]

/-- The substitution `t = cos θ` on `[0, 1]`: `∫₀¹ g(t) dt = ∫₀^{π/2} sin θ g(cos θ) dθ`. -/
theorem integral_zero_one_eq_integral_sin_smul_comp_cos (g : ℝ → F) :
    ∫ t in (0 : ℝ)..1, g t = ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ • g (Real.cos θ) := by
  have h := integral_deriv_smul_comp_of_deriv_nonpos (f := Real.cos)
    (f' := fun θ => -Real.sin θ) (g := g) (a := 0) (b := Real.pi / 2)
    Real.continuous_cos.continuousOn (fun θ _ => Real.hasDerivAt_cos θ) (fun θ hθ => by
      simp only [min_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        max_eq_right (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      exact neg_nonpos.2 (Real.sin_pos_of_pos_of_lt_pi hθ.1
        (by linarith [hθ.2, Real.pi_pos])).le)
  simp only [Function.comp_apply, Real.cos_zero, Real.cos_pi_div_two, neg_smul,
    integral_neg] at h
  rw [integral_symm 0 1] at h
  exact neg_injective h.symm

end intervalIntegral
