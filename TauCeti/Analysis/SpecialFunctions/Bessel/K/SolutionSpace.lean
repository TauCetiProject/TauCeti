/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Bessel.PositiveAxisK
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Equation
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Schlafli

/-!
# The solutions of the modified Bessel equation on the positive axis

For a complex order `ν`, this file describes the solutions `w : ℝ → ℂ` of the modified Bessel
equation

`u² w''(u) + u w'(u) − (u² + ν²) w(u) = 0`          (DLMF 10.25.1)

on the positive axis `u > 0`, in terms of the decaying solution `K_ν(u)`
(`Complex.positiveAxisBesselK`) and the solution `I_ν(u)` (`Complex.besselI`, restricted to the
positive axis):

* the Wronskian of the pair is `K_ν(u) I_ν′(u) − K_ν′(u) I_ν(u) = 1/u` (DLMF 10.28.2);
* every solution is `α K_ν + β I_ν` on `(0, ∞)` for a unique pair of constants `α`, `β`, so the
  solution space is two-dimensional;
* `I_ν(u)` is not `O(e^{a u})` as `u → ∞` for any `a < 1`;
* hence a solution that is `O(e^{a u})` as `u → ∞` for some `a < 1`, in particular one bounded by
  `C e^{−u/2}` for large `u`, is a constant multiple of `K_ν`.

The last statement is the dichotomy used for the Fourier modes of a square-integrable
eigenfunction of the hyperbolic Laplacian: such a mode is `√y` times a solution of the modified
Bessel equation in `2π|n|y`, and square-integrability excludes the growing solution.

## Proofs

The equation is the Sturm–Liouville equation `(u w′)′ = (u + ν²/u) w`, so for two solutions `f`, `g`
the product `u (f g′ − f′ g)` is constant on `(0, ∞)` (Abel's identity). For the pair `K_ν`, `I_ν`
this constant is `1`, by the Wronskian of Macdonald's function `Complex.besselK` on the slit plane
(`Complex.besselK_mul_deriv_besselI_sub`), which agrees with `K_ν` on the positive axis
(`Complex.besselK_ofReal_eq_positiveAxisBesselK`). For a solution `w`, the constants
`α = u (w I_ν′ − w′ I_ν)` and `β = u (K_ν w′ − K_ν′ w)` satisfy `w = α K_ν + β I_ν`, pointwise
from the three Wronskian identities, with no appeal to an existence or uniqueness theorem for the
equation.

For the growth of `I_ν`, write `G(u) = K_ν(u) I_ν(u) − log u`. By the Wronskian,
`G′ = 2 K_ν′ I_ν`. If `I_ν(u) = O(e^{a u})` with `a < 1`, then, since `K_ν` and `K_ν′` are
`O(e^{−u})`, the product `K_ν I_ν` tends to `0` and `K_ν′ I_ν` is integrable at infinity, so
`log u = K_ν(u) I_ν(u) − G(u)` would have a finite limit.

## Main results

* `Complex.positiveAxisBesselK_mul_deriv_besselI_sub`: the Wronskian
  `K_ν(u) I_ν′(u) − K_ν′(u) I_ν(u) = 1/u` on the positive axis.
* `Complex.existsUnique_eqOn_mul_positiveAxisBesselK_add_mul_besselI_of_bessel_ode`: every
  solution on `(0, ∞)` is a unique combination `α K_ν + β I_ν`.
* `Complex.not_isBigO_besselI_exp`: `I_ν(u)` is not `O(e^{a u})` as `u → ∞`, for `a < 1`.
* `Complex.exists_eqOn_mul_positiveAxisBesselK_of_bessel_ode`: a solution that is `O(e^{a u})` as
  `u → ∞`, for some `a < 1`, is a constant multiple of `K_ν` on `(0, ∞)`.

## References

* NIST *Digital Library of Mathematical Functions*, 10.25.1, 10.28.2 and §10.25(ii),
  <https://dlmf.nist.gov/10.25>, <https://dlmf.nist.gov/10.28>.
-/

public section

noncomputable section

open Set Filter Topology Asymptotics MeasureTheory

namespace Complex

/-! ### Restriction to the positive axis -/

/-- For a function `F` holomorphic on the slit plane, the restriction `u ↦ F(u)` to the positive
axis has derivative `F′(u)` and second derivative `F′′(u)` at `u > 0`. -/
private lemma hasDerivAt_ofReal_comp_of_analyticOnNhd {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F slitPlane) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ F x) (deriv F u) u ∧
      HasDerivAt (deriv fun x : ℝ ↦ F x) (deriv (deriv F) u) u := by
  have h₁ {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ ↦ F x) (deriv F x) x :=
    (hF x (ofReal_mem_slitPlane.mpr hx)).differentiableAt.hasDerivAt.comp_ofReal
  refine ⟨h₁ hu, ?_⟩
  have he : (deriv fun x : ℝ ↦ F x) =ᶠ[𝓝 u] fun x : ℝ ↦ deriv F x := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact (h₁ hx).deriv
  exact ((hF u (ofReal_mem_slitPlane.mpr hu)).deriv.differentiableAt.hasDerivAt.comp_ofReal
    ).congr_of_eventuallyEq he

/-- Near a point `u > 0`, `K_ν` agrees with the restriction of Macdonald's function
`Complex.besselK ν` to the real axis. -/
private lemma positiveAxisBesselK_eventuallyEq_besselK (ν : ℂ) {u : ℝ} (hu : 0 < u) :
    positiveAxisBesselK ν =ᶠ[𝓝 u] fun x : ℝ ↦ besselK ν x := by
  filter_upwards [Ioi_mem_nhds hu] with x hx
  exact (besselK_ofReal_eq_positiveAxisBesselK ν hx).symm

/-- `K_ν′` is differentiable at every `u ≠ 0`. -/
private lemma differentiableAt_deriv_positiveAxisBesselK (ν : ℂ) {u : ℝ} (hu : u ≠ 0) :
    DifferentiableAt ℝ (deriv (positiveAxisBesselK ν)) u := by
  have he : deriv (positiveAxisBesselK ν) =ᶠ[𝓝 u] fun x ↦
      -(positiveAxisBesselK (ν + 1) x + positiveAxisBesselK (ν - 1) x) / 2 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hu)] with x hx
    exact (hasDerivAt_positiveAxisBesselK_arg ν (mem_compl_singleton_iff.mp hx)).deriv
  exact ((((hasDerivAt_positiveAxisBesselK_arg (ν + 1) hu).add
    (hasDerivAt_positiveAxisBesselK_arg (ν - 1) hu)).neg.div_const 2).differentiableAt
    ).congr_of_eventuallyEq he

/-- The restriction of `I_ν` to the positive axis solves the modified Bessel equation there. -/
private lemma besselI_ofReal_ode (ν : ℂ) {u : ℝ} (hu : 0 < u) :
    (u : ℂ) ^ 2 * deriv (deriv fun x : ℝ ↦ besselI ν x) u +
      u * deriv (fun x : ℝ ↦ besselI ν x) u - ((u : ℂ) ^ 2 + ν ^ 2) * besselI ν u = 0 := by
  obtain ⟨h₁, h₂⟩ := hasDerivAt_ofReal_comp_of_analyticOnNhd (analyticOnNhd_besselI ν) hu
  have h := besselI_ode ν (ofReal_mem_slitPlane.mpr hu)
  rw [Function.iterate_succ_apply', Function.iterate_one] at h
  rw [h₁.deriv, h₂.deriv]
  exact h

/-- `K_ν` solves the modified Bessel equation on the positive axis, with the second derivative
written as `deriv (deriv _)`. -/
private lemma positiveAxisBesselK_ode' (ν : ℂ) (u : ℝ) :
    (u : ℂ) ^ 2 * deriv (deriv (positiveAxisBesselK ν)) u +
      u * deriv (positiveAxisBesselK ν) u - ((u : ℂ) ^ 2 + ν ^ 2) * positiveAxisBesselK ν u =
        0 := by
  have h := positiveAxisBesselK_ode ν u
  rwa [Function.iterate_succ_apply', Function.iterate_one] at h

/-- **The Wronskian of `K_ν` and `I_ν` on the positive axis** (DLMF 10.28.2):
`K_ν(u) I_ν′(u) − K_ν′(u) I_ν(u) = 1/u` for `u > 0`. -/
theorem positiveAxisBesselK_mul_deriv_besselI_sub (ν : ℂ) {u : ℝ} (hu : 0 < u) :
    positiveAxisBesselK ν u * deriv (fun x : ℝ ↦ besselI ν x) u -
      deriv (positiveAxisBesselK ν) u * besselI ν u = 1 / u := by
  have hslit : (u : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hu
  have hK : HasDerivAt (positiveAxisBesselK ν) (deriv (besselK ν) u) u :=
    (analyticOnNhd_besselK ν u hslit).differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq
      (positiveAxisBesselK_eventuallyEq_besselK ν hu)
  rw [(hasDerivAt_ofReal_comp_of_analyticOnNhd (analyticOnNhd_besselI ν) hu).1.deriv, hK.deriv,
    ← besselK_ofReal_eq_positiveAxisBesselK ν hu]
  exact besselK_mul_deriv_besselI_sub ν hslit

/-! ### The solution space -/

variable {ν : ℂ} {w : ℝ → ℂ}

/-- **Abel's identity** for the modified Bessel equation on the positive axis: for two solutions
`f`, `g`, the product `u (f g′ − f′ g)` of `u` with their Wronskian is constant on `(0, ∞)`.
This is `TauCeti.mul_wronskian_eq_of_sturmLiouville` for functions of a real variable with
complex values. -/
private lemma mul_wronskian_eq_of_bessel_ode {f g : ℝ → ℂ}
    (hf : DifferentiableOn ℝ f (Ioi 0)) (hf' : DifferentiableOn ℝ (deriv f) (Ioi 0))
    (hg : DifferentiableOn ℝ g (Ioi 0)) (hg' : DifferentiableOn ℝ (deriv g) (Ioi 0))
    (hfo : ∀ u : ℝ, 0 < u →
      (u : ℂ) ^ 2 * deriv (deriv f) u + u * deriv f u - ((u : ℂ) ^ 2 + ν ^ 2) * f u = 0)
    (hgo : ∀ u : ℝ, 0 < u →
      (u : ℂ) ^ 2 * deriv (deriv g) u + u * deriv g u - ((u : ℂ) ^ 2 + ν ^ 2) * g u = 0)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x : ℂ) * (f x * deriv g x - deriv f x * g x) =
      (y : ℂ) * (f y * deriv g y - deriv f y * g y) := by
  have hd (u : ℝ) (hu : 0 < u) :
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (f t * deriv g t - deriv f t * g t)) 0 u := by
    have hn := isOpen_Ioi.mem_nhds (mem_Ioi.mpr hu)
    have h := (hasDerivAt_id u).ofReal_comp.mul
      (((hf.differentiableAt hn).hasDerivAt.mul (hg'.differentiableAt hn).hasDerivAt).sub
        ((hf'.differentiableAt hn).hasDerivAt.mul (hg.differentiableAt hn).hasDerivAt))
    refine h.congr_deriv ?_
    have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
    -- multiplied by `u`, the derivative is `f · (equation for g) − g · (equation for f)`
    refine mul_left_cancel₀ hu' ?_
    simp only [Pi.mul_apply, Pi.sub_apply, id_eq, ofReal_one, one_mul, mul_zero]
    linear_combination f u * hgo u hu - g u * hfo u hu
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hd u hu).deriv) hx hy

/-- **The solution space of the modified Bessel equation on the positive axis.** Every solution
`w : ℝ → ℂ` of `u² w′′ + u w′ − (u² + ν²) w = 0` on `(0, ∞)` is a combination `α K_ν + β I_ν`
there, with unique constants `(α, β)`. -/
theorem existsUnique_eqOn_mul_positiveAxisBesselK_add_mul_besselI_of_bessel_ode
    (hw : DifferentiableOn ℝ w (Ioi 0)) (hw' : DifferentiableOn ℝ (deriv w) (Ioi 0))
    (hode : ∀ u : ℝ, 0 < u →
      (u : ℂ) ^ 2 * deriv (deriv w) u + u * deriv w u - ((u : ℂ) ^ 2 + ν ^ 2) * w u = 0) :
    ∃! c : ℂ × ℂ,
      EqOn w (fun u ↦ c.1 * positiveAxisBesselK ν u + c.2 * besselI ν u) (Ioi 0) := by
  set K := positiveAxisBesselK ν
  set I : ℝ → ℂ := fun x ↦ besselI ν x
  have hI (u : ℝ) (hu : 0 < u) :=
    hasDerivAt_ofReal_comp_of_analyticOnNhd (analyticOnNhd_besselI ν) hu
  have hKd : DifferentiableOn ℝ K (Ioi 0) := fun u hu ↦
    (hasDerivAt_positiveAxisBesselK_arg ν (ne_of_gt hu)).differentiableAt.differentiableWithinAt
  have hKd' : DifferentiableOn ℝ (deriv K) (Ioi 0) := fun u hu ↦
    (differentiableAt_deriv_positiveAxisBesselK ν (ne_of_gt hu)).differentiableWithinAt
  have hId : DifferentiableOn ℝ I (Ioi 0) := fun u hu ↦
    (hI u hu).1.differentiableAt.differentiableWithinAt
  have hId' : DifferentiableOn ℝ (deriv I) (Ioi 0) := fun u hu ↦
    (hI u hu).2.differentiableAt.differentiableWithinAt
  have hKo (u : ℝ) (_ : 0 < u) := positiveAxisBesselK_ode' ν u
  have hIo (u : ℝ) (hu : 0 < u) := besselI_ofReal_ode ν hu
  have hW (u : ℝ) (hu : 0 < u) : (u : ℂ) * (K u * deriv I u - deriv K u * I u) = 1 := by
    rw [positiveAxisBesselK_mul_deriv_besselI_sub ν hu]
    exact mul_one_div_cancel (ofReal_ne_zero.mpr hu.ne')
  -- the coefficients are the Wronskians of `w` with `I_ν` and of `K_ν` with `w`, at `u = 1`
  set α : ℂ := (1 : ℝ) * (w 1 * deriv I 1 - deriv w 1 * I 1)
  set β : ℂ := (1 : ℝ) * (K 1 * deriv w 1 - deriv K 1 * w 1)
  refine ⟨(α, β), fun u hu ↦ ?_, fun c hc ↦ ?_⟩
  · have h₁ := mul_wronskian_eq_of_bessel_ode hw hw' hId hId' hode hIo hu one_pos
    have h₂ := mul_wronskian_eq_of_bessel_ode hKd hKd' hw hw' hKo hode hu one_pos
    linear_combination K u * h₁ + I u * h₂ - w u * hW u hu
  · -- differentiating the representation at `u = 1` recovers the two Wronskians
    have he : w =ᶠ[𝓝 1] fun u ↦ c.1 * K u + c.2 * I u :=
      eventually_of_mem (isOpen_Ioi.mem_nhds (mem_Ioi.mpr one_pos)) hc
    have hc' : HasDerivAt (fun u ↦ c.1 * K u + c.2 * I u)
        (c.1 * deriv K 1 + c.2 * deriv I 1) 1 :=
      ((hKd.differentiableAt (Ioi_mem_nhds one_pos)).hasDerivAt.const_mul c.1).add
        ((hId.differentiableAt (Ioi_mem_nhds one_pos)).hasDerivAt.const_mul c.2)
    have hd : deriv w 1 = c.1 * deriv K 1 + c.2 * deriv I 1 := he.deriv_eq.trans hc'.deriv
    have h1 : w 1 = c.1 * K 1 + c.2 * I 1 := hc (mem_Ioi.mpr one_pos)
    have hW1 := hW 1 one_pos
    refine Prod.ext ?_ ?_
    · simp only [α, h1, hd]
      linear_combination -c.1 * hW1
    · simp only [β, h1, hd]
      linear_combination -c.2 * hW1

/-! ### The growth of `I_ν` and the decaying solutions -/

/-- On `[1, ∞)`, both `K_ν` and `K_ν′` are bounded by a constant multiple of `e^{−u}`. -/
private lemma exists_norm_positiveAxisBesselK_le_exp (ν : ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ u → ‖positiveAxisBesselK ν u‖ ≤ C * Real.exp (-u) ∧
      ‖deriv (positiveAxisBesselK ν) u‖ ≤ C * Real.exp (-u) := by
  have hs : Bornology.IsBounded (re '' {ν - 1, ν, ν + 1}) :=
    ((toFinite _).image _).isBounded
  obtain ⟨C, hC⟩ := exists_norm_positiveAxisBesselK_le hs
  have hb (μ : ℂ) (hμ : μ ∈ ({ν - 1, ν, ν + 1} : Set ℂ)) (u : ℝ) (hu : 1 ≤ u) :
      ‖positiveAxisBesselK μ u‖ ≤ max C 0 * Real.exp (-u) := by
    refine (hC μ hμ u hu).trans ?_
    have hr : u ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu (by norm_num)
    calc C * u ^ (-(1 / 2) : ℝ) * Real.exp (-u)
        ≤ max C 0 * u ^ (-(1 / 2) : ℝ) * Real.exp (-u) := by gcongr; exact le_max_left _ _
      _ ≤ max C 0 * 1 * Real.exp (-u) := by gcongr
      _ = max C 0 * Real.exp (-u) := by rw [mul_one]
  refine ⟨max C 0, le_max_right _ _, fun u hu ↦ ⟨hb ν (by simp) u hu, ?_⟩⟩
  rw [(hasDerivAt_positiveAxisBesselK_arg ν (by linarith : u ≠ 0)).deriv, norm_div, norm_neg,
    RCLike.norm_ofNat]
  have h₁ := hb (ν + 1) (by simp) u hu
  have h₂ := hb (ν - 1) (by simp) u hu
  linarith [norm_add_le (positiveAxisBesselK (ν + 1) u) (positiveAxisBesselK (ν - 1) u)]

/-- If `f` is continuous on `(0, ∞)` and `O(e^{a u})` as `u → ∞` with `a < 1`, then `K_ν f → 0`
and `K_ν′ f` is integrable on a half-line `(U, ∞)`, since `K_ν` and `K_ν′` are `O(e^{−u})`. -/
private lemma tendsto_mul_and_integrableOn_of_isBigO (ν : ℂ) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0)) {a : ℝ} (ha : a < 1)
    (hO : f =O[atTop] fun u ↦ Real.exp (a * u)) :
    Tendsto (fun u ↦ positiveAxisBesselK ν u * f u) atTop (𝓝 0) ∧
      ∃ U, 0 < U ∧ IntegrableOn (fun u ↦ deriv (positiveAxisBesselK ν) u * f u) (Ioi U) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_positiveAxisBesselK_le_exp ν
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp hc
  set U := max U₀ 1
  have hU1 : 1 ≤ U := le_max_right _ _
  -- the bounds `|K_ν f|, |K_ν′ f| ≤ C c e^{−(1 − a) u}` for `u ≥ U`
  have hbound (u : ℝ) (hu : U ≤ u) :
      ‖positiveAxisBesselK ν u * f u‖ ≤ C * c * Real.exp (-(1 - a) * u) ∧
        ‖deriv (positiveAxisBesselK ν) u * f u‖ ≤ C * c * Real.exp (-(1 - a) * u) := by
    have hu1 : 1 ≤ u := hU1.trans hu
    have hfu : ‖f u‖ ≤ c * Real.exp (a * u) := by
      simpa only [Real.norm_eq_abs, Real.abs_exp] using hU₀ u ((le_max_left _ _).trans hu)
    have he : C * Real.exp (-u) * (c * Real.exp (a * u)) = C * c * Real.exp (-(1 - a) * u) := by
      rw [show -(1 - a) * u = -u + a * u by ring, Real.exp_add]
      ring
    rw [norm_mul, norm_mul, ← he]
    exact ⟨mul_le_mul (hC u hu1).1 hfu (norm_nonneg _) (by positivity),
      mul_le_mul (hC u hu1).2 hfu (norm_nonneg _) (by positivity)⟩
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-(1 - a) * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  refine ⟨squeeze_zero_norm' (eventually_atTop.mpr ⟨U, fun u hu ↦ (hbound u hu).1⟩)
    (by simpa only [mul_zero] using hexp.const_mul (C * c)), U, by linarith, ?_⟩
  have hcont : ContinuousOn (fun u ↦ deriv (positiveAxisBesselK ν) u * f u) (Ioi U) := by
    refine ContinuousOn.mul (fun u hu ↦ ?_) (hf.mono (Ioi_subset_Ioi (by linarith)))
    exact (differentiableAt_deriv_positiveAxisBesselK ν
      (by linarith [mem_Ioi.mp hu])).continuousAt.continuousWithinAt
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi U (by linarith : 0 < 1 - a)).const_mul
    (C * c)) (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun u hu ↦ (hbound u (le_of_lt hu)).2)

/-- **`I_ν` grows.** For every complex order `ν` and every `a < 1`, the restriction of `I_ν` to
the positive axis is not `O(e^{a u})` as `u → ∞`. -/
theorem not_isBigO_besselI_exp (ν : ℂ) {a : ℝ} (ha : a < 1) :
    ¬ (fun u : ℝ ↦ besselI ν u) =O[atTop] fun u ↦ Real.exp (a * u) := by
  intro hO
  set K := positiveAxisBesselK ν
  set I : ℝ → ℂ := fun x ↦ besselI ν x
  have hIder (u : ℝ) (hu : 0 < u) : HasDerivAt I (deriv I u) u :=
    (hasDerivAt_ofReal_comp_of_analyticOnNhd (analyticOnNhd_besselI ν) hu).1.differentiableAt
      |>.hasDerivAt
  obtain ⟨hKI, U, hU, hint⟩ := tendsto_mul_and_integrableOn_of_isBigO ν
    (fun u hu ↦ (hIder u hu).continuousAt.continuousWithinAt) ha hO
  -- `G = K_ν I_ν − log` has derivative `F = 2 K_ν′ I_ν`, by the Wronskian
  set F : ℝ → ℂ := fun u ↦ 2 * (deriv K u * I u)
  set G : ℝ → ℂ := fun u ↦ K u * I u - (Real.log u : ℂ)
  have hG (u : ℝ) (hu : 0 < u) : HasDerivAt G (F u) u := by
    refine ((((hasDerivAt_positiveAxisBesselK_arg ν hu.ne').differentiableAt.hasDerivAt).mul
      (hIder u hu)).sub (Real.hasDerivAt_log hu.ne').ofReal_comp).congr_deriv ?_
    have hW : K u * deriv I u - deriv K u * I u = 1 / u :=
      positiveAxisBesselK_mul_deriv_besselI_sub ν hu
    simp only [F, ofReal_inv]
    linear_combination hW
  -- `G(b) = G(U) + ∫_U^b F`
  have hFTC (b : ℝ) (hb : U ≤ b) : G b = G U + ∫ u in U..b, F u := by
    have hsub : uIcc U b ⊆ Ioi 0 := by
      rw [uIcc_of_le hb]
      exact fun u hu ↦ mem_Ioi.mpr (by linarith [hu.1])
    have hFc : ContinuousOn F (uIcc U b) := fun u hu ↦
      (continuousAt_const.mul ((differentiableAt_deriv_positiveAxisBesselK ν
        (mem_Ioi.mp (hsub hu)).ne').continuousAt.mul
        (hIder u (hsub hu)).continuousAt)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ hG u (hsub hu))
      hFc.intervalIntegrable]
    ring
  -- hence `log u = K_ν I_ν − G(U) − ∫_U^u F` would converge, but `|log u| → ∞`
  have hlog : Tendsto (fun u : ℝ ↦ (Real.log u : ℂ)) atTop
      (𝓝 (0 - (G U + ∫ u in Ioi U, F u))) := by
    refine (hKI.sub (tendsto_const_nhds.add
      (intervalIntegral_tendsto_integral_Ioi U (hint.const_mul 2) tendsto_id))).congr' ?_
    filter_upwards [eventually_ge_atTop U] with b hb
    have h := hFTC b hb
    simp only [G, id] at h ⊢
    linear_combination h
  have h := hlog.norm
  simp only [norm_real] at h
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop) _ h

/-- **The decaying solutions of the modified Bessel equation.** A solution `w : ℝ → ℂ` of
`u² w′′ + u w′ − (u² + ν²) w = 0` on `(0, ∞)` that is `O(e^{a u})` as `u → ∞` for some `a < 1`,
for instance one bounded by `C e^{−u/2}` for large `u`, is a constant multiple of `K_ν` on
`(0, ∞)`. -/
theorem exists_eqOn_mul_positiveAxisBesselK_of_bessel_ode
    (hw : DifferentiableOn ℝ w (Ioi 0)) (hw' : DifferentiableOn ℝ (deriv w) (Ioi 0))
    (hode : ∀ u : ℝ, 0 < u →
      (u : ℂ) ^ 2 * deriv (deriv w) u + u * deriv w u - ((u : ℂ) ^ 2 + ν ^ 2) * w u = 0)
    {a : ℝ} (ha : a < 1) (hO : w =O[atTop] fun u ↦ Real.exp (a * u)) :
    ∃ α : ℂ, EqOn w (fun u ↦ α * positiveAxisBesselK ν u) (Ioi 0) := by
  obtain ⟨⟨α, β⟩, hrep, -⟩ :=
    existsUnique_eqOn_mul_positiveAxisBesselK_add_mul_besselI_of_bessel_ode hw hw' hode
  suffices hβ : β = 0 by
    refine ⟨α, fun u hu ↦ ?_⟩
    simpa only [hβ, zero_mul, add_zero] using hrep hu
  by_contra hβ
  -- with `a' = max a 0`, both `w` and `K_ν` are `O(e^{a' u})`
  set a' := max a 0
  have hexp : (fun u : ℝ ↦ Real.exp (a * u)) =O[atTop] fun u ↦ Real.exp (a' * u) := by
    refine IsBigO.of_bound 1 (eventually_atTop.mpr ⟨0, fun u hu ↦ ?_⟩)
    simp only [Real.norm_eq_abs, Real.abs_exp, one_mul, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hu
  obtain ⟨C, hC0, hC⟩ := exists_norm_positiveAxisBesselK_le_exp ν
  have hK : positiveAxisBesselK ν =O[atTop] fun u ↦ Real.exp (a' * u) := by
    refine IsBigO.of_bound C (eventually_atTop.mpr ⟨1, fun u hu ↦ ?_⟩)
    refine (hC u hu).1.trans ?_
    rw [Real.norm_eq_abs, Real.abs_exp]
    gcongr
    nlinarith [le_max_right a 0]
  -- so `I_ν = β⁻¹ (w − α K_ν)` on `(0, ∞)` is `O(e^{a' u})`, which is impossible
  have hI : (fun u : ℝ ↦ besselI ν u) =O[atTop] fun u ↦ Real.exp (a' * u) := by
    refine (((hO.trans hexp).sub (hK.const_mul_left α)).const_mul_left β⁻¹).congr' ?_
      EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with u hu
    have h := hrep (mem_Ioi.mpr hu)
    simp only at h ⊢
    field_simp
    linear_combination h
  exact not_isBigO_besselI_exp ν (max_lt ha one_pos) hI

end Complex
