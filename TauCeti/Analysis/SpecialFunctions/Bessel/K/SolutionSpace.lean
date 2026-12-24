/-
Copyright (c) 2026 Bastiaan J Braams, The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.PositiveAxisK
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.ODE.Complex.Wronskian
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Equation
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Schlafli
import TauCeti.Analysis.SpecialFunctions.Bessel.SolutionSpace

/-!
# The solutions of the modified Bessel equation

For a complex order `ν`, this file describes the solutions of the modified Bessel equation

`z² w′′(z) + z w′(z) − (z² + ν²) w(z) = 0`          (DLMF 10.25.1)

in terms of the modified Bessel functions `K_ν` and `I_ν`, first for holomorphic solutions on
the principal slit plane and then for solutions `w : ℝ → ℂ` on the positive axis.

## The slit plane

For every complex order `ν`, the modified Bessel functions `Complex.besselK ν` and
`Complex.besselI ν` span the holomorphic solutions of the modified Bessel equation on every
preconnected open subset of the principal slit plane, including at integer orders, since their
Wronskian `𝒲{K_ν, I_ν} = 1/z` (DLMF 10.28.2, `Complex.besselK_mul_deriv_besselI_sub`) vanishes
nowhere. The span argument is `IsOpen.exists_eq_mul_add_mul_of_secondOrderLinearEquation`, as for
the pair `J_ν`, `Y_ν` in `TauCeti.Analysis.SpecialFunctions.Bessel.SolutionSpace`.

## The positive axis

On the positive axis `u > 0`, the solutions `w : ℝ → ℂ` are described in terms of the decaying
solution `K_ν(u)` (`Complex.positiveAxisBesselK`) and the solution `I_ν(u)` (`Complex.besselI`,
restricted to the positive axis):

* the Wronskian of the pair is `K_ν(u) I_ν′(u) − K_ν′(u) I_ν(u) = 1/u` (DLMF 10.28.2);
* every solution is `α K_ν + β I_ν` on `(0, ∞)` for a unique pair of constants `α`, `β`, so the
  solution space is two-dimensional;
* `I_ν(u)` is not `O(e^{a u})` as `u → ∞` for any `a < 1`;
* hence a solution that is `O(e^{a u})` as `u → ∞` for some `a < 1`, in particular one bounded by
  `C e^{−u/2}` for large `u`, is a constant multiple of `K_ν`.

The last statement is the dichotomy used for the Fourier modes of a square-integrable
eigenfunction of the hyperbolic Laplacian: such a mode is `√y` times a solution of the modified
Bessel equation in `2π|n|y`, and square-integrability excludes the growing solution.

## Proofs on the positive axis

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

* `IsOpen.exists_eq_mul_besselK_add_mul_besselI_of_modified_bessel_ode`: every holomorphic
  solution of the modified Bessel equation on a preconnected open subset of the slit plane is
  `a K_ν + b I_ν` there.
* `IsOpen.exists_eq_mul_besselK_add_mul_besselI_of_normalized_modified_bessel_ode`: the same for
  the equation in the normalized form `w′′ + w′/z + (−1 − ν²/z²) w = 0`.
* `Complex.positiveAxisBesselK_mul_deriv_besselI_sub`: the Wronskian
  `K_ν(u) I_ν′(u) − K_ν′(u) I_ν(u) = 1/u` on the positive axis.
* `Complex.existsUnique_eqOn_mul_positiveAxisBesselK_add_mul_besselI_of_modified_bessel_ode`: every
  solution on `(0, ∞)` is a unique combination `α K_ν + β I_ν`.
* `Complex.not_isBigO_besselI_exp`: `I_ν(u)` is not `O(e^{a u})` as `u → ∞`, for `a < 1`.
* `Complex.exists_eqOn_mul_positiveAxisBesselK_of_modified_bessel_ode_of_isBigO`: a solution that is
  `O(e^{a u})` as `u → ∞`, for some `a < 1`, is a constant multiple of `K_ν` on `(0, ∞)`.
* `Complex.exists_eqOn_mul_sqrt_mul_positiveAxisBesselK_of_deriv_deriv_eq_of_isBigO`: a solution of
  `g'' = (c² + (ν² - 1/4)/y²) g` on `(0, ∞)` that is `O(e^{a y})` as `y → ∞`, for some `a < c`, is a
  constant multiple of `√y K_ν(c y)`.

## References

* NIST *Digital Library of Mathematical Functions*, 10.25.1, 10.28.2 and §10.25(ii),
  <https://dlmf.nist.gov/10.25>, <https://dlmf.nist.gov/10.28>.

The slit-plane results are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Struve/SeriesAndEquations.lean`
(`eq_besselK_besselI_of_residual`), with the span argument replaced by Tau Ceti's span criterion
for second-order linear equations.
-/

public section

noncomputable section

open Set Filter Topology Asymptotics MeasureTheory

/-! ### The slit plane -/

/-- The modified Bessel functions `K_ν`, `I_ν` span the holomorphic solutions of the modified
Bessel equation `z² w′′ + z w′ − (z² + ν²) w = 0` on every preconnected open subset of the slit
plane, for every complex order `ν`. -/
theorem IsOpen.exists_eq_mul_besselK_add_mul_besselI_of_modified_bessel_ode {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUs : U ⊆ Complex.slitPlane)
    (ν : ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hode : ∀ z ∈ U,
      z ^ 2 * deriv (deriv f) z + z * deriv f z - (z ^ 2 + ν ^ 2) * f z = 0) :
    ∃ a b : ℂ, ∀ z ∈ U, f z = a * Complex.besselK ν z + b * Complex.besselI ν z := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, by simp⟩
  -- The modified Bessel equation is `P w′′ + Q w′ + R w = 0` with `R z = -(z² + ν²)`.
  have hR {g : ℂ → ℂ} {z : ℂ}
      (h : z ^ 2 * deriv (deriv g) z + z * deriv g z - (z ^ 2 + ν ^ 2) * g z = 0) :
      z ^ 2 * deriv (deriv g) z + id z * deriv g z + -(z ^ 2 + ν ^ 2) * g z = 0 := by
    rw [id_eq]
    linear_combination h
  exact hU.exists_eq_mul_add_mul_of_secondOrderLinearEquation hUc dense_univ
    (P := fun z => z ^ 2) (Q := id) (R := fun z => -(z ^ 2 + ν ^ 2))
    (fun z hz => pow_ne_zero 2 (Complex.slitPlane_ne_zero (hUs hz.1)))
    ((Complex.analyticOnNhd_besselK ν).differentiableOn.mono hUs)
    ((Complex.analyticOnNhd_besselI ν).differentiableOn.mono hUs) hf
    (fun z hz => hR (Complex.besselK_ode ν (hUs hz.1)))
    (fun z hz => hR (Complex.besselI_ode ν (hUs hz.1)))
    (fun z hz => hR (hode z hz.1)) hz₀
    (by
      rw [Complex.besselK_mul_deriv_besselI_sub ν (hUs hz₀)]
      exact one_div_ne_zero (Complex.slitPlane_ne_zero (hUs hz₀)))

/-- `K_ν`, `I_ν` span the solutions of `w′′ + w′/z + (−1 − ν²/z²) w = 0` on any preconnected
open subset of the slit plane. -/
theorem IsOpen.exists_eq_mul_besselK_add_mul_besselI_of_normalized_modified_bessel_ode {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUs : U ⊆ Complex.slitPlane)
    (ν : ℂ) (u : ℂ → ℂ) (hu : DifferentiableOn ℂ u U)
    (h : ∀ z ∈ U, deriv^[2] u z + deriv u z / z + (-1 - ν ^ 2 / z ^ 2) * u z = 0) :
    ∃ A B : ℂ, ∀ z ∈ U, u z = A * Complex.besselK ν z + B * Complex.besselI ν z :=
  hU.exists_eq_mul_besselK_add_mul_besselI_of_modified_bessel_ode
    hUc hUs ν hu fun z hz ↦ by
      have hz₀ := Complex.slitPlane_ne_zero (hUs hz)
      have h' := hz₀.add_div_add_sub_div_sq_mul_eq_zero_iff.mp (h z hz)
      rw [Function.iterate_succ_apply', Function.iterate_one] at h'
      linear_combination h'

namespace Complex

/-! ### Restriction to the positive axis -/

/-- Near a point `u > 0`, `K_ν` agrees with the restriction of Macdonald's function
`Complex.besselK ν` to the real axis. -/
private lemma positiveAxisBesselK_eventuallyEq_besselK (ν : ℂ) {u : ℝ} (hu : 0 < u) :
    positiveAxisBesselK ν =ᶠ[𝓝 u] fun x : ℝ ↦ besselK ν x := by
  filter_upwards [Ioi_mem_nhds hu] with x hx
  exact (besselK_ofReal_eq_positiveAxisBesselK ν hx).symm

/-- The restriction of `I_ν` to the positive axis solves the modified Bessel equation there. -/
private lemma besselI_ofReal_ode (ν : ℂ) {u : ℝ} (hu : 0 < u) :
    (u : ℂ) ^ 2 * deriv (deriv fun x : ℝ ↦ besselI ν x) u +
      u * deriv (fun x : ℝ ↦ besselI ν x) u - ((u : ℂ) ^ 2 + ν ^ 2) * besselI ν u = 0 := by
  obtain ⟨h₁, h₂⟩ := AnalyticAt.hasDerivAt_and_hasDerivAt_deriv_comp_ofReal
    (analyticOnNhd_besselI ν u (ofReal_mem_slitPlane.mpr hu))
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
    (AnalyticAt.hasDerivAt_and_hasDerivAt_deriv_comp_ofReal (analyticOnNhd_besselK ν u hslit)).1
      |>.congr_of_eventuallyEq (positiveAxisBesselK_eventuallyEq_besselK ν hu)
  rw [(AnalyticAt.hasDerivAt_and_hasDerivAt_deriv_comp_ofReal
    (analyticOnNhd_besselI ν u hslit)).1.deriv, hK.deriv,
    ← besselK_ofReal_eq_positiveAxisBesselK ν hu]
  exact besselK_mul_deriv_besselI_sub ν hslit

/-! ### The solution space -/

variable {ν : ℂ} {w : ℝ → ℂ}

/-- **Abel's identity** for the modified Bessel equation on the positive axis: for two solutions
`f`, `g`, the product `u (f g′ − f′ g)` of `u` with their Wronskian is constant on `(0, ∞)`.
Divided by `u`, the equation is the Sturm–Liouville equation `(u w′)′ − (u + ν²/u) w = 0`, so
this is `TauCeti.mul_wronskian_eq_of_sturmLiouville`. -/
private lemma mul_wronskian_eq_of_modified_bessel_ode {f g : ℝ → ℂ}
    (hf : DifferentiableOn ℝ f (Ioi 0)) (hf' : DifferentiableOn ℝ (deriv f) (Ioi 0))
    (hg : DifferentiableOn ℝ g (Ioi 0)) (hg' : DifferentiableOn ℝ (deriv g) (Ioi 0))
    (hfo : ∀ u : ℝ, 0 < u →
      (u : ℂ) ^ 2 * deriv (deriv f) u + u * deriv f u - ((u : ℂ) ^ 2 + ν ^ 2) * f u = 0)
    (hgo : ∀ u : ℝ, 0 < u →
      (u : ℂ) ^ 2 * deriv (deriv g) u + u * deriv g u - ((u : ℂ) ^ 2 + ν ^ 2) * g u = 0)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x : ℂ) * (f x * deriv g x - deriv f x * g x) =
      (y : ℂ) * (f y * deriv g y - deriv f y * g y) := by
  have hSL {h : ℝ → ℂ} (ho : ∀ u : ℝ, 0 < u →
      (u : ℂ) ^ 2 * deriv (deriv h) u + u * deriv h u - ((u : ℂ) ^ 2 + ν ^ 2) * h u = 0)
      (u : ℝ) (hu : u ∈ Ioi 0) :
      (u : ℂ) * deriv (deriv h) u + 1 * deriv h u + -((u : ℂ) + ν ^ 2 / u) * h u = 0 := by
    have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hu)
    field_simp
    linear_combination ho u hu
  exact TauCeti.mul_wronskian_eq_of_sturmLiouville (p := fun u : ℝ ↦ (u : ℂ))
    isOpen_Ioi isPreconnected_Ioi (fun u _ ↦ (hasDerivAt_id u).ofReal_comp) hf hf' hg hg'
    (hSL hfo) (hSL hgo) hx hy

/-- **The solution space of the modified Bessel equation on the positive axis.** Every solution
`w : ℝ → ℂ` of `u² w′′ + u w′ − (u² + ν²) w = 0` on `(0, ∞)` is a combination `α K_ν + β I_ν`
there, with unique constants `(α, β)`. -/
theorem existsUnique_eqOn_mul_positiveAxisBesselK_add_mul_besselI_of_modified_bessel_ode
    (hw : DifferentiableOn ℝ w (Ioi 0)) (hw' : DifferentiableOn ℝ (deriv w) (Ioi 0))
    (hode : ∀ u : ℝ, 0 < u →
      (u : ℂ) ^ 2 * deriv (deriv w) u + u * deriv w u - ((u : ℂ) ^ 2 + ν ^ 2) * w u = 0) :
    ∃! c : ℂ × ℂ,
      EqOn w (fun u ↦ c.1 * positiveAxisBesselK ν u + c.2 * besselI ν u) (Ioi 0) := by
  set K := positiveAxisBesselK ν
  set I : ℝ → ℂ := fun x ↦ besselI ν x
  have hI (u : ℝ) (hu : 0 < u) := AnalyticAt.hasDerivAt_and_hasDerivAt_deriv_comp_ofReal
    (analyticOnNhd_besselI ν u (ofReal_mem_slitPlane.mpr hu))
  have hKd : DifferentiableOn ℝ K (Ioi 0) := fun u hu ↦
    (hasDerivAt_positiveAxisBesselK_arg ν (ne_of_gt hu)).differentiableAt.differentiableWithinAt
  have hKd' : DifferentiableOn ℝ (deriv K) (Ioi 0) := fun u hu ↦
    (hasDerivAt_deriv_positiveAxisBesselK ν (ne_of_gt hu)).differentiableAt.differentiableWithinAt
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
  · have h₁ := mul_wronskian_eq_of_modified_bessel_ode hw hw' hId hId' hode hIo hu one_pos
    have h₂ := mul_wronskian_eq_of_modified_bessel_ode hKd hKd' hw hw' hKo hode hu one_pos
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

/-- If `f` is continuous on `(0, ∞)` and `O(e^{a u})` as `u → ∞` with `a < 1`, then `K_ν f → 0`
and `K_ν′ f` is integrable on a half-line `(U, ∞)`, since `K_ν` and `K_ν′` are `O(e^{−u})`. -/
private lemma tendsto_mul_and_integrableOn_of_isBigO (ν : ℂ) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0)) {a : ℝ} (ha : a < 1)
    (hO : f =O[atTop] fun u ↦ Real.exp (a * u)) :
    Tendsto (fun u ↦ positiveAxisBesselK ν u * f u) atTop (𝓝 0) ∧
      ∃ U, 0 < U ∧ IntegrableOn (fun u ↦ deriv (positiveAxisBesselK ν) u * f u) (Ioi U) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_positiveAxisBesselK_and_norm_deriv_le_exp ν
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
    exact (hasDerivAt_deriv_positiveAxisBesselK ν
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
    (AnalyticAt.hasDerivAt_and_hasDerivAt_deriv_comp_ofReal
      (analyticOnNhd_besselI ν u (ofReal_mem_slitPlane.mpr hu))).1.differentiableAt.hasDerivAt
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
      (continuousAt_const.mul ((hasDerivAt_deriv_positiveAxisBesselK ν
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
theorem exists_eqOn_mul_positiveAxisBesselK_of_modified_bessel_ode_of_isBigO
    (hw : DifferentiableOn ℝ w (Ioi 0)) (hw' : DifferentiableOn ℝ (deriv w) (Ioi 0))
    (hode : ∀ u : ℝ, 0 < u →
      (u : ℂ) ^ 2 * deriv (deriv w) u + u * deriv w u - ((u : ℂ) ^ 2 + ν ^ 2) * w u = 0)
    {a : ℝ} (ha : a < 1) (hO : w =O[atTop] fun u ↦ Real.exp (a * u)) :
    ∃ α : ℂ, EqOn w (fun u ↦ α * positiveAxisBesselK ν u) (Ioi 0) := by
  obtain ⟨⟨α, β⟩, hrep, -⟩ :=
    existsUnique_eqOn_mul_positiveAxisBesselK_add_mul_besselI_of_modified_bessel_ode hw hw' hode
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
  obtain ⟨C, hC0, hC⟩ := exists_norm_positiveAxisBesselK_and_norm_deriv_le_exp ν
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

/-! ### The equation without first-order term -/

/-- The first two derivatives of `u ↦ u^{-1/2} g(u / c)` for `u > 0`. -/
private lemma hasDerivAt_rpow_mul_comp_div {g : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hg : DifferentiableOn ℝ g (Ioi 0)) (hg' : DifferentiableOn ℝ (deriv g) (Ioi 0)) {u : ℝ}
    (hu : 0 < u) :
    HasDerivAt (fun u : ℝ ↦ ((u ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * g (u / c))
        (((u ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) *
          (-(1 / 2) / u * g (u / c) + deriv g (u / c) / c)) u ∧
      HasDerivAt (fun u : ℝ ↦ ((u ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) *
          (-(1 / 2) / u * g (u / c) + deriv g (u / c) / c))
        (((u ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ((3 / 4) / u ^ 2 * g (u / c) -
          1 / u * (deriv g (u / c) / c) + deriv (deriv g) (u / c) / c ^ 2)) u := by
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have hp : HasDerivAt (fun u : ℝ ↦ ((u ^ (-(1 / 2) : ℝ) : ℝ) : ℂ))
      (-(1 / 2) / u * ((u ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) u := by
    refine (Real.hasDerivAt_rpow_const (p := -(1 / 2)) (Or.inl hu.ne')).ofReal_comp.congr_deriv ?_
    rw [Real.rpow_sub_one hu.ne']
    push_cast
    ring
  -- the chain rule for the rescaled argument
  have hcomp {k : ℝ → ℂ} (hk : DifferentiableOn ℝ k (Ioi 0)) :
      HasDerivAt (fun u ↦ k (u / c)) (deriv k (u / c) / c) u := by
    have := (hk.differentiableAt (Ioi_mem_nhds (div_pos hu hc))).hasDerivAt.scomp u
      ((hasDerivAt_id' u).div_const c)
    refine this.congr_deriv ?_
    rw [real_smul]
    push_cast
    ring
  have hinv : HasDerivAt (fun u : ℝ ↦ -(1 / 2) / (u : ℂ)) ((1 / 2) / (u : ℂ) ^ 2) u := by
    refine (((hasDerivAt_id' u).ofReal_comp.fun_inv hu0).const_mul (-(1 / 2) : ℂ)).congr_deriv ?_
    push_cast
    ring
  refine ⟨(hp.mul (hcomp hg)).congr_deriv (by ring),
    (hp.mul ((hinv.mul (hcomp hg)).add ((hcomp hg').div_const _))).congr_deriv ?_⟩
  simp only [Pi.add_apply, Pi.mul_apply]
  field_simp
  ring

/-- **The decaying solutions of `g'' = (c² + (ν² - 1/4)/y²) g`.** For `c > 0`, a solution
`g : ℝ → ℂ` on `(0, ∞)` that is `O(e^{a y})` as `y → ∞` for some `a < c`, for instance one of
polynomial growth, is a constant multiple of `√y K_ν(c y)`. -/
theorem exists_eqOn_mul_sqrt_mul_positiveAxisBesselK_of_deriv_deriv_eq_of_isBigO {g : ℝ → ℂ}
    {c : ℝ} (hc : 0 < c) (hg : DifferentiableOn ℝ g (Ioi 0))
    (hg' : DifferentiableOn ℝ (deriv g) (Ioi 0))
    (hode : ∀ y : ℝ, 0 < y → deriv (deriv g) y = ((c : ℂ) ^ 2 + (ν ^ 2 - 1 / 4) / y ^ 2) * g y)
    {a : ℝ} (ha : a < c) (hO : g =O[atTop] fun y ↦ Real.exp (a * y)) :
    ∃ α : ℂ, EqOn g (fun y ↦ α * √y * positiveAxisBesselK ν (c * y)) (Ioi 0) := by
  -- the substitution `g(y) = √y h(c y)` gives the modified Bessel equation of order `ν` for `h`
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  set p : ℝ → ℂ := fun u ↦ ((u ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)
  set h : ℝ → ℂ := fun u ↦ p u * g (u / c)
  have hh {u : ℝ} (hu : 0 < u) := hasDerivAt_rpow_mul_comp_div hc hg hg' hu
  have hdh {u : ℝ} (hu : 0 < u) :
      deriv h =ᶠ[𝓝 u] fun u ↦ p u * (-(1 / 2) / u * g (u / c) + deriv g (u / c) / c) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv using (hh hv).1.deriv
  have hbessel (u : ℝ) (hu : 0 < u) :
      (u : ℂ) ^ 2 * deriv (deriv h) u + u * deriv h u - ((u : ℂ) ^ 2 + ν ^ 2) * h u = 0 := by
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
    rw [(hdh hu).deriv_eq, (hh hu).2.deriv, (hh hu).1.deriv, hode _ (div_pos hu hc)]
    simp only [h, p]
    push_cast
    field_simp
    ring
  have hOh : h =O[atTop] fun u ↦ Real.exp (a / c * u) := by
    have h1 : p =O[atTop] fun _ ↦ (1 : ℝ) := by
      refine IsBigO.of_bound 1 (eventually_atTop.mpr ⟨1, fun u hu ↦ ?_⟩)
      rw [norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), norm_one, one_mul]
      exact Real.rpow_le_one_of_one_le_of_nonpos hu (by norm_num)
    refine (h1.mul (hO.comp_tendsto (tendsto_id.atTop_div_const hc))).congr_right fun u ↦ ?_
    simp only [Function.comp_apply, id, one_mul, mul_div_assoc', div_mul_eq_mul_div]
  obtain ⟨α, hα⟩ := exists_eqOn_mul_positiveAxisBesselK_of_modified_bessel_ode_of_isBigO
    (fun u hu ↦ (hh hu).1.differentiableAt.differentiableWithinAt)
    (fun u hu ↦ ((hdh hu).symm.differentiableAt_iff.mp
      (hh hu).2.differentiableAt).differentiableWithinAt)
    hbessel ((div_lt_one hc).mpr ha) hOh
  refine ⟨α * √c, fun y hy ↦ ?_⟩
  have hcy : 0 < c * y := mul_pos hc hy
  have key := hα (mem_Ioi.mpr hcy)
  simp only [mul_div_cancel_left₀ _ hc.ne'] at key
  have hs : ((√(c * y) : ℝ) : ℂ) * (((c * y) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_add hcy]
    norm_num
  rw [← one_mul (g y), ← hs, mul_assoc, key, Real.sqrt_mul hc.le]
  push_cast
  ring

end Complex
