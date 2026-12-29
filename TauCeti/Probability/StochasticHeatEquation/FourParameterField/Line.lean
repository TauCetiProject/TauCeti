/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticHeatEquation.FourParameterField.Basic
public import TauCeti.Probability.StochasticHeatEquation.MildSolution.SecondMoment

/-!
# The four-parameter field of the stochastic heat equation on the line

Let `ξ` be a space-time white noise on `ℝ × ℝ`. A four-parameter field of the stochastic heat
equation `∂_t Z = (κ/2) ∂²_x Z + β Z ξ` is a random field `Z(x, s; y, t)`, `s < t`, whose section
from every point `(x, s)` is a mild solution with the initial datum `δ_x` at the time `s`. This is
`TauCeti.IsFourParameterField` for the heat kernel `p_t(x, y) = (2πκt)^(-1/2) exp (-(x - y)² /
(2κt))`. For `κ = 1` the products `∏ᵢ Z(xᵢ₋₁, sᵢ₋₁; xᵢ, sᵢ)` along `s₀ < s₁ < ⋯ < sₙ`, divided by
`Z(x₀, s₀; xₙ, sₙ)`, are the finite-dimensional densities of the continuum directed random polymer.

For a field whose sections have second moments bounded by the squared heat kernel
(`TauCeti.HasHeatKernelSecondMoment`) this file computes the mean of the field, `p_(t-s)(y, x)`, and
the mean of these products, which is the product of the heat kernels because the factors are
independent. For `κ = 1` the latter are the finite-dimensional densities of Brownian bridges times
the heat kernel between the endpoints. It follows that the Chapman–Kolmogorov identity
`∫ Z(x, s; z, r) Z(z, r; y, t) dz = Z(x, s; y, t)` holds for the means of the integrand and of the
right-hand side; the almost sure identity is not treated here.

## Main definitions

* `TauCeti.IsLineFourParameterField κ β W P Z`: the field `Z` is a four-parameter field of the
  stochastic heat equation on the line.

## Main results

* `TauCeti.isLineFourParameterField_iff`: the definition in terms of mild solutions on the line.
* `TauCeti.isLineFourParameterField_heatKernel`: for `β = 0` the heat kernel is a four-parameter
  field.
* `TauCeti.integral_heatKernel_mul_heatKernel`: the Chapman–Kolmogorov identity for the heat kernel.
* `TauCeti.IsFourParameterField.integral_eq_heatKernel`: the mean of the field.
* `TauCeti.IsFourParameterField.integral_prod_eq_prod_heatKernel`: the mean of a product over
  disjoint time intervals, for instance along increasing times.
* `TauCeti.IsFourParameterField.integral_integral_mul_eq_heatKernel`: the Chapman–Kolmogorov
  identity for the means.

## References

* T. Alberts, K. Khanin, J. Quastel, *The continuum directed random polymer*, J. Stat. Phys. 154
  (2014), arXiv:1202.4403, (14)–(18), Theorem 3.1 and Lemma 4.2.
-/

public section

open MeasureTheory ProbabilityTheory Set Function Real
open scoped ENNReal NNReal

namespace TauCeti

open WhiteNoise

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ β : ℝ}
  {W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ}
  {Z : ForwardPair ℝ → Ω → ℝ}

/-- **Four-parameter fields on the line.** The random field `Z(x, s; y, t)`, `s < t`, is a
four-parameter field of the stochastic heat equation `∂_t Z = (κ/2) ∂²_x Z + β Z ξ` driven by the
white noise `W` on `ℝ × ℝ`. It is meant for `κ > 0`. -/
abbrev IsLineFourParameterField (κ β : ℝ)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ) (P : Measure Ω)
    (Z : ForwardPair ℝ → Ω → ℝ) : Prop :=
  IsFourParameterField (fun t x y ↦ heatKernel (κ * t / 2) (x - y)) univ β W P Z

/-- A random field is a four-parameter field on the line when the noise is a white noise, the field
is jointly measurable, and all its sections are mild solutions on the line from point masses. -/
theorem isLineFourParameterField_iff : IsLineFourParameterField κ β W P Z ↔
    ∃ hW : IsIsonormal W P, Measurable (uncurry Z) ∧ ∀ (p : ℝ × ℝ) (T : ℝ≥0),
      IsLineWalshMildSolution κ β (naturalFiltration W hW.measurable p.2) p.2 W P T
        (fun _ ↦ .dirac p.1) (forwardSection Z p) :=
  ⟨fun h ↦ ⟨h.toIsIsonormal, h.measurable_uncurry, fun p T ↦
    ⟨h.isWalshMildSolution p.1 (mem_univ _) p.2 T,
      .of_forall fun _ _ _ ↦ integrable_dirac (by finiteness)⟩⟩,
    fun ⟨hW, hm, h⟩ ↦ ⟨hW, hm, fun x _ s T ↦ (h (x, s) T).toIsWalshMildSolution⟩⟩

/-- **Zero coupling.** For `β = 0` the heat kernel `Z(x, s; y, t) = p_(t-s)(y, x)` is a
four-parameter field on the line. -/
theorem isLineFourParameterField_heatKernel (hW : IsIsonormal W P) (κ : ℝ) :
    IsLineFourParameterField κ 0 W P
      fun q _ ↦ heatKernel (κ * (q.val.2.2 - q.val.1.2) / 2) (q.val.2.1 - q.val.1.1) :=
  isFourParameterField_kernel hW (.heatKernel_sub (by fun_prop) (by fun_prop) (by fun_prop))
    fun x _ y _ r ↦ by
      rw [lintegral_enorm_heatKernel_mul_heatKernel_sq_timeMeasure]
      finiteness

/-- The Chapman–Kolmogorov identity `∫ p_(r-s)(z, x) p_(t-r)(y, z) dz = p_(t-s)(y, x)` for the heat
kernel `p_t(x, y) = (2πκt)^(-1/2) exp (-(x - y)² / (2κt))` and times `s < r < t`. For `κ ≤ 0` both
sides are zero by convention. -/
theorem integral_heatKernel_mul_heatKernel {s r t : ℝ} (hsr : s < r) (hrt : r < t) (x y : ℝ) :
    ∫ z, heatKernel (κ * (r - s) / 2) (z - x) * heatKernel (κ * (t - r) / 2) (y - z) =
      heatKernel (κ * (t - s) / 2) (y - x) := by
  have hsr' := sub_pos.2 hsr
  have := sub_pos.2 hrt
  rcases le_or_gt κ 0 with hκ | hκ
  · have h₀ {u : ℝ} (hu : 0 < u) : κ * u / 2 ≤ 0 := by
      linarith [mul_nonpos_of_nonpos_of_nonneg hκ hu.le]
    simp [h₀ hsr', h₀ (hsr'.trans (sub_lt_sub_right hrt s))]
  have hconv := congrFun (heatKernel_convolution_heatKernel (t := κ * (r - s) / 2)
    (s := κ * (t - r) / 2) (by positivity) (by positivity)) (y - x)
  have htime : κ * (r - s) / 2 + κ * (t - r) / 2 = κ * (t - s) / 2 := by ring
  rw [convolution_def, ← integral_sub_right_eq_self _ x, htime] at hconv
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_sub_cancel_right] using hconv

namespace IsFourParameterField

/-- **The mean of a four-parameter field on the line.** If the second moments of the section from
`(x, s)` are bounded by the squared heat kernel up to the time `t`, then
`E Z(x, s; y, t) = p_(t-s)(y, x)`. -/
theorem integral_eq_heatKernel (hZ : IsLineFourParameterField κ β W P Z) (q : ForwardPair ℝ)
    (h : HasHeatKernelSecondMoment κ P (q.val.2.2 - q.val.1.2).toNNReal q.val.1.1
      (forwardSection Z q.val.1)) :
    ∫ ω, Z q ω ∂P = heatKernel (κ * (q.val.2.2 - q.val.1.2) / 2) (q.val.2.1 - q.val.1.1) := by
  obtain ⟨hW, -, hsol⟩ := isLineFourParameterField_iff.1 hZ
  have hr := sub_pos.2 q.property
  have := (hsol q.val.1 (q.val.2.2 - q.val.1.2).toNNReal).integral_eq_heatKernel (x := q.val.2.1)
    (hW.isSpaceTimeWhiteNoise _) h ⟨Real.toNNReal_pos.2 hr, le_rfl⟩
  rwa [forwardSection_toNNReal_sub, Real.coe_toNNReal _ hr.le] at this

/-- **The mean of a product over disjoint time intervals.** For pairs `(xᵢ, sᵢ; yᵢ, tᵢ)` whose time
intervals `(sᵢ, tᵢ]` are pairwise disjoint, the mean of `∏ᵢ Z(xᵢ, sᵢ; yᵢ, tᵢ)` is
`∏ᵢ p_(tᵢ-sᵢ)(yᵢ, xᵢ)`, if the second moments of the section from `(xᵢ, sᵢ)` are bounded by the
squared heat kernel up to the time `tᵢ`. The successive intervals of increasing times
`s₀ < s₁ < ⋯ < sₙ` are pairwise disjoint by `Monotone.pairwise_disjoint_on_Ioc_castSucc_succ`. -/
theorem integral_prod_eq_prod_heatKernel (hZ : IsLineFourParameterField κ β W P Z) {ι : Type*}
    [Fintype ι] {q : ι → ForwardPair ℝ}
    (hd : Pairwise (Disjoint on fun i ↦ Ioc (q i).val.1.2 (q i).val.2.2))
    (h : ∀ i, HasHeatKernelSecondMoment κ P ((q i).val.2.2 - (q i).val.1.2).toNNReal
      (q i).val.1.1 (forwardSection Z (q i).val.1)) :
    ∫ ω, ∏ i, Z (q i) ω ∂P = ∏ i,
      heatKernel (κ * ((q i).val.2.2 - (q i).val.1.2) / 2) ((q i).val.2.1 - (q i).val.1.1) := by
  rw [hZ.integral_prod_eq (fun _ ↦ mem_univ _) hd]
  exact Finset.prod_congr rfl fun i _ ↦ hZ.integral_eq_heatKernel _ (h i)

/-- **The Chapman–Kolmogorov identity for the means.** For `s < r < t`,
`∫ E[Z(x, s; z, r) Z(z, r; y, t)] dz = p_(t-s)(y, x)`, if the second moments of the section from
`(x, s)` up to the time `r`, and of the section from `(z, r)` up to the time `t` for almost every
`z`, are bounded by the squared heat kernel. If the bound for the section from `(x, s)` holds up to
the time `t`, the right-hand side is the mean of `Z(x, s; y, t)`, see
`TauCeti.IsFourParameterField.integral_eq_heatKernel`. For `κ ≤ 0` both sides are zero by
convention. -/
theorem integral_integral_mul_eq_heatKernel (hZ : IsLineFourParameterField κ β W P Z) {x : ℝ}
    (y : ℝ) {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    (hx : HasHeatKernelSecondMoment κ P (r - s).toNNReal x (forwardSection Z (x, s)))
    (hr : ∀ᵐ z : ℝ, HasHeatKernelSecondMoment κ P (t - r).toNNReal z (forwardSection Z (z, r))) :
    ∫ z, ∫ ω, Z ⟨((x, s), (z, r)), hsr⟩ ω * Z ⟨((z, r), (y, t)), hrt⟩ ω ∂P =
      heatKernel (κ * (t - s) / 2) (y - x) := by
  have hz : ∀ᵐ z : ℝ, ∫ ω, Z ⟨((x, s), (z, r)), hsr⟩ ω * Z ⟨((z, r), (y, t)), hrt⟩ ω ∂P =
      heatKernel (κ * (r - s) / 2) (z - x) * heatKernel (κ * (t - r) / 2) (y - z) := by
    filter_upwards [hr] with z hz
    have h := hZ.integral_prod_eq_prod_heatKernel
      (q := ![⟨((x, s), (z, r)), hsr⟩, ⟨((z, r), (y, t)), hrt⟩])
      ((pairwise_disjoint_on _).2 (by simp [Fin.forall_fin_two]))
      (by simp [Fin.forall_fin_two, hx, hz])
    simpa [Fin.prod_univ_two] using h
  rw [integral_congr_ae hz, integral_heatKernel_mul_heatKernel hsr hrt]

end IsFourParameterField

end TauCeti
