/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Error
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.OutputEnd

/-!
# The Newton estimates at the ends of the capped input-exchange family

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c`,
`0 ≤ c ≤ 1`, on the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), in the real
coordinates `ℝ × ℝ ≃ ℂ`, with the cylindrical weight
`ρ(w) = max(|w|², 1/4)⁻¹ + |w - 1|⁻²` (`TauCeti.Floer.cappedCylindricalWeight`). The surface has two
ends: the input end at `1`, read in the positive end chart `φ'_1` of the pair of pants, and the
output end recentred at `c`, read in the chart `ζ ↦ φ'_∞(ζ) + (c, 0)`. The one-dimensional moduli
spaces of the family break off Floer cylinders at both ends, and gluing reverses the breaking by
the Newton iteration for the metric `ρ (ds² + dt²)` off the puncture
(`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_finite_compl`, for which the
weight has bounded geometry, `TauCeti.Floer.hasBoundedGeometry_cappedCylindricalWeight`), starting
from the pre-glued map: the pre-glued pair of pants `w_R = preglueEnd 1 x u v R` at the input end
(`TauCeti.Floer.preglueEnd`), and `w_R = preglueAffineEnd c 1 ∞ x u v R` at the recentred output
end (`TauCeti.Floer.preglueAffineEnd`). This file proves two of the inputs of the iteration,
uniformly in the gluing parameter `R`.

* **A small defect.** If `u` solves the Floer equation of `K_c` on the capped surface, converging
  along the end to an orbit `x` in `C¹` at the exponential rate `κ > 0`, and `v` is a Floer
  cylinder converging to `x` at the same rate, then for every exponent `p` the defect
  `ρ^(-1/2) F(w_R)` lies in `Lᵖ(ℂ ∖ {1}, ρ ds dt)` with norm at most `C' e^{-κ R}`. At the
  recentred output end this is proved here, in the namespace `TauCeti.SymplecticForm`, as the
  `preglueAffineEnd` form of
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_cappedDomain`.
  That theorem itself, the input end, is proved for all Floer data equal to the pair-of-pants
  datum far out on the end, as `K_c` is
  (`TauCeti.Floer.cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one`), in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.InputEnd.Gluing`.
* **A bounded `t`-derivative in the metric.** If the derivative of `u` in the metric and that of
  `v` are bounded, then `ρ^(-1/2) ∂t w_R` is bounded on the capped surface by a constant
  independent of `R`, at the input end (in the namespace `TauCeti.Floer`,
  `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le_of_cappedDomain`) and at
  the recentred output end (in the same namespace,
  `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_cappedDomain`).

Both ends are ends of the pair of pants translated by `(c, 0)` with a conformal band chart of the
capped surface, `TauCeti.Floer.cappedBandChart` (`c = 0`) and
`TauCeti.Floer.cappedOutputBandChart c`, along which `2π ≤ r √ρ ≤ 8π`, respectively `π ≤ r √ρ ≤ 13π`
beyond the height `0`. Far out on them the capped datum is the cylindrical datum of the end
(`TauCeti.Floer.cappedExchangePerturbation_zero_add_one_mul_comp_eq_smul_endAngularForm_one`,
`TauCeti.Floer.cappedExchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm`), so the
estimates at a translated end of a domain with a band chart
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Error`) apply. The input end avoids
its centre `1`, which is not in the capped surface; the centre `c` of the output end is not a
puncture of it.

The third input of the iteration, right inverses of the linearized operator on
`W^{1,p}_0(ℂ ∖ {1})` bounded uniformly in `R`, is a separate statement; on `W^{1,2}` it is, at the
input end, in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_cappedDomain`.
The target is a symplectic vector space.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and on
  capping its inputs.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction, its error estimate and gluing by the Newton iteration.
-/

public section

open Set Function Filter MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Real
open TauCeti.Complex (realChart_ofReal_add_one_mul)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

/-- The chart of the input end of the capped surface is the end chart `φ'_1` translated by
`(0, 0)`. -/
private theorem cappedBandChart_chart_eq_add :
    cappedBandChart.chart = fun ζ ↦ positiveEndChart one ζ + ((0 : ℝ), (0 : ℝ)) := by
  rw [cappedBandChart_chart]
  funext ζ
  rw [Prod.mk_zero_zero, add_zero]

/-- **The `t`-derivative of the pre-glued map at the input end of the capped surface is bounded
uniformly in the gluing parameter.** Let `u` be differentiable on the capped surface `ℂ ∖ {1}` with
derivative at most `B` in the metric `ρ (ds² + dt²)` of its cylindrical weight `ρ`, let `v` be
differentiable with derivative at most `B`, of period one in `t`, and let `x` be a loop of period
one with derivative `X`. Suppose that `u ∘ φ'_1` converges to `x` in `C¹` as `s → ∞`, and `v` to
`x` in `C⁰` as `s → -∞`, at an exponential rate, uniformly for `t ∈ [0, 1]`. Then the
`t`-derivative of the pre-glued pair of pants `w_R = preglueEnd 1 x u v R`, measured in the
metric, is bounded on the capped surface by a constant independent of every large gluing parameter
`R`. -/
theorem exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le_of_cappedDomain
    {x X : ℝ → V} (hx : ∀ t, HasDerivAt x (X t) t) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u cappedDomain) (hv : Differentiable ℝ v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B C κ : ℝ} (hκ : 0 ≤ κ)
    (huB : ∀ z ∈ cappedDomain, ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart one (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z ∈ cappedDomain,
      ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd one x u v R) z (0, 1)‖ ≤ B' := by
  have h :=
    exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart
    isOpen_cappedDomain (c := ((0 : ℝ) : ℂ)) one_ne_zero cappedBandChart
    (by rw [cappedBandChart_chart_eq_add, realChart_ofReal_add_one_mul_comp_positiveEndChart])
    (fun ζ _ ↦ cappedBandChart_chart_mem ζ)
    (Or.inr fun _ hz ↦ by simpa using ne_endCenter_one_of_mem_cappedDomain hz) (by positivity)
    (fun ζ _ ↦ two_pi_le_cappedBandChart_scale_mul_sqrt ζ)
    (fun ζ _ ↦ cappedBandChart_scale_mul_sqrt_le ζ) hx hxp hu hv hvp hκ huB hvB
    (by simpa only [realChart_ofReal_add_one_mul, Prod.mk_zero_zero, add_zero] using hux)
    (by
      simpa only [realChart_ofReal_add_one_mul, Prod.mk_zero_zero, add_zero, comp_def] using hdux)
    hvx
  simpa only [Complex.ofReal_zero, preglueAffineEnd_zero_one] using h

/-- **The `t`-derivative of the pre-glued map at the recentred output end of the capped surface is
bounded uniformly in the gluing parameter.** Let `0 ≤ c ≤ 1`, let `u` be differentiable on the
capped surface `ℂ ∖ {1}` with derivative at most `B` in the metric `ρ (ds² + dt²)` of its
cylindrical weight `ρ`, let `v` be differentiable with derivative at most `B`, of period one in
`t`, and let `x` be a loop of period one with derivative `X`. Suppose that `u` read in the
recentred chart, `ζ ↦ u(φ'_∞(ζ) + (c, 0))`, converges to `x` in `C¹` as `s → ∞`, and `v` to `x` in
`C⁰` as `s → -∞`, at an exponential rate, uniformly for `t ∈ [0, 1]`. Then the `t`-derivative of
the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end, measured in
the metric, is bounded on the capped surface by a constant independent of every large gluing
parameter `R`. -/
theorem
exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_cappedDomain
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {x X : ℝ → V} (hx : ∀ t, HasDerivAt x (X t) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : DifferentiableOn ℝ u cappedDomain)
    (hv : Differentiable ℝ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B C κ : ℝ}
    (hκ : 0 ≤ κ)
    (huB : ∀ z ∈ cappedDomain, ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z ∈ cappedDomain,
      ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (0, 1)‖ ≤
        B' :=
  exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart
    isOpen_cappedDomain (c := (c : ℂ)) one_ne_zero (cappedOutputBandChart c)
    (by rw [cappedOutputBandChart_chart, realChart_ofReal_add_one_mul_comp_positiveEndChart])
    (fun _ hζ ↦ cappedOutputBandChart_chart_mem hc₀ hc₁ hζ) (Or.inl rfl) Real.pi_pos
    (fun _ hζ ↦ pi_le_cappedOutputBandChart_scale_mul_sqrt hc₀ hc₁ hζ)
    (fun _ hζ ↦ cappedOutputBandChart_scale_mul_sqrt_le hc₀ hc₁ hζ) hx hxp hu hv hvp hκ huB hvB
    (by simpa only [realChart_ofReal_add_one_mul] using hux)
    (by simpa only [Function.comp_def, realChart_ofReal_add_one_mul] using hdux) hvx

end Floer

namespace SymplecticForm

open Floer

variable [FiniteDimensional ℝ V]

/-- **The pre-gluing error at the recentred output end of the capped input-exchange family in `Lᵖ`
of the cylindrical metric.** For `L ≥ 2` and `0 ≤ c ≤ 1`, let `H_∞` be a `C²` Hamiltonian of
period one, and let `J` be almost complex structures equal to a continuous family `J_∞(t)` beyond
some height `R₁` of the output end recentred at `c`, read in the chart `ζ ↦ φ'_∞(ζ) + (c, 0)`. Let
`u` be `C¹` on the capped surface `ℂ ∖ {1}` and solve there the Floer equation of the capped
input-exchange datum `TauCeti.Floer.cappedExchangePerturbation H L c`, with `u` read in the
recentred chart converging to a one-periodic orbit `x` of the end Hamiltonian `H'_∞` in `C¹` at the
exponential rate `κ > 0`, and let `v` be a `C¹` Floer cylinder of period one in `t` for
`(J_∞, H'_∞)` converging to `x` at the same rate as `s → -∞`. Then for every exponent `p` and every
large `R` the Floer operator of the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the
recentred output end, measured in the metric `ρ (ds² + dt²)` of the cylindrical weight `ρ` of the
capped surface, is exponentially small: `ρ^(-1/2) F(w_R)` lies in `Lᵖ(ℂ ∖ {1}, ρ ds dt)` with norm
at most `C' e^{-κ R}`. -/
theorem
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_cappedDomain
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : Periodic (H inf) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {L c : ℝ} (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Jq ζ.2)
    (hJc : Continuous (uncurry fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap))
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (huF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (κ * s)) (p : ℝ≥0∞) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cappedCylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦
              cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd c 1 inf x u v R) z) p
          (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cappedCylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦
              cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd c 1 inf x u v R) z) p
          (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight)).toReal ≤
          C' * Real.exp (-(κ * R)) :=
  exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_bandChart
    ω isOpen_cappedDomain measurable_cappedCylindricalWeight.aemeasurable (c := (c : ℂ))
    one_ne_zero (cappedOutputBandChart c)
    (by rw [cappedOutputBandChart_chart, realChart_ofReal_add_one_mul_comp_positiveEndChart])
    (by rw [cappedOutputBandChart_scale]; funext ζ; rw [norm_one, one_mul])
    (fun _ hζ ↦ cappedOutputBandChart_chart_mem hc₀ hc₁ hζ) Real.pi_pos
    (fun _ hζ ↦ pi_le_cappedOutputBandChart_scale_mul_sqrt hc₀ hc₁ hζ)
    (fun _ hζ ↦ cappedOutputBandChart_scale_mul_sqrt_le hc₀ hc₁ hζ) (T₀ := max R₁ 2)
    (fun w y hw ↦ cappedExchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm hL hc₀ hc₁ w
      y ((le_max_right R₁ 2).trans hw))
    hH hHs
    (fun ζ hζ ↦ by rw [realChart_ofReal_add_one_mul]; exact hJq ζ ((le_max_left R₁ 2).trans hζ))
    hJc hx hxp hu huF hv hvp hvF hκ (by simpa only [realChart_ofReal_add_one_mul] using hux)
    (by simpa only [Function.comp_def, realChart_ofReal_add_one_mul] using hdux) hvx hdvx p

end SymplecticForm

end TauCeti
