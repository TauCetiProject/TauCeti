/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Translate
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Error
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction

/-!
# Gluing a Floer cylinder at the output end of the input-exchange family

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. Far out on the output end, `K_c` is `H_∞(t) dt` in the end chart
`ζ ↦ φ'_∞(ζ) + (c, 0)` recentred at `c`. Let `u` solve the Floer equation of `K_c` on `S`,
converging along the recentred output end to an orbit `x`, and let `v` be a Floer cylinder breaking
off there. Gluing the broken configuration corrects the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end
(`TauCeti.Floer.preglueAffineEnd`), which is `u` up to the height `R - 1` of the recentred end and
the translate `v(s - 2R, t)` beyond `R + 1`, to an actual solution of the Floer equation of `K_c`,
by the Newton iteration along a family of approximate solutions
(`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`) for the
cylindrical metric `ρ (ds² + dt²)` of `S` and `2 < p < ∞`. This file supplies its inputs at the
recentred output end, uniformly in `R`, and the resulting gluing theorems.

* **The recentred end as a band chart.** The band chart of the output end translated by `(c, 0)`
  (`TauCeti.ConformalBandChart.translate`) is the recentred end chart
  (`TauCeti.Floer.positiveEndBandChart_translate_chart`), with the conformal scale `r` of the
  output end chart. On the part `s ≥ 0` of the recentred end, `π ≤ r √ρ ≤ 13π` (in the namespace
  `TauCeti.Floer`, `pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight` and
  `positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight_le_thirteen_mul_pi`, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction`), and far out on it the
  input-exchange datum is `H_∞(t) dt`
  (`TauCeti.Floer.exchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm`). So the estimates
  at a moved end of a domain with a band chart
  (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Error`) apply with `U = S` and the
  real translation `w ↦ c + 1 w`.
* **A bounded `t`-derivative in the metric**: `ρ^(-1/2) ∂t w_R` is bounded on `S` independently of
  `R` (in the namespace `TauCeti.Floer`,
  `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le`).
* **A small defect**: `ρ^(-1/2) F(w_R)` is `O(e^{-κ R})` in `Lᵖ(S, ρ ds dt)` for every `p`, by
  the theorem in the namespace `TauCeti.SymplecticForm`
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_exchange`.
* **Gluing.** Given right inverses of the linearized operator
  `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` (`TauCeti.SymplecticForm.floerConformalW1pOperator`)
  of norm at most `C₁` for every large `R`, some `ξ ∈ W^{1,p}_0(S)` of norm at most `C' e^{-κ R}`
  makes `w_R + ξ` a solution of the Floer equation of `K_c` in jet form almost everywhere on `S`
  (in the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_exchange`), and for
  `C^ℓ` data, `1 ≤ ℓ ≤ ∞`, a classical `C^ℓ` solution of it lies within `C'' e^{-κ R}` of `w_R` at
  every point (`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange`, in
  the same namespace). These are the counterparts for the input-exchange family of the gluing
  theorems at a fixed end of the pair of pants,
  `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add` and
  `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueEnd`.

**Regular pieces.** The uniformly bounded right inverses on `W^{1,p}_0(S)`, `p > 2`, hold when `u`
and `v` are regular: if `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have
bounded right inverses, then so does `D_{w_R}` for every large `R`, with a bound independent of `R`
(in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd`). So gluing a
Floer cylinder at the output end of a regular member of the input-exchange family gives classical
solutions near the pre-glued maps
(`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange_of_regular`, in the
same namespace).

The target is a symplectic vector space.

## Main results

In the namespace `TauCeti.Floer`:

* `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le`: the
  `t`-derivative of the map pre-glued at the recentred output end in the cylindrical metric is
  bounded uniformly in the gluing parameter.

In the namespace `TauCeti.SymplecticForm`:

* `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_exchange`:
  its pre-gluing error for the input-exchange datum is `O(e^{-κ R})` in `Lᵖ(S, ρ ds dt)`.
* `exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_exchange`: given
  uniformly bounded right inverses, it is within `C' e^{-κ R}` of a weak solution.
* `exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange`: for `C^ℓ` data,
  it is within `C' e^{-κ R}` of a classical `C^ℓ` solution.
* `exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange_of_regular`: the
  same conclusion when `u` and `v` are regular, their linearized operators on `W^{1,p}` having
  bounded right inverses.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the
  family behind the commutativity of the product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

open Real

/-! ### The derivative of the map pre-glued at the recentred output end -/

/-- Beyond the height `0`, the band chart of the output end recentred at `c ∈ [0, 1]` lands in
`S`. -/
private theorem positiveEndBandChart_translate_chart_mem_thricePuncturedSphereReal {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    ((positiveEndBandChart inf).translate (c, 0)).chart ζ ∈ thricePuncturedSphereReal := by
  rw [positiveEndBandChart_translate_chart]
  exact positiveEndChart_inf_add_mem_thricePuncturedSphereReal ((abs_of_nonneg hc₀).trans_le hc₁)
    hζ

/-- **The `t`-derivative of the map pre-glued at the recentred output end is bounded uniformly in
the gluing parameter.** Let `0 ≤ c ≤ 1`, let `u` be differentiable on `S` with derivative at most
`B` in the cylindrical metric `ρ (ds² + dt²)`, let `v` be differentiable with derivative at most
`B`, of period one in `t`, and let `x` be a loop of period one with derivative `X`. Suppose that `u`
read in the output end chart recentred at `c`, `ζ ↦ u(φ'_∞(ζ) + (c, 0))`, converges to `x` in `C¹`
as `s → ∞`, and `v` to `x` in `C⁰` as `s → -∞`, at an exponential rate, uniformly for
`t ∈ [0, 1]`. Then the `t`-derivative of the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued
at the recentred output end, measured in the cylindrical metric, is bounded on `S` by a constant
independent of every large gluing parameter `R`. This is the counterpart at the recentred output
end of `TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`. -/
theorem exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {x X : ℝ → V} (hx : ∀ t, HasDerivAt x (X t) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : DifferentiableOn ℝ u thricePuncturedSphereReal)
    (hv : Differentiable ℝ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B C κ : ℝ}
    (hκ : 0 ≤ κ)
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (0, 1)‖ ≤
        B' :=
  exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart
    isOpen_thricePuncturedSphereReal one_ne_zero ((positiveEndBandChart inf).translate (c, 0))
    ((positiveEndBandChart_translate_chart inf (c, 0)).trans
      (realChart_ofReal_add_one_mul_comp_positiveEndChart inf c).symm)
    (fun _ hζ ↦ positiveEndBandChart_translate_chart_mem_thricePuncturedSphereReal hc₀ hc₁ hζ)
    (Or.inl rfl) pi_pos
    (fun _ hζ ↦ pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight
      ((abs_of_nonneg hc₀).trans_le hc₁) hζ)
    (fun _ hζ ↦
      positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight_le_thirteen_mul_pi hc₀ hc₁ hζ)
    hx hxp hu hv hvp hκ huB hvB
    (by simpa only [TauCeti.Complex.realChart_ofReal_add_one_mul] using hux)
    (by simpa only [Function.comp_def, TauCeti.Complex.realChart_ofReal_add_one_mul] using hdux)
    hvx

end Floer


namespace SymplecticForm

open Floer Real

variable [FiniteDimensional ℝ V] {H : Puncture → ℝ → V → ℝ} {c : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}

/-! ### The pre-gluing error -/

/-- **The pre-gluing error at the output end of the input-exchange family in `Lᵖ` of the
cylindrical metric.** For `0 ≤ c ≤ 1`, let `H_∞` be a `C²` Hamiltonian of period one, and let `J` be
almost complex structures equal to a continuous family `J_e(t)` beyond the height `R₁` of the output
end recentred at `c`, read in the chart `ζ ↦ φ'_∞(ζ) + (c, 0)`. Let `u` be `C¹` on `S` and solve
there the Floer equation of the member `c` of the input-exchange family
`TauCeti.Floer.exchangePerturbation H c`, with `u` read in the recentred chart converging to a
one-periodic orbit `x` of the end Hamiltonian `H'_∞` in `C¹` at the exponential rate `κ > 0`, and
let `v` be a `C¹` Floer cylinder of period one in `t` for `(J_e, H'_∞)` converging to `x` at the
same rate as `s → -∞`. Then for every exponent `p` and every large `R` the Floer operator of the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end, measured in the
cylindrical metric `ρ (ds² + dt²)` of `S`, is exponentially small: `ρ^(-1/2) F(w_R)` lies in
`Lᵖ(S, ρ ds dt)` with norm at most `C' e^{-κ R}`. This is the counterpart at the recentred output
end of the estimate at a fixed end of the pair of pants, in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`. -/
theorem
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_exchange
    (ω : SymplecticForm V) (hH : Periodic (H inf) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (κ * s))
    (p : ℝ≥0∞) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          C' * exp (-(κ * R)) :=
  exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_bandChart
    ω isOpen_thricePuncturedSphereReal measurable_cylindricalWeight.aemeasurable one_ne_zero
    ((positiveEndBandChart inf).translate (c, 0))
    ((positiveEndBandChart_translate_chart inf (c, 0)).trans
      (realChart_ofReal_add_one_mul_comp_positiveEndChart inf c).symm)
    (by
      rw [ConformalBandChart.translate_scale, positiveEndBandChart_scale]
      simp only [norm_one, one_mul])
    (fun _ hζ ↦ positiveEndBandChart_translate_chart_mem_thricePuncturedSphereReal hc₀ hc₁ hζ)
    pi_pos
    (fun _ hζ ↦ pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight
      ((abs_of_nonneg hc₀).trans_le hc₁) hζ)
    (fun _ hζ ↦
      positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight_le_thirteen_mul_pi hc₀ hc₁ hζ)
    (T₀ := max R₁ 2)
    (fun w y hw ↦ exchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm hc₀ hc₁ w y
      ((le_max_right R₁ 2).trans hw))
    hH hHs
    (fun ζ hζ ↦ by
      rw [TauCeti.Complex.realChart_ofReal_add_one_mul]
      exact hJeq ζ ((le_max_left R₁ 2).trans hζ))
    hJe hx hxp hu huF hv hvp hvF hκ
    (by simpa only [TauCeti.Complex.realChart_ofReal_add_one_mul] using hux)
    (by simpa only [Function.comp_def, TauCeti.Complex.realChart_ofReal_add_one_mul] using hdux)
    hvx hdvx p

/-! ### Gluing -/

/-- **Gluing a Floer cylinder at the output end of the input-exchange family, given uniformly
bounded right inverses.** For `0 ≤ c ≤ 1`, let `u` be a `C¹` solution on `S` of the Floer equation
of the member `c` of the input-exchange family `TauCeti.Floer.exchangePerturbation H c`, for
structures `J` equal to `J_e(t)` beyond the height `R₁` of the output end recentred at `c`, with `u`
read in the recentred chart `ζ ↦ φ'_∞(ζ) + (c, 0)` converging in `C¹` at the exponential rate
`κ > 0` to a one-periodic orbit `x` of the end Hamiltonian `H'_∞`, and let `v` be a `C¹` Floer
cylinder of the end data, of period one in `t`, converging to `x` at the same rate as `s → -∞`; let
the derivatives of `u` in the cylindrical metric `ρ (ds² + dt²)` and of `v` be bounded. Let
`2 < p < ∞`, and let the data satisfy the bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`. Suppose that for every
large `R` the linearized operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` along the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end has a right inverse of
norm at most `C₁`. Then for every large `R` there is `ξ ∈ W^{1,p}_0(S)` of norm at most
`C' e^{-κ R}` such that `w_R + ξ` solves the Floer equation of the member `c` in jet form, read in
the orthonormal frame of the cylindrical metric, almost everywhere on `S`. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_exchange
    (ω : SymplecticForm V) (hH : Periodic (H inf) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          (J z (preglueAffineEnd c 1 inf x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z
            (preglueAffineEnd c 1 inf x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0 := by
  -- The `t`-derivative of `w_R` in the cylindrical metric is bounded uniformly in `R`, and its
  -- defect is `O(e^{-κ R})`.
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le
    hc₀ hc₁ hx hxp (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB
    hvB hux hdux hvx
  obtain ⟨CF, hCF⟩ :=
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_exchange
      ω hH hHs hc₀ hc₁ hJe hJeq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ω.exists_eventually_exists_norm_le_ae_floerConformal_add (G' := fun _ ↦ G')
    hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hκ ?_ hB' hp hpt
    hCF hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG) (fun _ ↦ hG'K)
    (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact (contDiffOn_preglueAffineEnd_inf (n := 0) one_ne_zero (contDiff_zero.2 hxc) hxp
    (hv.of_le (by norm_num)) hvp hR1 isOpen_thricePuncturedSphereReal
    (hu.of_le (by norm_num))).continuousOn

/-- **Gluing a Floer cylinder at the output end of the input-exchange family gives classical
solutions.** Under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_exchange`,
with `1 ≤ ℓ ≤ ∞`, let moreover `u` and `v` be of class `C^ℓ`, the Hamiltonians `H_q` of class
`C^(ℓ+1)` and of period one, and the structures `J` of class `C^ℓ` on `S × V`. Suppose that for
every large `R` the linearized operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` along the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end has a right inverse of
norm at most `C₁`. Then for every large `R` there is a map `w`, of class `C^ℓ` on `S`, which solves
the Floer equation of the member `c` of the input-exchange family at every point of `S` and lies
within `C' e^{-κ R}` of `w_R` at every point of the plane. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ (ℓ + 1) (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ ℓ u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) w z =
            0) ∧
      ∀ z, ‖w z - preglueAffineEnd c 1 inf x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (2 : ℕ∞) ≤ ℓ + 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  have hHs2 : ContDiff ℝ 2 (uncurry (H inf)) := (hHs inf).of_le (WithTop.coe_le_coe.2 h2)
  -- The input-exchange datum is of class `C^(ℓ+1)` on `S`.
  have hKℓ (w : ℂ) : ContDiffOn ℝ (ℓ + 1)
      (uncurry fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x w)
      (thricePuncturedSphereReal ×ˢ univ) :=
    contDiffOn_uncurry_exchangePerturbation (n := ℓ + 1) hH hHs c w
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le
    hc₀ hc₁ hx hxp ((hu.of_le hℓ').differentiableOn one_ne_zero)
    ((hv.of_le hℓ').differentiable one_ne_zero) hvp hκ.le huB hvB hux hdux hvx
  obtain ⟨CF, hCF⟩ :=
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_exchange
      ω (hH inf) hHs2 hc₀ hc₁ hJe hJeq hx hxp (hu.of_le hℓ') huF (hv.of_le hℓ') hvp hvF hκ hux
      hdux hvx hdvx p
  -- The orbit `x` is as regular as the end Hamiltonian, so `w_R` is `C^ℓ` on `S`.
  have hxℓ : ContDiff ℝ ℓ x := (ω.contDiff_of_hasDerivAt_hamiltonianVectorField
    (contDiff_uncurry_positiveEndHamiltonian (hHs inf)) hx).of_le le_self_add
  refine ω.exists_eventually_exists_floerOperator_eq_zero (G' := fun _ ↦ G')
    hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hℓ hκ ?_ hB' hp hpt
    hCF hJℓ (fun _ ↦ hKℓ 1) (fun _ ↦ hKℓ Complex.I) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L
    (fun _ ↦ hG) (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact contDiffOn_preglueAffineEnd_inf one_ne_zero hxℓ hxp hv hvp hR1
    isOpen_thricePuncturedSphereReal hu


/-- **Gluing a Floer cylinder at the output end of the input-exchange family from regular pieces.**
Under the hypotheses of
`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange`, with the end
structures `J_e(t)` of class `C¹` and of period one, and essentially bounded coefficients of the
linearized operators along `u` and `v`, suppose instead of uniformly bounded right inverses along
the pre-glued maps that `u` and `v` are regular: the linearized operators
`D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the cylindrical metric and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ`
have bounded right inverses. Then for every large `R` there is a map `w`, of class `C^ℓ` on `S`,
which solves the Floer equation of the member `c` of the input-exchange family at every point of
`S` and lies within `C' e^{-κ R}` of the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the
recentred output end at every point of the plane. The right inverses along `w_R` are those of
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd`. This is the
counterpart at the recentred output end of the input-exchange family of
`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular`. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange_of_regular
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ (ℓ + 1) (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ ℓ u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    {Qu : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) w z =
            0) ∧
      ∀ z, ‖w z - preglueAffineEnd c 1 inf x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ℓ + 1 := by
    have : (2 : ℕ∞) ≤ ℓ + 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ ℓ + 1 := by gcongr
    exact_mod_cast this
  have hS (z) (hz : z ∈ thricePuncturedSphereReal) (y : V) :
      thricePuncturedSphereReal ×ˢ univ ∈ 𝓝 (z, y) :=
    prod_mem_nhds (isOpen_thricePuncturedSphereReal.mem_nhds hz) univ_mem
  have hKℓ (w : ℂ) : ContDiffOn ℝ (ℓ + 1)
      (uncurry fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x w)
      (thricePuncturedSphereReal ×ˢ univ) :=
    contDiffOn_uncurry_exchangePerturbation (n := ℓ + 1) hH hHs c w
  -- Beyond the height `max R₁ 2` of the recentred output end, the recentred chart stays in `S`,
  -- where `u` solves the Floer equation, and the data are the translated pair-of-pants data.
  have hmem {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1) :
      positiveEndChart inf ζ + (c, 0) ∈ thricePuncturedSphereReal :=
    positiveEndChart_inf_add_mem_thricePuncturedSphereReal ((abs_of_nonneg hc₀).trans_le hc₁)
      (by linarith [le_max_right R₁ 2])
  -- The regular pieces give uniformly bounded right inverses along the pre-glued maps.
  obtain ⟨C₁, hQ⟩ :=
    exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd ω hH
      ((hHs inf).of_le h2) hc₀ hc₁ hJe hJep
      (fun z hz y ↦ (hJℓ.contDiffAt (hS z hz y)).of_le hℓ') (le_max_right R₁ 2)
      (fun ζ hζ ↦ hJeq ζ ((le_max_left R₁ 2).trans hζ))
      (fun z hz y ↦ ((hKℓ 1).contDiffAt (hS z hz y)).of_le h2)
      (fun z hz y ↦ ((hKℓ Complex.I).contDiffAt (hS z hz y)).of_le h2)
      (fun ζ hζ ↦ exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord hc₀ hc₁
        (by rw [fst_positiveEndCoord_positiveEndChart]; linarith [le_max_right R₁ 2]))
      hx hxp (hu.of_le hℓ')
      (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff J _ _ u _).1 (huF _ (hmem hζ))) (hv.of_le hℓ')
      hvp hvF hvBv hκ hux hdux hvx hdvx hM hp.le hpt hQu hQv
  exact exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange ω hℓ hH hHs
    hc₀ hc₁ hJe.continuous hJeq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB hp hpt hJℓ
    hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ

end SymplecticForm

end TauCeti
