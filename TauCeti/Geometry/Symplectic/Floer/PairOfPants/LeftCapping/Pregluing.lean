/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Domain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing

/-!
# Pre-gluing a Floer cylinder at the output end of the capped input-exchange family

The family `TauCeti.Floer.cappedExchangePerturbation H L c` caps the input at `0` of the
input-exchange family `TauCeti.Floer.exchangePerturbation H c` with a negative plane along a neck of
length `L`. Its domain `ℂ ∖ {1}` keeps two ends: the input end at `1` and the output end of the
pair of pants recentred at `c`, read through `z ↦ c + φ_∞(z)`. The latter is the end `∞` moved by
the affine map `w ↦ c + w`, so a Floer cylinder breaking off it can be pre-glued there
(`TauCeti.Floer.preglueAffineEnd`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine`), exactly as at the output
end of the input-exchange family
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing`).
The input end at `1` is not moved: on its part `s > 0` the capped datum is the pair-of-pants datum
(`TauCeti.Floer.cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one`), so pre-gluing
there is pre-gluing at a fixed end of the pair of pants (`TauCeti.Floer.preglueEnd`).

* **The pre-gluing error is exponentially small.** For `L ≥ 2` and `0 ≤ c ≤ 1` the moved datum is
  `H_∞(t) dt` far out on the output end, so when a solution `u` of the Floer equation of the family
  converges to an orbit `x` in `C¹` at an exponential rate in the recentred chart
  `ζ ↦ φ'_∞(ζ) + (c, 0)`, the Floer operator of the pre-glued map in that chart is at most
  `C' e^{-κR}` for large `R`
  (`TauCeti.SymplecticForm.`
  `exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_cappedExchange`).
* **The far-end estimate of the formal adjoint.** For `L > 4`, if moreover the formal adjoint of
  the linearized operator along `v` satisfies an injectivity estimate with constant `Cv`, then for
  every large `R` the formal adjoint `D^*_{w_R}` along the pre-glued map `w_R` satisfies the
  injectivity estimate with constant `64 π² Cv` and weight `|z - c|²` on covector fields supported
  in the part `s > R / 2` of the recentred output end
  (`TauCeti.SymplecticForm.`
`eventually_le_mul_integral_floerLinearizationAdjoint_cappedExchangePerturbation_preglueAffineEnd`
  ).
  This is the case of the recentred output end of the estimate at a moved end, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Adjoint`.
* **The pre-glued map solves the Floer equation far out on both ends.** Near the points of the
  input end at `1` beyond the height `0` the pre-glued map is `u`, and beyond the height `R + 1` of
  the recentred output end it is the translate of `v`, where the capped datum is the datum of the
  input-exchange family. So `w_R` solves the Floer equation of the capped datum far out on both
  ends whenever `u` does on the input end and `v` is a Floer cylinder
  (`TauCeti.SymplecticForm.`
  `isComplexLinearMap_perturbedFDeriv_cappedExchangePerturbation_preglueAffineEnd`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and on
  capping its inputs.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction and its error estimate.
-/

public section

open Filter Set Function ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_ofReal_add_one_mul)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace SymplecticForm

open Floer

variable [FiniteDimensional ℝ V]

/-- **The pre-gluing error at the output end of the capped input-exchange family.** For `L ≥ 2`
and `0 ≤ c ≤ 1`, let `u` solve the Floer equation of the capped input-exchange datum
`TauCeti.Floer.cappedExchangePerturbation H L c` at the points of the recentred output end chart
`ζ ↦ φ'_∞(ζ) + (c, 0)` beyond the height `2`, for an almost complex structure which is `J_∞(t)`
there, with `J_∞` continuous, and for a one-periodic `C²` Hamiltonian `H_∞`. Let `x` be a
one-periodic orbit of the end Hamiltonian `H'_∞` of the positive output end, and `v` a Floer
cylinder for `J_∞`, `H'_∞`, of period one in `t`. If `u` read in the recentred chart converges to
`x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, then for every large
`R` the Floer operator of the pre-glued map at the recentred output end, read in the recentred
chart, is at most `C' e^{-κR}` on `(2, ∞) × [0, 1]`. -/
theorem exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_cappedExchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : Periodic (H inf) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {L c : ℝ} (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {x : ℝ → V} {u v : ℝ × ℝ → V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Jq : ℝ → V → AlmostComplexStructure V} {C κ : ℝ}
    (hJq : ∀ ζ : ℝ × ℝ, 2 ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Jq ζ.2)
    (hJc : Continuous (uncurry fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap))
    (hu : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → DifferentiableAt ℝ u (positiveEndChart inf ζ + (c, 0)))
    (hfloer : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxper : Periodic x 1) (hκ : 0 < κ)
    (hu' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤
        C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (κ * s))
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Ioi 2 ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2)
        (fun ζ ↦ preglueAffineEnd c 1 inf x u v R (positiveEndChart inf ζ + (c, 0))) z‖ ≤
          C' * Real.exp (-(κ * R)) := by
  -- The recentred chart `w ↦ c + 1 w` is the translation by `(c, 0)`.
  have hA (z : ℝ × ℝ) : realChart (fun w ↦ (c : ℂ) + 1 * w) z = z + (c, 0) :=
    realChart_ofReal_add_one_mul c z
  simp only [← hA] at hJq hu hfloer hu' hdu
  simpa only [comp_def, hA] using
    ω.exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_floer one_ne_zero
      (cappedExchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm hL hc₀ hc₁) hH hHs hJq
      hJc hu hfloer hx hxper hκ hu' hdu hvd hv hdv hvper hvF

/-- **The far-end estimate of the formal adjoint at the output end of the capped input-exchange
family.** For `L > 4`, `0 ≤ c ≤ 1` and one-periodic jointly `C²` Hamiltonians `H`, let `J(z, y)`
be structures which are `J_e(t)` at the points of the recentred output end chart
`ζ ↦ φ'_∞(ζ) + (c, 0)` beyond the height `2`, for a `C²` family `J_e`, with `J` `C¹` there. Let `x`
be a one-periodic orbit of the end Hamiltonian `H'_∞` of the positive output end, let `u` be `C²`
and solve the Floer equation of the capped input-exchange datum
`TauCeti.Floer.cappedExchangePerturbation H L c` at those points, and let `v` be a `C²` Floer
cylinder for `J_e(t)` and `H'_∞(t) dt`, of period one in `t`. Suppose that `u` read in the
recentred chart converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as
`s → -∞`, and that the formal adjoint `D^*_v` satisfies the injectivity estimate
`‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector fields of period one in `t` vanishing
outside a strip. Then for every large gluing parameter `R`, every `C²` covector field `η` with
compact support in the part `s > R / 2` of the recentred output end satisfies

`∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ 64 π² Cv ∫ |z - c|² ‖D^*_{w_R} η (z)‖²`

for the formal adjoint `D^*_{w_R}` of the linearized Floer operator of the capped input-exchange
datum along the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end,
where `η'` is `η` read in the recentred chart as a `(0, 1)`-form (`TauCeti.Floer.covectorPullback`).
The constant does not depend on `R`, `c` or `L`. -/
theorem
eventually_le_mul_integral_floerLinearizationAdjoint_cappedExchangePerturbation_preglueAffineEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (positiveEndChart inf ζ + (c, 0), y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart inf ζ + (c, 0)))
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H inf p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ (fun z ↦ z - (c, 0)) ⁻¹' endRegion inf (R / 2) →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (fun ζ ↦ positiveEndChart inf ζ + (c, 0))
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (preglueAffineEnd c 1 inf x u v R) η) ζ ≤
        64 * Real.pi ^ 2 * Cv * ∫ z, ‖Complex.equivRealProdCLM.symm z - c‖ ^ 2 *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦
              cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd c 1 inf x u v R) η z‖ ^ 2 := by
  -- The recentred chart `w ↦ c + 1 w` is the translation by `(c, 0)`, with inverse the
  -- translation by `-(c, 0)`.
  have hA (z : ℝ × ℝ) : realChart (fun w ↦ (c : ℂ) + 1 * w) z = z + (c, 0) :=
    realChart_ofReal_add_one_mul c z
  have hA' (z : ℝ × ℝ) : realChart (fun w ↦ (w - c) / 1) z = z - (c, 0) :=
    TauCeti.Complex.realChart_sub_ofReal_div_one c z
  -- Beyond the height `2` the recentred output end avoids the remaining input `1`, off which the
  -- capped datum is smooth.
  have hKs (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) (y : V) (e : ℂ) : ContDiffAt ℝ 2
      (uncurry fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y e)
      (realChart (fun w ↦ (c : ℂ) + 1 * w) (positiveEndChart inf ζ), y) := by
    rw [hA]
    exact contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c
      (equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁ (by linarith)) y e
  -- The estimate at the output end moved by `w ↦ c + 1 w`.
  have h :=
  eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueAffineEnd
    ω inf one_ne_zero
    (cappedExchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm (by linarith) hc₀ hc₁)
    (hH inf) (hHs inf) (fun ζ hζ y ↦ hKs ζ hζ y 1) (fun ζ hζ y ↦ hKs ζ hζ y Complex.I)
    (fun ζ hζ y ↦ by rw [hA]; exact hJ ζ hζ y) hJe (fun ζ hζ ↦ by rw [hA]; exact hJeq ζ hζ) hx hxp
    (fun ζ hζ ↦ by rw [hA]; exact hu ζ hζ) (fun ζ hζ ↦ by rw [hA]; exact hF ζ hζ) hv hvp hvF hκ
    (by simpa only [Function.comp_apply, hA] using hux) (by simpa only [comp_def, hA] using hdux)
    hvx hdvx hCv hestv
  have hψ : (realChart fun w ↦ (c : ℂ) + 1 * w) ∘ positiveEndChart inf =
      fun ζ ↦ positiveEndChart inf ζ + (c, 0) := funext fun ζ ↦ hA _
  filter_upwards [h] with R hR η hη hηc hηR
  have hηR' : tsupport η ⊆ realChart (fun w ↦ (w - c) / 1) ⁻¹' endRegion inf (R / 2) :=
    fun z hz ↦ by simpa only [mem_preimage, hA'] using hηR hz
  simpa only [hψ, endCenter_inf, mul_zero, add_zero] using hR hη hηc hηR'

/-- **The map pre-glued at the output end of the capped family solves the Floer equation far out
on its ends.** Let `H` be period-one Hamiltonians differentiable in the target point, `L ≥ 2` and
`0 ≤ c ≤ 1`, let `x` be a `C¹` loop and `v` a `C¹` Floer cylinder for `J_e(t)` and `H'_∞(t) dt`,
both of period one in `t`, and let `u` be `C¹` on the capped surface `ℂ ∖ {1}` and solve the Floer
equation of the capped input-exchange datum `TauCeti.Floer.cappedExchangePerturbation H L c` beyond
the height `R₁` of the input end at `1`. Let the structure be `J_e(ζ.2)` at the points
`φ'_∞(ζ) + (c, 0)` of the recentred output end with `ζ.1 ≥ R₁`. Then for `R > 2` the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` solves the Floer equation of the capped datum beyond the
height `max R₁ (R + 2)` of the input end, where it is `u`, and of the recentred output end, where it
is the translate of `v`. -/
theorem isComplexLinearMap_perturbedFDeriv_cappedExchangePerturbation_preglueAffineEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHd : ∀ q t, Differentiable ℝ (H q t)) {L c : ℝ} (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {R : ℝ} (hR : 2 < R) :
    (∀ z ∈ thricePuncturedSphereReal, max R₁ (R + 2) ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (preglueAffineEnd c 1 inf x u v R z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c 1 inf x u v R) z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∀ z : ℝ × ℝ, max R₁ (R + 2) ≤ (positiveEndCoord inf z).1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J (z + (c, 0)) (preglueAffineEnd c 1 inf x u v R (z + (c, 0)))) (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          (preglueAffineEnd c 1 inf x u v R) (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V) := by
  refine ⟨fun z hz hzR ↦ ?_, fun z hzR ↦ ?_⟩
  · -- On the input end at `1`, `w_R` agrees with `u` near `z`.
    have heq := preglueAffineEnd_eventuallyEq_of_ne_inf (x := x) (u := u) (v := v) hc₀ hc₁
      (by decide : Puncture.one ≠ inf) (by linarith [le_max_right R₁ (R + 2)]) hR
    rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ heq, heq.eq_of_nhds]
    exact hF z hz ((le_max_left _ _).trans hzR)
  · -- On the recentred output end, the input-exchange family solves the equation there.
    have h1 : 1 < (positiveEndCoord inf z).1 := by linarith [le_max_right R₁ (R + 2)]
    have hz : positiveEndChart inf (positiveEndCoord inf z) = z :=
      positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord (by linarith)
    have h := ω.isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_positiveEndChart_inf_add hH hHd
      hc₀ hc₁ hx hxp (hu.mono thricePuncturedSphereReal_subset_cappedDomain) hv hvp hvF
      (by linarith) (ζ := positiveEndCoord inf z) ((le_max_right _ _).trans hzR)
      (hJeq_inf _ ((le_max_left _ _).trans hzR))
    rw [hz] at h
    -- There the capped datum and the input-exchange datum are both the pair-of-pants datum.
    have hK (e : ℂ) : (fun y ↦ cappedExchangePerturbation H L c
        (Complex.equivRealProdCLM.symm (z + (c, 0))) y e) =
        fun y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm (z + (c, 0))) y e :=
      funext fun y ↦ by
        rw [cappedExchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord hL hc₀ hc₁ h1,
          exchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord hc₀ hc₁ h1]
    rwa [ω.perturbedFDeriv_congr _
      (Ks' := fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
      (Kt' := fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
      (hK 1) (hK Complex.I)]

end SymplecticForm

end TauCeti
