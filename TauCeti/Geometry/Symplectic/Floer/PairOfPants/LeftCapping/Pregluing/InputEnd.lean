/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Adjoint
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# The capped input-exchange family pre-glued at its input end

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c`,
`0 ≤ c ≤ 1`, on the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), in the real
coordinates `ℝ × ℝ ≃ ℂ`. The surface has two ends: the input end at `1`, read in the positive end
chart `φ'_1` of the pair of pants, and the output end recentred at `c`. The one-dimensional moduli
spaces of this family break off Floer cylinders at both ends. Gluing at the recentred output end
starts from `TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing`; this file
supplies the same linear estimates at the input end.

Let `u` solve the Floer equation of `K_c`, converging along the input end to an orbit `x` of
`H_1`, and let `v` be a Floer cylinder breaking off there. The input end is not moved along the
family: on its part `s > 0` the capped datum is the pair-of-pants datum
(`TauCeti.Floer.cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one`), which beyond the
height `2` is `H_1(t) dt`. So the broken configuration is pre-glued by the pre-glued pair of pants
`w_R = preglueEnd 1 x u v R` (`TauCeti.Floer.preglueEnd`), which is `u` up to the height `R - 1` of
the input end and the translate of `v` beyond `R + 1`.

* **The pre-gluing error is exponentially small.** The Floer operator of `w_R`, read in `φ'_1`, is
  at most `C' e^{-κR}` beyond the height `2`
  (`exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_cappedExchange`, in the namespace
  `TauCeti.SymplecticForm`).
* **The far-end estimate of the formal adjoint.** If the formal adjoint along `v` satisfies an
  injectivity estimate with constant `Cv`, then for every large `R` the formal adjoint `D^*_{w_R}`
  satisfies the injectivity estimate with constant `64 π² Cv` and weight `|z - 1|²` on covector
  fields supported in the part `s > R / 2` of the input end
  (`eventually_le_mul_integral_floerLinearizationAdjoint_cappedExchangePerturbation_preglueEnd`, in
  the namespace `TauCeti.SymplecticForm`).
* **Patching at a long neck of the input end.** As at the output end, the injectivity estimate
  along `w_R` on all of the capped surface is patched together from the estimate along `u` on the
  near part, where `w_R = u`, and the far-end estimate. A covector field `η` is cut as
  `η = f η + (1 - f) η` by a cutoff `f` of the longitudinal coordinate of the input end, rising
  from `0` to `1` on a neck `[a, b]`; the error of the cutoff is absorbed by a long neck through
  the patching lemma of `TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching`, and beyond the
  height `0` of the input end the weight `|z - 1|²` is at most `5 ρ⁻¹` for the cylindrical weight
  `ρ` of the capped surface (`TauCeti.Floer.norm_sub_one_sq_le_inv_cappedCylindricalWeight`). For
  `w_R` this gives the injectivity estimate with the constant `8 (C₀ + 320 π² Cv)`, which does not
  depend on `R`.
* **The cokernel vanishes.** Hence, for every large `R`, the orthogonal complement of the range of
  the realization `D_{w_R} : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` is zero.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_cappedExchange`: the pre-gluing
  error at the input end.
* `eventually_le_mul_integral_floerLinearizationAdjoint_cappedExchangePerturbation_preglueEnd`:
  the far-end estimate of the formal adjoint at the input end.
* `sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_cappedDomain_one`:
  patching the injectivity estimate at a long neck of the input end of the capped surface.
* `eventually_sum_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_cappedExchange`: the
  injectivity estimate along `w_R`, with a constant independent of `R`.
* `eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot_of_cappedExchange`:
  the cokernel of `D_{w_R}` vanishes for long necks.

The target is a symplectic vector space.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and on
  capping its inputs.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction, its error estimate and the uniformly bounded right inverses of
  glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_zero_add_one_mul)
open scoped Topology ENNReal Real

namespace TauCeti.SymplecticForm

open Floer

variable {c : ℝ}

/-- The input end at `1` of the pair of pants avoids `1`. -/
private theorem equivRealProdCLM_symm_positiveEndChart_one_ne_one (ζ : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (positiveEndChart one ζ) ≠ 1 :=
  endCenter_one ▸ equivRealProdCLM_symm_positiveEndChart_ne_endCenter one ζ

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The pre-gluing error and the far-end estimate -/

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- **The family on the input end.** For `L ≥ 0` and `0 ≤ c ≤ 1`, beyond the height `2` of the
input end at `1`, the capped input-exchange datum is `H_1(t) dt` in the end coordinates: there it
is the pair-of-pants datum, which is cylindrical. -/
private theorem cappedExchangePerturbation_zero_add_one_mul_comp_mul_eq_smul_endAngularForm_one
    {H : Puncture → ℝ → V → ℝ} {L : ℝ} (hL : 0 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {w : ℂ}
    (hw : 2 ≤ one.endSign * (one.endCoord w).re) (y : V) :
    (cappedExchangePerturbation H L c (0 + 1 * w) y).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
      H one (one.endCoord w).im y • one.endAngularForm w := by
  have h0 : 0 < (positiveEndCoord one (Complex.equivRealProdCLM w)).1 := by
    rw [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply]
    linarith
  have h := cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one (H := H) hL hc₀ hc₁ h0 y
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [zero_add, one_mul, h, pairOfPantsPerturbation_eq_smul_endAngularForm hw y]
  simp

variable [FiniteDimensional ℝ V]

/-- **The pre-gluing error at the input end of the capped input-exchange family.** For `L ≥ 0`
and `0 ≤ c ≤ 1`, let `u` solve the Floer equation of the capped input-exchange datum
`TauCeti.Floer.cappedExchangePerturbation H L c` at the points of the positive end chart `φ'_1` of
the input end beyond the height `2`, for an almost complex structure which is `J_1(t)` there, with
`J_1` continuous, and for a one-periodic `C²` Hamiltonian `H_1`. Let `x` be a one-periodic orbit of
`H_1`, and `v` a Floer cylinder for `J_1`, `H_1`, of period one in `t`. If `u ∘ φ'_1` converges to
`x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, then for every large
`R` the Floer operator of the pre-glued pair of pants `TauCeti.Floer.preglueEnd 1 x u v R`, read in
`φ'_1`, is at most `C' e^{-κR}` on `(2, ∞) × [0, 1]`. -/
theorem exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_cappedExchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : Periodic (H one) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H one))) {L : ℝ} (hL : 0 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {x : ℝ → V} {u v : ℝ × ℝ → V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {J₁ : ℝ → V → AlmostComplexStructure V} {C κ : ℝ}
    (hJ₁ : ∀ ζ : ℝ × ℝ, 2 ≤ ζ.1 → J (positiveEndChart one ζ) = J₁ ζ.2)
    (hJc : Continuous (uncurry fun t y ↦ (J₁ t y).toLinearMap.toContinuousLinearMap))
    (hu : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → DifferentiableAt ℝ u (positiveEndChart one ζ))
    (hfloer : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart one ζ) (u (positiveEndChart one ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart one ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxper : Periodic x 1) (hκ : 0 < κ)
    (hu' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart one (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H one t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H one t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H one p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Ioi 2 ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H one p.2) (preglueEnd one x u v R ∘ positiveEndChart one) z‖ ≤
          C' * Real.exp (-(κ * R)) := by
  -- On the input end at `1` the end Hamiltonian is `H_1` itself.
  have hHe : positiveEndHamiltonian H one = H one :=
    positiveEndHamiltonian_of_endSign_eq_one _ endSign_one
  have h := ω.exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_floer (q := one)
    (c := 0) (a := 1) one_ne_zero (K := cappedExchangePerturbation H L c) (H := H) (T₀ := 2)
    (fun w y hw ↦ cappedExchangePerturbation_zero_add_one_mul_comp_mul_eq_smul_endAngularForm_one
      hL hc₀ hc₁ hw y)
    hH hHs (fun ζ hζ ↦ by rw [realChart_zero_add_one_mul]; exact hJ₁ ζ hζ) hJc
    (fun ζ hζ ↦ by rw [realChart_zero_add_one_mul]; exact hu ζ hζ)
    (fun ζ hζ ↦ by rw [realChart_zero_add_one_mul]; exact hfloer ζ hζ)
    (by simpa only [hHe] using hx) hxper hκ
    (by simpa only [realChart_zero_add_one_mul] using hu')
    (by simpa only [comp_def, realChart_zero_add_one_mul, hHe] using hdu) hvd hv
    (by simpa only [hHe] using hdv) hvper (by simpa only [hHe] using hvF)
  simpa only [hHe, preglueAffineEnd_zero_one, comp_def, realChart_zero_add_one_mul] using h

/-- **The far-end estimate of the formal adjoint at the input end of the capped input-exchange
family.** For `L > 4`, `0 ≤ c ≤ 1` and one-periodic jointly `C²` Hamiltonians `H`, let `J(z, y)` be
structures which are `J_e(t)` at the points of the positive end chart `φ'_1` of the input end beyond
the height `2`, for a `C²` family `J_e`, with `J` `C¹` there. Let `x` be a one-periodic orbit of
`H_1`, let `u` be `C²` and solve the Floer equation of the capped input-exchange datum
`TauCeti.Floer.cappedExchangePerturbation H L c` at those points, and let `v` be a `C²` Floer
cylinder for `J_e(t)` and `H_1(t) dt`, of period one in `t`. Suppose that `u ∘ φ'_1` converges to
`x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that the formal
adjoint `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²`
covector fields of period one in `t` vanishing outside a strip. Then for every large gluing
parameter `R`, every `C²` covector field `η` with compact support in the part `s > R / 2` of the
input end satisfies

`∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ 64 π² Cv ∫ |z - 1|² ‖D^*_{w_R} η (z)‖²`

for the formal adjoint `D^*_{w_R}` of the linearized Floer operator of the capped input-exchange
datum along the pre-glued pair of pants `w_R = TauCeti.Floer.preglueEnd 1 x u v R`, where `η'` is
`η` read in `φ'_1` as a `(0, 1)`-form (`TauCeti.Floer.covectorPullback`). The constant does not
depend on `R`, `c` or `L`. -/
theorem eventually_le_mul_integral_floerLinearizationAdjoint_cappedExchangePerturbation_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (positiveEndChart one ζ, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart one ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart one ζ))
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart one ζ) (u (positiveEndChart one ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart one ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart one (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H one t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H one t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ H one p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ endRegion one (R / 2) →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart one)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd one x u v R) η) ζ ≤
        64 * π ^ 2 * Cv * ∫ z, ‖Complex.equivRealProdCLM.symm z - 1‖ ^ 2 *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦
              cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd one x u v R) η z‖ ^ 2 := by
  -- On the input end at `1` the end Hamiltonian is `H_1` itself.
  have hHe : positiveEndHamiltonian H one = H one :=
    positiveEndHamiltonian_of_endSign_eq_one _ endSign_one
  -- The input end avoids `1`, off which the capped datum is smooth.
  have hK (ζ : ℝ × ℝ) (y : V) (w : ℂ) : ContDiffAt ℝ 2
      (uncurry fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y w)
      (realChart (fun w ↦ 0 + 1 * w) (positiveEndChart one ζ), y) := by
    rw [realChart_zero_add_one_mul]
    exact contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c
      (equivRealProdCLM_symm_positiveEndChart_one_ne_one ζ) y w
  have h :=
  eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueAffineEnd
    ω one (c := 0) (a := 1) one_ne_zero (K := cappedExchangePerturbation H L c) (H := H)
    (R₁ := 2)
    (fun w y hw ↦ cappedExchangePerturbation_zero_add_one_mul_comp_mul_eq_smul_endAngularForm_one
      (by linarith) hc₀ hc₁ hw y)
    (hH one) (hHs one) (fun ζ _ y ↦ hK ζ y 1) (fun ζ _ y ↦ hK ζ y Complex.I)
    (fun ζ hζ y ↦ by rw [realChart_zero_add_one_mul]; exact hJ ζ hζ y) hJe
    (fun ζ hζ ↦ by rw [realChart_zero_add_one_mul]; exact hJeq ζ hζ)
    (by simpa only [hHe] using hx) hxp
    (fun ζ hζ ↦ by rw [realChart_zero_add_one_mul]; exact hu ζ hζ)
    (fun ζ hζ ↦ by rw [realChart_zero_add_one_mul]; exact hF ζ hζ) hv hvp
    (by simpa only [hHe] using hvF) hκ
    (by simpa only [Function.comp_apply, realChart_zero_add_one_mul] using hux)
    (by simpa only [comp_def, realChart_zero_add_one_mul, hHe] using hdux) hvx
    (by simpa only [hHe] using hdvx) hCv (by simpa only [hHe] using hestv)
  filter_upwards [h] with R hR η hη hηc hηR
  have h' := hR hη hηc fun z hz ↦ by
    simpa only [mem_preimage, sub_zero, div_one, TauCeti.Complex.realChart_apply,
      ContinuousLinearEquiv.apply_symm_apply] using hηR hz
  simp only [comp_def, realChart_zero_add_one_mul, preglueAffineEnd_zero_one] at h'
  simpa only [endCenter_one, mul_one, zero_add] using h'

/-! ### A cutoff along the input end -/

/-- The cutoff `ψ((s - a) / (b - a))` along the input end at `1`, for the smooth transition
function `ψ` and the longitudinal coordinate `s` of that end: it is `0` where `s ≤ a` and `1` where
`s ≥ b`. -/
private noncomputable def inputCutoff (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (((positiveEndCoord one z).1 - a) / (b - a))

private theorem contDiffAt_fst_positiveEndCoord_one_of_mem {n : WithTop ℕ∞} {z : ℝ × ℝ}
    (hz : z ∈ cappedDomain) : ContDiffAt ℝ n (fun w ↦ (positiveEndCoord one w).1) z :=
  contDiffAt_fst_positiveEndCoord one (by rw [endCenter_one]; exact mem_cappedDomain.1 hz)

private theorem hasFDerivAt_inputCutoff (a b : ℝ) {z : ℝ × ℝ} (hz : z ∈ cappedDomain) :
    HasFDerivAt (inputCutoff a b)
      (deriv Real.smoothTransition (((positiveEndCoord one z).1 - a) / (b - a)) •
        (b - a)⁻¹ • fderiv ℝ (fun w ↦ (positiveEndCoord one w).1) z) z := by
  have hs : HasFDerivAt (fun w ↦ (positiveEndCoord one w).1)
      (fderiv ℝ (fun w ↦ (positiveEndCoord one w).1) z) z :=
    ((contDiffAt_fst_positiveEndCoord_one_of_mem (n := 1) hz).differentiableAt
      one_ne_zero).hasFDerivAt
  convert ((hs.sub_const a).mul_const (b - a)⁻¹).smoothTransition using 1
  · funext y
    simp only [inputCutoff, div_eq_mul_inv]
  · simp only [div_eq_mul_inv]

private theorem contDiffOn_inputCutoff (a b : ℝ) {n : ℕ∞} :
    ContDiffOn ℝ n (inputCutoff a b) cappedDomain := fun z hz ↦
  (Real.smoothTransition.contDiff.contDiffAt.comp z
    (((contDiffAt_fst_positiveEndCoord_one_of_mem hz).sub contDiffAt_const).div_const
      _)).contDiffWithinAt

private theorem inputCutoff_mem_Icc (a b : ℝ) (z : ℝ × ℝ) : inputCutoff a b z ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem inputCutoff_eq_zero {a b : ℝ} (hab : a < b) {z : ℝ × ℝ}
    (h : (positiveEndCoord one z).1 ≤ a) : inputCutoff a b z = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem inputCutoff_eq_one {a b : ℝ} (hab : a < b) {z : ℝ × ℝ}
    (h : b ≤ (positiveEndCoord one z).1) : inputCutoff a b z = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- Off the image under `φ'_1` of the neck `[a, b] × [0, 1)`, the cutoff has derivative zero on the
capped surface. -/
private theorem fderiv_inputCutoff_eq_zero_of_notMem_image {a b : ℝ} (hab : a < b) {z : ℝ × ℝ}
    (hz : z ∈ cappedDomain) (hz' : z ∉ positiveEndChart one '' (Icc a b ×ˢ Ico 0 1)) :
    fderiv ℝ (inputCutoff a b) z = 0 := by
  rw [(hasFDerivAt_inputCutoff a b hz).fderiv]
  by_cases h : (positiveEndCoord one z).1 ∈ Ioo a b
  · exact absurd ⟨endBandCoord one z, ⟨by rw [endBandCoord_apply]; exact ⟨h.1.le, h.2.le⟩,
      (endBandCoord_mem one z).2⟩, positiveEndChart_endBandCoord one
        (by rw [endCenter_one]; exact mem_cappedDomain.1 hz)⟩ hz'
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · rw [Real.smoothTransition.deriv_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_smul]
  · rw [Real.smoothTransition.deriv_of_one_le
      ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right h a)), zero_smul]

/-- The cutoff read in `φ'_1` is a function of `s` alone. -/
private theorem inputCutoff_comp_positiveEndChart (a b : ℝ) :
    inputCutoff a b ∘ positiveEndChart one =
      fun ζ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)) := by
  funext ζ
  simp [inputCutoff, fst_positiveEndCoord_positiveEndChart]

omit [FiniteDimensional ℝ V] in
/-- The far piece `f η` of a field `η` supported in the capped surface is supported there beyond
the height `a` of the input end. -/
private theorem tsupport_inputCutoff_smul_subset {a b : ℝ} (hab : a < b)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hηS : tsupport η ⊆ cappedDomain) :
    tsupport (fun z ↦ inputCutoff a b z • η z) ⊆
      {z | z ∈ cappedDomain ∧ a ≤ (positiveEndCoord one z).1} := by
  intro z hz
  have hzS := hηS (tsupport_smul_subset_right _ _ hz)
  refine ⟨hzS, le_of_not_gt fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [(contDiffAt_fst_positiveEndCoord_one_of_mem (n := 0) hzS).continuousAt.eventually
    (Iio_mem_nhds h)] with y hy
  simp [inputCutoff_eq_zero hab (le_of_lt hy)]

omit [FiniteDimensional ℝ V] in
/-- The near piece `(1 - f) η` of a field `η` supported in the capped surface is supported there up
to the height `b` of the input end. -/
private theorem tsupport_one_sub_inputCutoff_smul_subset {a b : ℝ} (hab : a < b)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hηS : tsupport η ⊆ cappedDomain) :
    tsupport (fun z ↦ (1 - inputCutoff a b z) • η z) ⊆
      {z | z ∈ cappedDomain ∧ (positiveEndCoord one z).1 ≤ b} := by
  intro z hz
  have hzS := hηS (tsupport_smul_subset_right _ _ hz)
  refine ⟨hzS, le_of_not_gt fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [(contDiffAt_fst_positiveEndCoord_one_of_mem (n := 0) hzS).continuousAt.eventually
    (Ioi_mem_nhds h)] with y hy
  simp [inputCutoff_eq_one hab (le_of_lt hy)]

/-! ### The patched estimate -/

/-- **Patching along the cutoff at a long neck of the input end.** Let `(J, K_s, K_t)` be data on
the capped surface with `J` `C¹` and `K_s`, `K_t` `C²` along a map `w` that is `C¹` there, and let
`f` be the cutoff of the input end rising on the neck `[a, b]`, `0 ≤ T < a < b`, `c ∈ [0, 1]`. If
the neck is long, `8 (C₀ + C₁) M² ≤ (b - a)²` for the supremum `M` of the derivative of the smooth
transition function, and the energies in the charts `TauCeti.Floer.cappedEndChart c e`, with the
core `Σ_T`, of the pieces `f η` and `(1 - f) η` of a `C¹` covector field `η` with compact support in
the capped surface are at most `C₁` and `C₀` times `∫ ρ⁻¹ ‖D^*_w ·‖²`, then
`E(η) ≤ 8 (C₀ + C₁) ∫ ρ⁻¹ ‖D^*_w η‖²`. -/
private theorem adjointEnergy_cappedEndChart_le_mul_integral_floerLinearizationAdjoint_of_input
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {w : ℝ × ℝ → V} (hJ : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z ∈ cappedDomain, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ cappedDomain, ContDiffAt ℝ 2 (uncurry Kt) (z, w z))
    (hw : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 w z) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {T a b C₀ C₁ : ℝ} (hT : 0 ≤ T) (hTa : T < a) (hab : a < b) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hneck : 8 * (C₀ + C₁) * (⨆ s, deriv Real.smoothTransition s) ^ 2 ≤ (b - a) ^ 2)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ cappedDomain)
    (hfar : adjointEnergy (cappedEndChart c) (cappedCore c T) J w T
        (fun z ↦ inputCutoff a b z • η z) ≤
      C₁ * ∫ z, (cappedCylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ inputCutoff a b z • η z) z‖ ^ 2)
    (hnear : adjointEnergy (cappedEndChart c) (cappedCore c T) J w T
        (fun z ↦ (1 - inputCutoff a b z) • η z) ≤
      C₀ * ∫ z, (cappedCylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ (1 - inputCutoff a b z) • η z) z‖ ^ 2) :
    adjointEnergy (cappedEndChart c) (cappedCore c T) J w T η ≤ 8 * (C₀ + C₁) *
      ∫ z, (cappedCylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 := by
  have ha : 0 < a := hT.trans_lt hTa
  have hψ (ζ : ℝ × ℝ) (hζ : ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1) : 0 < ζ.1 := ha.trans_le hζ.1.1
  have hψS (ζ : ℝ × ℝ) (hζ : ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1) :
      cappedEndChart c true ζ ∈ cappedDomain :=
    cappedEndChart_mem_cappedDomain hc₀ hc₁ true (hψ ζ hζ)
  exact adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_cutoff ω isOpen_cappedDomain
    hJ hKs hKt hw (ρ := fun z ↦ (cappedCylindricalWeight z)⁻¹)
    (continuousOn_inv_cappedCylindricalWeight.mono fun _ ↦ mem_cappedDomain.1)
    (fun z ↦ inv_nonneg.2 (cappedCylindricalWeight_nonneg z)) (fun e ↦ contDiff_cappedEndChart e)
    (isCompact_cappedCore c T)
    (fun e _ hθ hθc hθS ↦ integrableOn_sobolevDensity_covectorPullback_cappedEndChart hJ hw hθ hθc
      hθS e T)
    rfl hTa hab hC₀ hC₁ hneck
    ((injOn_cappedEndChart true).mono (prod_mono (subset_univ _) subset_rfl)) hψS
    (fun ζ _ ↦ isComplexLinearMap_fderiv_cappedEndChart c true ζ)
    (fun ζ hζ ↦ inv_pos.2
      (isWeight_cappedCylindricalWeight.pos _ (mem_cappedDomain.1 (hψS ζ hζ))))
    (fun ζ hζ ↦ inv_cappedCylindricalWeight_le_det_fderiv_cappedEndChart hc₀ hc₁ true (hψ ζ hζ).le)
    (contDiffOn_inputCutoff a b) (fun z _ ↦ inputCutoff_mem_Icc a b z)
    (by rw [cappedEndChart_true]; exact inputCutoff_comp_positiveEndChart a b)
    (fun z hz hz' ↦ fderiv_inputCutoff_eq_zero_of_notMem_image hab hz
      (by rwa [cappedEndChart_true] at hz'))
    hη hηc hηS hfar hnear

/-- **Patching the estimate of the formal adjoint at a long neck of the input end of the capped
surface.** Let `(J, K_s, K_t)` be data on the capped surface `ℂ ∖ {1}` with `J` `C¹` and `K_s`,
`K_t` `C²` along a map `w` that is `C¹` there, let `c ∈ [0, 1]`, and let `u` be a map that agrees
with `w` near every point of the capped surface whose longitudinal coordinate on the input end at
`1` is at most `b`. Suppose that

* **along `u`** the formal adjoint satisfies the injectivity estimate
  `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²` covector field `η` with compact support in the
  capped surface, where `E_u(η)` is the energy of `η` read beyond the height `T` in the charts
  `TauCeti.Floer.cappedEndChart c e` of the two ends, as the `(0, 1)`-forms
  `η' = η (φ ·) ∘ (a' + b' J)` (`TauCeti.Floer.covectorPullback`), plus the energy of `η` on the
  core `Σ_T`, and `ρ` is the cylindrical weight of the capped surface;
* **along `w`, far out on the input end**, every such `η` supported beyond the height `r` of the
  input end satisfies
  `∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ C₁ ∫ ρ⁻¹ ‖D^*_w η‖²`, with `η'` read in the
  positive end chart `φ'_1`.

If `0 ≤ T < a < b`, `r < a` and the neck `[a, b]` is long, `8 (C₀ + C₁) M² ≤ (b - a)²` for the
supremum `M` of the derivative of the smooth transition function, then `D^*_w` satisfies the
injectivity estimate `E_w(η) ≤ 8 (C₀ + C₁) ∫ ρ⁻¹ ‖D^*_w η‖²` on all of the capped surface. -/
theorem
sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_cappedDomain_one
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u w : ℝ × ℝ → V} (hJ : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z ∈ cappedDomain, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ cappedDomain, ContDiffAt ℝ 2 (uncurry Kt) (z, w z))
    (hw : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 w z) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {T r a b C₀ C₁ : ℝ} (hT : 0 ≤ T) (hTa : T < a) (hra : r < a) (hab : a < b)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hneck : 8 * (C₀ + C₁) * (⨆ s, deriv Real.smoothTransition s) ^ 2 ≤ (b - a) ^ 2)
    (hwu : ∀ z ∈ cappedDomain, cappedEndCoord c true z ≤ b → w =ᶠ[𝓝 z] u)
    (hu : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ cappedDomain →
      (∑ e, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (cappedEndChart c e) J u η) ζ) +
        ∫ z in cappedCore c T, sobolevDensity η z ≤
      C₀ * ∫ z, (cappedCylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2)
    (hfar : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z | z ∈ cappedDomain ∧ r < cappedEndCoord c true z} →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (cappedEndChart c true) J w η) ζ ≤
        C₁ * ∫ z, (cappedCylindricalWeight z)⁻¹ *
          ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2)
    ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄ (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ cappedDomain) :
    (∑ e, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (cappedEndChart c e) J w η) ζ) +
      ∫ z in cappedCore c T, sobolevDensity η z ≤
    8 * (C₀ + C₁) *
      ∫ z, (cappedCylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 := by
  -- The left side is the energy on the capped surface by definition.
  rw [← adjointEnergy_def]
  set f := inputCutoff a b
  have hf : ContDiffOn ℝ 2 f cappedDomain := contDiffOn_inputCutoff a b
  have hc (g : ℝ × ℝ → ℝ) : HasCompactSupport (fun z ↦ g z • η z) :=
    hηc.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ _))
  -- The far piece `f η` lives beyond the height `a > r` of the input end.
  have hfarA := tsupport_inputCutoff_smul_subset hab hηS
  have hfarS : tsupport (fun z ↦ f z • η z) ⊆
      {z | z ∈ cappedDomain ∧ r < cappedEndCoord c true z} := fun z hz ↦
    ⟨(hfarA hz).1, by rw [cappedEndCoord_true]; exact hra.trans_le (hfarA hz).2⟩
  -- The near piece `(1 - f) η` lives up to the height `b`, where `w = u`.
  have hnearS := tsupport_one_sub_inputCutoff_smul_subset hab hηS
  have h₁ : ContDiff ℝ 2 fun z ↦ f z • η z :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right hf hη.contDiffOn
      isOpen_cappedDomain hηS
  have h₂ : ContDiff ℝ 2 fun z ↦ (1 - f z) • η z :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right
      (contDiffOn_const.sub hf) hη.contDiffOn isOpen_cappedDomain hηS
  -- The estimate of the near piece along `u` is the same estimate along `w`.
  have hnear := adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq ω
    (cappedEndChart c) (cappedCore c T) J Ks Kt (fun z ↦ (cappedCylindricalWeight z)⁻¹) T C₀
    (fun z hz ↦ hwu z (hnearS hz).1 (by rw [cappedEndCoord_true]; exact (hnearS hz).2))
    ((adjointEnergy_def ..).trans_le (hu h₂ (hc _) fun z hz ↦ (hnearS hz).1))
  exact adjointEnergy_cappedEndChart_le_mul_integral_floerLinearizationAdjoint_of_input ω hJ hKs
    hKt hw hc₀ hc₁ hT hTa hab hC₀ hC₁ hneck (hη.of_le one_le_two) hηc hηS
    ((adjointEnergy_cappedEndChart_le_of_tsupport_subset hJ hw hc₀ hc₁ true hT
      (h₁.of_le one_le_two) (hc f)
      fun z hz ↦ ⟨(hfarA hz).1, by
        rw [cappedEndCoord_true]; exact hTa.trans_le (hfarA hz).2⟩).trans
      (hfar h₁ (hc f) hfarS)) hnear

/-! ### Along the capped input-exchange family -/

/-- **From the weight `|z - 1|²` to the weight `ρ⁻¹`.** For a covector field `η` with compact
support beyond the height `r ≥ 0` of the input end, a bound by `∫ |z - 1|² ‖D^* η‖²` gives a bound
by `5 ∫ ρ⁻¹ ‖D^* η‖²` for the cylindrical weight `ρ` of the capped surface. -/
private theorem mul_integral_norm_sub_one_sq_le_of_cappedDomain (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z ∈ cappedDomain, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ cappedDomain, ContDiffAt ℝ 2 (uncurry Kt) (z, w z))
    (hw : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 w z) {r : ℝ} (hr : 0 ≤ r)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηR : tsupport η ⊆ {z | z ∈ cappedDomain ∧ r < (positiveEndCoord one z).1}) (C : ℝ) :
    C * ∫ z, ‖Complex.equivRealProdCLM.symm z - 1‖ ^ 2 *
        ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 ≤
      max C 0 * 5 * ∫ z, (cappedCylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 :=
  ω.mul_integral_mul_norm_floerLinearizationAdjoint_sq_le (fun _ ↦ sq_nonneg _)
    (fun z hz ↦ norm_sub_one_sq_le_inv_cappedCylindricalWeight (by linarith [(hηR hz).2]))
    (ω.integrable_mul_norm_floerLinearizationAdjoint_sq isOpen_cappedDomain hJ hKs hKt hw
      (continuousOn_inv_cappedCylindricalWeight.mono fun _ ↦ mem_cappedDomain.1) hη subset_rfl hηc
      fun z hz ↦ (hηR hz).1) C

/-- **The estimate of the formal adjoint along the capped input-exchange family pre-glued at its
input end.** For `L > 4`, `0 ≤ c ≤ 1` and one-periodic jointly `C²` Hamiltonians `H`, let `J(z, y)`
be structures, `C¹` on the capped surface `ℂ ∖ {1}` times `V`, which are `J_e(t)` at the points of
the positive end chart `φ'_1` of the input end beyond the height `2`, for a `C²` family `J_e`. Let
`x` be a one-periodic orbit of `H_1`, let `u` be `C¹` on the capped surface, `C²` and a solution of
the Floer equation of the capped input-exchange datum
`TauCeti.Floer.cappedExchangePerturbation H L c` at those points, and let `v` be a `C²` Floer
cylinder for `J_e(t)` and `H_1(t) dt`, of period one in `t`. Suppose that `u ∘ φ'_1` converges to
`x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that

* `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²`
  covector field `η` with compact support in the capped surface, where `E_u(η)` is the energy of
  `η` read beyond the height `T ≥ 0` in the charts `TauCeti.Floer.cappedEndChart c e` of the input
  end and the recentred output end, as the `(0, 1)`-forms `η (φ ·) ∘ (a' + b' J)`, plus the energy
  of `η` on the core `Σ_T`, and `ρ` is the cylindrical weight of the capped surface;
* `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector
  fields of period one in `t` vanishing outside a strip.

Then for every large gluing parameter `R`, the formal adjoint `D^*_{w_R}` of the linearized Floer
operator of the capped input-exchange datum along the pre-glued pair of pants
`w_R = TauCeti.Floer.preglueEnd 1 x u v R` satisfies the injectivity estimate

`E_{w_R}(η) ≤ 8 (C₀ + 320 π² Cv) ∫ ρ⁻¹ ‖D^*_{w_R} η‖²`

for every `C²` covector field `η` with compact support in the capped surface. The constant does not
depend on `R`. -/
theorem eventually_sum_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_cappedExchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart one ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hu₂ : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart one ζ))
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart one ζ) (u (positiveEndChart one ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart one ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart one (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H one t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H one t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ cappedDomain →
      (∑ e, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (cappedEndChart c e)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in cappedCore c T, sobolevDensity η z ≤
      C₀ * ∫ z, (cappedCylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ H one p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ cappedDomain →
      (∑ e, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (cappedEndChart c e)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (preglueEnd one x u v R) η) ζ) +
        ∫ z in cappedCore c T, sobolevDensity η z ≤
      8 * (C₀ + 320 * π ^ 2 * Cv) * ∫ z, (cappedCylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd one x u v R) η z‖ ^ 2 := by
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField ((hHs one).of_le one_le_two) hx
  set M := ⨆ s, deriv Real.smoothTransition s
  have hM : 0 ≤ M := Real.smoothTransition.iSup_deriv_nonneg
  have hC₁ : 0 ≤ 320 * π ^ 2 * Cv := by positivity
  -- The far estimate against the weight `|z - 1|²`, for covector fields beyond `R / 2`.
  have hfar :=
    eventually_le_mul_integral_floerLinearizationAdjoint_cappedExchangePerturbation_preglueEnd
    ω hH hHs hL hc₀ hc₁
    (fun ζ _ y ↦ hJ _ (mem_cappedDomain.2 (equivRealProdCLM_symm_positiveEndChart_one_ne_one ζ)) y)
    hJe hJeq hx hxp hu₂ hF hv hvp hvF hκ hux hdux hvx hdvx hCv hestv
  filter_upwards [hfar, eventually_ge_atTop (max (max (2 * T) 8)
    (2 * (√(8 * (C₀ + 320 * π ^ 2 * Cv)) * M) + 6))] with R hfarR hR η hη hηc hηS
  have hRT : 2 * T ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR8 : 8 ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRM : 2 * (√(8 * (C₀ + 320 * π ^ 2 * Cv)) * M) + 6 ≤ R := (le_max_right _ _).trans hR
  -- The pre-glued map is `C¹` on the capped surface, which avoids the centre `1` of the input end.
  have hw₁ : ContDiffOn ℝ 1 (preglueEnd one x u v R) cappedDomain := by
    rw [← preglueAffineEnd_zero_one]
    exact contDiffOn_preglueAffineEnd one_ne_zero hx₁ hxp (hv.of_le one_le_two) hvp
      (by linarith) isOpen_cappedDomain
      (fun z hz ↦ by simpa only [endCenter_one, mul_one, zero_add] using mem_cappedDomain.1 hz) hu
  have hw' (z : ℝ × ℝ) (hz : z ∈ cappedDomain) : ContDiffAt ℝ 1 (preglueEnd one x u v R) z :=
    hw₁.contDiffAt (isOpen_cappedDomain.mem_nhds hz)
  have hJ' (z : ℝ × ℝ) (hz : z ∈ cappedDomain) (y : V) :
      ContDiffAt ℝ 1 (uncurry fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (z, y) := by
    simpa only [uncurry_def] using hJ z hz y
  have hK (z : ℝ × ℝ) (hz : z ∈ cappedDomain) (y : V) (e : ℂ) :=
    contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c (mem_cappedDomain.1 hz) y e
  -- The neck `[R / 2 + 1, R - 2]` of length `R / 2 - 3` is long enough.
  have hneck : 8 * (C₀ + 320 * π ^ 2 * Cv) * M ^ 2 ≤ (R - 2 - (R / 2 + 1)) ^ 2 :=
    calc 8 * (C₀ + 320 * π ^ 2 * Cv) * M ^ 2 =
          (√(8 * (C₀ + 320 * π ^ 2 * Cv)) * M) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ (R - 2 - (R / 2 + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine
    sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_cappedDomain_one
    ω (fun z hz ↦ hJ' z hz _) (fun z hz ↦ hK z hz _ 1) (fun z hz ↦ hK z hz _ Complex.I) hw' hc₀ hc₁
    hT (by linarith) (by linarith : R / 2 < R / 2 + 1) (by linarith) hC₀ hC₁ hneck
    (fun z hz hzb ↦ preglueEnd_eventuallyEq_of_lt
      (by rw [endCenter_one]; exact mem_cappedDomain.1 hz)
      (by rw [cappedEndCoord_true] at hzb; linarith)) hest
    (fun θ hθ hθc hθR ↦ ?_) hη hηc hηS
  -- The far estimate, against the weight `ρ⁻¹`.
  have hθR' (z : ℝ × ℝ) (hz : z ∈ tsupport θ) : R / 2 < (positiveEndCoord one z).1 :=
    cappedEndCoord_true (c := c) z ▸ (hθR hz).2
  rw [cappedEndChart_true]
  refine (hfarR hθ hθc fun z hz ↦ mem_endRegion.2
    ⟨by rw [endCenter_one]; exact mem_cappedDomain.1 (hθR hz).1, hθR' z hz⟩).trans ?_
  refine (mul_integral_norm_sub_one_sq_le_of_cappedDomain ω (fun z hz ↦ hJ' z hz _)
    (fun z hz ↦ hK z hz _ 1) (fun z hz ↦ hK z hz _ Complex.I) hw' (by linarith : 0 ≤ R / 2)
    (hθ.of_le one_le_two) hθc (fun z hz ↦ ⟨(hθR hz).1, hθR' z hz⟩) _).trans_eq ?_
  rw [max_eq_left (by positivity)]
  ring

end NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The cokernel along the capped input-exchange family pre-glued at its input end vanishes for
long necks.** For `L > 4`, `0 ≤ c ≤ 1` and one-periodic jointly `C⁴` Hamiltonians `H`, let `J(z, y)`
be structures, `C³` on the capped surface `ℂ ∖ {1}` times `V`, which are `J_e(t)` at the points of
the positive end chart `φ'_1` of the input end beyond the height `2`, for a `C²` family `J_e`. Let
`x` be a one-periodic orbit of `H_1`, let `u` be `C³` on the capped surface and a solution of the
Floer equation of the capped input-exchange datum `TauCeti.Floer.cappedExchangePerturbation H L c`
at the points of `φ'_1` beyond the height `2`, and let `v` be a `C³` Floer cylinder for `J_e(t)` and
`H_1(t) dt`, of period one in `t`. Suppose that `u ∘ φ'_1` converges to `x` in `C¹` at the
exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that

* `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²`
  covector field `η` with compact support in the capped surface, where `E_u(η)` is the energy of
  `η` read beyond the height `T ≥ 0` in the charts `TauCeti.Floer.cappedEndChart c e` of the input
  end and the recentred output end, as the `(0, 1)`-forms `η (φ ·) ∘ (a' + b' J)`, plus the energy
  of `η` on the core `Σ_T`, and `ρ` is the cylindrical weight of the capped surface;
* `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector
  fields of period one in `t` vanishing outside a strip.

Then for every large gluing parameter `R` at which the coefficient field of the linearized Floer
operator along `w_R = TauCeti.Floer.preglueEnd 1 x u v R` on conformal jets is essentially bounded
on the capped surface, the orthogonal complement of the range of the realization
`D_{w_R} : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` is zero. -/
theorem
eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot_of_cappedExchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) {L : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart one ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 3 u cappedDomain)
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart one ζ) (u (positiveEndChart one ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart one ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart one (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H one t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H one t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ cappedDomain →
      (∑ e, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (cappedEndChart c e)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in cappedCore c T, sobolevDensity η z ≤
      C₀ * ∫ z, (cappedCylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ H one p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd one x u v R)) ∞
          (volume.restrict {z | Complex.equivRealProdCLM.symm z ≠ 1}) →
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd one x u v R)).rangeᗮ = ⊥ := by
  -- The orbit `x` is `C³`, as an integral curve of a `C⁴` time-dependent Hamiltonian.
  have hx₃ : ContDiff ℝ 3 x :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2) ((hHs one).of_le (by norm_num)) hx
  -- The input end stays in the capped surface, where `u` is `C³`.
  have hu₂ (ζ : ℝ × ℝ) (_ : 2 < ζ.1) : ContDiffAt ℝ 2 u (positiveEndChart one ζ) :=
    (hu.contDiffAt (isOpen_cappedDomain.mem_nhds (mem_cappedDomain.2
      (equivRealProdCLM_symm_positiveEndChart_one_ne_one ζ)))).of_le (by norm_num)
  -- The uniform injectivity estimate of the formal adjoint along `w_R`.
  have hunif :=
    eventually_sum_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_cappedExchange ω hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hL hc₀ hc₁
      (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJe hJeq hx hxp (hu.of_le (by norm_num)) hu₂
      hF (hv.of_le (by norm_num)) hvp hvF hκ hux hdux hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hunif, eventually_ge_atTop 1] with R hR hR1 hM
  -- The pre-glued map is `C³` on the capped surface, which avoids the centre `1` of the input end.
  have hw : ContDiffOn ℝ 3 (preglueEnd one x u v R) cappedDomain := by
    rw [← preglueAffineEnd_zero_one]
    exact contDiffOn_preglueAffineEnd one_ne_zero hx₃ hxp hv hvp hR1 isOpen_cappedDomain
      (fun z hz ↦ by simpa only [endCenter_one, mul_one, zero_add] using mem_cappedDomain.1 hz) hu
  exact ω.orthogonal_range_floerConformalSobolevOperator_capped_eq_bot hc₀ hc₁
    (fun z hz ↦ hJ z (mem_cappedDomain.2 hz) _)
    (fun z hz ↦ contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c hz _ Complex.I)
    (fun z hz ↦ hw.contDiffAt (isOpen_cappedDomain.mem_nhds (mem_cappedDomain.2 hz))) hM hT hR

end TauCeti.SymplecticForm
