/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Sobolev
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching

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
height `2` is `H_1(t) dt` (`TauCeti.Floer.cappedExchangePerturbation_eq_smul_endAngularForm_one`).
So the broken configuration is pre-glued by the pre-glued pair of pants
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
  `η = f η + (1 - f) η` by the cutoff `f = TauCeti.Floer.cappedEndCutoff c true a b` of the
  longitudinal coordinate of the input end, rising from `0` to `1` on a neck `[a, b]`; the error of
  the cutoff is absorbed by a long neck through the patching lemma of the capped surface, stated
  for either end
  (`sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_cappedDomain`, in
  the namespace `TauCeti.SymplecticForm`), and beyond the
  height `0` of the input end the weight `|z - 1|²` is at most `5 ρ⁻¹` for the cylindrical weight
  `ρ` of the capped surface (`TauCeti.Floer.norm_sub_one_sq_le_inv_cappedCylindricalWeight`). For
  `w_R` this gives the injectivity estimate with the constant `8 (C₀ + 320 π² Cv)`, which does not
  depend on `R`.
* **The cokernel vanishes.** Hence, for every large `R`, the orthogonal complement of the range of
  the realization `D_{w_R} : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` is zero.
* **The ends of the pre-glued map.** For `R > 1`, beyond the height `R + 1` of the input end `w_R`
  is the translate `v(s - 2R, t)`, and beyond the height `1` of the output end recentred at `c` it
  is `u`, since those points lie on the output end of the pair of pants, away from the input end.
  So its loops and slice defects on the input end are those of `v`, converging to the far orbit
  `y` of `v`, and on the recentred output end those of `u`, and it solves the Floer equation of
  `K_c` far out on both ends
  (`isComplexLinearMap_perturbedFDeriv_cappedExchangePerturbation_preglueEnd`).
* **The range is closed, so `D_{w_R}` is onto.** With these ends, the coefficient field of `D_{w_R}`
  is essentially bounded
  (`memLp_floerConformalJetCoeff_cappedExchangePerturbation_preglueEnd`) and, when `y` and the
  orbit of `u` at the recentred output end are nondegenerate, the range of `D_{w_R}` is closed
  (`isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation_preglueEnd`), by the
  Fredholm theory of the capped family
  (`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_cappedExchangePerturbation`,
  `TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation`).
  Together with the vanishing cokernel, `D_{w_R}` is onto for every large `R`
  (`eventually_surjective_floerConformalSobolevOperator_cappedExchangePerturbation_preglueEnd`).
  This is the input-end counterpart of the surjectivity at the recentred output end,
  `eventually_surjective_floerConformalSobolevOperator_cappedExchangePerturbation_preglueAffineEnd`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_cappedExchange`: the pre-gluing
  error at the input end.
* `eventually_le_mul_integral_floerLinearizationAdjoint_cappedExchangePerturbation_preglueEnd`:
  the far-end estimate of the formal adjoint at the input end.
* `eventually_sum_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_cappedExchange`: the
  injectivity estimate along `w_R`, with a constant independent of `R`.
* `eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot_of_cappedExchange`:
  the cokernel of `D_{w_R}` vanishes for long necks.
* `isComplexLinearMap_perturbedFDeriv_cappedExchangePerturbation_preglueEnd`: `w_R` solves the
  Floer equation far out on both ends.
* `memLp_floerConformalJetCoeff_cappedExchangePerturbation_preglueEnd` and
  `isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation_preglueEnd`: the
  coefficient field of `D_{w_R}` is essentially bounded and its range is closed.
* `eventually_surjective_floerConformalSobolevOperator_cappedExchangePerturbation_preglueEnd`:
  `D_{w_R}` is onto for long necks.

The target is a symplectic vector space. A bound on a right inverse of `D_{w_R}` uniform in `R`,
which the Newton iteration of the gluing theorem needs, is not treated here.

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
open scoped Topology ENNReal NNReal Real Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {c : ℝ}

/-- The input end at `1` of the pair of pants avoids `1`. -/
private theorem equivRealProdCLM_symm_positiveEndChart_one_ne_one (ζ : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (positiveEndChart one ζ) ≠ 1 :=
  endCenter_one ▸ equivRealProdCLM_symm_positiveEndChart_ne_endCenter one ζ

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The pre-glued pair of pants at the input end is `Cⁿ` on the capped surface, which avoids the
centre `1` of that end, if `u`, `x` and `v` are `Cⁿ`, `x` and `v` have period one in `t`, and
`R ≥ 1`. -/
private theorem contDiffOn_preglueEnd_one_cappedDomain {n : ℕ∞} {x : ℝ → V} {u v : ℝ × ℝ → V}
    {R : ℝ} (hx : ContDiff ℝ n x) (hxp : Periodic x 1) (hv : ContDiff ℝ n v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 1 ≤ R) (hu : ContDiffOn ℝ n u cappedDomain) :
    ContDiffOn ℝ n (preglueEnd one x u v R) cappedDomain := by
  rw [← preglueAffineEnd_zero_one]
  exact contDiffOn_preglueAffineEnd one_ne_zero hx hxp hv hvp hR isOpen_cappedDomain
    (fun z hz ↦ by simpa only [one_mul, zero_add] using ne_endCenter_one_of_mem_cappedDomain hz) hu

/-! ### The pre-gluing error and the far-end estimate -/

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
    (cappedExchangePerturbation_zero_add_one_mul_comp_eq_smul_endAngularForm_one hL hc₀ hc₁)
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
    (cappedExchangePerturbation_zero_add_one_mul_comp_eq_smul_endAngularForm_one (by linarith) hc₀
      hc₁)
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
  have hw₁ : ContDiffOn ℝ 1 (preglueEnd one x u v R) cappedDomain :=
    contDiffOn_preglueEnd_one_cappedDomain hx₁ hxp (hv.of_le one_le_two) hvp (by linarith) hu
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
  refine sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_cappedDomain
    ω (fun z hz ↦ hJ' z hz _) (fun z hz ↦ hK z hz _ 1) (fun z hz ↦ hK z hz _ Complex.I) hw' hc₀ hc₁
    true hT (by linarith) (by linarith : R / 2 < R / 2 + 1) (by linarith) hC₀ hC₁ hneck
    (fun z hz hzb ↦ preglueEnd_eventuallyEq_of_lt (ne_endCenter_one_of_mem_cappedDomain hz)
      (by rw [cappedEndCoord_true] at hzb; linarith)) hest
    (fun θ hθ hθc hθR ↦ ?_) hη hηc hηS
  -- The far estimate, against the weight `ρ⁻¹`.
  have hθR' (z : ℝ × ℝ) (hz : z ∈ tsupport θ) : R / 2 < (positiveEndCoord one z).1 :=
    cappedEndCoord_true (c := c) z ▸ (hθR hz).2
  rw [cappedEndChart_true]
  refine (hfarR hθ hθc fun z hz ↦ mem_endRegion.2
    ⟨ne_endCenter_one_of_mem_cappedDomain (hθR hz).1, hθR' z hz⟩).trans ?_
  refine (mul_integral_norm_sub_one_sq_le_of_cappedDomain ω (fun z hz ↦ hJ' z hz _)
    (fun z hz ↦ hK z hz _ 1) (fun z hz ↦ hK z hz _ Complex.I) hw' (by linarith : 0 ≤ R / 2)
    (hθ.of_le one_le_two) hθc (fun z hz ↦ ⟨(hθR hz).1, hθR' z hz⟩) _).trans_eq ?_
  rw [max_eq_left (by positivity)]
  ring

/-! ### The ends of the map pre-glued at the input end -/

omit [FiniteDimensional ℝ V] in
/-- Beyond the height `1` of the output end recentred at `c ∈ [0, 1]`, the map pre-glued at the
input end at `1` is `u`, for `R > 1`: such points lie in `S` and beyond the height `0` of the
output end, away from the input end. -/
private theorem preglueEnd_one_eventuallyEq_add {x : ℝ → V} {u v : ℝ × ℝ → V} {R : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hR : 1 < R) {z : ℝ × ℝ}
    (hz : 1 < (positiveEndCoord inf z).1) : preglueEnd one x u v R =ᶠ[𝓝 (z + (c, 0))] u := by
  have h := mem_thricePuncturedSphereReal_and_pos_of_one_lt (abs_le.2 ⟨by linarith, hc₁⟩)
    (z := z + (c, 0)) (by rwa [add_sub_cancel_right])
  exact preglueEnd_eventuallyEq_of_ne (by decide : inf ≠ one) h.1 h.2 hR

/-- **The map pre-glued at the input end of the capped family solves the Floer equation far out
on its ends.** Let `H` be period-one Hamiltonians differentiable in the target point, `L ≥ 0` and
`0 ≤ c ≤ 1`, let `x` be a `C¹` loop and `v` a `C¹` Floer cylinder for `J_e(t)` and `H_1(t) dt`,
both of period one in `t`, and let `u` be `C¹` on the capped surface `ℂ ∖ {1}` and solve the Floer
equation of the capped input-exchange datum `TauCeti.Floer.cappedExchangePerturbation H L c`
beyond the height `R₁` of the output end recentred at `c`. Let the structure be `J_e(ζ.2)` at the
points `φ'_1(ζ)` of the input end with `ζ.1 ≥ R₁`. Then for `R > 1` the map
`w_R = preglueEnd 1 x u v R` solves the Floer equation of the capped datum beyond the height
`max R₁ (R + 2)` of the input end, where it is the translate of `v`, and of the recentred output
end, where it is `u`. -/
theorem isComplexLinearMap_perturbedFDeriv_cappedExchangePerturbation_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHd : ∀ q t, Differentiable ℝ (H q t)) {L : ℝ} (hL : 0 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {R : ℝ} (hR : 1 < R) :
    (∀ z ∈ thricePuncturedSphereReal, max R₁ (R + 2) ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (preglueEnd one x u v R z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueEnd one x u v R) z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∀ z : ℝ × ℝ, max R₁ (R + 2) ≤ (positiveEndCoord inf z).1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J (z + (c, 0)) (preglueEnd one x u v R (z + (c, 0)))) (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          (preglueEnd one x u v R) (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V) := by
  refine ⟨fun z hz hzR ↦ ?_, fun z hzR ↦ ?_⟩
  · -- On the input end beyond the height `R + 2`, the capped datum is the pair-of-pants datum.
    have hK (w : ℝ × ℝ) (_ : w ∈ thricePuncturedSphereReal)
        (hw : max R₁ (R + 2) ≤ (positiveEndCoord one w).1) (e : ℂ) :
        (fun y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm w) y e) =
          fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm w) y e :=
      funext fun y ↦ by
        rw [cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one hL hc₀ hc₁
          (by linarith [le_max_right R₁ (R + 2)])]
    exact ω.isComplexLinearMap_perturbedFDeriv_preglueEnd_self hH hHd (R₁ := max R₁ (R + 2))
      (fun ζ hζ ↦ hJeq ζ ((le_max_left _ _).trans hζ))
      (fun w hw hwR ↦ ⟨hK w hw hwR 1, hK w hw hwR Complex.I⟩) hx hxp
      (hu.mono thricePuncturedSphereReal_subset_cappedDomain) hv hvp
      (by rwa [positiveEndHamiltonian_of_endSign_eq_one H endSign_one]) hR hz
      (by rwa [max_assoc, max_self])
  · -- On the recentred output end, `w_R` agrees with `u` near `z + (c, 0)`.
    have heq := preglueEnd_one_eventuallyEq_add (x := x) (u := u) (v := v) hc₀ hc₁ hR
      (z := z) (by linarith [le_max_right R₁ (R + 2)])
    rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ heq, heq.eq_of_nhds]
    exact hF_inf z ((le_max_left _ _).trans hzR)

/-- **The ends of the map pre-glued at the input end.** For `R > 1`, the loops and slice defects
of `w_R = preglueEnd 1 x_1 u v R` on the input end are those of `v` at `s - 2R`, so they converge to
the far loop `y` of `v` and to zero; on the output end recentred at `c ∈ [0, 1]` they are those of
`u`. So the limit loops of `w_R` at the ends `1` and `∞` are those of `update x 1 y`. -/
private theorem tendstoUniformlyOn_preglueEnd_one_ends (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {x : Puncture → ℝ → V} {y : ℝ → V}
    (hxp : Periodic (x one) 1) {u v : ℝ × ℝ → V}
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H one t)) v (s, t)) 0 atTop (Icc 0 1))
    {R : ℝ} (hR : 1 < R) :
    TendstoUniformlyOn (fun s t ↦ preglueEnd one (x one) u v R (positiveEndChart one (s, t)))
        (update x one y one) atTop (Icc 0 1) ∧
      TendstoUniformlyOn
        (fun s t ↦ preglueEnd one (x one) u v R (positiveEndChart inf (s, t) + (c, 0)))
        (update x one y inf) atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
          (preglueEnd one (x one) u v R ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
          (fun ζ ↦ preglueEnd one (x one) u v R (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop
        (Icc 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [update_self]
    exact tendstoUniformlyOn_preglueEnd_positiveEndChart_self hxp hvp hvy (by linarith)
  · -- On the recentred output end the loops are those of `u`.
    rw [update_of_ne (by decide : Puncture.inf ≠ one)]
    refine hux_inf.congr ?_
    filter_upwards [eventually_gt_atTop 1] with s hs t _
    refine ((preglueEnd_one_eventuallyEq_add hc₀ hc₁ hR ?_).eq_of_nhds).symm
    rwa [fst_positiveEndCoord_positiveEndChart]
  · rw [positiveEndHamiltonian_of_endSign_eq_one H endSign_one]
    exact tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart_self hxp hvp _ hδv
      (zero_le_one.trans hR.le)
  · -- On the recentred output end the slice defects are those of `u`.
    exact tendstoUniformlyOn_sliceDefect_comp_of_eventuallyEq (a := 1)
      (φ := fun ζ ↦ positiveEndChart inf ζ + (c, 0))
      ((contDiff_positiveEndChart inf 0).continuous.add continuous_const)
      (fun ζ hζ ↦ preglueEnd_one_eventuallyEq_add hc₀ hc₁ hR
        (by rwa [fst_positiveEndCoord_positiveEndChart])) hδ_inf

/-- A statement about the punctures other than `0`, the ends `1` and `∞` of the capped surface,
holds at each of them once it holds at `1` and at `∞`. -/
private theorem forall_ne_zero_of_one_of_inf {P : ∀ q : Puncture, q ≠ zero → Prop}
    (h₁ : P one (by decide)) (h_inf : P inf (by decide)) (q : Puncture) (hq : q ≠ zero) :
    P q hq :=
  match q with
  | zero => absurd rfl hq
  | one => h₁
  | inf => h_inf

/-- **The coefficient field along the capped input-exchange family pre-glued at its input end is
essentially bounded.** Let `H_q` be jointly `C²` period-one Hamiltonians, `L > 4` and
`0 ≤ c ≤ 1`, and let `J` be `C¹` on the capped surface `ℂ ∖ {1}` times `V`, equal beyond the height
`R₁` of the input end at `1` to the structures `J_e,1(t)` and beyond the height `R₁` of the output
end recentred at `c` to `J_e,∞(t)`, for `C¹` families `J_e`. Let `u` be `C¹` on `ℂ ∖ {1}`, solve
the Floer equation of the capped datum `TauCeti.Floer.cappedExchangePerturbation H L c` beyond
`R₁` on the recentred output end, and have loops there converging uniformly to a loop `x_∞` with
slice defects tending uniformly to zero. Let `v` be a `C¹` Floer cylinder for `J_e,1(t)` and
`H_1(t) dt`, of period one in `t` like the `C¹` loop `x_1`, whose loops converge uniformly to `y` as
`s → ∞` with slice defects tending to zero, all loops continuous on `[0, 1]`. Then for `R > 1` the
coefficient field of the linearized Floer operator on conformal jets along
`w_R = preglueEnd 1 x_1 u v R` is essentially bounded on `ℂ ∖ {1}`. -/
theorem memLp_floerConformalJetCoeff_cappedExchangePerturbation_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {x : Puncture → ℝ → V} (hx : ContDiff ℝ 1 (x one)) (hxp : Periodic (x one) 1)
    (hxc : ContinuousOn (x inf) (Icc 0 1)) {y : ℝ → V} (hy : ContinuousOn y (Icc 0 1))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je one p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H one t)) v (s, t)) 0 atTop (Icc 0 1))
    {R : ℝ} (hR : 1 < R) :
    MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueEnd one (x one) u v R)) ∞
        (volume.restrict {z | Complex.equivRealProdCLM.symm z ≠ 1}) := by
  have hHd (q : Puncture) (t : ℝ) : Differentiable ℝ (H q t) :=
    ((hHs q).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  obtain ⟨hFw, hFw_inf⟩ :=
    ω.isComplexLinearMap_perturbedFDeriv_cappedExchangePerturbation_preglueEnd hH hHd
      (by linarith) hc₀ hc₁ hJeq hx hxp hu hF_inf hv hvp hvF hR
  have hw := contDiffOn_preglueEnd_one_cappedDomain hx hxp hv hvp hR.le hu
  have hR₁ {r : ℝ} (hr : max R₁ (R + 2) ≤ r) : R₁ ≤ r := (le_max_left _ _).trans hr
  -- The limit loops of `w_R` are `y` on the input end and those of `u` on the output end.
  have hends := tendstoUniformlyOn_preglueEnd_one_ends ω hc₀ hc₁ hxp hux_inf hδ_inf hvp hvy hδv hR
  refine ω.memLp_floerConformalJetCoeff_cappedExchangePerturbation hH hHs hL hc₀ hc₁
    (x := update x one y) (forall_ne_zero_of_one_of_inf (by simpa using hy) (by simpa using hxc))
    hJe (R₁ := max R₁ (R + 2))
    (fun ζ hζ ↦ hJeq ζ (hR₁ hζ)) (fun ζ hζ ↦ hJeq_inf ζ (hR₁ hζ))
    (fun z hz ↦ hJ z (mem_cappedDomain.2 hz) _)
    (fun z hz ↦ hw.contDiffAt (isOpen_cappedDomain.mem_nhds (mem_cappedDomain.2 hz))) hFw hFw_inf
    hends.1 hends.2.1 hends.2.2.1 hends.2.2.2

/-- **The linearized operator along the capped input-exchange family pre-glued at its input end
has closed range.** Under the hypotheses of
`memLp_floerConformalJetCoeff_cappedExchangePerturbation_preglueEnd`, let `J` be compatible with
`ω` on the capped surface, let `x_1` and `y` be orbits of `H_1`, with `y` nondegenerate, and let
the loop `x_∞` of the recentred output end be a nondegenerate orbit of the end Hamiltonian `H'_∞`,
the end Hamiltonians having globally Lipschitz suspended vector fields. Then for `R > 1` the
realization `D_{w_R} : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` of the linearized Floer operator of
the capped datum along `w_R = preglueEnd 1 x_1 u v R` has closed range. -/
theorem isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ t, HasDerivAt (x one) (ω.hamiltonianVectorField (H one t) (x one t)) t)
    (hxp : Periodic (x one) 1)
    (hx_inf : ∀ t, HasDerivAt (x inf)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x inf t)) t)
    (hnd_inf : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H inf) (hX inf (by decide)) 0 1)
      (x inf 0))
    {y : ℝ → V} (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H one t) (y t)) t)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H one) (hX one (by decide)) 0 1)
      (y 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJc : ∀ z ∈ cappedDomain, ∀ y, ω.Compatible (J z y))
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je one p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H one t)) v (s, t)) 0 atTop (Icc 0 1))
    {R : ℝ} (hR : 1 < R) :
    IsClosed ((ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueEnd one (x one) u v R)).range :
        Set (Lp V 2 (volume.restrict {z | Complex.equivRealProdCLM.symm z ≠ 1}))) := by
  have hHd (q : Puncture) (t : ℝ) : Differentiable ℝ (H q t) :=
    ((hHs q).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hx₁ : ContDiff ℝ 1 (x one) :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 0) ((hHs one).of_le (by norm_num)) hx
  obtain ⟨hFw, hFw_inf⟩ :=
    ω.isComplexLinearMap_perturbedFDeriv_cappedExchangePerturbation_preglueEnd hH hHd
      (by linarith) hc₀ hc₁ hJeq hx₁ hxp hu hF_inf hv hvp hvF hR
  have hw := contDiffOn_preglueEnd_one_cappedDomain hx₁ hxp hv hvp hR.le hu
  have hR₁ {r : ℝ} (hr : max R₁ (R + 2) ≤ r) : R₁ ≤ r := (le_max_left _ _).trans hr
  -- The orbits at the ends of `w_R` are `y` on the input end and those of `u` on the output end.
  have h1 : positiveEndHamiltonian H one = H one :=
    positiveEndHamiltonian_of_endSign_eq_one H endSign_one
  have hx' : ∀ q, q ≠ zero → ∀ t, HasDerivAt (update x one y q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (update x one y q t)) t :=
    forall_ne_zero_of_one_of_inf (by simpa [h1] using hy) (by simpa using hx_inf)
  have hnd' : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1)
      (update x one y q 0) :=
    forall_ne_zero_of_one_of_inf (by simpa using hndy) (by simpa using hnd_inf)
  have hends := tendstoUniformlyOn_preglueEnd_one_ends ω hc₀ hc₁ hxp hux_inf hδ_inf hvp hvy hδv hR
  refine ω.isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation hH hHs hL hc₀
    hc₁ hX hx' hnd' hJe
    (fun q hq t ↦ ω.compatible_of_forall_compatible_cappedDomain hc₀ hc₁ hJc hJeq hJeq_inf q hq t _)
    (R₁ := max R₁ (R + 2))
    (fun ζ hζ ↦ hJeq ζ (hR₁ hζ)) (fun ζ hζ ↦ hJeq_inf ζ (hR₁ hζ))
    (fun z hz ↦ hJ z (mem_cappedDomain.2 hz) _)
    (fun z hz ↦ hw.contDiffAt (isOpen_cappedDomain.mem_nhds (mem_cappedDomain.2 hz)))
    (fun z hz ↦ hJc z (mem_cappedDomain.2 hz) _) hFw hFw_inf hends.1 hends.2.1 hends.2.2.1
    hends.2.2.2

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
  have hw : ContDiffOn ℝ 3 (preglueEnd one x u v R) cappedDomain :=
    contDiffOn_preglueEnd_one_cappedDomain hx₃ hxp hv hvp hR1 hu
  exact ω.orthogonal_range_floerConformalSobolevOperator_capped_eq_bot hc₀ hc₁
    (fun z hz ↦ hJ z (mem_cappedDomain.2 hz) _)
    (fun z hz ↦ contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c hz _ Complex.I)
    (fun z hz ↦ hw.contDiffAt (isOpen_cappedDomain.mem_nhds (mem_cappedDomain.2 hz))) hM hT hR


/-- **The linearized operator along the capped input-exchange family pre-glued at its input end is
onto for long necks.** Let `H_q` be jointly `C⁴` period-one Hamiltonians, whose end Hamiltonians
`H'_q` have globally Lipschitz suspended vector fields, and let `L > 4` and `0 ≤ c ≤ 1`. Let `J` be
`C³` and compatible with `ω` on the capped surface `ℂ ∖ {1}` times `V`, equal beyond the height `2`
of the input end at `1` to the structures `J_e,1(t)`, and beyond the height `R₁` of the output end
recentred at `c` to `J_e,∞(t)`, for `C²` families `J_e`. Let `u` be `C³` on `ℂ ∖ {1}` and solve the
Floer equation of the capped input-exchange datum `TauCeti.Floer.cappedExchangePerturbation H L c`
beyond `2` on the input end and beyond `R₁` on the recentred output end, converging in `C¹` at the
exponential rate `κ` to an orbit `x_1` of `H_1` along the input end, and with loops converging on
the recentred output end to a nondegenerate orbit `x_∞` and slice defects tending to zero. Let `v`
be a `C³` Floer cylinder for `J_e,1(t)` and `H_1(t) dt`, of period one in `t`, converging in `C¹` at
the rate `κ` to `x_1` as `s → -∞`, and with loops converging to a nondegenerate orbit `y` as
`s → ∞` with slice defects tending to zero. Suppose that the formal adjoints `D^*_u` and `D^*_v`
satisfy the injectivity estimates under which the cokernel along the capped family pre-glued at
its input end vanishes
(`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot_of_cappedExchange`).
Then for every large gluing parameter `R` the realization
`D_{w_R} : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` of the linearized Floer operator of the capped
datum along the map `w_R = preglueEnd 1 x_1 u v R` pre-glued at the input end is onto. -/
theorem eventually_surjective_floerConformalSobolevOperator_cappedExchangePerturbation_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) {L : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ t, HasDerivAt (x one) (ω.hamiltonianVectorField (H one t) (x one t)) t)
    (hxp : Periodic (x one) 1)
    (hx_inf : ∀ t, HasDerivAt (x inf)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x inf t)) t)
    (hnd_inf : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H inf) (hX inf (by decide)) 0 1)
      (x inf 0))
    {y : ℝ → V} (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H one t) (y t)) t)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H one) (hX one (by decide)) 0 1)
      (y 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJc : ∀ z ∈ cappedDomain, ∀ y, ω.Compatible (J z y))
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 2 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 3 u cappedDomain)
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart one ζ) (u (positiveEndChart one ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart one ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je one p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H one t)) v (s, t)) 0 atTop (Icc 0 1))
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart one (s, t)) - x one t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x one t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x one t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x one t))‖ ≤ C * Real.exp (κ * s))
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
            (fun p y ↦ (Je one p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ H one p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, Surjective (ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueEnd one (x one) u v R)) := by
  have hx₁ : ContDiff ℝ 1 (x one) :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 0) ((hHs one).of_le (by norm_num)) hx
  have hxc : ContinuousOn (x inf) (Icc 0 1) :=
    (continuous_iff_continuousAt.2 fun t ↦ (hx_inf t).continuousAt).continuousOn
  have hyc : ContinuousOn y (Icc 0 1) :=
    (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt).continuousOn
  have hR₁ {r : ℝ} (hr : max R₁ 3 ≤ r) : R₁ ≤ r := (le_max_left _ _).trans hr
  have h2 {r : ℝ} (hr : max R₁ 3 ≤ r) : 2 < r := by linarith [le_max_right R₁ 3]
  -- The cokernel of `D_{w_R}` vanishes for long necks wherever its coefficient field is bounded.
  have hcok :=
    eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot_of_cappedExchange
    ω hH hHs hL hc₀ hc₁ hJ (hJe one (by decide)) hJeq hx hxp hu hF hv hvp hvF hκ hux hdux hvx hdvx
    hT hC₀ hCv hest hestv
  filter_upwards [hcok, eventually_gt_atTop 1] with R hR hR1
  -- The coefficient field of `D_{w_R}` is essentially bounded, so its cokernel vanishes.
  have hM := ω.memLp_floerConformalJetCoeff_cappedExchangePerturbation_preglueEnd hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hL hc₀ hc₁ hx₁ hxp hxc hyc
    (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) (fun q hq ↦ (hJe q hq).of_le one_le_two)
    (R₁ := max R₁ 3) (fun ζ hζ ↦ hJeq ζ (h2 hζ)) (fun ζ hζ ↦ hJeq_inf ζ (hR₁ hζ))
    (hu.of_le (by norm_num)) (fun z hz ↦ hF_inf z (hR₁ hz)) hux_inf hδ_inf
    (hv.of_le (by norm_num)) hvp hvF hvy hδv hR1
  have hperp := hR hM
  -- Its range is closed, so it is onto.
  have hcl :=
    ω.isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation_preglueEnd hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hL hc₀ hc₁ hX hx hxp hx_inf hnd_inf hy hndy
      (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJc (fun q hq ↦ (hJe q hq).of_le one_le_two)
      (R₁ := max R₁ 3) (fun ζ hζ ↦ hJeq ζ (h2 hζ)) (fun ζ hζ ↦ hJeq_inf ζ (hR₁ hζ))
      (hu.of_le (by norm_num)) (fun z hz ↦ hF_inf z (hR₁ hz)) hux_inf hδ_inf
      (hv.of_le (by norm_num)) hvp hvF hvy hδv hR1
  have := hcl.completeSpace_coe
  exact LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1 hperp)

end TauCeti.SymplecticForm
