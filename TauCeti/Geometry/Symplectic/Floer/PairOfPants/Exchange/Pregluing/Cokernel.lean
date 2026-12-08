/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Cokernel
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The cokernel along the input-exchange family pre-glued at its output end

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. Far out on the output end, `K_c` is `H_∞(t) dt` in the end chart
`φ_c(ζ) = φ'_∞(ζ) + (c, 0)` recentred at `c`. Let `u` solve the Floer equation of `K_c`, converging
along the recentred output end to an orbit `x`, and let `v` be a Floer cylinder breaking off there.
Gluing the broken configuration starts from the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued
at the recentred output end (`TauCeti.Floer.preglueAffineEnd`), which is `u` up to the height
`R - 1` of the recentred end and the translate of `v` beyond `R + 1`.

If `u` and `v` are regular in the sense that the formal adjoints `D^*_u` and `D^*_v` satisfy
injectivity estimates, the formal adjoint along `w_R` satisfies an injectivity estimate whose
constant does not depend on `R`
(`eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueAffineEnd`
in the namespace `TauCeti.SymplecticForm`). This file draws the consequence for the realization
`D_{w_R} : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operator along `w_R` for the
cylindrical weight: for every large `R` at which its coefficient field is essentially bounded, the
orthogonal complement of its range is zero
(`eventually_orthogonal_range_floerConformalSobolevOperator_preglueAffineEnd_eq_bot_of_exchange`
in the namespace `TauCeti.SymplecticForm`). So the cokernel of the linearized operator along the
pre-glued map vanishes for long necks: the range of `D_{w_R}` is dense, and `D_{w_R}` is onto
whenever its range is closed.

The energy in the injectivity estimate along `w_R` reads covector fields on the output end in the
recentred chart shifted by one unit along the end, `ψ(ζ) = φ'_∞(ζ + 1) + (c, 0)`, so the truncation
`S_T` and the half-cylinders beyond `T` in the charts need not cover `S`. The vanishing of the
cokernel only uses the energy on `S_T`, which bounds the `L²` norm there
(`TauCeti.SymplecticForm.setIntegral_norm_sq_le_adjointEnergy`), through the criterion
`orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot_of_setIntegral_norm_sq_le` in
the namespace `TauCeti.SymplecticForm`, which spreads the vanishing from `S_T` to `S` by unique
continuation.

The target is a symplectic vector space. The closedness of the range along `w_R` and a bound on a
right inverse of `D_{w_R}` that is uniform in `R`, which the Newton iteration needs, are not treated
here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the
  family behind the commutativity of the product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the linearized operator along a pre-glued curve.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {c : ℝ}

/-- **The cokernel along the input-exchange family pre-glued at its output end vanishes for long
necks.** Let `H_q` be jointly `C⁴` period-one Hamiltonians and `c ∈ [0, 1]`. Let `J` be a family of
almost complex structures on `S = ℂ ∖ {0, 1}`, `C³` on `S × V`, which far out on the output end
recentred at `c`, beyond the height `2`, is a `C²` family of structures `J_∞(t)`. Let `x` be a
one-periodic orbit of the positive end Hamiltonian `H'_∞`. Let `u` be a map that is `C³` on `S` and
a solution of the Floer equation of `K_c = exchangePerturbation H c` far out on the recentred
output end, and let `v` be a `C³` Floer cylinder for `J_∞(t)` and `H'_∞(t) dt`, of period one in
`t`. Suppose that `u` read in the recentred chart converges to `x` in `C¹` at the exponential rate
`κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that

* `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²`
  covector field `η` with compact support in `S`, where `E_u(η)` is the energy of `η` read beyond
  the height `T ≥ 0` in the positive end charts of the input ends and in the shifted recentred
  chart `ψ(ζ) = φ'_∞(ζ + 1) + (c, 0)` of the output end, plus the energy of `η` on the truncation
  `S_T`, and `ρ` is the cylindrical weight;
* `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²`
  covector fields of period one in `t` vanishing outside a strip.

Then for every large gluing parameter `R` at which the coefficient field of the linearized Floer
operator of `(J, K_c)` along `w_R = preglueAffineEnd c 1 ∞ x u v R` on conformal jets is
essentially bounded on `S`, the orthogonal complement of the range of the realization
`D_{w_R} : W^{1,2}_0(S, V) → L²(S, V)` is zero. -/
theorem
  eventually_orthogonal_range_floerConformalSobolevOperator_preglueAffineEnd_eq_bot_of_exchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 3 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          ((update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) p)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C₀ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H inf p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, MemLp (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd c 1 inf x u v R)) ∞ (volume.restrict thricePuncturedSphereReal) →
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd c 1 inf x u v R)).rangeᗮ = ⊥ := by
  -- The orbit `x` is `C³`, as an integral curve of a `C³` time-dependent Hamiltonian.
  have hx₃ : ContDiff ℝ 3 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2)
    ((contDiff_uncurry_positiveEndHamiltonian (hHs inf)).of_le (by norm_num)) hx
  -- Beyond the height `2`, the recentred end chart stays in `S`, where `u` is `C³`.
  have hu₂ (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) : ContDiffAt ℝ 2 u (positiveEndChart inf ζ + (c, 0)) :=
    (hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
      (positiveEndChart_inf_add_mem_thricePuncturedSphereReal (abs_le.2 ⟨by linarith, hc₁⟩)
        (by linarith)))).of_le (by norm_num)
  -- The uniform injectivity estimate of the formal adjoint along `w_R`.
  have hunif :=
    eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueAffineEnd ω
      hH (fun q ↦ (hHs q).of_le (by norm_num)) hc₀ hc₁
      (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJe hJeq hx hxp (hu.of_le (by norm_num))
      hu₂ hF (hv.of_le (by norm_num)) hvp hvF hκ hux hdux hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hunif, eventually_ge_atTop 1] with R hR hR1 hM
  -- The pre-glued map is `C³` on `S`.
  have hw := contDiffOn_preglueAffineEnd_inf (n := 3) (c := c) one_ne_zero hx₃ hxp hv hvp hR1
    isOpen_thricePuncturedSphereReal hu
  -- Only the energy on the truncation `S_T` enters, as a bound of the `L²` norm there.
  refine
    ω.orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot_of_setIntegral_norm_sq_le
      (C := 8 * (C₀ + 1280 * Real.pi ^ 2 * Cv)) (fun z hz ↦ hJ z hz _)
      (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz _ 1)
      (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz _ Complex.I)
      (fun z hz ↦ hw.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)) hM hT
      fun _ hη hηc hηS ↦ ?_
  exact ((setIntegral_norm_sq_le_adjointEnergy
    (update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) _
    (preglueAffineEnd c 1 inf x u v R) T
    ((continuous_sobolevDensity (hη.of_le one_le_two)).continuousOn.integrableOn_compact
      (isCompact_preimage_truncation T))).trans_eq (adjointEnergy_def _ _ _ _ _ _)).trans
    (hR hη hηc hηS)

end TauCeti.SymplecticForm
