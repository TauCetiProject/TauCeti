/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.LeftCapping

/-!
# The energy of the input-exchange family capped at `0` from the limits of its end terms

The pair-of-pants product is unital on the left because of the input-exchange family capped at
`0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c` for `0 ≤ c ≤ 1` and a neck length
`L > 4`: the capping datum at `0` with the output end recentred at `c`. Its domain is the capped
surface `ℂ ∖ {1}`, with one input end at `1`, carrying `H_1`, and the output end recentred at `c`,
carrying `H_∞`. Let `u` be a map which is `C¹` on `S = ℂ ∖ {0, 1}`, with values in a
finite-dimensional manifold `M` carrying a nondegenerate two-form `ω`, such as a closed symplectic
manifold, and solving the Floer equation `(du - X_{K_c})^{0,1} = 0` on `S` for almost complex
structures tamed by `ω`. Write

`b_1(R) = ∫₀¹ H_1(t, u(φ_1(R + i t))) dt`,  `b_∞(R) = ∫₀¹ H_∞(t, u(c + φ_∞(-R + i t))) dt`

for the Hamiltonian terms along the boundary circles of the input end at `1` and of the recentred
output end, and suppose that they converge to `h_1` and `h_∞` as `R → ∞`, and that the symplectic
area density of `u` is integrable over `S`.

`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.LeftCapping` proves the energy identity of
the family for a map whose energy density is integrable, from the limits `h_1` and `h_∞` of its end
terms
(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedExchangePerturbation_of_tendsto`),
and, by its form for pointwise converging end loops and bounded Hamiltonians, that the energy
differs from the area minus the end terms by at most a constant uniform in `c` and `L`. The
integrability of the energy density is a hypothesis there. For a solution of the Floer equation it
is a consequence: the energy density is nonnegative, hence integrable over `S` under the
convergence of the end terms
(`SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_cappedExchangePerturbation`). This
file draws the consequences for such a solution, with no integrability hypothesis on its energy
density, no convergence of its end loops and no bound on the Hamiltonians:

`E(u) = ∫_S u^*ω - h_1 + h_∞ + ∫_S R_{K_c}(u)`

(`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_cappedExchangePerturbation_eq`).
When `|H_q| ≤ B_q`, the integral of the absolute value of the curvature is at most
`B_0 + (B_0 + B_1 + B_∞)`
(`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_cappedExchangePerturbation_le`), so

`E(u) ≤ ∫_S u^*ω - h_1 + h_∞ + (B_0 + (B_0 + B_1 + B_∞))`,

uniformly in `c ∈ [0, 1]` and in the neck length
(`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_cappedExchangePerturbation_le`). This
is the energy bound with which Gromov–Floer compactness applies to the solutions of the whole
family, which therefore need not be assumed of finite energy. In the other direction, since the
energy is nonnegative,

`-(B_0 + (B_0 + B_1 + B_∞)) ≤ ∫_S u^*ω - h_1 + h_∞`

(in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.neg_add_sum_le_integral_sub_add_of_tendsto_cappedExchangePerturbation`).
Once the area is expressed through the actions of capped orbits and the class of the solution,
this is the lower bound on the valuation of the output monomials of the left unit homotopy on a
closed symplectic manifold.

The energy is the Lebesgue integral of the nonnegative energy density, which is integrable, so it
is the Bochner integral computed by the energy identity from the limits of the end terms.

These are the analogues for the capped family of the energy bounds of the input-exchange family
`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_exchangePerturbation_eq` and
`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_exchangePerturbation_le`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  energy identity for Hamiltonian perturbations.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology Manifold

namespace TauCeti

namespace SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {L c : ℝ}
  {u : ℝ × ℝ → M} {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))} {h₁ hinf : ℝ}

/-- **The energy along the input-exchange family capped at `0`, for a manifold target, from the
limits of its end terms.** Let `K_c` be the member `c ∈ [0, 1]` of the family capped at `0` along a
neck of length `L > 4`, for period-one `C¹` Hamiltonians `H_q` on a finite-dimensional manifold
with a nondegenerate two-form, and let `u` be a map which is `C¹` on `S` and solves the Floer
equation `(du - X_{K_c})^{0,1} = 0` on `S` for almost complex structures `J z` on the tangent
spaces `T_{u(z)} M` tamed by the two-form. Suppose that its symplectic area density is integrable
over `S`, and that the Hamiltonian terms `∫₀¹ H_1(t, u(φ_1(R + i t))) dt` along the circles of the
input end at `1` and `∫₀¹ H_∞(t, u(c + φ_∞(-R + i t))) dt` along the circles of the recentred
output end converge to `h_1` and `h_∞` as `R → ∞`. Then the energy of `u` over `S` is

`E(u) = ∫_S u^*ω - h_1 + h_∞ + ∫_S R_{K_c}(u)`.

In particular the energy is finite. Neither the integrability of the energy density, nor the
convergence of the end loops, nor a bound on the Hamiltonians is assumed. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_cappedExchangePerturbation_eq
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hh₁ : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H one t (u (Complex.equivRealProdCLM
      (one.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 h₁))
    (hhinf : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H inf t (u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 hinf)) :
    ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z) =
      ENNReal.ofReal ((∫ z in thricePuncturedSphereReal,
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
        h₁ + hinf +
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z)) := by
  -- The energy density of a solution is nonnegative, hence integrable.
  have he (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  have hE := hω.integrableOn_floerEnergyDensity_cappedExchangePerturbation hH hHs hL hc₀ hc₁ hu hh₁
    hhinf he hA
  rw [← ofReal_integral_eq_lintegral_ofReal hE
    (ae_restrict_of_forall_mem isOpen_thricePuncturedSphereReal.measurableSet he),
    hω.integral_floerEnergyDensity_cappedExchangePerturbation_of_tendsto hH hHs hL hc₀ hc₁ hu hh₁
      hhinf hE hA]

/-- **The energy bound along the input-exchange family capped at `0`, for a manifold target, from
the limits of its end terms.** Under the hypotheses of
`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_cappedExchangePerturbation_eq`, if
`|H_q| ≤ B_q`, then the energy of `u` over `S` is at most
`∫_S u^*ω - h_1 + h_∞ + (B_0 + (B_0 + B_1 + B_∞))`, uniformly in `c ∈ [0, 1]` and in the neck
length `L`. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_cappedExchangePerturbation_le
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hh₁ : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H one t (u (Complex.equivRealProdCLM
      (one.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 h₁))
    (hhinf : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H inf t (u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 hinf)) :
    ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z) ≤
      ENNReal.ofReal ((∫ z in thricePuncturedSphereReal,
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
        h₁ + hinf + (B zero + ∑ q, B q)) := by
  rw [hω.lintegral_floerEnergyDensity_cappedExchangePerturbation_eq hH hHs hL hc₀ hc₁ hu hJ hfloer
    hA hh₁ hhinf]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1
    (ω.abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_le hH hHs hB hL hc₀ hc₁
      u thricePuncturedSphereReal)).2])

/-- **The topological energy along the input-exchange family capped at `0` is bounded below, for a
manifold target, from the limits of its end terms.** Under the hypotheses of
`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_cappedExchangePerturbation_eq`, if
`|H_q| ≤ B_q`, then

`-(B_0 + (B_0 + B_1 + B_∞)) ≤ ∫_S u^*ω - h_1 + h_∞`,

uniformly in `c ∈ [0, 1]` and in the neck length `L`. Neither the integrability of the energy
density nor the convergence of the end loops is assumed. -/
theorem IsNondegenerate.neg_add_sum_le_integral_sub_add_of_tendsto_cappedExchangePerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hh₁ : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H one t (u (Complex.equivRealProdCLM
      (one.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 h₁))
    (hhinf : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H inf t (u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 hinf)) :
    -(B zero + ∑ q, B q) ≤
      (∫ z in thricePuncturedSphereReal,
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
        h₁ + hinf := by
  have he (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  have hpos := setIntegral_nonneg (μ := volume) isOpen_thricePuncturedSphereReal.measurableSet he
  rw [hω.integral_floerEnergyDensity_cappedExchangePerturbation_of_tendsto hH hHs hL hc₀ hc₁ hu hh₁
    hhinf (hω.integrableOn_floerEnergyDensity_cappedExchangePerturbation hH hHs hL hc₀ hc₁ hu hh₁
      hhinf he hA) hA] at hpos
  linarith [(abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_le hH hHs
    hB hL hc₀ hc₁ u thricePuncturedSphereReal)).2]

end SmoothTwoForm

end TauCeti
