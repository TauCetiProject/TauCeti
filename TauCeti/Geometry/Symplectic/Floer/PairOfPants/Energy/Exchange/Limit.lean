/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral

/-!
# The energy of the input-exchange family from the limits of its end terms

Graded commutativity of the pair-of-pants product is proved with the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, of perturbation data on
`S = ℂ ∖ {0, 1}`, whose output end is the end at `∞` recentred at `c`. Let `u` be a map which is
`C¹` on `S`, with values in a finite-dimensional manifold `M` carrying a nondegenerate two-form
`ω`, such as a closed symplectic manifold, and solving the Floer equation `(du - X_{K_c})^{0,1} = 0`
on `S` for almost complex structures tamed by `ω`. Write

`b_q(R) = ∫₀¹ H_q(t, u(φ_q(R + i t))) dt`,  `b_∞(R) = ∫₀¹ H_∞(t, u(c + φ_∞(-R + i t))) dt`

for the Hamiltonian terms along the boundary circles of the input ends `q ∈ {0, 1}` and of the
recentred output end, and suppose that they converge to `h_q` as `R → ∞`, and that the symplectic
area density of `u` is integrable over `S`.

`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange` computes the energy of `u` over
the truncations `T_R` of `S` with recentred output end, and over the whole of `S` under the extra
hypothesis that the energy density is integrable. This file removes that hypothesis. The
truncations exhaust `S`, so by monotone convergence the energy over `S` is the limit of the
energies over `T_R`, and the truncated identity gives

`E(u) = ∫_S u^*ω + h₀ + h₁ - h_∞ - ∫_S R_{K_c}(u)`

(`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_exchangePerturbation_eq`). For this
the curvature term must be integrable over `S`. The diffeomorphism `Φ_c`
(`TauCeti.Floer.exchangeMap`) maps `S` onto itself and pulls `K_c` back to the pair-of-pants datum,
whose curvature along `u ∘ Φ_c` is integrable over `S`
(`TauCeti.SmoothTwoForm.integrableOn_hamiltonianCurvature_pairOfPantsPerturbation`), so the
curvature of `K_c` along `u` is integrable over `S` by change of variables
(`SmoothTwoForm.integrableOn_hamiltonianCurvature_exchangePerturbation`). No bound on the
Hamiltonians is needed. Hence the energy is finite and the energy density is integrable over `S`
(`SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_exchangePerturbation`). For bounded
Hamiltonians the Hamiltonian terms converge as soon as the end loops of `u` converge pointwise, so
the energy density of such a solution is integrable over `S`
(`IsNondegenerate.integrableOn_floerEnergyDensity_exchangePerturbation_of_tendsto_endLoop` in
`TauCeti.SmoothTwoForm`); this is the form in which the compactness theorems of the family use
it. When `|H_q| ≤ B_q`, the integral of the absolute value of the curvature is at most
`B₀ + B₁ + B_∞`
(`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_exchangePerturbation_le`), so

`E(u) ≤ ∫_S u^*ω + h₀ + h₁ - h_∞ + B₀ + B₁ + B_∞`

uniformly in `c ∈ [0, 1]`
(`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_exchangePerturbation_le`). This is the
energy bound with which Gromov–Floer compactness applies to the solutions of the whole family. In
the other direction, the nonnegativity of the energy over the truncations gives the lower bound

`-(B₀ + B₁ + B_∞) ≤ ∫_S u^*ω + h₀ + h₁ - h_∞`

(`SmoothTwoForm.IsNondegenerate.neg_sum_le_integral_add_sum_of_tendsto_exchangePerturbation`). It
bounds the curvature term on each truncation, so it needs neither the integral of the curvature over
`S` nor its integrability there. Once the area is expressed through the actions of capped
orbits and the class of the solution, this is the lower bound on the valuation of the output
monomials of the commutativity homotopy on a closed symplectic manifold.

These are the manifold versions of the energy bounds
`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_exchangePerturbation_eq`,
`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_exchangePerturbation_le` and
`TauCeti.SymplecticForm.le_add_add_sum_of_tendsto_hamiltonianAction_exchangePerturbation` for a
symplectic vector space target, where the area and the Hamiltonian terms combine into actions.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product and its energy
  estimate.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  energy identity for Hamiltonian perturbations.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology Manifold

namespace TauCeti

namespace Floer

/-- The Hamiltonian terms along the boundary circles of the truncations with output end recentred
at `c` converge to the signed sum of their limits on the three ends. -/
private theorem tendsto_exchangeBoundary {M : Type*} {H : Puncture → ℝ → M → ℝ} {c : ℝ}
    {u : ℝ × ℝ → M} {h : Puncture → ℝ}
    (hh : ∀ q ≠ inf, Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H q t (u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (h q)))
    (hhinf : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H inf t (u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 (h inf))) :
    Tendsto (fun R : ℝ ↦ (∫ t in (0 : ℝ)..1, H zero t (u (Complex.equivRealProdCLM
        (zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) +
      (∫ t in (0 : ℝ)..1, H one t (u (Complex.equivRealProdCLM
        (one.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
      ∫ t in (0 : ℝ)..1, H inf t (u (Complex.equivRealProdCLM
        (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop
      (𝓝 (∑ q, q.endSign * h q)) := by
  have hsum : ∑ q, q.endSign * h q = h zero + h one - h inf := by
    simp only [Puncture.sum_univ, endSign_zero, endSign_one, endSign_inf, one_mul, neg_one_mul]
    ring
  rw [hsum]
  exact ((hh zero (by decide)).add (hh one (by decide))).sub hhinf

end Floer

namespace SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  {H : Puncture → ℝ → M → ℝ} {c : ℝ}

variable [IsManifold I ⊤ M]

/-- **The curvature of the input-exchange family is integrable, for a manifold target.** Along a
map `u` which is continuous on `S`, the curvature of the member `c ∈ [0, 1]` of the family of
period-one `C¹` Hamiltonians on a manifold with a two-form is integrable over `S`. -/
theorem integrableOn_hamiltonianCurvature_exchangePerturbation (ω : SmoothTwoForm I M)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {u : ℝ × ℝ → M} (hu : ContinuousOn u thricePuncturedSphereReal) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)) thricePuncturedSphereReal := by
  have hc : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  rw [← image_exchangeMap_thricePuncturedSphereReal hc]
  exact ω.integrableOn_hamiltonianCurvature_image_exchangeMap
    (contMDiffAt_exchangePerturbation_apply hH hHs c)
    (perturbationPullback_exchangeMap_exchangePerturbation hc₀ hc₁) hc u
    isOpen_thricePuncturedSphereReal.measurableSet subset_rfl
    (integrableOn_hamiltonianCurvature_pairOfPantsPerturbation ω hH hHs
      (hu.comp (contDiff_exchangeMap (n := 0) c).continuous.continuousOn
        fun w hw ↦ (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 hw))

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}

variable {B : Puncture → ℝ} {u : ℝ × ℝ → M} {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
  {h : Puncture → ℝ}

/-- Along a map which is `C¹` on `S`, the energy density of the member `c ∈ [0, 1]` of the family
is integrable over each truncation with recentred output end. -/
private theorem
    IsNondegenerate.integrableOn_floerEnergyDensity_exchangePerturbation_exchangeTruncation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) (R : ℝ) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      (Complex.equivRealProdCLM.symm ⁻¹' exchangeTruncation c R) :=
  hω.integrableOn_floerEnergyDensity isOpen_thricePuncturedSphereReal hu
    (contMDiffOn_uncurry_exchangePerturbation hH hHs c 1)
    (contMDiffOn_uncurry_exchangePerturbation hH hHs c Complex.I)
    (Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
      (isCompact_exchangeTruncation c R)) (preimage_exchangeTruncation_subset c R)
    ((ω.integrableOn_hamiltonianCurvature_exchangePerturbation hH hHs hc₀ hc₁
      hu.continuousOn).mono_set (preimage_exchangeTruncation_subset c R))

/-- **The energy along the input-exchange family, for a manifold target, from the limits of its
end terms.** Let `K_c` be the member `c ∈ [0, 1]` of the input-exchange family of period-one
`C¹` Hamiltonians `H_q` on a finite-dimensional manifold with a nondegenerate two-form,
and let `u` be a map which is `C¹` on `S` and solves the Floer equation `(du - X_{K_c})^{0,1} = 0`
on `S` for almost complex structures `J z` on the tangent spaces `T_{u(z)} M` tamed by the
two-form. Suppose that its symplectic area density is integrable over `S`, and that the Hamiltonian
terms `∫₀¹ H_q(t, u(φ_q(R + i t))) dt` along the circles of the input ends `q ∈ {0, 1}` and
`∫₀¹ H_∞(t, u(c + φ_∞(-R + i t))) dt` along the circles of the recentred output end converge to
`h_q` as `R → ∞`. Then the energy of `u` over `S` is

`E(u) = ∫_S u^*ω + h₀ + h₁ - h_∞ - ∫_S R_{K_c}(u)`.

In particular the energy is finite. Neither the integrability of the energy density nor the
convergence of the end loops is assumed. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_exchangePerturbation_eq
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hh : ∀ q ≠ inf, Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H q t (u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (h q)))
    (hhinf : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H inf t (u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 (h inf))) :
    ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z) =
      ENNReal.ofReal ((∫ z in thricePuncturedSphereReal,
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * h q -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z)) := by
  set e : ℝ × ℝ → ℝ := ω.floerEnergyDensity
    (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u
  set T : ℝ → Set (ℝ × ℝ) := fun R ↦ Complex.equivRealProdCLM.symm ⁻¹' exchangeTruncation c R
  have hTS := preimage_exchangeTruncation_subset c
  have hTm := measurableSet_preimage_exchangeTruncation c
  have hR := ω.integrableOn_hamiltonianCurvature_exchangePerturbation hH hHs hc₀ hc₁
    hu.continuousOn
  -- The energies over the truncations increase to the energy over `S`.
  have hlim := tendsto_measure_iUnion_atTop
    (μ := volume.withDensity fun z ↦ ENNReal.ofReal (e z)) (s := T)
    fun R R' hRR' ↦ preimage_mono (exchangeTruncation_mono c hRR')
  rw [iUnion_preimage_exchangeTruncation,
    withDensity_apply _ isOpen_thricePuncturedSphereReal.measurableSet] at hlim
  refine tendsto_nhds_unique hlim ((ENNReal.continuous_ofReal.tendsto _).comp
    ((((tendsto_setIntegral_exchangeTruncation c hA).add (tendsto_exchangeBoundary hh hhinf)).sub
      (tendsto_setIntegral_exchangeTruncation c hR))) |>.congr' ?_)
  -- On `T R`, `R ≥ 2`, the energy density is integrable and the truncated identity applies.
  filter_upwards [eventually_ge_atTop 2] with R hR₂
  simp only [Function.comp_apply]
  rw [eq_comm, withDensity_apply _ (hTm R), ← ofReal_integral_eq_lintegral_ofReal
    (hω.integrableOn_floerEnergyDensity_exchangePerturbation_exchangeTruncation hH hHs hc₀ hc₁ hu
      R)
    (ae_restrict_of_forall_mem (hTm R) fun z hz ↦
      floerEnergyDensity_nonneg hω (hJ z (hTS R hz)) (hfloer z (hTS R hz))),
    hω.integral_floerEnergyDensity_exchangePerturbation_exchangeTruncation hH hHs hc₀ hc₁ hu
      (by linarith), smoothTransition.one_of_one_le (by linarith), one_mul]

/-- **The energy bound along the input-exchange family, for a manifold target, from the limits of
its end terms.** Under the hypotheses of
`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_exchangePerturbation_eq`, if
`|H_q| ≤ B_q`, then the energy of `u` over `S` is at most
`∫_S u^*ω + h₀ + h₁ - h_∞ + B₀ + B₁ + B_∞`, uniformly in `c ∈ [0, 1]`. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_exchangePerturbation_le
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hh : ∀ q ≠ inf, Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H q t (u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (h q)))
    (hhinf : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H inf t (u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 (h inf))) :
    ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤
      ENNReal.ofReal ((∫ z in thricePuncturedSphereReal,
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * h q + ∑ q, B q) := by
  rw [hω.lintegral_floerEnergyDensity_exchangePerturbation_eq hH hHs hc₀ hc₁ hu hJ hfloer hA hh
    hhinf]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [neg_abs_le (∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)), abs_setIntegral_hamiltonianCurvature_exchangePerturbation_le ω hH hHs hB hc₀ hc₁ u
      thricePuncturedSphereReal]

/-- **Finite energy along the input-exchange family, for a manifold target.** Under the
hypotheses of `SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_exchangePerturbation_eq`,
the Floer energy density of `u` is integrable over `S`. So the energy identity
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_exchangePerturbation` in terms of the
asymptotic loops applies to `u` without an integrability hypothesis on its energy density. -/
theorem IsNondegenerate.integrableOn_floerEnergyDensity_exchangePerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hh : ∀ q ≠ inf, Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H q t (u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (h q)))
    (hhinf : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H inf t (u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 (h inf))) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal := by
  -- The truncations of integer size also exhaust `S`.
  have hU : ⋃ n : ℕ, Complex.equivRealProdCLM.symm ⁻¹' exchangeTruncation c n =
      thricePuncturedSphereReal := by
    rw [← iUnion_preimage_exchangeTruncation c]
    exact Monotone.iUnion_comp_tendsto_atTop
      (fun _ _ h ↦ preimage_mono (exchangeTruncation_mono c h)) tendsto_natCast_atTop_atTop
  have hmeas : AEStronglyMeasurable (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      (volume.restrict thricePuncturedSphereReal) := by
    rw [← hU, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (hω.integrableOn_floerEnergyDensity_exchangePerturbation_exchangeTruncation hH hHs
      hc₀ hc₁ hu n).aestronglyMeasurable
  refine ⟨hmeas, (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem
    isOpen_thricePuncturedSphereReal.measurableSet fun z hz ↦
      floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz))).2 ?_⟩
  rw [hω.lintegral_floerEnergyDensity_exchangePerturbation_eq hH hHs hc₀ hc₁ hu hJ hfloer hA hh
    hhinf]
  exact ENNReal.ofReal_lt_top

/-- **Finite energy along the input-exchange family from converging end loops, for a manifold
target.** Let `u` be `C¹` on `S` and solve the Floer equation `(du - X_{K_c})^{0,1} = 0` on `S`
for the member `c ∈ [0, 1]` of the family, for almost complex structures tamed by the two-form,
with `|H_q| ≤ B_q`. If its symplectic area density is integrable over `S` and its loops along the
circles of the input ends and of the recentred output end converge pointwise, then its Floer energy
density is integrable over `S`. The Hamiltonian terms along the circles then converge, which is the
hypothesis of `SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_exchangePerturbation`.
-/
theorem IsNondegenerate.integrableOn_floerEnergyDensity_exchangePerturbation_of_tendsto_endLoop
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {x : Puncture → ℝ → M}
    (hx : ∀ q ≠ inf, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (hxinf : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (x inf t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal := by
  -- The Hamiltonian terms along the end circles of `u ∘ Φ_c` converge, and they are eventually
  -- those of `u` along the circles of the input ends and of the recentred output end.
  have hh (q : Puncture) := tendsto_intervalIntegral_endChart (hHs q).continuous (hB q)
    (contMDiffOn_comp_exchangeMap (abs_le.2 ⟨by linarith, hc₁⟩) hu).continuousOn
    (tendsto_comp_exchangeMap_endChart hx hxinf q)
  refine hω.integrableOn_floerEnergyDensity_exchangePerturbation hH hHs hc₀ hc₁ hu hJ hfloer hA
    (h := fun q ↦ ∫ t in (0 : ℝ)..1, H q t (x q t)) (fun q hq ↦ (hh q).congr' ?_)
    ((hh inf).congr' ?_)
  · exact (eventually_exchangeMap_endChart c hq).mono fun R hR ↦ by simp only [comp_apply, hR]
  · exact (eventually_exchangeMap_endChart_inf c).mono fun R hR ↦ by simp only [comp_apply, hR]

/-- **The topological energy along the input-exchange family is bounded below, for a manifold
target, from the limits of its end terms.** Let `u` be `C¹` on `S` and solve the Floer equation
`(du - X_{K_c})^{0,1} = 0` on `S` for the member `c ∈ [0, 1]` of the family, for almost complex
structures `J z` on the tangent spaces `T_{u(z)} M` tamed by the two-form, with `|H_q| ≤ B_q`.
If its symplectic area density is integrable over `S` and the Hamiltonian terms along the circles
of the input ends and of the recentred output end converge to `h_q`, then

`-(B₀ + B₁ + B_∞) ≤ ∫_S u^*ω + h₀ + h₁ - h_∞`,

uniformly in `c`. Neither the integrability of the energy density nor the convergence of the end
loops is assumed. -/
theorem IsNondegenerate.neg_sum_le_integral_add_sum_of_tendsto_exchangePerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hh : ∀ q ≠ inf, Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H q t (u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (h q)))
    (hhinf : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H inf t (u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 (h inf))) :
    -∑ q, B q ≤
      (∫ z in thricePuncturedSphereReal,
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * h q := by
  have hTS := preimage_exchangeTruncation_subset c
  refine ge_of_tendsto ((tendsto_setIntegral_exchangeTruncation c hA).add
    (tendsto_exchangeBoundary hh hhinf)) ?_
  filter_upwards [eventually_ge_atTop 2] with R hR
  exact hω.neg_sum_le_integral_add_of_exchangePerturbation_exchangeTruncation hH hHs hB hc₀ hc₁ hu
    hR (fun z hz ↦ hJ z (hTS R hz)) (fun z hz ↦ hfloer z (hTS R hz))

end SmoothTwoForm

end TauCeti
