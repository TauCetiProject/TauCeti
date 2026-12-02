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
the family under the extra hypothesis that the energy density is integrable. This file removes that
hypothesis: the energy density of `u` is integrable over `S`
(`SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_cappedExchangePerturbation`), and

`E(u) = ∫_S u^*ω + h_1 - h_∞ - ∫_S R_{K_c}(u)`

(`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_cappedExchangePerturbation_eq`). No
bound on the Hamiltonians is needed. When `|H_q| ≤ B_q`, the integral of the absolute value of the
curvature is at most `B_0 + (B_0 + B_1 + B_∞)`
(`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_cappedExchangePerturbation_le`), so

`E(u) ≤ ∫_S u^*ω + h_1 - h_∞ + (B_0 + (B_0 + B_1 + B_∞))`,

uniformly in `c ∈ [0, 1]` and in the neck length
(`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_cappedExchangePerturbation_le`). This
is the energy bound with which Gromov–Floer compactness applies to the solutions of the whole
family, which therefore need not be assumed of finite energy. In the other direction, since the
energy is nonnegative,

`-(B_0 + (B_0 + B_1 + B_∞)) ≤ ∫_S u^*ω + h_1 - h_∞`

(in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.neg_add_sum_le_integral_add_sub_of_tendsto_cappedExchangePerturbation`).
Once the area is expressed through the actions of capped orbits and the class of the solution,
this is the lower bound on the valuation of the output monomials of the left unit homotopy on a
closed symplectic manifold.

The proof reduces to the start `c = 0` of the family, as in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.LeftCapping`. The diffeomorphism `Φ_c`
(`TauCeti.Floer.exchangeMap`) maps `S` onto itself and pulls `K_c` back to `K_0`
(`TauCeti.Floer.perturbationPullback_exchangeMap_cappedExchangePerturbation`), and it is the
identity on the circles of the input end at `1` and the translation by `c` on the circles of the
output end far out, so the map `v = u ∘ Φ_c` has the end terms `h_1` and `h_∞` along the ends of
`S` at `1` and `∞`. The datum `K_0` is `H_1(t) dt` and `H_∞(t) dt` far out on those ends, and it
vanishes beyond the height `L` of the end at `0`
(`TauCeti.Floer.cappedExchangePerturbation_zero_eq_smul_endAngularForm`). The energy density of `v`
is that of `u` at `Φ_c`, times the nonnegative Jacobian of `Φ_c`
(`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_exchangeMap`), so it is nonnegative on `S`, and
the curvature of `K_0` along `v` is integrable
(`SmoothTwoForm.IsNondegenerate.integrable_hamiltonianCurvature_cappedExchangePerturbation`). So
the energy identity for a nonnegative energy density of data cylindrical on the ends, with the
Hamiltonian `0` on the end at `0`, shows that the energy density of `v` is integrable
(`SmoothTwoForm.IsNondegenerate.integrable_floerEnergyDensity_of_eq_smul_endAngularForm`) and
computes its integral
(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_of_eq_smul_endAngularForm`).
Change of variables along `Φ_c` carries both statements back to `u`.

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

namespace Floer

variable {M : Type*} {H : Puncture → ℝ → M → ℝ} {c : ℝ} {u : ℝ × ℝ → M} {h₁ hinf : ℝ}

/-- Along the ends of `S`, the Hamiltonian terms of `u ∘ Φ_c` for the end Hamiltonians of the
capping datum at `0`, with `H_0` replaced by `0`, converge to `0`, `h_1` and `h_∞` when those of
`u` along the input end at `1` and the recentred output end converge to `h_1` and `h_∞`. -/
private theorem tendsto_endLoop_update_comp_exchangeMap
    (hh₁ : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H one t (u (Complex.equivRealProdCLM
      (one.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 h₁))
    (hhinf : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, H inf t (u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) atTop (𝓝 hinf))
    (q : Puncture) :
    Tendsto (fun σ ↦ ∫ t in (0 : ℝ)..1,
      update H zero 0 q t ((u ∘ exchangeMap c) (endChart q (q.endSign * σ, t))))
      atTop (𝓝 (Puncture.rec 0 h₁ hinf q)) := by
  cases q with
  | zero => simp
  | one =>
    refine hh₁.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hz : endChart one (one.endSign * R, t) =
        Complex.equivRealProdCLM (one.cylindricalEndLift (↑R + ↑t * Complex.I)) := by
      rw [endChart_apply, endSign_one, one_mul, Complex.equivRealProdCLM_symm_apply]
    simp only [comp_apply, hz, exchangeMap_cylindricalEndLift c (by decide : one ≠ inf) hR t,
      update_of_ne (by decide : one ≠ zero)]
  | inf =>
    refine hhinf.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hz : endChart inf (inf.endSign * R, t) =
        Complex.equivRealProdCLM (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)) := by
      rw [endChart_apply, endSign_inf, neg_one_mul, Complex.equivRealProdCLM_symm_apply]
    simp only [comp_apply, hz, exchangeMap_cylindricalEndLift_inf c hR t,
      update_of_ne (by decide : inf ≠ zero)]

end Floer

namespace SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M]
  [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {L c : ℝ}
  {u : ℝ × ℝ → M} {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))} {h₁ hinf : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The energy density of `u ∘ Φ_c` for the capping datum at `0` is nonnegative on `S`: it is the
energy density of `u` for the member `c` at `Φ_c`, times the nonnegative Jacobian of `Φ_c`. -/
private theorem IsNondegenerate.floerEnergyDensity_comp_exchangeMap_nonneg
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
            Complex.I) u z).toLinearMap) :
    ∀ w ∈ thricePuncturedSphereReal, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x Complex.I)
      (u ∘ exchangeMap c) w := fun w hw ↦ by
  have hw' := (exchangeMap_mem_thricePuncturedSphereReal_iff hc₀ hc₁ w).2 hw
  rw [ω.floerEnergyDensity_comp_exchangeMap
    (contMDiffAt_cappedExchangePerturbation_apply hH hHs hL c)
    (perturbationPullback_exchangeMap_cappedExchangePerturbation (by linarith) hc₀ hc₁) hc₀ hc₁ hu
    hw]
  exact mul_nonneg (det_fderiv_exchangeMap_nonneg (abs_le.2 ⟨by linarith, hc₁⟩) w)
    (floerEnergyDensity_nonneg hω (hJ _ hw') (hfloer _ hw'))

/-- The start `c = 0` of the family along `u ∘ Φ_c`: the energy density of `u ∘ Φ_c` for the
capping datum at `0` is integrable, and its integral over `S` is the symplectic area plus
`h_1 - h_∞` minus the integrated curvature. -/
private theorem IsNondegenerate.integrable_and_integral_floerEnergyDensity_comp_exchangeMap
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
    Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x Complex.I)
      (u ∘ exchangeMap c)) ∧
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) (u ∘ exchangeMap c) z =
      (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω ((u ∘ exchangeMap c) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z stdComplexLineImag) : ℝ)) +
        h₁ - hinf -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
            Complex.I) z ((u ∘ exchangeMap c) z) := by
  have hS : volume.restrict thricePuncturedSphereReal = volume :=
    Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal
  have hs := isOpen_thricePuncturedSphereReal.measurableSet
  -- The member `0` of the family is `C¹` on `S × M`.
  have hK₀ (w : ThricePuncturedSphere) (x : M) :
      ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
        (fun p : ℂ × M ↦ cappedExchangePerturbation H L 0 p.1 p.2) ((w : ℂ), x) :=
    (contMDiffAt_cappedExchangePerturbation hH hHs hL 0 w.property.2 x).comp
      (f := fun p : ℂ × M ↦ ((0 : ℝ), p)) _ (contMDiffAt_const.prodMk contMDiffAt_id)
  have hv := contMDiffOn_comp_exchangeMap hc₀ hc₁ hu
  have he := hω.floerEnergyDensity_comp_exchangeMap_nonneg hH hHs hL hc₀ hc₁ hu hJ hfloer
  -- Its area density is integrable, by change of variables along `Φ_c`.
  have hAv := integrableOn_of_integrableOn_image_exchangeMap hc₀ hc₁ hs
    ((image_exchangeMap_thricePuncturedSphereReal hc₀ hc₁).symm ▸ hA)
    fun w hw ↦ ω.eval₂_mfderiv_comp_stdComplexLine
      ((contDiff_exchangeMap c).differentiable two_ne_zero w)
      (mdifferentiableAt_exchangeMap hc₀ hc₁ hu hw)
  rw [IntegrableOn, hS] at hAv
  have hR := hω.integrable_hamiltonianCurvature_cappedExchangePerturbation hH hHs hL le_rfl
    zero_le_one hv.continuousOn
  -- The datum `K_0` is cylindrical on all three ends, with the Hamiltonian `0` on the end at `0`.
  have hKH (q : Puncture) (w : ℂ) (x : M) (hw : L ≤ q.endSign * (q.endCoord w).re) :=
    cappedExchangePerturbation_zero_eq_smul_endAngularForm (H := H) (by linarith) q w x hw
  have hH' : ∀ q, Periodic (update H zero 0 q) 1 :=
    forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH zero
  have hh := tendsto_endLoop_update_comp_exchangeMap (c := c) hh₁ hhinf
  have hE := hω.integrable_floerEnergyDensity_of_eq_smul_endAngularForm hK₀ hKH hH' hv he hAv hR hh
  refine ⟨hE, ?_⟩
  have h := hω.integral_floerEnergyDensity_of_eq_smul_endAngularForm hK₀ hKH hH' hv hE hAv hR hh
  simp only [hS, Puncture.sum_univ, endSign_zero, endSign_one, endSign_inf] at h ⊢
  rw [h]
  ring

/-- **Finite energy along the input-exchange family capped at `0`, for a manifold target.** Let
`K_c` be the member `c ∈ [0, 1]` of the family capped at `0` along a neck of length `L > 4`, for
period-one `C¹` Hamiltonians `H_q` on a finite-dimensional manifold with a nondegenerate two-form,
and let `u` be a map which is `C¹` on `S` and solves the Floer equation `(du - X_{K_c})^{0,1} = 0`
on `S` for almost complex structures `J z` on the tangent spaces `T_{u(z)} M` tamed by the
two-form. Suppose that its symplectic area density is integrable over `S`, and that the
Hamiltonian terms `∫₀¹ H_1(t, u(φ_1(R + i t))) dt` along the circles of the input end at `1` and
`∫₀¹ H_∞(t, u(c + φ_∞(-R + i t))) dt` along the circles of the recentred output end converge as
`R → ∞`. Then the Floer energy density of `u` is integrable over `S`. -/
theorem IsNondegenerate.integrableOn_floerEnergyDensity_cappedExchangePerturbation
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
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) thricePuncturedSphereReal := by
  have hKc := contMDiffAt_cappedExchangePerturbation_apply hH hHs hL c
  rw [← image_exchangeMap_thricePuncturedSphereReal hc₀ hc₁,
    integrableOn_image_exchangeMap_iff hc₀ hc₁ isOpen_thricePuncturedSphereReal.measurableSet
      fun w hw ↦ ω.floerEnergyDensity_comp_exchangeMap hKc
        (perturbationPullback_exchangeMap_cappedExchangePerturbation (by linarith) hc₀ hc₁)
        hc₀ hc₁ hu hw]
  exact (hω.integrable_and_integral_floerEnergyDensity_comp_exchangeMap hH hHs hL hc₀ hc₁ hu hJ
    hfloer hA hh₁ hhinf).1.integrableOn

/-- The energy identity of the member `c` along `u`, as a Bochner integral, from the limits of
its end terms. -/
private theorem IsNondegenerate.integral_floerEnergyDensity_cappedExchangePerturbation_of_tendsto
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
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z =
      (∫ z in thricePuncturedSphereReal,
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        h₁ - hinf -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z) := by
  have hs := isOpen_thricePuncturedSphereReal.measurableSet
  have hKc := contMDiffAt_cappedExchangePerturbation_apply hH hHs hL c
  have hp := perturbationPullback_exchangeMap_cappedExchangePerturbation (H := H) (L := L)
    (by linarith) hc₀ hc₁
  -- Transport everything along `Φ_c`, which maps `S` onto itself, to the map `u ∘ Φ_c` and the
  -- capping datum at `0`.
  rw [← image_exchangeMap_thricePuncturedSphereReal hc₀ hc₁,
    ω.integral_floerEnergyDensity_image_exchangeMap hKc hp hc₀ hc₁ hu hs subset_rfl,
    integral_area_image_exchangeMap ω hc₀ hc₁ hu hs subset_rfl,
    ω.integral_hamiltonianCurvature_image_exchangeMap hKc hp hc₀ hc₁ u hs subset_rfl]
  exact (hω.integrable_and_integral_floerEnergyDensity_comp_exchangeMap hH hHs hL hc₀ hc₁ hu hJ
    hfloer hA hh₁ hhinf).2

/-- **The energy along the input-exchange family capped at `0`, for a manifold target, from the
limits of its end terms.** Under the hypotheses of
`SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_cappedExchangePerturbation`, with
the Hamiltonian terms along the circles of the input end at `1` and of the recentred output end
converging to `h_1` and `h_∞`, the energy of `u` over `S` is

`E(u) = ∫_S u^*ω + h_1 - h_∞ - ∫_S R_{K_c}(u)`.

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
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        h₁ - hinf -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hω.integrableOn_floerEnergyDensity_cappedExchangePerturbation hH hHs hL hc₀ hc₁ hu hJ hfloer
      hA hh₁ hhinf)
    (ae_restrict_of_forall_mem isOpen_thricePuncturedSphereReal.measurableSet fun z hz ↦
      floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)),
    hω.integral_floerEnergyDensity_cappedExchangePerturbation_of_tendsto hH hHs hL hc₀ hc₁ hu hJ
      hfloer hA hh₁ hhinf]

/-- **The energy bound along the input-exchange family capped at `0`, for a manifold target, from
the limits of its end terms.** Under the hypotheses of
`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_cappedExchangePerturbation_eq`, if
`|H_q| ≤ B_q`, then the energy of `u` over `S` is at most
`∫_S u^*ω + h_1 - h_∞ + (B_0 + (B_0 + B_1 + B_∞))`, uniformly in `c ∈ [0, 1]` and in the neck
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
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        h₁ - hinf + (B zero + ∑ q, B q)) := by
  rw [hω.lintegral_floerEnergyDensity_cappedExchangePerturbation_eq hH hHs hL hc₀ hc₁ hu hJ hfloer
    hA hh₁ hhinf]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1
    (ω.abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_le hH hHs hB hL hc₀ hc₁
      u)).1])

/-- **The topological energy along the input-exchange family capped at `0` is bounded below, for a
manifold target, from the limits of its end terms.** Under the hypotheses of
`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_cappedExchangePerturbation_eq`, if
`|H_q| ≤ B_q`, then

`-(B_0 + (B_0 + B_1 + B_∞)) ≤ ∫_S u^*ω + h_1 - h_∞`,

uniformly in `c ∈ [0, 1]` and in the neck length `L`. Neither the integrability of the energy
density nor the convergence of the end loops is assumed. -/
theorem IsNondegenerate.neg_add_sum_le_integral_add_sub_of_tendsto_cappedExchangePerturbation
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
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        h₁ - hinf := by
  have hpos := setIntegral_nonneg (μ := volume) isOpen_thricePuncturedSphereReal.measurableSet
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  rw [hω.integral_floerEnergyDensity_cappedExchangePerturbation_of_tendsto hH hHs hL hc₀ hc₁ hu hJ
    hfloer hA hh₁ hhinf] at hpos
  linarith [(abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_le hH hHs
    hB hL hc₀ hc₁ u)).1]

end SmoothTwoForm

end TauCeti
