/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.Curvature.Energy
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Curvature control for core perturbations of PSS planes

The perturbation `K = TauCeti.Floer.PSSPlane.perturbation H` of a PSS plane, `β(ε s - 1) H(t) dt`
in the end coordinates `(s, t)` of the plane, vanishes on the closed pole disc
`‖w‖ ≤ exp (2π)`, where `ε s ≤ 1` (`TauCeti.Floer.PSSPlane.perturbation_eq_zero_of_norm_le`). The
moduli spaces of PSS planes are made regular by adding Hamiltonian one-forms
`δ = δ_s ds + δ_t dt` supported in that disc: such variations, supported over any open set of the
plane, detect the cokernel of the linearized operator of a plane
(`TauCeti.Geometry.Symplectic.Floer.Plane.Transversality`). Such a
core perturbation leaves the datum `H(t) dt` on the end untouched, and since the two one-forms
have disjoint supports, the curvature of `K + δ` is the sum of their curvatures, with no mixed
Poisson-bracket term (`TauCeti.SmoothTwoForm.hamiltonianCurvature_add_of_eq_zero_on`).

This file bounds the integrated curvature of `K + δ`, which is the term by which the energy of a
perturbed plane differs from its topological energy.

* For a single perturbation supported in a closed set `D` inside an open set `U` of the pole disc,
  and `|H| ≤ B`, the integral of `|R_{K + δ}(u)|` along every map `u` is at most `B` plus the
  integral of `|R_δ(u)|`
  (`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_add_le`).
* For a jointly `C¹` family `δ_q`, `q` in a compact parameter set, supported in a common compact
  set `D` of the pole disc, there is one constant `C ≥ 0` such that the integral of
  `|R_{K + δ_q}(u)|` is at most `B + C` for every member and every map `u` sending `D` into a
  given compact target window
  (`IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_add_le`, in
  the namespace `TauCeti.SmoothTwoForm`). On a compact target the window is the whole target, so
  the bound holds along every map.

For a solution of the Floer equation for `K + δ` with integrable area density, these terms also
bound the energy over the discs of the plane, so that the energy density is integrable
(`IsNondegenerate.integrable_floerEnergyDensity_pssPlanePerturbation_add_of_floer`, in the namespace
`TauCeti.SmoothTwoForm`).

The curvature bounds are the pair-of-pants statements of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore` for the planes of the
Piunikhin–Salamon–Schwarz maps.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  perturbed planes of the PSS maps and their transversality.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, for
  localized Hamiltonian variations and curvature in the inhomogeneous equation.
-/

public section

open Filter Function MeasureTheory Set Real
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer Floer.PSSPlane

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {p : PSSPlane} {H : ℝ → M → ℝ} {B : ℝ}

/-- **Adding a core perturbation to a PSS plane adds its curvature allowance.** Let `K` be the
perturbation of a PSS plane given by a period-one `C¹` Hamiltonian `H` with `|H| ≤ B`, and let
`δ = δ_s ds + δ_t dt` vanish off a closed set `D` contained in an open set `U` of the pole disc
`‖w‖ ≤ exp (2π)`, where `K` vanishes. Then along every map `u` the integral of `|R_{K + δ}(u)|` is
at most `B` plus the integral of `|R_δ(u)|`. -/
theorem lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_add_le (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    (hB : ∀ t x, |H t x| ≤ B) {δs δt : ℝ × ℝ → M → ℝ} {D U : Set (ℝ × ℝ)} (hD : IsClosed D)
    (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π))
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x)
        z (u z)‖ₑ ≤
      ENNReal.ofReal B + ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ := by
  rw [ω.lintegral_enorm_hamiltonianCurvature_add_of_eq_zero_on hD hU hDU
    (fun _ hz ↦ perturbation_eq_zero_of_forall_norm_le hcore 1 hz)
    (fun _ hz ↦ perturbation_eq_zero_of_forall_norm_le hcore Complex.I hz) hs ht u]
  exact add_le_add_left
    (ω.lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_le hH hHs hB u) _

/-- **Floer PSS planes of integrable area have integrable energy.** Let `K` be the perturbation of
a PSS plane given by a period-one `C¹` Hamiltonian `H` with `|H| ≤ B`, and `δ` a `C¹` perturbation
vanishing off a compact set `D` contained in an open set `U` of the pole disc. If `u` solves the
Floer equation `(du - X_{K + δ})^{0,1} = 0` for tamed structures and its area density is integrable,
then so is its energy density. Over a disc `D_R` containing `D`, the energy for `K + δ` is the
energy for `K` minus the integrated curvature of `δ`
(`IsNondegenerate.setIntegral_floerEnergyDensity_add_of_eq_zero_on`), and the energy for `K` is the
area, plus a boundary term of `H` bounded by `B`, minus the integrated curvature of `K`, which
is integrable (`IsNondegenerate.integral_floerEnergyDensity_pssPlanePerturbation_closedBall`). -/
theorem IsNondegenerate.integrable_floerEnergyDensity_pssPlanePerturbation_add_of_floer
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) (hB : ∀ t x, |H t x| ≤ B)
    {δs δt : ℝ × ℝ → M → ℝ} (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) {D U : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π))
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0)
    {u : ℝ × ℝ → M} {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z, (hω.symplecticFormAt (u z)).Tames (J z)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hfloer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x)
        u z).toLinearMap)
    (hA : Integrable fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) :
    Integrable (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) u) := by
  -- The perturbation `K` vanishes on `U`, and its curvature is integrable.
  have hK (w : ℂ) (z : ℝ × ℝ) (hz : z ∈ U) :=
    perturbation_eq_zero_of_forall_norm_le (p := p) (H := H) hcore w hz
  have hRK := ω.integrable_hamiltonianCurvature_pssPlanePerturbation (p := p) hH hHs hu.continuous
  -- The energy density for `K`, hence for `K + δ`, is integrable over every disc `D_R`.
  have hEK (R : ℝ) := hω.integrableOn_floerEnergyDensity isOpen_univ hu.contMDiffOn
    (contMDiff_uncurry_perturbation (p := p) hH hHs 1).contMDiffOn
    (contMDiff_uncurry_perturbation (p := p) hH hHs Complex.I).contMDiffOn
    (Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall (0 : ℂ) (Real.exp (2 * π * R)))) (subset_univ _) hRK.integrableOn
  have hE (R : ℝ) := (hω.integrableOn_floerEnergyDensity_add_iff_of_eq_zero_on hδs hδt hD hU hDU
    (hK 1) (hK Complex.I) hs ht hu.contMDiffOn _).2 (hEK R)
  -- The energy over the discs `D_R` is bounded, and the discs exhaust the plane.
  refine (aecover_preimage_closedBall (μ := volume) (x₀ := (0 : ℂ))
    (r := fun R ↦ Real.exp (2 * π * R)) Complex.equivRealProdCLM.symm.continuous
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.two_pi_pos))
    ).integrable_of_integral_bounded_of_nonneg_ae
    ((∫ z, |ω.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]|) +
      B + (∫ z, |ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)|) +
      |∫ z, ω.hamiltonianCurvature δs δt z (u z)|) hE
    (.of_forall fun z ↦ floerEnergyDensity_nonneg hω (hJ z) (hfloer z)) ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  -- The disc `D_R` contains `D`, so the energy for `K + δ` is the one for `K` minus `∫ R_δ`.
  have hDS : D ⊆ Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)) :=
    fun z hz ↦ mem_closedBall_zero_iff.2 ((hcore z (hDU hz)).trans
      (Real.exp_le_exp.2 (le_mul_of_one_le_right Real.two_pi_pos.le hR)))
  have h₁ := hω.setIntegral_floerEnergyDensity_add_of_eq_zero_on hδs hδt hD hU hDU (hK 1)
    (hK Complex.I) hs ht hu.contMDiffOn hDS (hEK R)
  have hK := hω.integral_floerEnergyDensity_pssPlanePerturbation_closedBall (p := p) hH hHs hu hR
  simp only [eval₂_mfderiv_stdComplexLine ω] at hK
  have habs {f : ℝ × ℝ → ℝ} (hf : Integrable f) :
      |∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)), f z| ≤
        ∫ z, |f z| :=
    abs_integral_le_integral_abs.trans
      (setIntegral_le_integral hf.abs (.of_forall fun _ ↦ abs_nonneg _))
  -- The boundary term is at most `B`.
  have h₄ (g : ℝ → M) : p.endSign * smoothTransition (R - 1) * (∫ t in 0..1, H t (g t)) ≤ B := by
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := B)
      (f := fun t ↦ H t (g t)) fun t _ ↦ hB t _
    rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hI
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_endSign, one_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans hI
  linarith [(abs_le.1 (habs hA)).2, (abs_le.1 (habs hRK)).1,
    neg_abs_le (∫ z, ω.hamiltonianCurvature δs δt z (u z)),
    h₄ fun t ↦ u (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))]

variable [FiniteDimensional ℝ E]
  {E' G' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace G']
  {J : ModelWithCorners ℝ E' G'} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold J 1 N]

/-- **Core perturbations of a PSS plane have a uniform curvature allowance.** Let `ω` be a
nondegenerate two-form on a finite-dimensional manifold `M`, `K` the perturbation of a PSS plane
given by a period-one `C¹` Hamiltonian `H` with `|H| ≤ B`, and `δ_q`, `q ∈ A`, a jointly `C¹`
family of perturbations over a compact parameter set `A`, vanishing off a common compact set `D`
contained in an open set `U` of the pole disc `‖w‖ ≤ exp (2π)`. Then there is a constant `C ≥ 0`
such that for every `q ∈ A` and every map `u` sending `D` into the compact set `Q`, the integral of
`|R_{K + δ_q}(u)|` over the plane is at most `B + C`. -/
theorem IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_add_le
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) (hB : ∀ t x, |H t x| ≤ B)
    {δs δt : N → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦ δs r.1.1 r.1.2 r.2))
    (hδt : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦ δt r.1.1 r.1.2 r.2))
    {A : Set N} {D U : Set (ℝ × ℝ)} {Q : Set M} (hA : IsCompact A) (hD : IsCompact D)
    (hQ : IsCompact Q) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π))
    (hs : ∀ q ∈ A, ∀ z ∉ D, δs q z = 0) (ht : ∀ q ∈ A, ∀ z ∉ D, δt q z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ A, ∀ u : ℝ × ℝ → M, (∀ z ∈ D, u z ∈ Q) →
      ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs q z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt q z x)
        z (u z)‖ₑ ≤ ENNReal.ofReal (B + C) := by
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact hδs hδt hA hD hQ hs ht
  refine ⟨C, hC, fun q hq u hu ↦ ?_⟩
  rw [ENNReal.ofReal_add ((abs_nonneg _).trans (hB 0 (u 0))) hC]
  exact (ω.lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_add_le hH hHs hB
    hD.isClosed hU hDU hcore (hs q hq) (ht q hq) u).trans (add_le_add le_rfl (hbound q hq u hu))

end TauCeti.SmoothTwoForm
