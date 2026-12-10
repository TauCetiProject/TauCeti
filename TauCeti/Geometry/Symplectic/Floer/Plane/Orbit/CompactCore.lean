/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.CompactCore
public import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.CapClass
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral

/-!
# The energy of PSS planes with core perturbations at cap classes, uniformly over families

The moduli spaces of the planes of the Piunikhin–Salamon–Schwarz maps are made regular by adding
to the perturbation `K = TauCeti.Floer.PSSPlane.perturbation H` of a plane Hamiltonian one-forms
`δ = δ_s ds + δ_t dt` supported in the pole disc `‖w‖ ≤ exp (2π)`, where `K` vanishes: finitely
many such variations, supported over any open set of the plane, span the target of the linearized
operator of a plane together with its range
(`TauCeti.Geometry.Symplectic.Floer.Plane.Transversality`). The PSS maps and the unit of the
pair-of-pants product count the solutions `v` of `(dv - X_{K + δ})^{0,1} = 0` class by class, with
the class `κ -ᵥ u` of `v` relative to a cap class `κ` of its asymptotic loop `γ`, where `u` is the
cap class of the plane (`TauCeti.Floer.PSSPlane.capClass`). Their coefficients are supported by a
bound on the areas of these classes, and the compactness of their moduli spaces below an area
level rests on an energy cutoff. Both have to hold uniformly over the finite-dimensional family of
perturbations used for transversality.

This file proves both, for smooth maps into a compact manifold whose end loops converge in `C¹`
through a chart, as in `TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.CapClass`.

* **The energy identity at cap classes.** For a single `C¹` perturbation `δ` supported in a
  compact set `D` of the pole disc, and every cap class `κ` of `γ`,

  `∫ E_{K + δ}(v) = ε (A_H(γ, κ) + ω(κ -ᵥ u)) - ∫ R_{K + δ}(v)`

  (`integral_floerEnergyDensity_pssPlanePerturbation_add_eq_endSign_mul_action_add_area`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), where `ε` is the sign of the end of the plane
  and `A_H` the capped action `TauCeti.Floer.SphericalCapClass.action`: the topological energy
  does not see `δ`. Indeed `K + δ` and `K` agree off `D`, so by Stokes' theorem the energy plus the
  integrated curvature over the plane is the same for both
  (`IsNondegenerate.integral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn`), and the
  identity for `K` is
  `integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area`.
* **The energy cutoff and the action bound, uniformly over a family.** For a jointly `C¹` family
  `δ_q`, `q` in a compact parameter set, supported in a common compact set of the pole disc, and
  `|H| ≤ B`, there is a constant `C ≥ 0` such that for every member, every such map `v` and every
  cap class `κ`, the energy of `v` is at most `ε (A_H(γ, κ) + ω(κ -ᵥ u)) + B + C`
  (`exists_integral_le_endSign_mul_action_add_area_add_of_pssPlanePerturbation_add`),
  and, if `v` solves the Floer equation for tamed almost complex structures,
  `-(B + C) ≤ ε (A_H(γ, κ) + ω(κ -ᵥ u))`
  (`exists_neg_add_le_endSign_mul_action_add_area_of_pssPlanePerturbation_add`). The constant comes
  from the curvature allowance of the family
  (`IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_add_le`, in
  the namespace `TauCeti.SmoothTwoForm`), which on a compact target holds along every map.

These are the plane counterparts of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CompactCore.CapClass`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  perturbed planes of the PSS maps, their classes and their energy.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on
  Hamiltonian perturbations, their curvature and the energy identity.
-/

public section

open Set Real Function MeasureTheory Filter CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

-- `ω` names the symplectic form here and `a` the area homomorphism, so the `ContDiff` scope, whose
-- notation includes `ω`, is not opened, and smoothness `∞` is written out.
variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M]
  [T2Space M] {ω : SmoothTwoForm I M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {p : PSSPlane} {H : ℝ → M → ℝ} {B : ℝ} {D U : Set (ℝ × ℝ)}

/-- **The energy identity of a PSS plane with a core perturbation at cap classes.** Let `ω` be a
closed nondegenerate two-form on a compact manifold `M`, `a` a homomorphism on `H₂(M; ℤ)` that
agrees with the integral of `ω` on the Hurewicz classes of spheres, `H` a period-one `C¹`
Hamiltonian, `K` the perturbation of the PSS plane `p` given by `H`, and `δ = δ_s ds + δ_t dt` a
`C¹` perturbation vanishing off a compact set `D` contained in an open set `U` of the pole disc
`‖w‖ ≤ exp (2π)`. Let `v` be a smooth map of the plane whose end loops converge to the loop `γ`, as
in `TauCeti.Floer.PSSPlane.area_capClass_eq_neg_endSign_mul_integral`, and whose Floer energy
density for `K + δ` and symplectic area density are integrable. Then for every cap class `κ` of `γ`

`∫ E_{K + δ}(v) = ε (A_H(γ, κ) + a(κ -ᵥ u)) - ∫ R_{K + δ}(v)`,

where `ε` is the sign of the end of `p`, `A_H(γ, κ)` is the capped action
`TauCeti.Floer.SphericalCapClass.action` and `u` is the cap class of the plane
(`TauCeti.Floer.PSSPlane.capClass`). -/
theorem integral_floerEnergyDensity_pssPlanePerturbation_add_eq_endSign_mul_action_add_area
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {δs δt : ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt))
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π))
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {y : M} {γ : Path y y} {v : ℝ × ℝ → M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, p.endLoopMap v (s, t) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (p.endLoopMap v (s, t)) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ p.endLoopMap v) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h : ∃ u, IsSmoothBasedCap I γ u)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) v))
    (hA : Integrable fun z ↦
      ω.val (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)])
    (κ : SphericalCapClass a c γ) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x)
        v z =
      p.endSign * (SphericalCapClass.action hσ hdσ ha H h κ +
        PeriodGroup.area _ _ (κ -ᵥ p.capClass a c hv.continuous hγ)) -
      ∫ z, ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x)
        z (v z) := by
  have hv₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v := hv.of_le (by simp)
  -- The datum of the plane vanishes on `U`, where `K + δ` is `δ`.
  have hK0 (w : ℂ) {z : ℝ × ℝ} (hz : z ∈ U) :
      (fun x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x w) = 0 := by
    funext x
    simp [perturbation_eq_zero_of_norm_le (hcore z hz) x]
  have hKU (w : ℂ) {r : (ℝ × ℝ) × M} (hr : r ∈ U ×ˢ (univ : Set M)) :
      p.perturbation H (Complex.equivRealProdCLM.symm r.1) r.2 w = 0 :=
    congrFun (hK0 w hr.1) r.2
  have hRK : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (v z) :=
    ω.integrable_hamiltonianCurvature_pssPlanePerturbation hH hHs hv.continuous
  -- The curvature of `K + δ` is the sum of those of `K` and `δ`, so it is integrable.
  have hRK' : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) z (v z) :=
    (hRK.add (hω.integrable_hamiltonianCurvature_of_isCompact hδs hδt hD hs ht
      hv.continuous.continuousOn)).congr (Eventually.of_forall fun z ↦
        (ω.hamiltonianCurvature_add_of_eq_zero_on hD.isClosed hU hDU (fun _ hz ↦ hK0 1 hz)
          (fun _ hz ↦ hK0 Complex.I hz) hs ht z (v z)).symm)
  -- The energy density of `K` is that of `K + δ` off `D`, and the area density on `D`, so it is
  -- integrable.
  have hEK : Integrable (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v) := by
    rw [← integrableOn_univ, ← union_compl_self D]
    refine .union ((ω.integrableOn_eval₂_mfderiv isOpen_univ hv₁.contMDiffOn hD (subset_univ D)
      stdComplexLineReal stdComplexLineImag).congr_fun (fun z hz ↦
        (ω.floerEnergyDensity_of_eq_zero v (hK0 1 (hDU hz)) (hK0 Complex.I (hDU hz))).symm)
      hD.measurableSet) (hE.integrableOn.congr_fun (fun z hz ↦
        ω.floerEnergyDensity_congr_perturbation v (by funext x; simp [hs z hz])
          (by funext x; simp [ht z hz])) hD.measurableSet.compl)
  -- The two data agree off `D`, so the energy plus the integrated curvature is the same for both.
  linarith [hω.integral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn
    (Ks := (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1))
    (Kt := (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I))
    (Ks' := (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x))
    (Kt' := (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x))
    hU hv₁.contMDiffOn ((contMDiffOn_const (c := (0 : ℝ))).congr fun _ hr ↦ hKU 1 hr)
    ((contMDiffOn_const (c := (0 : ℝ))).congr fun _ hr ↦ hKU Complex.I hr)
    (hδs.contMDiffOn.congr fun r hr ↦ (congrArg (· + δs r.1 r.2) (hKU 1 hr)).trans (zero_add _))
    (hδt.contMDiffOn.congr fun r hr ↦
      (congrArg (· + δt r.1 r.2) (hKU Complex.I hr)).trans (zero_add _))
    hD hDU (fun z hz ↦ by funext x; simp [hs z hz]) (fun z hz ↦ by funext x; simp [ht z hz])
    hEK hRK hE hRK',
    hω.integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area hH hHs hv
      hγ hξ hξp hξΦ hsrc hconv ha h hEK hA κ]

variable {E' G' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace G']
  {IN : ModelWithCorners ℝ E' G'} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold IN 1 N]
  {δs δt : N → ℝ × ℝ → M → ℝ} {A : Set N}

omit [I.Boundaryless] [T2Space M] in
/-- The integrated curvature of a family of core-perturbed data of a PSS plane is bounded
uniformly over the family and over all maps into the compact target. -/
private theorem exists_abs_integral_hamiltonianCurvature_pssPlanePerturbation_add_le
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) (hB : ∀ t x, |H t x| ≤ B)
    (hδs : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦ δs r.1.1 r.1.2 r.2))
    (hδt : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦ δt r.1.1 r.1.2 r.2))
    (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π))
    (hs : ∀ q ∈ A, ∀ z ∉ D, δs q z = 0) (ht : ∀ q ∈ A, ∀ z ∉ D, δt q z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ A, ∀ v : ℝ × ℝ → M,
      |∫ z, ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs q z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt q z x)
        z (v z)| ≤ B + C := by
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_add_le (p := p) hH hHs hB
      hδs hδt hA hD isCompact_univ hU hDU hcore hs ht
  refine ⟨C, hC, fun q hq v ↦ ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg ((abs_nonneg _).trans (hB 0 (v 0))) hC),
    ← Real.eNorm_eq_ofReal_abs]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (hbound q hq v fun _ _ ↦ mem_univ _)

/-- **The energy cutoff of PSS planes with core perturbations at cap classes, uniform over a
compact family.** Let `ω` be a closed nondegenerate two-form on a compact manifold `M`, `K` the
perturbation of the PSS plane `p` given by a period-one `C¹` Hamiltonian `H` with `|H| ≤ B`, and
`δ_q`, `q ∈ A`, a jointly `C¹` family of perturbations over a compact parameter set `A`, vanishing
off a common compact set `D` contained in an open set `U` of the pole disc `‖w‖ ≤ exp (2π)`. Then
there is a constant `C ≥ 0` with the following property. For every `q ∈ A`, every smooth map `v`
of the plane whose end loops converge to a loop `γ` and whose energy and area densities for
`K + δ_q` are integrable, as in
`integral_floerEnergyDensity_pssPlanePerturbation_add_eq_endSign_mul_action_add_area`, and every
cap class `κ` of `γ`, the energy of `v` is at most `ε (A_H(γ, κ) + a(κ -ᵥ u)) + B + C`, where `u`
is the cap class of the plane. -/
theorem exists_integral_le_endSign_mul_action_add_area_add_of_pssPlanePerturbation_add
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) (hB : ∀ t x, |H t x| ≤ B)
    (hδs : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦ δs r.1.1 r.1.2 r.2))
    (hδt : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦ δt r.1.1 r.1.2 r.2))
    (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π))
    (hs : ∀ q ∈ A, ∀ z ∉ D, δs q z = 0) (ht : ∀ q ∈ A, ∀ z ∉ D, δt q z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ A, ∀ (y : M) (γ : Path y y) (v : ℝ × ℝ → M)
      (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
      (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
      (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ → Periodic ξ 1 → (∀ t, ξ t ∈ Φ.target) →
      (∀ᶠ s in atTop, ∀ t, p.endLoopMap v (s, t) ∈ Φ.source) →
      (∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (p.endLoopMap v (s, t)) - ξ t‖ +
        ‖fderiv ℝ (Φ ∘ p.endLoopMap v) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) →
      ∀ (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
        (h : ∃ u, IsSmoothBasedCap I γ u),
      Integrable (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs q z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt q z x) v) →
      Integrable (fun z ↦
        ω.val (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)]) →
      ∀ κ : SphericalCapClass a c γ,
      ∫ z, ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs q z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt q z x) v z ≤
        p.endSign * (SphericalCapClass.action hσ hdσ ha H h κ +
          PeriodGroup.area _ _ (κ -ᵥ p.capClass a c hv.continuous hγ)) + (B + C) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_integral_hamiltonianCurvature_pssPlanePerturbation_add_le
    (p := p) hω hH hHs hB hδs hδt hA hD hU hDU hcore hs ht
  refine ⟨C, hC, fun q hq y γ v hv hγ Φ ξ hξ hξp hξΦ hsrc hconv ha h hE hArea κ ↦ ?_⟩
  have hι : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 1
      (fun r : (ℝ × ℝ) × M ↦ ((q, r.1), r.2)) :=
    (contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd
  rw [hω.integral_floerEnergyDensity_pssPlanePerturbation_add_eq_endSign_mul_action_add_area hH hHs
    (δs := δs q) (δt := δt q) (hδs.comp hι) (hδt.comp hι) hD hU hDU hcore (hs q hq) (ht q hq) hv
    hγ hξ hξp hξΦ hsrc hconv ha h hE hArea κ]
  linarith [(abs_le.1 (hbound q hq v)).1]

/-- **The capped action bound of Floer PSS planes with core perturbations at cap classes, uniform
over a compact family.** Under the hypotheses of
`exists_integral_le_endSign_mul_action_add_area_add_of_pssPlanePerturbation_add`
there is a constant `C ≥ 0` such that, for every `q ∈ A`, every map `v` as there which solves the
Floer equation `(dv - X_{K + δ_q})^{0,1} = 0` for almost complex structures `J(z)` tamed by `ω`, and
every cap class `κ` of its asymptotic loop,

`-(B + C) ≤ ε (A_H(γ, κ) + a(κ -ᵥ u))`,

where `u` is the cap class of the plane. Fixing a reference cap class `κ`, this bounds the area
`a(κ -ᵥ u)` of the class in which a plane is counted above on the negative plane and below on the
positive plane, by a constant that serves every perturbation of the family. -/
theorem exists_neg_add_le_endSign_mul_action_add_area_of_pssPlanePerturbation_add
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) (hB : ∀ t x, |H t x| ≤ B)
    (hδs : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦ δs r.1.1 r.1.2 r.2))
    (hδt : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦ δt r.1.1 r.1.2 r.2))
    (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π))
    (hs : ∀ q ∈ A, ∀ z ∉ D, δs q z = 0) (ht : ∀ q ∈ A, ∀ z ∉ D, δt q z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ A, ∀ (y : M) (γ : Path y y) (v : ℝ × ℝ → M)
      (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
      (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
      (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ → Periodic ξ 1 → (∀ t, ξ t ∈ Φ.target) →
      (∀ᶠ s in atTop, ∀ t, p.endLoopMap v (s, t) ∈ Φ.source) →
      (∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (p.endLoopMap v (s, t)) - ξ t‖ +
        ‖fderiv ℝ (Φ ∘ p.endLoopMap v) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) →
      ∀ (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
        (h : ∃ u, IsSmoothBasedCap I γ u),
      Integrable (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs q z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt q z x) v) →
      Integrable (fun z ↦
        ω.val (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)]) →
      ∀ J : ∀ z, AlmostComplexStructure (TangentSpace I (v z)),
      (∀ z, (hω.symplecticFormAt (v z)).Tames (J z)) →
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs q z x)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt q z x)
          v z).toLinearMap) →
      ∀ κ : SphericalCapClass a c γ,
      -(B + C) ≤ p.endSign * (SphericalCapClass.action hσ hdσ ha H h κ +
        PeriodGroup.area _ _ (κ -ᵥ p.capClass a c hv.continuous hγ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_integral_hamiltonianCurvature_pssPlanePerturbation_add_le
    (p := p) hω hH hHs hB hδs hδt hA hD hU hDU hcore hs ht
  refine ⟨C, hC, fun q hq y γ v hv hγ Φ ξ hξ hξp hξΦ hsrc hconv ha h hE hArea J hJ hfloer κ ↦ ?_⟩
  have hι : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 1
      (fun r : (ℝ × ℝ) × M ↦ ((q, r.1), r.2)) :=
    (contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd
  -- The energy of a Floer solution for tamed structures is nonnegative.
  have hE₀ : 0 ≤ ∫ z, ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs q z x)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt q z x) v z :=
    integral_nonneg fun z ↦ floerEnergyDensity_nonneg hω (hJ z) (hfloer z)
  rw [hω.integral_floerEnergyDensity_pssPlanePerturbation_add_eq_endSign_mul_action_add_area hH hHs
    (δs := δs q) (δt := δt q) (hδs.comp hι) (hδt.comp hι) hD hU hDU hcore (hs q hq) (ht q hq) hv
    hγ hξ hξp hξΦ hsrc hconv ha h hE hArea κ] at hE₀
  linarith [(abs_le.1 (hbound q hq v)).1]

end TauCeti.SmoothTwoForm.IsNondegenerate
