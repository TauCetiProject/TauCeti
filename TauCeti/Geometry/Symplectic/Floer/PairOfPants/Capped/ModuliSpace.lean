/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.ThreePoleSphere.HomotopyClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Sphere
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic

/-!
# The Floer spheres of the comparison family

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes. The result is a sphere
with three poles `0`, `1` and `∞`, carrying the one-parameter family of Hamiltonian data
`K_R = TauCeti.Floer.cappedComparisonPerturbation H R` and of almost complex structures
`J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`. This file defines
the maps which the comparison counts, in a closed manifold `M` with a nondegenerate two-form `ω`.

* `Compatible.IsComparisonSphere h₀ J hJ H R u`: the map `u : OnePoint ℂ → M` of the Riemann sphere
  is smooth, and on the plane it solves the Floer equation `(du - X_{K_R})^{0,1} = 0` for `J_R`.
  By the removal of the singularity at `∞`, these are the smooth solutions of finite symplectic area
  on the plane (`Compatible.exists_isComparisonSphere`).
* `IsComparisonSphere.sphereClass a c hu`: the class of `u` in the period group
  `Γ = TauCeti.Floer.SphericalPeriodGroup a c`, in which `u` is counted. It is also the class of `u`
  relative to the trivial caps at its three poles
  (`IsComparisonSphere.sphereClass_eq_threePoleSphereClass`).
* The energy of a comparison sphere is the area of its class minus the integrated curvature of
  `K_R` (`IsComparisonSphere.integral_floerEnergyDensity_eq_area_sub`).

The evaluations of `u` at its three poles are the values `u 0`, `u 1` and `u ∞`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 8.1 (the energy identity for Hamiltonian
  perturbations).
-/

public section

open AlgebraicTopology CategoryTheory Complex Filter Function HomotopyGroup MeasureTheory OnePoint
  Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Floer TauCeti.ThricePuncturedSphere

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G}

section Definition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {ω : SmoothTwoForm I M}
  {J₀ : SmoothAlmostComplexStructure I M}

/-- **The Floer spheres of the comparison family.** The map `u` of the Riemann sphere is smooth, and
on the plane, read in the real coordinates `Complex.equivRealProdCLM`, it solves the Floer equation
`(du - X_{K_R})^{0,1} = 0` of the member `R` of the comparison family of Hamiltonian data
`TauCeti.Floer.cappedComparisonPerturbation` and almost complex structures
`TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex`. -/
structure IsComparisonSphere (h₀ : ω.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, ω.Tames (J q t))
    (H : Puncture → ℝ → M → ℝ) (R : ℝ) (u : OnePoint ℂ → M) : Prop where
  /-- A comparison sphere is smooth, the poles included. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
  /-- A comparison sphere solves the Floer equation of the member `R` of the family on the plane. -/
  isComplexLinearMap (z : ℝ × ℝ) : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    ((h₀.cappedComparisonAlmostComplex J hJ R
      (equivRealProdCLM.symm z)).almostComplexStructureAt (u (equivRealProdCLM.symm z : ℂ)))
    (ω.perturbedMFDeriv
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
      (fun z ↦ u (equivRealProdCLM.symm z : ℂ)) z).toLinearMap

variable {h₀ : ω.Compatible J₀} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {hJ : ∀ q t, ω.Tames (J q t)} {H : Puncture → ℝ → M → ℝ} {R : ℝ} {u : OnePoint ℂ → M}

namespace IsComparisonSphere

/-- A comparison sphere is smooth on the plane, in real coordinates. -/
theorem contMDiff_plane (hu : h₀.IsComparisonSphere J hJ H R u) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun z : ℝ × ℝ ↦ u (equivRealProdCLM.symm z : ℂ) :=
  contMDiff_of_onePoint_of_forall_eq hu.contMDiff fun z ↦ by
    rw [ContinuousLinearEquiv.symm_apply_apply]

/-- On the plane, in real coordinates, a comparison sphere tends to its value at `∞`. -/
theorem tendsto_cocompact (hu : h₀.IsComparisonSphere J hJ H R u) :
    Tendsto (fun z : ℝ × ℝ ↦ u (equivRealProdCLM.symm z : ℂ)) (cocompact (ℝ × ℝ)) (𝓝 (u ∞)) :=
  (hu.contMDiff.continuous.tendsto ∞).comp <| (coclosedCompact_eq_cocompact (X := ℂ) ▸
    tendsto_coe_infty).comp equivRealProdCLM.symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact

/-- The energy density of a comparison sphere is nonnegative. -/
theorem floerEnergyDensity_nonneg (hu : h₀.IsComparisonSphere J hJ H R u) (z : ℝ × ℝ) :
    0 ≤ ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
      (fun z ↦ u (equivRealProdCLM.symm z : ℂ)) z :=
  SmoothTwoForm.floerEnergyDensity_nonneg h₀.isNondegenerate
    (h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ R _ _)
    (hu.isComplexLinearMap z)

/-- The symplectic area density of a comparison sphere is integrable on the plane. -/
theorem integrable_eval₂ (hu : h₀.IsComparisonSphere J hJ H R u) :
    Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u (equivRealProdCLM.symm z : ℂ))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (equivRealProdCLM.symm z : ℂ)) z
        stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (equivRealProdCLM.symm z : ℂ)) z
        stdComplexLineImag) : ℝ) :=
  integrable_eval₂_mfderiv_of_forall_eq hu.contMDiff fun z ↦ by
    rw [ContinuousLinearEquiv.symm_apply_apply]

/-- The energy density of a comparison sphere is integrable on the plane. -/
theorem integrable_floerEnergyDensity (hu : h₀.IsComparisonSphere J hJ H R u)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) :
    Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
      (fun z ↦ u (equivRealProdCLM.symm z : ℂ))) :=
  (h₀.isNondegenerate.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs R
    (hu.contMDiff_plane.of_le (by simp))).2 hu.integrable_eval₂

/-- The symplectic area of the class `u_*[S²]` of a comparison sphere is its area over the plane. -/
theorem sphereIntegral_eq_integral_eval₂ [I.Boundaryless] [CompactSpace M] [T2Space M]
    (hu : h₀.IsComparisonSphere J hJ H R u) (hσ : ω.IsClosed) :
    sphereIntegral ω.val (u ∞)
        (HomotopyGroup.map ⟨u, hu.contMDiff.continuous⟩ rfl ⟦riemannSphereSquare⟧) =
      ∫ z, (SmoothBundleForm.eval₂ ω (u (equivRealProdCLM.symm z : ℂ))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (equivRealProdCLM.symm z : ℂ)) z
          stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (equivRealProdCLM.symm z : ℂ)) z
          stdComplexLineImag) : ℝ) :=
  sphereIntegral_eq_integral_eval₂_of_forall_eq hσ hu.contMDiff fun z ↦ by
    rw [ContinuousLinearEquiv.symm_apply_apply]

/-- The energy of a comparison sphere is its symplectic area over the plane minus the integrated
curvature of `K_R`. -/
theorem integral_floerEnergyDensity_eq_integral_eval₂_sub (hu : h₀.IsComparisonSphere J hJ H R u)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        (fun z ↦ u (equivRealProdCLM.symm z : ℂ)) z =
      (∫ z, (SmoothBundleForm.eval₂ ω (u (equivRealProdCLM.symm z : ℂ))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (equivRealProdCLM.symm z : ℂ)) z
          stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (equivRealProdCLM.symm z : ℂ)) z
          stdComplexLineImag) : ℝ)) - ∫ z, ω.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) z
        (u (equivRealProdCLM.symm z : ℂ)) :=
  h₀.isNondegenerate.integral_floerEnergyDensity_cappedComparisonPerturbation hH hHs R
    (hu.contMDiff_plane.of_le (by simp)) (hu.integrable_floerEnergyDensity hH hHs)
    (h₀.isNondegenerate.integrable_hamiltonianCurvature_cappedComparisonPerturbation hH hHs R
      hu.contMDiff_plane.continuous)

end IsComparisonSphere

/-- **Solutions of finite area on the plane are comparison spheres.** Let `M` be closed. A smooth
map of the plane which solves the Floer equation of the member `R` of the comparison family, with
integrable symplectic area density, is the restriction of a comparison sphere, whose value at `∞` is
its limit there. -/
theorem exists_isComparisonSphere [I.Boundaryless] [CompactSpace M] [T2Space M]
    {v : ℝ × ℝ → M} (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (v z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        v z).toLinearMap)
    (hint : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (v z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z stdComplexLineImag) : ℝ)) :
    ∃ u, h₀.IsComparisonSphere J hJ H R u ∧ (∀ z : ℝ × ℝ, u (equivRealProdCLM.symm z : ℂ) = v z) ∧
      Tendsto v (cocompact (ℝ × ℝ)) (𝓝 (u ∞)) := by
  obtain ⟨u, huv, hlim, hu⟩ := h₀.exists_contMDiff_onePoint_of_cappedComparison J hJ R hv hfl hint
  have h (z : ℝ × ℝ) : u (equivRealProdCLM.symm z : ℂ) = v z := by
    rw [huv, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨u, ⟨hu, fun z ↦ ?_⟩, h, hlim⟩
  rw [funext h, h]
  exact hfl z

end Definition

namespace IsComparisonSphere

variable {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {ω : SmoothTwoForm I M}
  {J₀ : SmoothAlmostComplexStructure I M} {h₀ : ω.Compatible J₀}
  {J : Puncture → ℝ → SmoothAlmostComplexStructure I M} {hJ : ∀ q t, ω.Tames (J q t)}
  {H : Puncture → ℝ → M → ℝ} {R : ℝ} {u : OnePoint ℂ → M}
  (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ)
  (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ)

/-- **The class of a comparison sphere** in the period group of the spherical classes of `M`, the
class in which it is counted. -/
noncomputable def sphereClass (hu : h₀.IsComparisonSphere J hJ H R u) : SphericalPeriodGroup a c :=
  .ofSphere a c ⟨u, hu.contMDiff.continuous⟩

/-- The defining formula of `TauCeti.SmoothTwoForm.Compatible.IsComparisonSphere.sphereClass`. -/
theorem sphereClass_def (hu : h₀.IsComparisonSphere J hJ H R u) :
    hu.sphereClass a c = .ofSphere a c ⟨u, hu.contMDiff.continuous⟩ :=
  (rfl)

/-- The class of a comparison sphere is its class relative to the trivial caps of the constant loops
at its three poles. -/
theorem sphereClass_eq_threePoleSphereClass (hu : h₀.IsComparisonSphere J hJ H R u) :
    hu.sphereClass a c =
      threePoleSphereClass a c hu.contMDiff_plane.continuous hu.tendsto_cocompact :=
  (threePoleSphereClass_eq_ofSphere a c ⟨u, hu.contMDiff.continuous⟩ _ _ (fun _ ↦ rfl) rfl).symm

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {a}
  {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0} {B : Puncture → ℝ}

/-- The area of the class of a comparison sphere is its symplectic area over the plane. -/
theorem area_sphereClass_eq_integral_eval₂ (hu : h₀.IsComparisonSphere J hJ H R u)
    (ha : ∀ b, a (hurewiczIntHom M (u ∞) 1 b) = sphereIntegralHom (u ∞) hσ hdσ b) :
    PeriodGroup.area _ _ (hu.sphereClass a c) =
      ∫ z, (SmoothBundleForm.eval₂ ω (u (equivRealProdCLM.symm z : ℂ))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (equivRealProdCLM.symm z : ℂ)) z
          stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (equivRealProdCLM.symm z : ℂ)) z
          stdComplexLineImag) : ℝ) := by
  rw [sphereClass_def, SphericalPeriodGroup.area_ofSphere_eq_sphereIntegral c _ ha]
  exact hu.sphereIntegral_eq_integral_eval₂ ((SmoothForm.isClosed_def _).2 hdσ)

/-- **The energy identity of the comparison family.** The energy of a comparison sphere is the area
of its class minus the integrated curvature of `K_R`: `E(u) = a(A_u) - ∫ R_{K_R}(u)`. -/
theorem integral_floerEnergyDensity_eq_area_sub (hu : h₀.IsComparisonSphere J hJ H R u)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (ha : ∀ b, a (hurewiczIntHom M (u ∞) 1 b) = sphereIntegralHom (u ∞) hσ hdσ b) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        (fun z ↦ u (equivRealProdCLM.symm z : ℂ)) z =
      PeriodGroup.area _ _ (hu.sphereClass a c) - ∫ z, ω.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) z
        (u (equivRealProdCLM.symm z : ℂ)) := by
  rw [sphereClass_def, SphericalPeriodGroup.area_ofSphere_eq_sphereIntegral c _ ha]
  have hω := h₀.isNondegenerate
  exact hω.integral_floerEnergyDensity_cappedComparisonPerturbation_eq_sphereIntegral_sub
    ((SmoothForm.isClosed_def _).2 hdσ) hH hHs R hu.contMDiff fun z ↦ by
      rw [ContinuousLinearEquiv.symm_apply_apply]

/-- **The energy of a comparison sphere is the area of its class up to a uniform constant.** For `R
≥ 0` and `|H_q| ≤ B_q`, the energy of a comparison sphere differs from the area of its class by at
most `2 (B₀ + B₁ + B_∞)`. The bound does not depend on `R`. -/
theorem abs_integral_floerEnergyDensity_sub_area_le (hu : h₀.IsComparisonSphere J hJ H R u)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) (hR : 0 ≤ R)
    (ha : ∀ b, a (hurewiczIntHom M (u ∞) 1 b) = sphereIntegralHom (u ∞) hσ hdσ b) :
    |(∫ z, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        (fun z ↦ u (equivRealProdCLM.symm z : ℂ)) z) -
      PeriodGroup.area _ _ (hu.sphereClass a c)| ≤ 2 * ∑ q, B q := by
  rw [sphereClass_def, SphericalPeriodGroup.area_ofSphere_eq_sphereIntegral c _ ha]
  have hω := h₀.isNondegenerate
  exact hω.abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_sphereIntegral_le
    ((SmoothForm.isClosed_def _).2 hdσ) hH hHs hB hR hu.contMDiff fun z ↦ by
      rw [ContinuousLinearEquiv.symm_apply_apply]

end IsComparisonSphere

end TauCeti.SmoothTwoForm.Compatible
