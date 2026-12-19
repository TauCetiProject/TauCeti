/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.ThreePoleSphere
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capped

/-!
# The energy of the comparison family at the class of its members

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving the sphere
`ℂ ∪ {∞}` with three poles `0`, `1` and `∞`, and deforms the Hamiltonian perturbation on it along
the one-parameter family `K_R = TauCeti.Floer.cappedComparisonPerturbation H R`. Its members are
maps `u` of the sphere, and they are counted in their class `A`, the class
`TauCeti.Floer.threePoleSphereClass` of `u` relative to the trivial caps of the constant loops at
the three poles. This file computes the area of `A` and writes the energy identity of the
comparison family in terms of it.

A map of the sphere is here a smooth map `u` of the plane chart `ℂ ≅ ℝ × ℝ` which is `C¹` at the
pole `∞`: read in the chart `y ↦ y⁻¹` at `∞` and given its value `y` there, it is `C¹` at `0`. Its
loops along the ends of `S` converge in `C¹` through charts to the constant loops at the poles
(`TauCeti.Floer.exists_partialDiffeomorph_eventually_forall_mem_and_norm_le` at the input poles,
`TauCeti.Floer.exists_partialDiffeomorph_eventually_forall_mem_and_norm_le_inf` at `∞`), so the
area of cap classes glued along `u` is computed by
`TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom_eq_add_setIntegral`. That
computation assumes that the input loops of `u` at height `0`, and their collared concatenation,
have smooth based caps; the class itself is glued from the trivial caps only. The trivial caps have
area `0` (`TauCeti.Floer.RawCap.area_id`), and so:

* **The area of the class.** For a closed `C¹` two-form `σ` on a compact manifold `M` and a
  homomorphism `a` on `H₂(M; ℤ)` which is the integral of `σ` on spherical classes, if the
  symplectic area density of `u` is integrable and the input loops of `u` at height `0` and their
  collared concatenation have smooth based caps, then the area `a(A)` of the class of `u` is
  the symplectic area `∫ u^* σ` of `u` (`TauCeti.Floer.area_threePoleSphereClass`, and
  `TauCeti.SmoothTwoForm.area_threePoleSphereClass_eq_integral_eval₂` with the integrand written
  through `TauCeti.SmoothBundleForm.eval₂`).

Combined with the energy identity on the capped three-pole sphere
(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedComparisonPerturbation`), for a
closed nondegenerate two-form `ω` on a compact manifold, under the same integrability hypothesis
on the area density and smooth-based-cap hypothesis on the input loops, and every `R`:

* **The energy identity at the class.** `E(u) = a(A) - ∫ R_{K_R}(u)`
  (`integral_floerEnergyDensity_cappedComparisonPerturbation_eq_area_sub`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`): no actions appear, since all three ends are capped.

For a Floer solution `u` of the comparison family with almost complex structures tamed by `ω`,
`|H_q| ≤ B_q` and `R ≥ 0`:

* **The lower bound on the class.** `-2 (B₀ + B₁ + B_∞) ≤ a(A)`
  (`neg_two_mul_sum_le_area_threePoleSphereClass_of_cappedComparisonPerturbation`): the classes of
  solutions are bounded below in area, uniformly along the family.
* **The energy cutoff.** The energy of `u` over every region is at most
  `a(A) + 2 (B₀ + B₁ + B_∞)`
  (`setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le_area_add`): bounding the area of
  the class bounds the energy, uniformly along the family.

These are the uniform-in-`R` area lower bound and energy bound at the class `A`, which the
compactness arguments for the comparison family use, at the classes indexing its counts.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200,
  Section 5, on the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 8.1, on the energy identity for Hamiltonian
  perturbations.
-/

public section

open Set Filter MeasureTheory Function AlgebraicTopology HomotopyGroup CategoryTheory
open scoped Topology Manifold

namespace TauCeti.Floer

open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture TauCeti.Complex

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M} {y : M}

/-- **The area of the class of a map of the three-pole sphere is its symplectic area.** Let `σ` be a
closed `C¹` two-form on a compact manifold `M`, and `ω` a homomorphism on `H₂(M; ℤ)` which is the
integral of `σ` on spherical classes based at the three poles' values `u(0)`, `u(1)` and `y`. Let
`u` be a smooth map of the plane which, read in the chart `w ↦ w⁻¹` at `∞` and given the value `y`
there, is `C¹` at `0`, and whose symplectic area density `σ(∂ₛu, ∂ₜu)` is integrable. Then the
area of the class of `u` relative to the trivial caps at its poles is `∫ u^* σ`, provided that the
input loops of `u` at height `0` and their collared concatenation have smooth based caps
(`h₀`, `h₁`, `h₀₁`). The class itself is glued from the trivial caps only; these hypotheses are
needed by the area computation of
`TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom_eq_add_setIntegral`. -/
theorem area_threePoleSphereClass (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (update (fun w ↦ u (realChart (·⁻¹) w)) 0 y) 0)
    (hA : Integrable fun z ↦ σ (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
    (hω₀ : ∀ b, ω (hurewiczIntHom M (u (Complex.equivRealProdCLM zero.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM zero.endCenter)) hσ hdσ b)
    (hω₁ : ∀ b, ω (hurewiczIntHom M (u (Complex.equivRealProdCLM one.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM one.endCenter)) hσ hdσ b)
    (hωy : ∀ b, ω (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero)
      (by decide)).collaredTrans
        (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide)) v) :
    PeriodGroup.area _ _ (threePoleSphereClass ω c hu.continuous
        (tendsto_cocompact_of_continuousAt_update_realChart_inv hy.continuousAt)) =
      ∫ z, σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  have hy' := tendsto_cocompact_of_continuousAt_update_realChart_inv hy.continuousAt
  -- Along each end the loops of `u` converge in `C¹`, through a chart, to the constant loop at the
  -- pole.
  obtain ⟨Φ₀, hΦ₀, hsrc₀, hconv₀⟩ := exists_partialDiffeomorph_eventually_forall_mem_and_norm_le
    (I := I) (q := .zero) (hu.contMDiffAt.of_le (by exact_mod_cast le_top))
  obtain ⟨Φ₁, hΦ₁, hsrc₁, hconv₁⟩ := exists_partialDiffeomorph_eventually_forall_mem_and_norm_le
    (I := I) (q := .one) (hu.contMDiffAt.of_le (by exact_mod_cast le_top))
  obtain ⟨Φ, hΦ, hsrc, hconv⟩ := exists_partialDiffeomorph_eventually_forall_mem_and_norm_le_inf
    (I := I) hy
  have e := SphericalCapClass.area_pantsGlue_pairOfPantsHom_eq_add_setIntegral hu.contMDiffOn
    hA.integrableOn (tendsto_comp_endChart_of_continuousAt hu.continuous.continuousAt)
    (tendsto_comp_endChart_of_continuousAt hu.continuous.continuousAt)
    (tendsto_comp_endChart_inf_of_tendsto_cocompact hy')
    (ξ₀ := fun _ ↦ Φ₀ (u (Complex.equivRealProdCLM zero.endCenter))) contDiff_const
    (fun _ ↦ rfl) (fun _ ↦ Φ₀.map_source hΦ₀) hsrc₀ hconv₀
    (ξ₁ := fun _ ↦ Φ₁ (u (Complex.equivRealProdCLM one.endCenter))) contDiff_const
    (fun _ ↦ rfl) (fun _ ↦ Φ₁.map_source hΦ₁) hsrc₁ hconv₁
    (ξ := fun _ ↦ Φ y) contDiff_const (fun _ ↦ rfl) (fun _ ↦ Φ.map_source hΦ) hsrc hconv
    hω₀ hω₁ hωy ⟨_, isSmoothBasedCap_refl _⟩ ⟨_, isSmoothBasedCap_refl _⟩ h₀₁ h₀ h₁
    ⟨_, isSmoothBasedCap_refl _⟩ (SphericalCapClass.mk ω c (𝟙 _)) (SphericalCapClass.mk ω c (𝟙 _))
  -- The trivial caps have area `0`, and the complement of the pair of pants is null.
  rw [SphericalCapClass.area_mk, SphericalCapClass.area_mk, RawCap.area_id hσ hdσ,
    RawCap.area_id hσ hdσ, zero_add, zero_add,
    Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal] at e
  rw [threePoleSphereClass_def,
    ← SphericalCapClass.area_sub_area hωy ⟨_, isSmoothBasedCap_refl y⟩, e,
    SphericalCapClass.area_mk, RawCap.area_id hσ hdσ, sub_zero]

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture TauCeti.Complex

-- `ω` names the two-form here, so the `ContDiff` scope, whose notation includes `ω`, is not
-- opened, and smoothness `∞` is written out.
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {R : ℝ}
  {u : ℝ × ℝ → M} {y : M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- `TauCeti.Floer.area_threePoleSphereClass` for a two-form `ω` with its integrand written as
`ω(∂ₛu, ∂ₜu)` through `TauCeti.SmoothBundleForm.eval₂` and the standard basis
`TauCeti.stdComplexLineReal`, `TauCeti.stdComplexLineImag`: the area of the class of `u` relative to
the trivial caps at its poles is `∫ ω(∂ₛu, ∂ₜu)`, provided that the input loops of `u` at height
`0` and their collared concatenation have smooth based caps. -/
theorem area_threePoleSphereClass_eq_integral_eval₂
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (update (fun w ↦ u (realChart (·⁻¹) w)) 0 y) 0)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (ha₀ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM zero.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM zero.endCenter)) hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM one.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM one.endCenter)) hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero)
      (by decide)).collaredTrans
        (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide)) v) :
    PeriodGroup.area _ _ (threePoleSphereClass a c hu.continuous
        (tendsto_cocompact_of_continuousAt_update_realChart_inv hy.continuousAt)) =
      ∫ z, (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) := by
  rw [area_threePoleSphereClass hu hy
    (hA.congr (.of_forall fun z ↦ eval₂_mfderiv_stdComplexLine ω z)) ha₀ ha₁ ha h₀₁ h₀ h₁]
  exact integral_congr_ae (.of_forall fun z ↦ (eval₂_mfderiv_stdComplexLine ω z).symm)

namespace IsNondegenerate

/-- **The energy identity of the comparison family at the class of its members.** Let `ω` be a
closed nondegenerate two-form on a compact manifold `M`, `a` a homomorphism on `H₂(M; ℤ)` which is
the integral of `ω` on spherical classes based at the values of `u` at the three poles, and `H_q`
period-one `C¹` Hamiltonians. Let `u` be a smooth map of the plane, `C¹` at the pole `∞` in the
chart `w ↦ w⁻¹` with the value `y` there, whose symplectic area density is integrable, and whose
input loops at height `0` and their collared concatenation have smooth based caps
(`h₀`, `h₁`, `h₀₁`). Then for
every `R` the energy of `u` for the datum `K_R` of the comparison family is the area of the class
`A` of `u` relative to the trivial caps at its poles minus the integrated curvature:
`E(u) = a(A) - ∫ R_{K_R}(u)`. -/
theorem integral_floerEnergyDensity_cappedComparisonPerturbation_eq_area_sub
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (R : ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (update (fun w ↦ u (realChart (·⁻¹) w)) 0 y) 0)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (ha₀ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM zero.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM zero.endCenter)) hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM one.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM one.endCenter)) hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero)
      (by decide)).collaredTrans
        (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide)) v) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      PeriodGroup.area _ _ (threePoleSphereClass a c hu.continuous
          (tendsto_cocompact_of_continuousAt_update_realChart_inv hy.continuousAt)) -
        ∫ z, ω.hamiltonianCurvature
          (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z) := by
  have hu₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.of_le (by exact_mod_cast le_top)
  rw [hω.integral_floerEnergyDensity_cappedComparisonPerturbation hH hHs R hu₁
      ((hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs R hu₁).2 hA)
      (hω.integrable_hamiltonianCurvature_cappedComparisonPerturbation hH hHs R hu.continuous),
    area_threePoleSphereClass_eq_integral_eval₂ hu hy hA ha₀ ha₁ ha h₀₁ h₀ h₁]

/-- **The classes of solutions of the comparison family are bounded below.** Under the hypotheses of
`integral_floerEnergyDensity_cappedComparisonPerturbation_eq_area_sub`, with `|H_q| ≤ B_q` and
`R ≥ 0`, if `u` solves the Floer equation `(du - X_{K_R})^{0,1} = 0` for almost complex structures
tamed by `ω`, then the area of its class relative to the trivial caps at its poles is at least
`-2 (B₀ + B₁ + B_∞)`. The bound does not depend on `R`. -/
theorem neg_two_mul_sum_le_area_threePoleSphereClass_of_cappedComparisonPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) (hR₀ : 0 ≤ R)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (update (fun w ↦ u (realChart (·⁻¹) w)) 0 y) 0)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (ha₀ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM zero.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM zero.endCenter)) hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM one.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM one.endCenter)) hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero)
      (by decide)).collaredTrans
        (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide)) v) :
    -(2 * ∑ q, B q) ≤ PeriodGroup.area _ _ (threePoleSphereClass a c hu.continuous
      (tendsto_cocompact_of_continuousAt_update_realChart_inv hy.continuousAt)) := by
  have hu₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.of_le (by exact_mod_cast le_top)
  rw [area_threePoleSphereClass_eq_integral_eval₂ hu hy hA ha₀ ha₁ ha h₀₁ h₀ h₁]
  exact hω.neg_two_mul_sum_le_integral_eval₂_of_cappedComparisonPerturbation hH hHs hB hR₀ hu₁ hJ
      hfloer ((hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs R hu₁).2 hA)
      (hω.integrable_hamiltonianCurvature_cappedComparisonPerturbation hH hHs R hu.continuous)

/-- **The energy cutoff of the comparison family at the class of its members.** Under the
hypotheses of `integral_floerEnergyDensity_cappedComparisonPerturbation_eq_area_sub`, with
`|H_q| ≤ B_q` and `R ≥ 0`, if `u` solves the Floer equation `(du - X_{K_R})^{0,1} = 0` for almost
complex structures tamed by `ω`, then its energy over every region `D` is at most the area of its
class relative to the trivial caps at its poles plus `2 (B₀ + B₁ + B_∞)`. The bound does not depend
on `R`. -/
theorem setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le_area_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) (hR₀ : 0 ≤ R)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (update (fun w ↦ u (realChart (·⁻¹) w)) 0 y) 0)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (ha₀ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM zero.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM zero.endCenter)) hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM one.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM one.endCenter)) hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero)
      (by decide)).collaredTrans
        (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide)) v)
    (D : Set (ℝ × ℝ)) :
    ∫ z in D, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z ≤
      PeriodGroup.area _ _ (threePoleSphereClass a c hu.continuous
          (tendsto_cocompact_of_continuousAt_update_realChart_inv hy.continuousAt)) +
        2 * ∑ q, B q :=
  hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH hHs hB hR₀
    (hu.of_le (by exact_mod_cast le_top)) hJ hfloer hA
    (area_threePoleSphereClass_eq_integral_eval₂ hu hy hA ha₀ ha₁ ha h₀₁ h₀ h₁).ge D

end IsNondegenerate

end TauCeti.SmoothTwoForm
