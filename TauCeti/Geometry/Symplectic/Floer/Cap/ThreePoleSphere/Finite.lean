/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capped.CapClass
import TauCeti.Geometry.Manifold.SmoothSingular.Sphere
import TauCeti.Geometry.Manifold.SmoothSingular.Sphere.Finite
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants
import TauCeti.Geometry.Symplectic.Floer.Cap.ThreePoleSphere.HomotopyClass

/-!
# Maps of the three-pole sphere with bounded integrals of closed two-forms

Let `u_i` be smooth maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere `ℂ ∪ {∞}` into a
closed manifold `M`, of class `C¹` at the pole `∞`. Each has a class
`TauCeti.Floer.threePoleSphereClass` in the spherical period group, its class relative to the
trivial caps at the three poles. This file shows that only finitely many classes arise once the
integrals `∫ u_i^* φ` are bounded uniformly in `i`, for every closed two-form `φ` on `M`. No
equation for the `u_i` is assumed.

The class of `u_i` is the class of its extension to a sphere `f_i : S² → M`
(`TauCeti.Floer.threePoleSphereClass_eq_ofHomotopyGroup_map`), so it is determined by the Hurewicz
class of `f_i` in `H₂(M; ℤ)`. For a closed two-form `φ` the integral of `φ` over `f_i` is
`∫ u_i^* φ`, by the area formula `TauCeti.Floer.area_threePoleSphereClass` applied to `φ` in place
of the symplectic form. Only finitely many Hurewicz classes have bounded integrals of all closed
two-forms (`TauCeti.finite_setOf_hurewiczIntHom_of_forall_abs_sphereIntegral_le`).

The homomorphisms on `H₂(M; ℤ)` that define the period group are arbitrary, and the periods of the
first one may be dense in `ℝ`. A bound on the area of the classes alone would then not be enough.

## Main results

* `TauCeti.Floer.exists_isSmoothBasedCap_pairOfPantsInputLoop_of_contMDiff`: the input loops of a
  smooth map of the whole plane have smooth based caps.
* `TauCeti.Floer.finite_range_threePoleSphereClass_of_forall_norm_integral_le`: maps of the
  three-pole sphere with bounded integrals of all closed two-forms represent finitely many classes.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Proposition 4.1.5 (finiteness of the classes of bounded energy).
-/

public section

open Set Filter MeasureTheory Function AlgebraicTopology HomotopyGroup CategoryTheory
open scoped Topology _root_.Manifold

namespace TauCeti.Floer

open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture TauCeti.Complex

section InputLoop

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]

/-- **Smooth caps of the input loops of a map of the plane.** For a smooth map `u` of the plane the
loop of `u` at height `0` of an input end `q` has a smooth based cap: it contracts to the value of
`u` at the pole of the end, along the circles around the pole. -/
theorem exists_isSmoothBasedCap_pairOfPantsInputLoop_of_contMDiff {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u) {q : Puncture} (hq : q ≠ .inf) :
    ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuous.continuousOn hq) v :=
  exists_isSmoothBasedCap_pairOfPantsInputLoop hu.contMDiffOn hq
    (tendsto_comp_endChart_of_continuousAt hu.continuous.continuousAt) (Path.Homotopic.refl _)

end InputLoop

-- De Rham's theorem is available for model spaces in `Type`.
variable {E HM : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]

/-- A smooth map `u` of the plane which is `C¹` at the pole `∞` with value `y` represents an element
`b` of `π₂(M, y)`: for all homomorphisms `a` and `c` on `H₂(M; ℤ)` the class of `u` is that of `b`,
and the integral of a closed two-form over `b` is its integral over `u`. -/
private theorem exists_threePoleSphereClass_eq_and_sphereIntegral_eq {u : ℝ × ℝ → M} {y : M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (update (fun w ↦ u (realChart (·⁻¹) w)) 0 y) 0) :
    ∃ b : Additive (HomotopyGroup (Fin 2) M y),
      (∀ a c, threePoleSphereClass a c hu.continuous
          (tendsto_cocompact_of_continuousAt_update_realChart_inv hy.continuousAt) =
        SphericalPeriodGroup.ofHomotopyGroup a c y b) ∧
      ∀ φ : closedForms I M 2, (Integrable fun z ↦ (φ.val : RoughForm I M ℝ 2) (u z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) →
        sphereIntegral (φ.val : RoughForm I M ℝ 2) y b.toMul =
          ∫ z, (φ.val : RoughForm I M ℝ 2) (u z)
            ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  have hy' := tendsto_cocompact_of_continuousAt_update_realChart_inv hy.continuousAt
  -- The extension of `u` to the Riemann sphere.
  let g : C(ℂ, M) := ⟨fun w ↦ u (Complex.equivRealProdCLM w),
    hu.continuous.comp Complex.equivRealProdCLM.continuous⟩
  have hg : Tendsto g (coclosedCompact ℂ) (𝓝 y) := by
    rw [coclosedCompact_eq_cocompact]
    exact hy'.comp Complex.equivRealProdCLM.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  let f : C(OnePoint ℂ, M) := OnePoint.continuousMapMk g y hg
  have hclass (a c) := threePoleSphereClass_eq_ofHomotopyGroup_map a c f hu.continuous hy'
    (fun z ↦ congrArg u (Complex.equivRealProdCLM.apply_symm_apply z)) rfl
  refine ⟨_, hclass, fun φ hφ ↦ ?_⟩
  have hsm : IsSmoothForm I 1 (φ.val : RoughForm I M ℝ 2) := φ.val.isSmoothForm.of_le (by simp)
  have hcl : mextDeriv (φ.val : RoughForm I M ℝ 2) = 0 := (mem_closedForms I _).mp φ.property
  -- The area formula for the homomorphism given by the integrals of `φ` over spheres.
  obtain ⟨P, hP⟩ := exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom hsm hcl
  rw [← area_threePoleSphereClass (ω := P) (c := 0) hu hy hφ (hP _) (hP _) (hP _)
    (exists_isSmoothBasedCap_pairOfPantsInputLoop_of_contMDiff hu _)
    (exists_isSmoothBasedCap_pairOfPantsInputLoop_of_contMDiff hu _), hclass,
    SphericalPeriodGroup.area_ofHomotopyGroup, hP, sphereIntegralHom_apply]

/-- **Maps of the three-pole sphere with bounded integrals of all closed two-forms represent
finitely many classes.** Let `u_i` be smooth maps of the plane into a closed manifold `M` which,
read in the chart `w ↦ w⁻¹` at `∞` and given the value `y_i` there, are `C¹` at `0`. Suppose that
for every closed two-form `φ` on `M` the densities `φ(∂ₛu_i, ∂ₜu_i)` are integrable, with integrals
at most `C φ` in absolute value for all `i`. Then only finitely many elements of the spherical
period group are classes of some `u_i` relative to the trivial caps at its poles.

The homomorphisms `a` and `c` on `H₂(M; ℤ)` that define the period group are arbitrary; in
particular the periods of `a` may be dense. No equation for `u_i` is assumed. -/
theorem finite_range_threePoleSphereClass_of_forall_norm_integral_le
    {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℤ}
    {u : ι → ℝ × ℝ → M} {y : ι → M}
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i))
    (hy : ∀ i, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1
      (update (fun w ↦ u i (realChart (·⁻¹) w)) 0 (y i)) 0)
    (hint : ∀ (φ : closedForms I M 2) i, Integrable fun z ↦ (φ.val : RoughForm I M ℝ 2) (u i z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (0, 1)])
    (C : closedForms I M 2 → ℝ)
    (hC : ∀ (φ : closedForms I M 2) i, ‖∫ z, (φ.val : RoughForm I M ℝ 2) (u i z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (0, 1)]‖ ≤ C φ) :
    (range fun i ↦ threePoleSphereClass a c (hu i).continuous
      (tendsto_cocompact_of_continuousAt_update_realChart_inv (hy i).continuousAt)).Finite := by
  choose b hb hbφ using fun i ↦ exists_threePoleSphereClass_eq_and_sphereIntegral_eq (hu i) (hy i)
  -- The Hurewicz classes of the spheres `b i` are finitely many, and determine the classes.
  have hfin : (range fun i ↦ hurewiczIntHom M (y i) 1 (b i)).Finite :=
    (finite_setOf_hurewiczIntHom_of_forall_abs_sphereIntegral_le (I := I) (M := M) C).subset <| by
      rintro _ ⟨i, rfl⟩
      exact ⟨y i, b i, rfl, fun φ ↦ by rw [hbφ i φ (hint φ i)]; exact hC φ i⟩
  have hfac : FactorsThrough (fun i ↦ SphericalPeriodGroup.ofHomotopyGroup a c (y i) (b i))
      fun i ↦ hurewiczIntHom M (y i) 1 (b i) := fun i j hij ↦
    SphericalPeriodGroup.ofHomotopyGroup_eq_ofHomotopyGroup_iff.2
      ⟨congrArg a hij, congrArg c hij⟩
  simp_rw [hb]
  rw [← hfac.extend_comp fun _ ↦ 0, range_comp]
  exact hfin.image _

end TauCeti.Floer
