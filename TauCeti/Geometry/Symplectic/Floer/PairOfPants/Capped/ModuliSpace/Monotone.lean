/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capped.ModuliSpace
import TauCeti.Topology.Instances.Real.Periodic

/-!
# The energy ceiling of the comparison family in a monotone manifold

Let `M` be a closed manifold with a closed nondegenerate two-form `ω`, and let `a` be the area and
`c` the first Chern number of spherical classes. The manifold is *spherically monotone* if `a = τ c`
on spheres. The comparison between the pair-of-pants product and the quantum product counts the
Floer spheres `u` of its one-parameter family of data
(`TauCeti.SmoothTwoForm.Compatible.IsComparisonSphere`), for all parameters `R ≥ 0`, by their class
`A_u` in the period group. The expected dimension of the space of pairs `(R, u)` with incidence
conditions at the three poles is `2 c(A_u)` plus a number which depends on the conditions only, so a
bound on the dimension is a bound `c(A_u) ≤ N` on the Chern number. This file shows that such a
bound controls everything else, uniformly over the family. Let `|H_q| ≤ B_q`.

* The energy of `u` is `τ c(A_u)` up to the error `2 (B₀ + B₁ + B_∞)`, for all `R ≥ 0`
  (`IsComparisonSphere.abs_integral_floerEnergyDensity_sub_mul_chern_le`).
* **The energy ceiling.** If `τ ≥ 0` and `c(A_u) ≤ N`, the energy of `u` is at most
  `τ N + 2 (B₀ + B₁ + B_∞)` (`IsComparisonSphere.integral_floerEnergyDensity_le_of_chern_le`).
* Since energies are nonnegative, `-2 (B₀ + B₁ + B_∞) ≤ τ c(A_u)`
  (`IsComparisonSphere.neg_two_mul_sum_le_mul_chern`). So for `τ > 0` only finitely many classes
  with `c ≤ N` contain comparison spheres (`finite_setOf_sphereClass_chern_le`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the monotone case.
-/

public section

open AlgebraicTopology CategoryTheory Complex Function HomotopyGroup MeasureTheory OnePoint
open scoped Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Floer TauCeti.ThricePuncturedSphere

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {ω : SmoothTwoForm I M}
  {J₀ : SmoothAlmostComplexStructure I M} {h₀ : ω.Compatible J₀}
  {J : Puncture → ℝ → SmoothAlmostComplexStructure I M} {hJ : ∀ q t, ω.Tames (J q t)}
  {H : Puncture → ℝ → M → ℝ} {R : ℝ} {u : OnePoint ℂ → M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0} {B : Puncture → ℝ} {τ : ℝ}

namespace IsComparisonSphere

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- In a spherically monotone manifold the area of the class of a comparison sphere is `τ` times its
first Chern number. -/
theorem area_sphereClass_eq_mul_chern
    (hu : h₀.IsComparisonSphere J hJ H R u)
    (hτ : ∀ y b, a (hurewiczIntHom M y 1 b) = τ * c (hurewiczIntHom M y 1 b)) :
    PeriodGroup.area _ _ (hu.sphereClass a c) = τ * PeriodGroup.chern _ _ (hu.sphereClass a c) := by
  rw [sphereClass_def]
  exact SphericalPeriodGroup.area_ofSphere_eq_mul_chern hτ _

variable (hu : h₀.IsComparisonSphere J hJ H R u) (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
  (hB : ∀ q t x, |H q t x| ≤ B q) (hR : 0 ≤ R)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
  (hτ : ∀ y b, a (hurewiczIntHom M y 1 b) = τ * c (hurewiczIntHom M y 1 b))

include hu hH hHs hB hR ha hτ

/-- **In a monotone manifold the Chern number of a comparison sphere determines its energy up to a
uniform constant.** If the areas of spheres are `τ` times their first Chern numbers, the energy of a
comparison sphere of parameter `R ≥ 0` differs from `τ` times the first Chern number of its class by
at most `2 (B₀ + B₁ + B_∞)`, where `|H_q| ≤ B_q`. -/
theorem abs_integral_floerEnergyDensity_sub_mul_chern_le :
    |(∫ z, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        (fun z ↦ u (equivRealProdCLM.symm z : ℂ)) z) -
      τ * PeriodGroup.chern _ _ (hu.sphereClass a c)| ≤ 2 * ∑ q, B q :=
  hu.area_sphereClass_eq_mul_chern hτ ▸
    hu.abs_integral_floerEnergyDensity_sub_area_le c hH hHs hB hR (ha _)

/-- **The energy ceiling of the comparison family in a monotone manifold.** If the areas of spheres
are `τ ≥ 0` times their first Chern numbers, all comparison spheres of first Chern number at most
`N`, for all parameters `R ≥ 0`, have energy at most `τ N + 2 (B₀ + B₁ + B_∞)`, where
`|H_q| ≤ B_q`. -/
theorem integral_floerEnergyDensity_le_of_chern_le (hτ₀ : 0 ≤ τ) {N : ℤ}
    (hN : PeriodGroup.chern _ _ (hu.sphereClass a c) ≤ N) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        (fun z ↦ u (equivRealProdCLM.symm z : ℂ)) z ≤ τ * N + 2 * ∑ q, B q := by
  have h := abs_le.1 (hu.abs_integral_floerEnergyDensity_sub_mul_chern_le hH hHs hB hR ha hτ)
  linarith [h.2, mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ).2 hN) hτ₀]

/-- **The Chern numbers of comparison spheres are bounded below in a monotone manifold.** If the
areas of spheres are `τ` times their first Chern numbers, then `-2 (B₀ + B₁ + B_∞) ≤ τ c(A_u)` for
every comparison sphere `u` of a parameter `R ≥ 0`, where `|H_q| ≤ B_q`, since its energy is
nonnegative. -/
theorem neg_two_mul_sum_le_mul_chern :
    -(2 * ∑ q, B q) ≤ τ * PeriodGroup.chern _ _ (hu.sphereClass a c) := by
  rw [← hu.area_sphereClass_eq_mul_chern hτ, sphereClass_def,
    SphericalPeriodGroup.area_ofSphere_eq_sphereIntegral c _ (ha _)]
  have hω := h₀.isNondegenerate
  exact hω.neg_two_mul_sum_le_sphereIntegral_of_cappedComparisonPerturbation
    ((SmoothForm.isClosed_def _).2 hdσ) hH hHs hB hR hu.contMDiff
    (fun z ↦ by rw [ContinuousLinearEquiv.symm_apply_apply])
    (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ R _ _)
    hu.isComplexLinearMap

end IsComparisonSphere

/-- **Finitely many classes of comparison spheres below every Chern number.** If the areas of
spheres are `τ > 0` times their first Chern numbers, then for every `N` only finitely many classes
of the period group with `c ≤ N` contain a comparison sphere, for all parameters `R ≥ 0` together.
The orbits of the `H_q` may be degenerate. -/
theorem finite_setOf_sphereClass_chern_le (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hτ : ∀ y b, a (hurewiczIntHom M y 1 b) = τ * c (hurewiczIntHom M y 1 b)) (hτ₀ : 0 < τ)
    (N : ℤ) :
    {κ : SphericalPeriodGroup a c | PeriodGroup.chern _ _ κ ≤ N ∧ ∃ R ≥ 0, ∃ u,
      ∃ hu : h₀.IsComparisonSphere J hJ H R u, hu.sphereClass a c = κ}.Finite := by
  choose B hB using fun q ↦ (hH q).exists_bound_of_continuous_uncurry one_ne_zero (hHs q).continuous
  -- The Chern number is injective on classes, and takes values in an interval.
  refine .of_finite_image ((Set.finite_Icc ⌊-(2 * ∑ q, B q) / τ⌋ N).subset ?_)
    (PeriodGroup.chern_injective_of_area_eq_mul_chern
      (SphericalPeriodGroup.area_eq_mul_chern_of_forall_hurewiczIntHom hτ)).injOn
  rintro _ ⟨_, ⟨hN, R, hR, u, hu, rfl⟩, rfl⟩
  refine ⟨Int.cast_le (R := ℝ).1 ((Int.floor_le _).trans ?_), hN⟩
  exact (div_le_iff₀' hτ₀).2 (hu.neg_two_mul_sum_le_mul_chern hH hHs hB hR ha hτ)

end TauCeti.SmoothTwoForm.Compatible
