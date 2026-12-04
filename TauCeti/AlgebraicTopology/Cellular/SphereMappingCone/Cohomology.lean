/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Homology
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

/-!
# The cohomology of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` with cells in non-adjacent dimensions

Let `f : Sᵏ → Sⁿ⁺¹` with `n + 1 < k`, and let `X = Sⁿ⁺¹ ∪_f Dᵏ⁺¹` (`TauCeti.sphereMappingCone f`).
Its cells lie in the dimensions `0`, `n + 1` and `k + 1`, no two of them adjacent, so with
coefficients in a commutative ring `R` its singular homology is `R` in these three degrees and `0`
in every other degree (`TauCeti.sphereMappingConeSingularHomologySphereLinearEquiv`,
`TauCeti.sphereMappingConeSingularHomologyTopCellLinearEquiv`). In particular it is projective in
every degree (`TauCeti.projective_singularHomology_sphereMappingCone`), and the universal
coefficient theorem with projective homology identifies `Hʲ(X; M)` with `Hom(Hⱼ(X; R), M)` for
every `R`-module `M`. This gives

* `Hⁿ⁺¹(X; M) ≃ M` (`TauCeti.sphereMappingConeSingularCohomologySphereLinearEquiv`), and
* `Hᵏ⁺¹(X; M) ≃ M` (`TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv`),

each evaluating a class on the homology class of the corresponding cell. The classes taking the
value `1` there are the cell generators `TauCeti.sphereMappingConeSphereClass`, in degree `n + 1`,
and `TauCeti.sphereMappingConeTopCellClass`, in degree `k + 1`, written with coefficients in the
monoidal unit `𝟙_ (ModuleCat R)`, the form that cup products take. Every class of degree `n + 1`,
respectively `k + 1`, is a unique multiple of the generator
(`TauCeti.sphereMappingConeSingularCohomologySphereLinearEquiv_symm_eq_smul`,
`TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv_symm_eq_smul`).

For `k = 2n + 1` these are the classes `u ∈ Hⁿ⁺¹` and `v ∈ H²ⁿ⁺²` whose cup product relation
`u ⌣ u = H(f) • v` defines the Hopf invariant of `f` (`TauCeti.hopfInvariant`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (Theorem 3.2, the universal coefficient theorem) and Section 4.B (the cohomology of
  the mapping cone of a map `S²ⁿ⁻¹ → Sⁿ`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Metric AlgebraicTopology

universe u

namespace TauCeti

variable {ι : Type u} [Fintype ι] {n k : ℕ} (h : Fintype.card ι = n + 1 + 1) (hk : n + 1 < k)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

include h hk in
/-- **The homology of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` is projective.** For `n + 1 < k`, the singular homology of
`Sⁿ⁺¹ ∪_f Dᵏ⁺¹` with coefficients in a commutative ring `R` is `R` in the degrees `0`, `n + 1` and
`k + 1`, and zero in every other degree, so it is a projective `R`-module in every degree. -/
theorem projective_singularHomology_sphereMappingCone (j : ℕ) :
    Projective (((singularHomologyFunctor (ModuleCat.{u} R) j).obj (ModuleCat.of R R)).obj
      (TopCat.of (sphereMappingCone f))) := by
  by_cases h0 : j = 0
  · subst h0
    exact ModuleCat.projective_of_free
      ((Module.Basis.singleton Unit R).map
        (sphereMappingConeSingularHomologyZeroLinearEquiv h R hk.le f).symm)
  by_cases h1 : j = n + 1
  · subst h1
    exact ModuleCat.projective_of_free
      ((Module.Basis.singleton Unit R).map
        (sphereMappingConeSingularHomologySphereLinearEquiv h R hk f).symm)
  by_cases h2 : j = k + 1
  · subst h2
    exact ModuleCat.projective_of_free
      ((Module.Basis.singleton Unit R).map
        (sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk f).symm)
  exact (isZero_sphereMappingCone_singularHomology_of_ne h R hk.le f h0 h1 h2).projective

/-- The Kronecker map identifies `Hʲ(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; M)` with the linear maps
`Hⱼ(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) →ₗ[R] M`, since the homology is projective in every degree. -/
private def singularCohomologyLinearEquiv (j : ℕ) :
    (TopCat.of (sphereMappingCone f)).singularCohomology (ModuleCat.of R R) R M j ≃ₗ[R]
      (((singularHomologyFunctor (ModuleCat.{u} R) j).obj (ModuleCat.of R R)).obj
        (TopCat.of (sphereMappingCone f)) →ₗ[R] M) :=
  LinearEquiv.ofBijective _
      ((TopCat.of (sphereMappingCone f)).singularKronecker_bijective_of_projective_homology_lt M j
        fun i _ ↦ projective_singularHomology_sphereMappingCone h hk f R i) ≪≫ₗ
    ModuleCat.homLinearEquiv

private lemma singularCohomologyLinearEquiv_apply (j : ℕ)
    (α : (TopCat.of (sphereMappingCone f)).singularCohomology (ModuleCat.of R R) R M j)
    (z : ((singularHomologyFunctor (ModuleCat.{u} R) j).obj (ModuleCat.of R R)).obj
        (TopCat.of (sphereMappingCone f))) :
    singularCohomologyLinearEquiv h hk f R M j α z =
      (TopCat.of (sphereMappingCone f)).singularKronecker R j α z :=
  (rfl)

/-- **The cohomology of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` in the dimension of its sphere.** For `n + 1 < k` and every
module `M` over a commutative ring `R`, `Hⁿ⁺¹(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; M) ≃ M`, evaluating a class on the
homology class of the `(n + 1)`-cell
(`TauCeti.sphereMappingConeSingularCohomologySphereLinearEquiv_apply`). -/
def sphereMappingConeSingularCohomologySphereLinearEquiv :
    (TopCat.of (sphereMappingCone f)).singularCohomology (ModuleCat.of R R) R M (n + 1) ≃ₗ[R] M :=
  singularCohomologyLinearEquiv h hk f R M (n + 1) ≪≫ₗ
    (sphereMappingConeSingularHomologySphereLinearEquiv h R hk f).arrowCongr (LinearEquiv.refl R M)
      ≪≫ₗ LinearMap.ringLmapEquivSelf R R M

/-- `TauCeti.sphereMappingConeSingularCohomologySphereLinearEquiv` evaluates a class on the homology
class of the `(n + 1)`-cell, the class corresponding to `1` under
`TauCeti.sphereMappingConeSingularHomologySphereLinearEquiv`. -/
@[simp]
theorem sphereMappingConeSingularCohomologySphereLinearEquiv_apply
    (α : (TopCat.of (sphereMappingCone f)).singularCohomology (ModuleCat.of R R) R M (n + 1)) :
    sphereMappingConeSingularCohomologySphereLinearEquiv h hk f R M α =
      (TopCat.of (sphereMappingCone f)).singularKronecker R (n + 1) α
        ((sphereMappingConeSingularHomologySphereLinearEquiv h R hk f).symm 1) := by
  simp [sphereMappingConeSingularCohomologySphereLinearEquiv, singularCohomologyLinearEquiv_apply]

/-- **The top cohomology of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹`.** For `n + 1 < k` and every module `M` over a
commutative ring `R`, `Hᵏ⁺¹(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; M) ≃ M`, evaluating a class on the homology class of the
`(k + 1)`-cell, oriented by its characteristic map
(`TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv_apply`). -/
def sphereMappingConeSingularCohomologyTopCellLinearEquiv :
    (TopCat.of (sphereMappingCone f)).singularCohomology (ModuleCat.of R R) R M (k + 1) ≃ₗ[R] M :=
  singularCohomologyLinearEquiv h hk f R M (k + 1) ≪≫ₗ
    (sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk f).arrowCongr
      (LinearEquiv.refl R M) ≪≫ₗ LinearMap.ringLmapEquivSelf R R M

/-- `TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv` evaluates a class on the
homology class of the `(k + 1)`-cell, the class corresponding to `1` under
`TauCeti.sphereMappingConeSingularHomologyTopCellLinearEquiv`. -/
@[simp]
theorem sphereMappingConeSingularCohomologyTopCellLinearEquiv_apply
    (α : (TopCat.of (sphereMappingCone f)).singularCohomology (ModuleCat.of R R) R M (k + 1)) :
    sphereMappingConeSingularCohomologyTopCellLinearEquiv h hk f R M α =
      (TopCat.of (sphereMappingCone f)).singularKronecker R (k + 1) α
        ((sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk f).symm 1) := by
  simp [sphereMappingConeSingularCohomologyTopCellLinearEquiv, singularCohomologyLinearEquiv_apply]

/-- **The generator of `Hⁿ⁺¹(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R)`**, for `n + 1 < k`: the class taking the value `1`
on the homology class of the `(n + 1)`-cell. Its coefficients are written as the monoidal unit
`𝟙_ (ModuleCat R)`, the form in which cup products take them. -/
def sphereMappingConeSphereClass :
    (TopCat.of (sphereMappingCone f)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
      (𝟙_ (ModuleCat.{u} R)) (n + 1) :=
  (sphereMappingConeSingularCohomologySphereLinearEquiv h hk f R (𝟙_ (ModuleCat.{u} R))).symm 1

/-- **The generator of `Hᵏ⁺¹(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R)`**, for `n + 1 < k`: the class taking the value `1`
on the homology class of the `(k + 1)`-cell, oriented by its characteristic map. Its coefficients
are written as the monoidal unit `𝟙_ (ModuleCat R)`, the form in which cup products take them. -/
def sphereMappingConeTopCellClass :
    (TopCat.of (sphereMappingCone f)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
      (𝟙_ (ModuleCat.{u} R)) (k + 1) :=
  (sphereMappingConeSingularCohomologyTopCellLinearEquiv h hk f R (𝟙_ (ModuleCat.{u} R))).symm 1

/-- The generator of `Hⁿ⁺¹(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R)` corresponds to `1` under
`TauCeti.sphereMappingConeSingularCohomologySphereLinearEquiv`. -/
theorem sphereMappingConeSingularCohomologySphereLinearEquiv_sphereMappingConeSphereClass :
    sphereMappingConeSingularCohomologySphereLinearEquiv h hk f R (𝟙_ (ModuleCat.{u} R))
      (sphereMappingConeSphereClass h hk f R) = 1 :=
  LinearEquiv.apply_symm_apply _ _

/-- The generator of `Hᵏ⁺¹(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R)` corresponds to `1` under
`TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv`. -/
theorem sphereMappingConeSingularCohomologyTopCellLinearEquiv_sphereMappingConeTopCellClass :
    sphereMappingConeSingularCohomologyTopCellLinearEquiv h hk f R (𝟙_ (ModuleCat.{u} R))
      (sphereMappingConeTopCellClass h hk f R) = 1 :=
  LinearEquiv.apply_symm_apply _ _

/-- The generator of `Hⁿ⁺¹(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R)` takes the value `1` on the homology class of the
`(n + 1)`-cell. -/
@[simp]
theorem singularKronecker_sphereMappingConeSphereClass :
    (TopCat.of (sphereMappingCone f)).singularKronecker R (n + 1)
        (sphereMappingConeSphereClass h hk f R)
        ((sphereMappingConeSingularHomologySphereLinearEquiv h R hk f).symm 1) = (1 : R) := by
  rw [← sphereMappingConeSingularCohomologySphereLinearEquiv_apply]
  exact sphereMappingConeSingularCohomologySphereLinearEquiv_sphereMappingConeSphereClass h hk f R

/-- The generator of `Hᵏ⁺¹(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R)` takes the value `1` on the homology class of the
`(k + 1)`-cell. -/
@[simp]
theorem singularKronecker_sphereMappingConeTopCellClass :
    (TopCat.of (sphereMappingCone f)).singularKronecker R (k + 1)
        (sphereMappingConeTopCellClass h hk f R)
        ((sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk f).symm 1) = (1 : R) := by
  rw [← sphereMappingConeSingularCohomologyTopCellLinearEquiv_apply]
  exact sphereMappingConeSingularCohomologyTopCellLinearEquiv_sphereMappingConeTopCellClass h hk f R

/-- Every class of `Hⁿ⁺¹(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R)` is a multiple of the generator: the inverse of
`TauCeti.sphereMappingConeSingularCohomologySphereLinearEquiv` sends `c` to
`c • TauCeti.sphereMappingConeSphereClass`. -/
theorem sphereMappingConeSingularCohomologySphereLinearEquiv_symm_eq_smul (c : R) :
    (sphereMappingConeSingularCohomologySphereLinearEquiv h hk f R (𝟙_ (ModuleCat.{u} R))).symm c =
      c • sphereMappingConeSphereClass h hk f R := by
  rw [LinearEquiv.symm_apply_eq, map_smul,
    sphereMappingConeSingularCohomologySphereLinearEquiv_sphereMappingConeSphereClass]
  exact (mul_one c).symm

/-- Every class of `Hᵏ⁺¹(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R)` is a multiple of the generator: the inverse of
`TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv` sends `c` to
`c • TauCeti.sphereMappingConeTopCellClass`. -/
theorem sphereMappingConeSingularCohomologyTopCellLinearEquiv_symm_eq_smul (c : R) :
    (sphereMappingConeSingularCohomologyTopCellLinearEquiv h hk f R
        (𝟙_ (ModuleCat.{u} R))).symm c =
      c • sphereMappingConeTopCellClass h hk f R := by
  rw [LinearEquiv.symm_apply_eq, map_smul,
    sphereMappingConeSingularCohomologyTopCellLinearEquiv_sphereMappingConeTopCellClass]
  exact (mul_one c).symm

end TauCeti
