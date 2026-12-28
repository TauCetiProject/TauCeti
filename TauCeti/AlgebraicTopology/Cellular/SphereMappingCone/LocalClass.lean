/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ComplSingleton
public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Cohomology

/-!
# The top class of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` in local (co)homology

Let `f : Sᵏ → Sⁿ⁺¹` with `n + 1 < k`, let `X = Sⁿ⁺¹ ∪_f Dᵏ⁺¹` (`TauCeti.sphereMappingCone f`), and
let `x` be a point of the open `(k + 1)`-cell. The homology class of the `(k + 1)`-cell, which
generates `Hₖ₊₁(X; R) ≅ R` (`TauCeti.sphereMappingConeSingularHomologyTopCellLinearEquiv`), maps
in the local homology `Hₖ₊₁(X, X ∖ {x}; R)` to the local class of the cell at `x`
(`TauCeti.complexCellLocalClass`), the image of the fundamental class of the disk under the
characteristic map
(`TauCeti.singularHomologyπ_sphereMappingConeSingularHomologyTopCellLinearEquiv_symm`).

Dually, the image in `Hᵏ⁺¹(X; M)` of a relative class `w ∈ Hᵏ⁺¹(X, X ∖ {x}; M)` has, as its
coordinate along the top cell (`TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv`),
the value of `w` on the local class
(`TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv_singularCohomologyπ`). So the
coefficient of a top-degree class that lifts to `Hᵏ⁺¹(X, X ∖ {x}; M)`, for instance a cup product
of two classes vanishing on open sets that together cover `X ∖ {x}`, is determined by the lift near
`x`. This is how the Hopf invariant of `f` is read off locally
(`TauCeti.hopfInvariant_eq_singularKronecker`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2 (cellular homology), Section 3.3 (local homology) and Section 4.B (the Hopf
  invariant).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Topology.RelCWComplex

universe u

namespace TauCeti

variable {ι : Type u} [Fintype ι] {n k : ℕ} (h : Fintype.card ι = n + 1 + 1) (hk : n + 1 < k)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))

section Homology

variable (R : Type u) [Ring R]

/-- **The top homology class of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` is the local class of the top cell.** For
`n + 1 < k`, `r : R` and a point `x` of the open `(k + 1)`-cell, the image of `r` times the homology
class of the `(k + 1)`-cell in the local homology `Hₖ₊₁(X, X ∖ {x}; R)` is `r` times the local class
of that cell at `x`. -/
theorem singularHomologyπ_sphereMappingConeSingularHomologyTopCellLinearEquiv_symm
    (x : sphereMappingCone f)
    (hx : letI := sphereMappingConeCWComplex h hk.le f
      (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))) ∈
        openCell (k + 1) (sphereMappingConeTopCell h hk.le f)) (r : R) :
    letI := sphereMappingConeCWComplex h hk.le f
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of (sphereMappingCone f)))).singularHomologyπ
        (ModuleCat.of R R) (k + 1)
        ((sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk f).symm r) =
      r • complexCellLocalClass (sphereMappingCone f) (ModuleCat.of R R) x hx 1 := by
  let _ := sphereMappingConeCWComplex h hk.le f
  have := finite_sphereMappingConeCWComplex h hk.le f
  let K := cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)
  let z := K.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (k + 1)).symm
    (r • cellularChainBasis _ R (k + 1) (sphereMappingConeTopCell h hk.le f))) k
    (by simp) (by rw [cellularChainComplex_sphereMappingCone_d_top_eq_zero h R hk]; simp)
  rw [sphereMappingConeSingularHomologyTopCellLinearEquiv_symm_apply h R hk f r z
      (K.iCycles_moduleCatCyclesMk _ _ _ _ _),
    singularHomologyπ_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ _ R x hx z
      (K.iCycles_moduleCatCyclesMk _ _ _ _ _), map_smul, Module.Basis.repr_self,
    smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

end Homology

section Cohomology

variable (R : Type u) [CommRing R]

/-- **Top classes of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` are read off in local cohomology.** For `n + 1 < k`, a point
`x` of the open `(k + 1)`-cell and a relative class `w ∈ Hᵏ⁺¹(X, X ∖ {x}; M)`, the image of `w` in
`Hᵏ⁺¹(X; M)` corresponds under `TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv` to
the value of `w` on the local class of the `(k + 1)`-cell at `x`. -/
theorem sphereMappingConeSingularCohomologyTopCellLinearEquiv_singularCohomologyπ
    (M : ModuleCat.{u} R) (x : sphereMappingCone f)
    (hx : letI := sphereMappingConeCWComplex h hk.le f
      (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))) ∈
        openCell (k + 1) (sphereMappingConeTopCell h hk.le f))
    (w : (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of (sphereMappingCone f)))).singularCohomology
      (ModuleCat.of R R) R M (k + 1)) :
    sphereMappingConeSingularCohomologyTopCellLinearEquiv h hk f R M
        ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of (sphereMappingCone f)))).singularCohomologyπ
          (ModuleCat.of R R) R M (k + 1) w) =
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of (sphereMappingCone f)))).singularKronecker R (k + 1)
        w (letI := sphereMappingConeCWComplex h hk.le f
          complexCellLocalClass (sphereMappingCone f) (ModuleCat.of R R) x hx 1) := by
  rw [sphereMappingConeSingularCohomologyTopCellLinearEquiv_apply]
  refine (TopPair.singularKronecker_singularCohomologyπ_apply
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of (sphereMappingCone f)))) R (k + 1) w _).trans ?_
  rw [singularHomologyπ_sphereMappingConeSingularHomologyTopCellLinearEquiv_symm h hk f R x hx,
    one_smul]

end Cohomology

end TauCeti
