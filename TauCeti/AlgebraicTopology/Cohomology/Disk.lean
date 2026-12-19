/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.DiskSphere

/-!
# The relative singular cohomology of a disk modulo its boundary

For a projective module `R` over a commutative ring `k`, the relative singular homology of the
disk pair `(Dⁿ, Sⁿ⁻¹)` with coefficients in `R` is `R` in degree `n` and zero otherwise
(`TauCeti.singularHomologyDiskBoundaryPairIso`,
`TauCeti.isZero_singularHomology_diskBoundaryPair_of_ne`).
It is projective in every degree, so the relative universal coefficient theorem
(`TopPair.singularKroneckerEquivOfProjectiveHomology`) computes the relative cohomology with values
in every module `M`, with no Ext term:

* `Hʲ(Dⁿ, Sⁿ⁻¹; R, M) = 0` for `j ≠ n` (`TauCeti.isZero_singularCohomology_diskBoundaryPair_of_ne`);
* `Hⁿ(Dⁿ, Sⁿ⁻¹; R, M) ≃ (R ⟶ M)`, by evaluation on the image of `R` in `Hₙ(Dⁿ, Sⁿ⁻¹; R)`
  (`TauCeti.singularCohomologyDiskBoundaryPairEquiv`), and for `R = k`,
  `Hⁿ(Dⁿ, Sⁿ⁻¹; k, M) ≅ M` (`TauCeti.singularCohomologyDiskBoundaryPairIso`), naturally in `M`
  (`TauCeti.singularCohomologyDiskBoundaryPairIso_hom_naturality`).

This is the cohomological counterpart of `TauCeti.AlgebraicTopology.Singular.DiskSphere`, and the
disk computation behind cellular cohomology: the characteristic maps of the `n`-cells of a CW
complex compare the relative cohomology of consecutive skeleta with that of a disjoint union of
disk pairs.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.1, Theorem 3.2 (universal coefficients) and
  Theorem 3.5 (cellular cohomology).
-/

public section

noncomputable section

open CategoryTheory Limits

universe w

namespace TauCeti

section Projective

variable {k : Type*} [CommRing k] (R M : ModuleCat.{w} k) [Module.Projective k R]

/-- The relative singular homology of a disk pair with projective coefficients is projective in
every degree: it is the coefficient module in the dimension of the disk and zero otherwise. -/
instance projective_singularHomology_diskBoundaryPair (n j : ℕ) :
    Projective ((diskBoundaryPair.{w} n).singularHomology R j) := by
  rcases eq_or_ne j n with rfl | hj
  · exact Projective.of_iso (singularHomologyDiskBoundaryPairIso R j).symm inferInstance
  · exact (isZero_singularHomology_diskBoundaryPair_of_ne R hj).projective

/-- **The relative cohomology of a disk vanishes outside its dimension**: for a projective module
`R`, `Hʲ(Dⁿ, Sⁿ⁻¹; R, M) = 0` for `j ≠ n` and every module `M`. -/
theorem isZero_singularCohomology_diskBoundaryPair_of_ne {n j : ℕ} (hj : j ≠ n) :
    IsZero ((diskBoundaryPair.{w} n).singularCohomology R k M j) := by
  have : Subsingleton ((diskBoundaryPair.{w} n).singularHomology R j ⟶ M) :=
    ⟨(isZero_singularHomology_diskBoundaryPair_of_ne R hj).eq_of_src⟩
  have := ((diskBoundaryPair.{w} n).singularKroneckerEquivOfProjectiveHomology R M j).toEquiv
    |>.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- **The relative cohomology of a disk in its dimension**: for a projective module `R`,
`Hⁿ(Dⁿ, Sⁿ⁻¹; R, M) ≃ (R ⟶ M)`, by the relative Kronecker map followed by precomposition with the
identification `R ≅ Hₙ(Dⁿ, Sⁿ⁻¹; R)` of `TauCeti.singularHomologyDiskBoundaryPairIso`. -/
def singularCohomologyDiskBoundaryPairEquiv (n : ℕ) :
    (diskBoundaryPair.{w} n).singularCohomology R k M n ≃ₗ[k] (R ⟶ M) :=
  (diskBoundaryPair.{w} n).singularKroneckerEquivOfProjectiveHomology R M n ≪≫ₗ
    Linear.homCongr k (singularHomologyDiskBoundaryPairIso R n) (Iso.refl M)

/-- `TauCeti.singularCohomologyDiskBoundaryPairEquiv` evaluates the Kronecker map of a class on
the image of `R` in `Hₙ(Dⁿ, Sⁿ⁻¹; R)`. -/
@[simp]
lemma singularCohomologyDiskBoundaryPairEquiv_apply (n : ℕ)
    (α : (diskBoundaryPair.{w} n).singularCohomology R k M n) :
    singularCohomologyDiskBoundaryPairEquiv R M n α =
      (singularHomologyDiskBoundaryPairIso R n).inv ≫
        (diskBoundaryPair.{w} n).singularKronecker k n α := by
  simp [singularCohomologyDiskBoundaryPairEquiv, Linear.homCongr_apply]

end Projective

section Ring

variable {k : Type w} [CommRing k] (M : ModuleCat.{w} k)

/-- **The relative cohomology of a disk in its dimension with coefficients in the ring**:
`Hⁿ(Dⁿ, Sⁿ⁻¹; k, M) ≅ M`, the value of the Kronecker map of a class on the image of `1` under the
identification `k ≅ Hₙ(Dⁿ, Sⁿ⁻¹; k)`. -/
def singularCohomologyDiskBoundaryPairIso (n : ℕ) :
    (diskBoundaryPair.{w} n).singularCohomology (ModuleCat.of k k) k M n ≅ M :=
  (singularCohomologyDiskBoundaryPairEquiv (ModuleCat.of k k) M n ≪≫ₗ
    ModuleCat.homLinearEquiv ≪≫ₗ LinearMap.ringLmapEquivSelf k k M).toModuleIso

/-- `TauCeti.singularCohomologyDiskBoundaryPairIso` sends a class to the value of its Kronecker map
on the image of `1` in `Hₙ(Dⁿ, Sⁿ⁻¹; k)`. -/
lemma singularCohomologyDiskBoundaryPairIso_hom_apply (n : ℕ)
    (α : (diskBoundaryPair.{w} n).singularCohomology (ModuleCat.of k k) k M n) :
    (singularCohomologyDiskBoundaryPairIso M n).hom α =
      ((diskBoundaryPair.{w} n).singularKronecker k n α)
        ((singularHomologyDiskBoundaryPairIso (ModuleCat.of k k) n).inv (1 : k)) := by
  simp only [singularCohomologyDiskBoundaryPairIso, LinearEquiv.toModuleIso_hom,
    ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    singularCohomologyDiskBoundaryPairEquiv_apply, LinearMap.ringLmapEquivSelf_apply]
  -- `ModuleCat.homLinearEquiv` is the underlying linear map; it has no apply lemma.
  rfl

/-- **The identification `Hⁿ(Dⁿ, Sⁿ⁻¹; k, M) ≅ M` is natural in `M`**: changing the cochain values
by postcomposition with `g : M ⟶ N` corresponds to `g`. -/
@[reassoc]
theorem singularCohomologyDiskBoundaryPairIso_hom_naturality {N : ModuleCat.{w} k} (g : M ⟶ N)
    (n : ℕ) :
    HomologicalComplex.homologyMap
        (((diskBoundaryPair.{w} n).singularChainComplex (ModuleCat.of k k)).linearYonedaObjMap k g)
        n ≫ (singularCohomologyDiskBoundaryPairIso N n).hom =
      (singularCohomologyDiskBoundaryPairIso M n).hom ≫ g := by
  ext α
  simp only [ModuleCat.comp_apply, singularCohomologyDiskBoundaryPairIso_hom_apply,
    TopPair.singularKronecker_coefficient_naturality]

end Ring

end TauCeti
