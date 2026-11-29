/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
public import TauCeti.NumberTheory.IntegralLattice.Localization.Basic
import TauCeti.LinearAlgebra.FiniteBilinearModule.Primary.Component
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Refinement
import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Classification

/-!
# Classification of odd-prime localizations by discriminant forms

For nondegenerate integral lattices `L, M` and an odd prime `p`, `L_p ≃ M_p` is classified by equal
rank, equal `p`-adic determinant square class, and isometric `p`-primary discriminant bilinear
(`TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_nonempty_isometry_primaryComponent`) or,
for even lattices, quadratic
(`TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_primaryDiscriminantQuadratic`) modules,
together with their equal-determinant specializations.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.9, §1.16.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
-/

public section

open AddCommGroup Function Module

namespace TauCeti.IntegralLattice

/-! ### Local isometry from rank, determinant, and `p`-primary discriminant form -/

/-- When two nondegenerate integral lattices have equal signed determinants, their localizations at
an odd prime `p` are isometric if and only if they have the same rank and isometric `p`-primary
discriminant bilinear modules. -/
theorem localIntegralForm_equivalent_iff_primaryDiscriminantBilinear_of_determinant_eq
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (L : IntegralLattice V) (M : IntegralLattice W) [L.IsNondegenerate] [M.IsNondegenerate]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hdet : L.determinant = M.determinant) :
    (L.localIntegralForm p).Equivalent (M.localIntegralForm p) ↔ finrank ℤ L = finrank ℤ M ∧
      Nonempty (FiniteBilinearModule.Isometry
        (L.discriminantBilinearModule.restrict (primaryComponent L.discriminantBilinearModule p))
        (M.discriminantBilinearModule.restrict
          (primaryComponent M.discriminantBilinearModule p))) := by
  rw [localIntegralForm_equivalent_iff_nonempty_isometry_primaryComponent hp]
  simp [hdet, IsSquare.mul_self]

/-- **Odd-prime local classification for even lattices by the discriminant quadratic form.** At an
odd prime `p`, the integral localizations `L_p` and `M_p` of two even nondegenerate integral
lattices are isometric if and only if `L` and `M` have the same rank, their signed determinants
agree modulo squares in `ℤ_p`, and the `p`-primary components of their discriminant quadratic
modules are isometric. -/
theorem localIntegralForm_equivalent_iff_primaryDiscriminantQuadratic
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (L : IntegralLattice V) (M : IntegralLattice W) [L.IsNondegenerate] [M.IsNondegenerate]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hL : L.IsEven) (hM : M.IsEven) :
    (L.localIntegralForm p).Equivalent (M.localIntegralForm p) ↔
      finrank ℤ L = finrank ℤ M ∧ IsSquare ((L.determinant : ℤ_[p]) * (M.determinant : ℤ_[p])) ∧
        Nonempty (FiniteQuadraticModule.Isometry
          ((L.discriminantQuadraticModule hL).restrict
            (primaryComponent (L.discriminantQuadraticModule hL) p))
          ((M.discriminantQuadraticModule hM).restrict
            (primaryComponent (M.discriminantQuadraticModule hM) p))) := by
  rw [localIntegralForm_equivalent_iff_nonempty_isometry_primaryComponent hp,
    ← L.discriminantQuadraticModule_toFiniteBilinearModule hL,
    ← M.discriminantQuadraticModule_toFiniteBilinearModule hM,
    ← FiniteQuadraticModule.restrict_toFiniteBilinearModule,
    ← FiniteQuadraticModule.restrict_toFiniteBilinearModule,
    FiniteQuadraticModule.nonempty_isometry_iff_bilinear_isometry_of_odd
      ((L.discriminantQuadraticModule hL).odd_natCard_restrict_primaryComponent Fact.out hp)]

/-- When two even nondegenerate integral lattices have equal signed determinants, their
localizations at an odd prime `p` are isometric if and only if they have the same rank and
isometric `p`-primary discriminant quadratic modules. -/
theorem localIntegralForm_equivalent_iff_primaryDiscriminantQuadratic_of_determinant_eq
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (L : IntegralLattice V) (M : IntegralLattice W) [L.IsNondegenerate] [M.IsNondegenerate]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hL : L.IsEven) (hM : M.IsEven)
    (hdet : L.determinant = M.determinant) :
    (L.localIntegralForm p).Equivalent (M.localIntegralForm p) ↔ finrank ℤ L = finrank ℤ M ∧
      Nonempty (FiniteQuadraticModule.Isometry
        ((L.discriminantQuadraticModule hL).restrict
          (primaryComponent (L.discriminantQuadraticModule hL) p))
        ((M.discriminantQuadraticModule hM).restrict
          (primaryComponent (M.discriminantQuadraticModule hM) p))) := by
  rw [localIntegralForm_equivalent_iff_primaryDiscriminantQuadratic L M hp hL hM]
  simp [hdet, IsSquare.mul_self]

end TauCeti.IntegralLattice
