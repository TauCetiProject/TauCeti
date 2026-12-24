/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Basis
public import TauCeti.Algebra.Lie.Presentation.Serre.Injective
import TauCeti.Algebra.Lie.Chevalley.Frame.Components

/-!
# Serre's presentation of the derived ideal of a rational Chevalley Lie algebra

Let `P` be a finite root datum with finitely generated cocharacter lattice, `b` a base of `P` and
`c` a table of Chevalley constants. The derived ideal of the rational Chevalley Lie algebra
`ℚ ⊗ ChevalleyLieAlgebra c` is presented by Serre's relations for the transposed Cartan matrix of
`b`. The root system may be reducible, and the root datum may have a central torus.

The derived ideal is Killing (`RootPairing.ChevalleyLieAlgebra.isKilling_derivedSeries_one`), and
the root vectors of the simple roots and of their negatives form a `LieAlgebra.Basis` of it with
matrix `b.cartanMatrix` (`RootPairing.Base.chevalleyLieBasis`), so Serre's theorem
(`LieAlgebra.Basis.serreLiftEquiv`) applies.

## Main definitions

* `RootPairing.Base.serreDerivedEquiv`: the presentation of the derived ideal by Serre's relations.

## References

* [J.P. Serre, *Complex Semisimple Lie Algebras*][serre1965], chapter VI, §4 and appendix
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972],
  §§18, 25
-/

public section

open LieAlgebra TauCeti TensorProduct
open scoped Matrix

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  (b : P.Base) (c : P.ChevalleyConstants) [Module.Finite ℤ Y]

/-- **The derived ideal of the rational Chevalley Lie algebra is presented by Serre's relations**
for the transposed Cartan matrix of a base, for every table `c` of Chevalley constants of a finite
root datum with finitely generated cocharacter lattice `Y`. The generators go to the coroots and the
root vectors of the simple roots and their negatives. -/
noncomputable def serreDerivedEquiv [DecidableEq b.support] :
    Matrix.ToLieAlgebra ℚ b.cartanMatrixᵀ ≃ₗ⁅ℚ⁆
      derivedSeries ℚ (ℚ ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1 :=
  -- The derived ideal is spanned by the finitely many coroots and root vectors.
  have : Module.Finite ℚ (derivedSeries ℚ (ℚ ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1) :=
    .of_fg <| ChevalleyLieAlgebra.derivedSeries_one_eq_span c ℚ ▸
      Submodule.fg_span ((Set.finite_range _).union (Set.finite_range _))
  (b.chevalleyLieBasis c).serreLiftEquiv (by simp)

section SerreDerivedEquiv

variable [DecidableEq b.support] (i : b.support)

@[simp]
theorem serreDerivedEquiv_serreH :
    b.serreDerivedEquiv c (serreH ℚ b.cartanMatrixᵀ i) = c.derivedCoroot i := by
  simp [serreDerivedEquiv]

@[simp]
theorem serreDerivedEquiv_serreE :
    b.serreDerivedEquiv c (serreE ℚ b.cartanMatrixᵀ i) = c.derivedRoot i := by
  simp [serreDerivedEquiv]

@[simp]
theorem serreDerivedEquiv_serreF :
    b.serreDerivedEquiv c (serreF ℚ b.cartanMatrixᵀ i) =
      c.derivedRoot (P.reflectionPerm i i) := by
  simp [serreDerivedEquiv]

@[simp]
theorem serreDerivedEquiv_symm_derivedCoroot :
    (b.serreDerivedEquiv c).symm (c.derivedCoroot i) = serreH ℚ b.cartanMatrixᵀ i :=
  (b.serreDerivedEquiv c).symm_apply_eq.2 (b.serreDerivedEquiv_serreH c i).symm

@[simp]
theorem serreDerivedEquiv_symm_derivedRoot :
    (b.serreDerivedEquiv c).symm (c.derivedRoot i) = serreE ℚ b.cartanMatrixᵀ i :=
  (b.serreDerivedEquiv c).symm_apply_eq.2 (b.serreDerivedEquiv_serreE c i).symm

@[simp]
theorem serreDerivedEquiv_symm_derivedRoot_reflectionPerm :
    (b.serreDerivedEquiv c).symm (c.derivedRoot (P.reflectionPerm i i)) =
      serreF ℚ b.cartanMatrixᵀ i :=
  (b.serreDerivedEquiv c).symm_apply_eq.2 (b.serreDerivedEquiv_serreF c i).symm

end SerreDerivedEquiv

end RootPairing.Base
