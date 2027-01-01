/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.MeasureTheory.Group.AveragedConstantTerm
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal

/-!
# Averaged constant terms on the general linear group

Let `N` be the group of upper unitriangular matrices in `GL_n(R)`, for a commutative ring `R`. For
a diagonal matrix `a` and `n ∈ N`, every conjugate of `a n` has the characteristic polynomial of
`a`. So multiplying a function on `GL_n(R)` by a function of the characteristic polynomial
multiplies its averaged constant term at `a` by a scalar.

## Main results

* `MeasureTheory.Measure.averagedConstantTerm_smul_of_charpoly`: on the diagonal torus, the averaged
  constant term of the product with a function of the characteristic polynomial.
-/

public section

open Matrix TauCeti

namespace MeasureTheory.Measure

/-- Let `N` be the group of upper unitriangular matrices in `GL_n`. If `Φ g` depends only on the
characteristic polynomial of `g`, multiplication by `Φ` multiplies the averaged constant term at a
diagonal matrix by the value of `Φ` there. -/
theorem averagedConstantTerm_smul_of_charpoly {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] [MeasurableSpace (GL ι R)] {K : Subgroup (GL ι R)} {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (lam : Measure (upperUnitriangularGroup ι R)) (κ : Measure K) (f : GL ι R → 𝕜) {Φ : GL ι R → E}
    (hΦ : ∀ g h : GL ι R, g.val.charpoly = h.val.charpoly → Φ g = Φ h) (t : ι → Rˣ) :
    lam.averagedConstantTerm κ (fun g ↦ f g • Φ g) (GeneralLinearGroup.diagonal t) =
      lam.averagedConstantTerm κ f (GeneralLinearGroup.diagonal t) •
        Φ (GeneralLinearGroup.diagonal t) := by
  refine averagedConstantTerm_smul_of_forall lam κ f fun k n ↦ hΦ _ _ ?_
  rw [Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj', Units.val_mul,
    GeneralLinearGroup.coe_diagonal_apply]
  exact (UpperUnitriangularGroup.mem_iff.1 n.property).charpoly_diagonal_mul _

end MeasureTheory.Measure
