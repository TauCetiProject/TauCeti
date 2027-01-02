/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointFunctions
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Basic
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Functions
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.PointFunctions

/-!
# Coordinate functions on the special orthogonal group

Over a commutative ring `k`, the matrix group `SOₙ(k)` is the group of `k`-points of the algebraic
group `SOₙ` (`TauCeti.SpecialOrthogonal.pointsMulEquiv`). Its matrices have determinant one, so the
coordinate functions of `SOₙ` are the polynomials in the matrix entries. In particular these
polynomials are stable under `g ↦ g⁻¹`.

## Main results

* `TauCeti.SpecialOrthogonal.pointFunctions_pointsMulEquiv_symm`: the coordinate functions on
  `SOₙ(k)` are the polynomials in the matrix entries.
* `TauCeti.SpecialOrthogonal.comp_inv_mem_polynomialFunctions`: they are stable under inversion.
-/

public section

open Matrix WithConv

-- `Matrix.specialOrthogonalGroup` reads the transpose as a `star`, through the trivial star
-- structure on the commutative coefficient ring, as in `Mathlib.LinearAlgebra.UnitaryGroup`.
attribute [local instance] starRingOfComm

namespace TauCeti.SpecialOrthogonal

variable (k : Type*) [CommRing k] {n : ℕ}

/-- The point named by a special orthogonal matrix `g` takes the generic matrix to `g`. -/
theorem ofConv_pointsMulEquiv_symm_genericMatrix
    (g : Matrix.specialOrthogonalGroup (Fin n) k) (i j : Fin n) :
    ((pointsMulEquiv k n (A := k)).symm g).ofConv
      ((coordinateMap k n).hom (GeneralLinear.genericMatrix k n i j)) =
        (g : Matrix (Fin n) (Fin n) k) i j := by
  obtain ⟨p, rfl⟩ := (pointsMulEquiv k n (A := k)).surjective g
  rw [MulEquiv.symm_apply_apply, ← pointsMulEquiv_coe k n p, GeneralLinear.pointsMulEquiv_apply,
    GeneralLinear.pointToGeneralLinear_apply, coordinateMap_def, CommHopfAlgCat.mkQuotient_apply,
    GeneralLinear.genericMatrix_apply]
  exact (CommHopfAlgCat.quotientPointsHom_apply_apply (GeneralLinear.coordinateHopfAlgebra k n)
    (definingHopfIdeal k n) (CommAlgCat.of k k) p _).symm

variable (n)

/-- **The coordinate functions on the special orthogonal group are the polynomials in the matrix
entries.** -/
theorem pointFunctions_pointsMulEquiv_symm :
    HopfAlgebra.pointFunctions (pointsMulEquiv k n (A := k)).symm =
      (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions := by
  ext a
  rw [Submonoid.mem_polynomialFunctions]
  refine GeneralLinear.mem_pointFunctions_iff_exists_eval_eq
    (G := Matrix.specialOrthogonalGroup (Fin n) k)
    ((coordinateMap k n).hom :
      GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] coordinateHopfAlgebra k n)
    ?_ (.refl _) (fun g ↦ (g : Matrix (Fin n) (Fin n) k))
    (ofConv_pointsMulEquiv_symm_genericMatrix k) fun g ↦ ?_
  · rw [coordinateMap_def]
    exact CommHopfAlgCat.mkQuotient_surjective _ _
  · exact (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).2

variable {k n}

/-- The polynomial functions on the special orthogonal group are stable under inversion. -/
theorem comp_inv_mem_polynomialFunctions {a : Matrix.specialOrthogonalGroup (Fin n) k → k}
    (ha : a ∈ (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions) :
    (fun g ↦ a g⁻¹) ∈ (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions := by
  rw [← pointFunctions_pointsMulEquiv_symm] at ha ⊢
  exact HopfAlgebra.comp_inv_mem_pointFunctions ha

end TauCeti.SpecialOrthogonal
