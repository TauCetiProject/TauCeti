/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointFunctions
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Functions
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.PointFunctions

/-!
# Coordinate functions on the symplectic group

Over a commutative ring `k`, the matrix group `Sp₂ᵣ(k)` is the group of `k`-points of the algebraic
group `Sp₂ᵣ`. A symplectic matrix has determinant one, so the coordinate functions of `Sp₂ᵣ` are the
polynomials in the matrix entries. In particular these polynomials are stable under `g ↦ g⁻¹`.

## Main definitions

* `TauCeti.Symplectic.symplecticGroupMulEquivPoints`: symplectic matrices are the points of `Sp₂ᵣ`.

## Main results

* `TauCeti.Symplectic.pointFunctions_symplecticGroupMulEquivPoints`: the coordinate functions on
  `Sp₂ᵣ(k)` are the polynomials in the matrix entries.
* `TauCeti.Symplectic.comp_inv_mem_polynomialFunctions`: they are stable under inversion.
-/

public section

open Matrix WithConv

namespace TauCeti.Symplectic

variable (k : Type*) [CommRing k] (r : ℕ)

/-- **Symplectic matrices are the points of `Sp₂ᵣ`**: the group `Matrix.symplecticGroup (Fin r) k`
is the group of `k`-valued points of the coordinate Hopf algebra of `Sp₂ᵣ`. -/
noncomputable def symplecticGroupMulEquivPoints :
    Matrix.symplecticGroup (Fin r) k ≃* WithConv (coordinateHopfAlgebra k r →ₐ[k] k) :=
  ((pointsMulEquivGLSymplectic k r (A := k)).trans
    (GLSymplectic.mulEquivSymplecticGroup (Fin r) k)).symm

variable {r}

/-- The point named by a symplectic matrix `g` takes the generic matrix to `g`. -/
theorem symplecticGroupMulEquivPoints_apply_genericMatrix (g : Matrix.symplecticGroup (Fin r) k)
    (i j : Fin r ⊕ Fin r) :
    (symplecticGroupMulEquivPoints k r g).ofConv ((coordinateMap k r).hom
      (GeneralLinear.genericMatrix k (r + r) (finSumFinEquiv i) (finSumFinEquiv j))) =
        (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) k) i j := by
  obtain ⟨p, rfl⟩ := (symplecticGroupMulEquivPoints k r).symm.surjective g
  rw [MulEquiv.apply_symm_apply, GeneralLinear.genericMatrix_apply,
    ← pointsMulEquiv_apply_entry k r p]
  have h := congr(($(coe_pointsMulEquivGLSymplectic k r (A := k) p) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) k) i j)
  simpa [symplecticGroupMulEquivPoints] using h.symm

variable (r)

/-- **The coordinate functions on the symplectic group are the polynomials in the matrix
entries.** -/
theorem pointFunctions_symplecticGroupMulEquivPoints :
    HopfAlgebra.pointFunctions (symplecticGroupMulEquivPoints k r) =
      (Matrix.symplecticGroup (Fin r) k).polynomialFunctions := by
  ext a
  rw [Submonoid.mem_polynomialFunctions]
  refine GeneralLinear.mem_pointFunctions_iff_exists_eval_eq (G := Matrix.symplecticGroup (Fin r) k)
    ((coordinateMap k r).hom :
      GeneralLinear.coordinateHopfAlgebra k (r + r) →ₐ[k] coordinateHopfAlgebra k r)
    ?_ finSumFinEquiv (fun g ↦ (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) k))
    (symplecticGroupMulEquivPoints_apply_genericMatrix k) fun g ↦ ?_
  · rw [coordinateMap_def]
    exact CommHopfAlgCat.mkQuotient_surjective _ _
  · rw [det_submatrix_equiv_self, SymplecticGroup.det_eq_one g.property]

variable {k r}

/-- The polynomial functions on the symplectic group are stable under inversion. -/
theorem comp_inv_mem_polynomialFunctions {a : Matrix.symplecticGroup (Fin r) k → k}
    (ha : a ∈ (Matrix.symplecticGroup (Fin r) k).polynomialFunctions) :
    (fun g ↦ a g⁻¹) ∈ (Matrix.symplecticGroup (Fin r) k).polynomialFunctions := by
  rw [← pointFunctions_symplecticGroupMulEquivPoints] at ha ⊢
  exact HopfAlgebra.comp_inv_mem_pointFunctions ha

end TauCeti.Symplectic
