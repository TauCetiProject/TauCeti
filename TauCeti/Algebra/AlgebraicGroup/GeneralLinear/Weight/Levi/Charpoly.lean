/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.DiagonalTorus
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Discriminant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable

/-!
# The characteristic polynomial of the generic matrix of a weight Levi

Let `w : Fin N → ℤ` be a weight and let `M ⊆ GL_N` be its weight Levi, the group scheme of the
invertible matrices whose entry `(i, j)` vanishes when `w i ≠ w j`. It contains the diagonal torus
`T`. This file computes the characteristic polynomials of the diagonal blocks of the generic matrix
of `M` on `T`, shows that the generic matrix has nonzero discriminant, and conjugates the points of
`M` with split separable characteristic polynomial into `T`.

## Main declarations

* `exists_eq_mul_mapDomain_weightLeviDiagonalCoordinateMap_mul_inv_of_separable`, in the namespace
  `TauCeti.GeneralLinear`: a point of `M` with values in a field, whose characteristic
  polynomial splits and is separable, is conjugate in `M` to a point of `T`.
* `TauCeti.GeneralLinear.discr_weightLeviGenericMatrix_ne_zero`: the generic matrix of `M` has
  nonzero discriminant.
* `weightLeviDiagonalCoordinateMap_coeff_charpoly_toSquareBlock_weightLeviGenericMatrix`, in the
  namespace `TauCeti.GeneralLinear`: the characteristic polynomials of the blocks on `T`.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS **25** (1965),
  §6.
-/

public section

open WithConv Polynomial

namespace TauCeti.GeneralLinear

universe u

variable {R : Type u} [CommRing R] {N : ℕ} (w : Fin N → ℤ)

/-- **A point of a weight Levi with values in a field, whose characteristic polynomial splits and is
separable, is conjugate, inside the Levi, to a point of the diagonal torus.** -/
theorem exists_eq_mul_mapDomain_weightLeviDiagonalCoordinateMap_mul_inv_of_separable
    {L : Type*} [Field L] [Algebra R L] (x : WithConv (weightLeviCoordinateHopfAlgebra R w →ₐ[R] L))
    (hs : ((weightLeviGenericMatrix R w).map x.ofConv).charpoly.Splits)
    (hx : ((weightLeviGenericMatrix R w).map x.ofConv).charpoly.Separable) :
    ∃ g s, x = g * (weightLeviDiagonalCoordinateMap R w).hom.mapDomain s * g⁻¹ := by
  rw [map_weightLeviGenericMatrix] at hs hx
  obtain ⟨P, d, hP, hPd⟩ :=
    Matrix.exists_forall_apply_eq_zero_and_mul_eq_mul_diagonal_of_separable _ hs hx w
      fun i j ↦ (mem_leviSubgroup w).mp (weightLeviPointsMulEquiv w x).prop i j
  have hd := Matrix.isUnit_of_mul_eq_mul_diagonal (Units.isUnit _) hPd
  refine ⟨(weightLeviPointsMulEquiv w).symm ⟨P, (mem_leviSubgroup w).mpr hP⟩,
    SplitTorus.pointsMulEquiv.symm fun i ↦ (hd i.down).unit,
    (weightLeviPointsMulEquiv w).injective (Subtype.ext (Units.ext ?_))⟩
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, Subgroup.coe_mul, Subgroup.coe_inv,
    Units.val_mul]
  rw [coe_weightLeviPointsMulEquiv_mapDomain_weightLeviDiagonalCoordinateMap,
    MulEquiv.apply_symm_apply]
  simp only [IsUnit.unit_spec]
  rw [← hPd, mul_assoc, Units.mul_inv, mul_one]

/-- The generic matrix of a weight Levi has nonzero discriminant over every nontrivial ring, since
it has nonzero discriminant on the diagonal torus. -/
theorem discr_weightLeviGenericMatrix_ne_zero [Nontrivial R] :
    (weightLeviGenericMatrix R w).discr ≠ 0 := by
  refine ne_zero_of_map (f := RingHomClass.toRingHom (weightLeviDiagonalCoordinateMap R w).hom) ?_
  rw [← Matrix.discr_map, RingHom.coe_coe,
    map_weightLeviGenericMatrix_weightLeviDiagonalCoordinateMap,
    ← map_genericMatrix_diagonalTorusCoordinateMap]
  exact discr_map_genericMatrix_diagonalTorusCoordinateMap_ne_zero

/-- On the diagonal torus, the characteristic polynomial of the block of the generic matrix of
weight `k` is the product of the `X - t i` over the coordinates `t i` with `w i = k`. -/
theorem weightLeviDiagonalCoordinateMap_coeff_charpoly_toSquareBlock_weightLeviGenericMatrix
    (k : ℤ) (n : ℕ) :
    (weightLeviDiagonalCoordinateMap R w).hom
        (((weightLeviGenericMatrix R w).toSquareBlock w k).charpoly.coeff n) =
      (∏ i : {i // w i = k}, (X - C (MonoidAlgebra.single (Multiplicative.ofAdd
        (Finsupp.single (ULift.up (i : Fin N)) (1 : ℤ))) (1 : R)))).coeff n := by
  rw [Matrix.map_charpoly_coeff, ← Matrix.map_toSquareBlock,
    map_weightLeviGenericMatrix_weightLeviDiagonalCoordinateMap, ← Matrix.charpoly_diagonal,
    Matrix.toSquareBlock_def, Matrix.toBlock_diagonal_self]

end TauCeti.GeneralLinear
