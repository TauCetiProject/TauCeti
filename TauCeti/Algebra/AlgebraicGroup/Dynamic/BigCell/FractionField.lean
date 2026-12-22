/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
import TauCeti.AlgebraicGeometry.AffineScheme.OpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Irreducible
import TauCeti.RingTheory.RegularLocalRing.Normal

/-!
# Functions on the dynamic big cell are fractions of functions on the group

Let `λ` be a cocharacter of a smooth affine group `G` over a field. Multiplication
`U_G(λ) × P_G(-λ) → G` is an open immersion onto the dynamic big cell, so functions on `G` restrict
to functions on the cell. This file compares the two rings of functions, for this order of the
factors and for the order `P_G(-λ) × U_G(λ) → G`.

* Every function on the cell is a quotient of functions on `G`.
* If a positive power of a function on the cell extends to `G`, then the function itself extends to
  `G`. The proof takes no root in the base field, and the exponent may be divisible by its
  characteristic.
* If `G` is connected, then the functions on the cell form a domain. So do the functions on `G`, by
  `TauCeti.isDomain_of_smooth`; hence the functions on the cell lie in the field of rational
  functions on `G`.

For example, a character of the Levi subgroup `Z_G(λ)` defines a function on the cell, which in
general does not extend to `G`. By the second statement it extends as soon as a positive power of it
does.

## Main results

* `BialgHom.exists_bigCellCoordinateMap_mul_eq` and
  `BialgHom.exists_parabolicBigCellCoordinateMap_mul_eq`: functions on the cell are fractions.
* `BialgHom.mem_range_bigCellCoordinateMap_of_pow_mem_range` and
  `BialgHom.mem_range_parabolicBigCellCoordinateMap_of_pow_mem_range`: a function on the cell with a
  positive power that extends to `G` extends to `G`.
* `BialgHom.isDomain_bigCell` and `BialgHom.isDomain_parabolicBigCell`: for connected `G`, the
  functions on the cell form a domain.

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
* J. E. Humphreys, *Linear Algebraic Groups*, §31.4.
-/

public section

open scoped TensorProduct

universe u

namespace BialgHom

open TauCeti TauCeti.Cocharacter

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
variable (l : H →ₐc[k] LaurentPolynomial k)

omit [Algebra.Smooth k H] in
/-- The product of two closed subgroups has a nonzero coordinate ring. -/
private theorem nontrivial_quotient_tensorProduct (I J : HopfIdeal k H) :
    Nontrivial ((H ⧸ I.toIdeal) ⊗[k] (H ⧸ J.toIdeal)) :=
  have : Nontrivial (H ⧸ I.toIdeal) := Bialgebra.nontrivial k
  have : Nontrivial (H ⧸ J.toIdeal) := Bialgebra.nontrivial k
  inferInstance

/-- Every function on the dynamic big cell `U_G(λ) × P_G(-λ)` of a smooth affine group `G` over a
field is a quotient of functions on `G`. -/
theorem exists_bigCellCoordinateMap_mul_eq
    (a : (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)) :
    ∃ r s : H, s ≠ 0 ∧ l.bigCellCoordinateMap s * a = l.bigCellCoordinateMap r := by
  have := l.isOpenImmersion_specMap_bigCellCoordinateMap
  have := nontrivial_quotient_tensorProduct l.unipotentDefiningHopfIdeal
    (parabolicDefiningHopfIdeal l.oppositeCocharacter)
  obtain ⟨r, s, hs, h⟩ :=
    l.bigCellCoordinateMap.toRingHom.exists_map_ne_zero_mul_eq_of_isOpenImmersion a
  exact ⟨r, s, ne_zero_of_map hs, h⟩

/-- Every function on the dynamic big cell `P_G(-λ) × U_G(λ)` of a smooth affine group `G` over a
field is a quotient of functions on `G`. -/
theorem exists_parabolicBigCellCoordinateMap_mul_eq
    (a : (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[k]
      (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)) :
    ∃ r s : H, s ≠ 0 ∧
      l.parabolicBigCellCoordinateMap s * a = l.parabolicBigCellCoordinateMap r := by
  have := l.isOpenImmersion_specMap_parabolicBigCellCoordinateMap
  have := nontrivial_quotient_tensorProduct (parabolicDefiningHopfIdeal l.oppositeCocharacter)
    l.unipotentDefiningHopfIdeal
  obtain ⟨r, s, hs, h⟩ :=
    l.parabolicBigCellCoordinateMap.toRingHom.exists_map_ne_zero_mul_eq_of_isOpenImmersion a
  exact ⟨r, s, ne_zero_of_map hs, h⟩

/-- Let `G` be a smooth affine group over a field. A function on the dynamic big cell
`U_G(λ) × P_G(-λ)` with a positive power that extends to `G` extends to `G`. -/
theorem mem_range_bigCellCoordinateMap_of_pow_mem_range
    {a : (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)} {n : ℕ} (hn : n ≠ 0)
    (ha : a ^ n ∈ l.bigCellCoordinateMap.range) : a ∈ l.bigCellCoordinateMap.range := by
  have := l.isOpenImmersion_specMap_bigCellCoordinateMap
  have : IsRegularRing H := IsRegularRing.of_smooth (R := k)
  exact l.bigCellCoordinateMap.toRingHom.mem_range_of_pow_mem_range_of_isOpenImmersion
    (fun _ _ ↦ ⟨inferInstance, inferInstance⟩) hn ha

/-- Let `G` be a smooth affine group over a field. A function on the dynamic big cell
`P_G(-λ) × U_G(λ)` with a positive power that extends to `G` extends to `G`. -/
theorem mem_range_parabolicBigCellCoordinateMap_of_pow_mem_range
    {a : (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[k]
      (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)} {n : ℕ} (hn : n ≠ 0)
    (ha : a ^ n ∈ l.parabolicBigCellCoordinateMap.range) :
    a ∈ l.parabolicBigCellCoordinateMap.range := by
  have := l.isOpenImmersion_specMap_parabolicBigCellCoordinateMap
  have : IsRegularRing H := IsRegularRing.of_smooth (R := k)
  exact l.parabolicBigCellCoordinateMap.toRingHom.mem_range_of_pow_mem_range_of_isOpenImmersion
    (fun _ _ ↦ ⟨inferInstance, inferInstance⟩) hn ha

section Connected

variable [ConnectedSpace (PrimeSpectrum H)]

/-- The functions on the dynamic big cell `U_G(λ) × P_G(-λ)` of a smooth connected affine group over
a field form a domain. -/
theorem isDomain_bigCell :
    IsDomain ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)) := by
  have := l.isOpenImmersion_specMap_bigCellCoordinateMap
  have := nontrivial_quotient_tensorProduct l.unipotentDefiningHopfIdeal
    (parabolicDefiningHopfIdeal l.oppositeCocharacter)
  have : IsDomain H := isDomain_of_smooth k
  exact l.bigCellCoordinateMap.toRingHom.isDomain_of_isOpenImmersion

/-- The functions on the dynamic big cell `P_G(-λ) × U_G(λ)` of a smooth connected affine group over
a field form a domain. -/
theorem isDomain_parabolicBigCell :
    IsDomain ((H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[k]
      (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)) := by
  have := l.isDomain_bigCell
  exact l.bigCellInversionAlgEquiv.symm.toMulEquiv.isDomain _

end Connected

end BialgHom
