/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.CentralCharacter
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Degree
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Weight
import TauCeti.Algebra.Coalgebra.Subcoalgebra.Map
import TauCeti.Algebra.Coalgebra.Subcoalgebra.RegularSubcomodule

/-!
# The simple polynomial representations of `GLₙ`

A rational representation of `GLₙ` over a field `k` is *polynomial* when its coaction takes
values in the polynomial matrix coordinates `k[xᵢⱼ] ⊆ O(GLₙ)`, equivalently when it extends,
necessarily uniquely, to a rational representation of the monoid of `n × n` matrices
(`TauCeti.GeneralLinear.existsUnique_matrixMonoidComodule_iff`). The simple representations of
`GLₙ` are classified by their highest weights, the dominant weights `d₁ ≥ ⋯ ≥ dₙ` in `ℤⁿ`. This
file proves that a simple representation is polynomial exactly when its highest weight is
polynomial, that is, has nonnegative entries; as the highest weight is dominant, this is the
single condition `dₙ ≥ 0` on its last entry
(`TauCeti.DominantWeight.isPolynomial_iff_zero_le_detShift`). So the simple polynomial
representations of `GLₙ` are classified by the partitions with at most `n` parts. No
semisimplicity is used: the statement holds in every characteristic.

For the simple representation `L(d)` of highest weight `d`, generated inside the regular
representation by the function `F_d = Δ_c · det ^ dₙ`, the condition says that `L(d)` consists of
polynomial functions. Over every nonzero commutative ring a function `Δ_c · det ^ e`, a product
of leading principal minors times an integer power of the determinant, is a polynomial in the
matrix entries exactly when its weight `c + e` has nonnegative entries
(`TauCeti.GeneralLinear.leadingMinorFunction_mem_range_polynomialCoordinateBialgHom_iff`); the
generator `F_d` of `L(d)` is the case of weight `d`.

A polynomial representation is homogeneous of degree `r` when the scalar matrices `t • 1` act by
`tʳ`, equivalently when it is a comodule over the coalgebra `A(n, r)` of homogeneous polynomial
functions of degree `r` on matrices, the dual of the Schur algebra `S(n, r)`. A simple
representation of highest weight `d` is such a comodule exactly when `d` is polynomial with
`d₁ + ⋯ + dₙ = r`: the simple comodules over `A(n, r)` are classified by the partitions of `r`
with at most `n` parts.

## Main results

* `TauCeti.GeneralLinear.existsUnique_matrixMonoidComodule_iff_isPolynomial_highestDominantWeight`:
  **a simple representation of `GLₙ` is polynomial exactly when its highest weight is.**
* `existsUnique_comoduleFactor_homogeneousSubcoalgebra_iff_isPolynomial_and_sum_eq`, in the
  namespace `TauCeti.GeneralLinear`: a simple representation of `GLₙ` is a comodule over
  `A(n, r)` exactly when its highest weight is polynomial of total degree `r`.
* `TauCeti.GeneralLinear.simpleSubcomodule_toSubmodule_le_range_polynomialCoordinateBialgHom_iff`:
  the simple representation `L(d)` consists of polynomial functions exactly when `d` is
  polynomial.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, Lecture Notes in Math. 830, §§3.2 and 3.5.
* J. C. Jantzen, *Representations of Algebraic Groups* (2nd ed.), Part II, Sections A.3 and A.5.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k] {n : ℕ}

/-! ### The simple representations inside the polynomial functions -/

/-- If the generator `F_d = Δ_c · det ^ e` of the simple representation `L(d)` of `GLₙ` is a
polynomial in the matrix entries, then `L(d)` consists of polynomial functions: it lies in the
image of the coordinate ring of the monoid of `n × n` matrices. -/
private theorem simpleSubcomodule_toSubmodule_le_range_polynomialCoordinateBialgHom
    (d : DominantWeight n)
    (hF : leadingMinorFunction k (leadingMinorExponent fun j : Fin n ↦ d.detShiftShape.rowLen j)
        d.detShift ∈
      LinearMap.range (polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap) :
    (simpleSubcomodule k d).toSubmodule ≤
      LinearMap.range (polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap := by
  -- The polynomial functions form a subrepresentation of the regular representation.
  rw [← Subcoalgebra.map_top_toSubmodule, ← Subcoalgebra.toRegularSubcomodule_toSubmodule,
    Subcomodule.toSubmodule_le_toSubmodule, simpleSubcomodule_le_iff,
    Subcoalgebra.mem_toRegularSubcomodule, ← Subcoalgebra.mem_toSubmodule,
    Subcoalgebra.map_top_toSubmodule]
  exact hF

/-! ### Simple polynomial representations -/

section Simple

variable {k}
variable (L : Type*) [AddCommGroup L] [Module k L] [Comodule k (coordinateHopfAlgebra k n) L]
  [IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) L)]

/-- **A simple representation of `GLₙ` is polynomial exactly when its highest weight is.** Over a
field, a simple rational representation of `GLₙ` extends to a rational representation of the
monoid of `n × n` matrices, necessarily uniquely, if and only if its highest weight
`d₁ ≥ ⋯ ≥ dₙ` has nonnegative entries. -/
theorem existsUnique_matrixMonoidComodule_iff_isPolynomial_highestDominantWeight :
    (∃! σ : Comodule k (MatrixMonoid.coordinateBialgebra k (Fin n)) L,
      (polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap.lTensor L ∘ₗ σ.coact =
        Comodule.coact (R := k) (C := coordinateHopfAlgebra k n)) ↔
      (highestDominantWeight k n L).IsPolynomial := by
  refine ⟨fun h ↦ (DominantWeight.isPolynomial_def _).mpr fun i ↦ ?_, fun h ↦ ?_⟩
  · -- The weights of a polynomial representation are nonnegative, and the highest weight is one.
    rw [highestDominantWeight_val_apply]
    exact toAdd_nonneg_of_weightSpace_ne_bot ((existsUnique_matrixMonoidComodule_iff k n L).mp h)
      (weightSpace_highestWeight_ne_bot k n L) (ULift.up i)
  · -- `L` is isomorphic to `L(d)`, a subrepresentation of the regular representation.
    obtain ⟨φ, hφ⟩ := highestDominantWeight_eq_iff_exists_hom_simpleSubcomodule_bijective.mp
      (rfl : highestDominantWeight k n L = _)
    have hinj := polynomialCoordinateBialgHom_injective k n
    -- The generator `Δ_c · det ^ e` of `L(d)` is polynomial, as `e ≥ 0`, so `L(d)` consists of
    -- polynomial functions.
    have hle := simpleSubcomodule_toSubmodule_le_range_polynomialCoordinateBialgHom k
      (highestDominantWeight k n L)
      (leadingMinorFunction_mem_range_polynomialCoordinateBialgHom k _
        ((DominantWeight.isPolynomial_iff_zero_le_detShift _).mp h))
    refine (polynomialCoordinateBialgHom k n).toCoalgHom.existsUnique_comoduleFactor_of_injective
      hinj φ hφ.injective ((CoalgHom.existsUnique_comoduleFactor_iff_forall_apply_mem_range _ hinj
        (simpleSubcomodule k (highestDominantWeight k n L)).subtype
        (Subcomodule.subtype_injective _)).mpr fun v ↦ ?_)
    rw [Subcomodule.subtype_apply]
    exact hle v.property

/-- **The simple comodules over the homogeneous polynomial functions on matrices.** Over a field,
the coaction of a simple rational representation of `GLₙ` descends, necessarily uniquely, to the
coalgebra `A(n, r)` of homogeneous polynomial functions of degree `r` on `n × n` matrices if and
only if its highest weight `d₁ ≥ ⋯ ≥ dₙ` has nonnegative entries and `d₁ + ⋯ + dₙ = r`. -/
theorem existsUnique_comoduleFactor_homogeneousSubcoalgebra_iff_isPolynomial_and_sum_eq (r : ℕ) :
    (∃! τ : Comodule k (MatrixMonoid.homogeneousSubcoalgebra k (Fin n) r).toSubmodule L,
      ((polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap ∘ₗ
          (MatrixMonoid.homogeneousSubcoalgebra k (Fin n) r).toSubmodule.subtype).lTensor L ∘ₗ
        τ.coact = Comodule.coact (R := k) (C := coordinateHopfAlgebra k n)) ↔
      (highestDominantWeight k n L).IsPolynomial ∧
        ∑ i, (highestDominantWeight k n L).val i = r := by
  rw [existsUnique_comoduleFactor_homogeneousSubcoalgebra_iff,
    ← existsUnique_matrixMonoidComodule_iff,
    existsUnique_matrixMonoidComodule_iff_isPolynomial_highestDominantWeight,
    cocharacterWeightSpace_weightCocharacter_one_eq_top_iff, eq_comm]

end Simple

/-! ### Polynomial functions -/

/-- **The simple representation `L(d)` of `GLₙ` consists of polynomial functions exactly when
`d` is polynomial.** For a dominant weight `d` of `GLₙ` over a field, the subrepresentation
`L(d)` of the regular representation lies in the image of the coordinate ring of the monoid of
`n × n` matrices if and only if the entries of `d` are nonnegative. -/
theorem simpleSubcomodule_toSubmodule_le_range_polynomialCoordinateBialgHom_iff
    (d : DominantWeight n) :
    (simpleSubcomodule k d).toSubmodule ≤
        LinearMap.range (polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap ↔
      d.IsPolynomial := by
  have h := existsUnique_matrixMonoidComodule_iff_isPolynomial_highestDominantWeight (k := k)
    (n := n) (L := simpleSubcomodule k d)
  rw [highestDominantWeight_simpleSubcomodule,
    CoalgHom.existsUnique_comoduleFactor_iff_forall_apply_mem_range _
      (polynomialCoordinateBialgHom_injective k n) (simpleSubcomodule k d).subtype
      (Subcomodule.subtype_injective _)] at h
  simp only [Subcomodule.subtype_apply, Subtype.forall] at h
  exact ⟨fun hle ↦ h.mp fun _ hv ↦ hle hv, fun hd _ hv ↦ h.mpr hd _ hv⟩

end TauCeti.GeneralLinear
