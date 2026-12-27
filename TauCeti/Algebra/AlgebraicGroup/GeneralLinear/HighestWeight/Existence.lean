/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.WeightUnipotent

/-!
# Existence of highest weight vectors of representations of `GLₙ`

Let `T` be the diagonal torus of `GLₙ` and `U⁺` the group of upper unitriangular matrices. A
**highest weight vector** of a representation `V` of `GLₙ`, a comodule over the coordinate Hopf
algebra, is a nonzero vector of some weight for `T` that is fixed by `U⁺`: its coaction
`∑ v₀ ⊗ v₁` restricts to `v ⊗ 1` on `U⁺`.

The main result is that **every nonzero representation of `GLₙ` over a field has a highest weight
vector** (`TauCeti.GeneralLinear.exists_mem_weightSpace_diagonalTorus_lTensor_coact_eq_tmul_one`).
The representation may be infinite-dimensional, and the field may be replaced by a commutative
ring over which the coordinate Hopf algebra is a projective module. For a simple representation
this is the existence of its highest weight, the first step of the classification of the simple
representations of `GLₙ` by their highest weights.

The argument is the one for a general group with a cocharacter, in
`TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight`. Let `ψ` be a cocharacter
`t ↦ diag(t ^ ψ₀, …, t ^ ψₙ₋₁)` of `T` with strictly decreasing exponents, such as
`t ↦ diag(1, t⁻¹, …, t ^ (1 - n))`. Conjugation by `ψ(t)` multiplies the entry `(i, j)` of a
matrix by `t ^ (ψᵢ - ψⱼ)`, a positive power of `t` when `i < j`, so `U⁺` lies in the dynamic
unipotent subgroup of `ψ`
(`TauCeti.UpperUnitriangular.coordinateMap_eq_zero_of_mem_unipotentDefiningHopfIdeal`). That
subgroup fixes the vectors of each weight `x` of `V` whose pairing with `ψ` is the greatest among
the weights of `V`
(`TauCeti.GeneralLinear.lTensor_upperUnitriangular_coact_eq_tmul_one_of_forall_pairing_le`), and
such a weight exists in a subrepresentation with finitely many weights. For
`ψ : t ↦ diag(1, t⁻¹, …, t ^ (1 - n))` the pairing of `x = (x₀, …, xₙ₋₁)` with `ψ` is
`-(0 x₀ + 1 x₁ + ⋯ + (n - 1) xₙ₋₁)`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §§1.19, 2.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 22.2.
* J. E. Humphreys, *Linear Algebraic Groups*, §31.2.
-/

public section

open TauCeti.DiagonalizableGroup
open scoped TensorProduct

universe u

namespace TauCeti

/-! ### Highest weight vectors -/

namespace GeneralLinear

variable (R : Type u) [CommRing R] {n : ℕ} {V : Type*} [AddCommMonoid V] [Module R V]
  [Comodule R (coordinateHopfAlgebra R n) V]

/-- **The upper unitriangular group fixes the vectors of highest weight.** Let `ψ` be a
cocharacter `t ↦ diag(t ^ ψ₀, …, t ^ ψₙ₋₁)` of the diagonal torus of `GLₙ` with
`ψ₀ > ⋯ > ψₙ₋₁`, and let `x` be a character of the diagonal torus whose pairing with `ψ` is the
greatest among the characters with a nonzero weight space in the representation `V`. Then every
vector `v` of weight `x` is fixed by the upper unitriangular group: its coaction `∑ v₀ ⊗ v₁`
restricts to `v ⊗ 1` on that group. -/
theorem lTensor_upperUnitriangular_coact_eq_tmul_one_of_forall_pairing_le
    {ψ : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : StrictAnti fun a : Fin n ↦ SplitTorus.cocharEquiv ψ (ULift.up a))
    {x : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)} {v : V}
    (hv : v ∈ weightSpace V (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom x)
    (hx : ∀ y, weightSpace V (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom y ≠ ⊥ →
      pairing y ψ ≤ pairing x ψ) :
    ((UpperUnitriangular.coordinateMap R n).hom.toCoalgHom :
          coordinateHopfAlgebra R n →ₗ[R]
            UpperUnitriangular.coordinateHopfAlgebra R (Fin n)).lTensor V (Comodule.coact v) =
        v ⊗ₜ[R] 1 := by
  have h := BialgHom.lTensor_coact_eq_tmul_one_of_forall_pairing_le _ ψ
    (q := ((UpperUnitriangular.coordinateMap R n).hom.toCoalgHom :
      coordinateHopfAlgebra R n →ₗ[R] UpperUnitriangular.coordinateHopfAlgebra R (Fin n)))
    (fun _ hh ↦ UpperUnitriangular.coordinateMap_eq_zero_of_mem_unipotentDefiningHopfIdeal R hψ hh)
    hv hx
  rwa [LinearMap.coe_ofClass, BialgHom.coe_toCoalgHom, map_one] at h

/-- **Every nonzero representation of `GLₙ` has a highest weight vector.** Let `V` be a nonzero
representation of `GLₙ` over a field, or over a commutative ring over which the coordinate Hopf
algebra is a projective module. Then `V` has a nonzero vector `v` of some weight `x` for the
diagonal torus that is fixed by the upper unitriangular group: its coaction `∑ v₀ ⊗ v₁` restricts
to `v ⊗ 1` on that group. The representation may be infinite-dimensional. -/
theorem exists_mem_weightSpace_diagonalTorus_lTensor_coact_eq_tmul_one
    [Module.Projective R (coordinateHopfAlgebra R n)] [Nontrivial V] :
    ∃ x, ∃ v ∈ weightSpace V (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom x,
      v ≠ 0 ∧ ((UpperUnitriangular.coordinateMap R n).hom.toCoalgHom :
          coordinateHopfAlgebra R n →ₗ[R]
            UpperUnitriangular.coordinateHopfAlgebra R (Fin n)).lTensor V (Comodule.coact v) =
        v ⊗ₜ[R] 1 := by
  -- The cocharacter `t ↦ diag(1, t⁻¹, …, t ^ (1 - n))` has strictly decreasing exponents.
  have hψ : StrictAnti fun a : Fin n ↦ SplitTorus.cocharEquiv
      (SplitTorus.cocharEquiv.symm fun a : ULift.{u} (Fin n) ↦ -(a.down : ℤ)) (ULift.up a) := by
    simp only [Equiv.apply_symm_apply]
    exact fun a b hab ↦ neg_lt_neg (Int.ofNat_lt.mpr hab)
  obtain ⟨x, v, hv, hv₀, h⟩ :=
    BialgHom.exists_mem_weightSpace_ne_zero_lTensor_coact_eq_tmul_one (V := V)
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom _
      (q := ((UpperUnitriangular.coordinateMap R n).hom.toCoalgHom :
        coordinateHopfAlgebra R n →ₗ[R] UpperUnitriangular.coordinateHopfAlgebra R (Fin n)))
      (fun _ hh ↦
        UpperUnitriangular.coordinateMap_eq_zero_of_mem_unipotentDefiningHopfIdeal R hψ hh)
  refine ⟨x, v, hv, hv₀, ?_⟩
  rwa [LinearMap.coe_ofClass, BialgHom.coe_toCoalgHom, map_one] at h

end GeneralLinear

end TauCeti
