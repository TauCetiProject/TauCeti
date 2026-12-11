/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential

/-!
# Exponentials and logarithms of points of a closed subgroup of `GLₙ` in a value algebra

Let `H` be a closed subgroup of `GLₙ` over a commutative ring `R`, cut out by a Hopf ideal `I` of
the coordinate Hopf algebra, and let `A` be a commutative `R`-algebra containing `ℚ`. The
`A`-valued tangent vectors of `H` at the identity form a Lie subalgebra `Lie(H)(A)` of `𝔤𝔩ₙ(A)`,
the image of `I.lieSubalgebra (B := A)` under `TauCeti.GeneralLinear.tangentLieEquivMatrix`. This
file proves that, for each such `A`, the finite exponential and logarithm are inverse bijections
between the nilpotent matrices in `Lie(H)(A)` and the unipotent points of `H(A)`, and that these
bijections commute with the entrywise maps induced by homomorphisms of value algebras.

The base-ring statements of `TauCeti.GeneralLinear.nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff`
and `TauCeti.GeneralLinear.expEquivHopfIdealPoints` are the case `A = R`. The general case is
deduced from the former over the base ring `A`, applied to the scalar extension of `I`: that
extension has the same matrix points and the same matrix Lie algebra as `I`
(`TauCeti.GeneralLinear.hopfIdealPointsSubgroup_map_baseChangeHopfIdeal` and
`TauCeti.GeneralLinear.map_tangentLieEquivMatrix_lieSubalgebra_map_baseChangeHopfIdeal`). Only the
value algebra is assumed rational, and `H` need not be smooth, connected or reduced, so the
bijection holds on points with values in nonreduced algebras.

When the cotangent space of `H` is finite projective, in particular over a field, `Lie(H)(A)` is
the `A`-span of the Lie algebra of `H`
(`TauCeti.GeneralLinear.toSubmodule_map_tangentLieEquivMatrix_lieSubalgebra_eq_span`), so `exp X`
is then an `A`-point of `H` exactly when the nilpotent matrix `X` lies in that span.

This file does not construct the affine scheme of the Lie subspace of `H`, nor an isomorphism of
schemes with a unipotent `H`; it supplies the bijection on points and its naturality.

## Main declarations

* `TauCeti.GeneralLinear.nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff_mem_map_lieSubalgebra`:
  for a nilpotent matrix `X` over `A`, `exp X ∈ H(A)` exactly when `X ∈ Lie(H)(A)`.
* `TauCeti.GeneralLinear.log_mem_map_lieSubalgebra_of_mem_hopfIdealPointsSubgroup`: the logarithm
  of a unipotent point of `H(A)` lies in `Lie(H)(A)`.
* `TauCeti.GeneralLinear.expEquivHopfIdealValuePoints`: exponential and logarithm identify the
  nilpotent elements of `Lie(H)(A)` with the unipotent points of `H(A)`.
* `TauCeti.GeneralLinear.coe_expEquivHopfIdealValuePoints_eq_map` and
  `TauCeti.GeneralLinear.coe_expEquivHopfIdealValuePoints_symm_eq_mapMatrix`: this identification
  and its inverse commute with entrywise maps of value algebras.
* `TauCeti.GeneralLinear.expSMulHom_mem_hopfIdealPointsSubgroup_of_mem_map_lieSubalgebra`: for a
  nilpotent `X ∈ Lie(H)(A)`, the curve `t ↦ exp(tX)` lies in `H` over every rational `A`-algebra.
* `TauCeti.GeneralLinear.nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff_mem_span`: when the
  cotangent space of `H` is finite projective, `exp X ∈ H(A)` exactly when the nilpotent matrix
  `X` lies in the `A`-span of the Lie algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), §14.c, 14.31 and Proposition 14.32.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §15.3.
-/

public section

namespace TauCeti.GeneralLinear

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} [CommRing R] (n : ℕ) (I : HopfIdeal R (coordinateHopfAlgebra R n))

section ValueAlgebra

variable {A : Type v} [CommRing A] [Algebra R A] [Algebra ℚ A] {X : Matrix (Fin n) (Fin n) A}

/-- **A nilpotent matrix over a rational value algebra `A` is an `A`-valued tangent vector of a
closed subgroup of `GLₙ` exactly when its exponential is an `A`-point of the subgroup.** -/
theorem nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff_mem_map_lieSubalgebra
    (hX : IsNilpotent X) :
    nilpotentExpUnit hX ∈ hopfIdealPointsSubgroup n I A ↔
      X ∈ (I.lieSubalgebra (B := A)).map
        (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom := by
  -- The base-change comparison of coordinate Hopf algebras needs a value algebra whose universe
  -- contains that of `R`, so both sides are transported along a universe lift of `A`.
  let φ : A →ₐ[R] ULift.{u} A := (ULift.algEquiv (R := R) (A := A)).symm
  let ψ : ULift.{u} A →ₐ[R] A := ULift.algEquiv (R := R) (A := A)
  have hψφ (Y : Matrix (Fin n) (Fin n) A) :
      (ψ : ULift.{u} A →+* A).mapMatrix ((φ : A →+* ULift.{u} A).mapMatrix Y) = Y := by
    ext i j
    simp only [AlgEquiv.toAlgHom_toRingHom, RingHom.mapMatrix_apply, RingHom.coe_coe,
      Matrix.map_apply, AlgEquiv.apply_symm_apply, ψ, φ]
  -- Over the lift, apply the base-ring criterion to the scalar extension of `I`, which has the
  -- same matrix points and the same matrix Lie algebra as `I`.
  have hlift : nilpotentExpUnit (hX.map (φ : A →+* ULift.{u} A).mapMatrix) ∈
        hopfIdealPointsSubgroup n I (ULift.{u} A) ↔
      (φ : A →+* ULift.{u} A).mapMatrix X ∈ (I.lieSubalgebra (B := ULift.{u} A)).map
        (tangentLieEquivMatrix (R := R) (B := ULift.{u} A) n).toLieHom := by
    rw [← hopfIdealPointsSubgroup_map_baseChangeHopfIdeal (A := ULift.{u} A) n I (ULift.{u} A),
      ← map_tangentLieEquivMatrix_lieSubalgebra_map_baseChangeHopfIdeal]
    exact nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff n _ _
  constructor
  · intro h
    have h' := map_mem_hopfIdealPointsSubgroup n I φ h
    rw [Matrix.GeneralLinearGroup.map_nilpotentExpUnit] at h'
    simpa only [hψφ] using mapMatrix_mem_map_lieSubalgebra n I ψ (hlift.mp h')
  · intro h
    have h' := map_mem_hopfIdealPointsSubgroup n I ψ
      (hlift.mpr (mapMatrix_mem_map_lieSubalgebra n I φ h))
    rw [Matrix.GeneralLinearGroup.map_nilpotentExpUnit] at h'
    simpa only [hψφ] using h'

/-- **The logarithm of a unipotent point of a closed subgroup of `GLₙ` with values in a rational
algebra `A` is an `A`-valued tangent vector of the subgroup.** Here `g - 1` is nilpotent, so
`log g` is the finite logarithm series. -/
theorem log_mem_map_lieSubalgebra_of_mem_hopfIdealPointsSubgroup
    (g : Matrix.GeneralLinearGroup (Fin n) A)
    (hg : IsNilpotent ((g : Matrix (Fin n) (Fin n) A) - 1))
    (hI : g ∈ hopfIdealPointsSubgroup n I A) :
    IsNilpotent.log (g : Matrix (Fin n) (Fin n) A) ∈
      (I.lieSubalgebra (B := A)).map (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom :=
  (nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff_mem_map_lieSubalgebra n I
    (IsNilpotent.isNilpotent_log hg)).mp (by rwa [Units.nilpotentExpUnit_log g hg])

/-- **The finite exponential and logarithm identify the nilpotent `A`-valued tangent vectors of
a closed subgroup of `GLₙ` with its unipotent `A`-points**, for every rational value algebra `A`.
This is an equivalence of sets, not of groups. It is natural in `A`, by
`coe_expEquivHopfIdealValuePoints_eq_map`. -/
noncomputable def expEquivHopfIdealValuePoints :
    {X : Matrix (Fin n) (Fin n) A // X ∈ (I.lieSubalgebra (B := A)).map
        (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom ∧ IsNilpotent X} ≃
      {g : Matrix.GeneralLinearGroup (Fin n) A //
        g ∈ hopfIdealPointsSubgroup n I A ∧
          IsNilpotent ((g : Matrix (Fin n) (Fin n) A) - 1)} where
  toFun X := ⟨nilpotentExpUnit X.property.2,
    (nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff_mem_map_lieSubalgebra n I
      X.property.2).mpr X.property.1,
    by simpa using IsNilpotent.isNilpotent_exp_sub_one X.property.2⟩
  invFun g := ⟨IsNilpotent.log ((g.val : Matrix.GeneralLinearGroup (Fin n) A) :
      Matrix (Fin n) (Fin n) A),
    log_mem_map_lieSubalgebra_of_mem_hopfIdealPointsSubgroup n I g.val g.property.2 g.property.1,
    IsNilpotent.isNilpotent_log g.property.2⟩
  left_inv X := Subtype.ext (by simpa using IsNilpotent.log_exp X.property.2)
  right_inv g := Subtype.ext (Units.nilpotentExpUnit_log g.val g.property.2)

/-- The forward map of `expEquivHopfIdealValuePoints` is the finite exponential. -/
@[simp]
theorem coe_expEquivHopfIdealValuePoints_apply
    (X : {X : Matrix (Fin n) (Fin n) A // X ∈ (I.lieSubalgebra (B := A)).map
        (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom ∧ IsNilpotent X}) :
    ((expEquivHopfIdealValuePoints n I X : Matrix.GeneralLinearGroup (Fin n) A) :
        Matrix (Fin n) (Fin n) A) = IsNilpotent.exp (X : Matrix (Fin n) (Fin n) A) := by
  simp only [expEquivHopfIdealValuePoints, Equiv.coe_fn_mk, coe_nilpotentExpUnit]

/-- The inverse map of `expEquivHopfIdealValuePoints` is the finite logarithm. -/
@[simp]
theorem coe_expEquivHopfIdealValuePoints_symm_apply
    (g : {g : Matrix.GeneralLinearGroup (Fin n) A //
        g ∈ hopfIdealPointsSubgroup n I A ∧ IsNilpotent ((g : Matrix (Fin n) (Fin n) A) - 1)}) :
    ((expEquivHopfIdealValuePoints n I).symm g : Matrix (Fin n) (Fin n) A) =
      IsNilpotent.log ((g : Matrix.GeneralLinearGroup (Fin n) A) : Matrix (Fin n) (Fin n) A) :=
  (rfl)

variable {B : Type w} [CommRing B] [Algebra R B] [Algebra ℚ B]

/-- **The exponential identification is natural in the value algebra.** Let `φ : A → B` be a
homomorphism of rational `R`-algebras. If a nilpotent `B`-valued tangent vector `Y` is the
entrywise image of a nilpotent `A`-valued tangent vector `X`, then the point of `Y` is the
entrywise image of the point of `X`. Entrywise images of tangent vectors and of points stay in
the closed subgroup, by `mapMatrix_mem_map_lieSubalgebra` and `map_mem_hopfIdealPointsSubgroup`,
so the bijections `expEquivHopfIdealValuePoints` form a commuting square for each `φ`. -/
theorem coe_expEquivHopfIdealValuePoints_eq_map (φ : A →ₐ[R] B)
    {X : {X : Matrix (Fin n) (Fin n) A // X ∈ (I.lieSubalgebra (B := A)).map
        (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom ∧ IsNilpotent X}}
    {Y : {Y : Matrix (Fin n) (Fin n) B // Y ∈ (I.lieSubalgebra (B := B)).map
        (tangentLieEquivMatrix (R := R) (B := B) n).toLieHom ∧ IsNilpotent Y}}
    (h : (Y : Matrix (Fin n) (Fin n) B) = (φ : A →+* B).mapMatrix X) :
    (expEquivHopfIdealValuePoints n I Y : Matrix.GeneralLinearGroup (Fin n) B) =
      Matrix.GeneralLinearGroup.map (φ : A →+* B) (expEquivHopfIdealValuePoints n I X) := by
  apply Units.ext
  rw [coe_expEquivHopfIdealValuePoints_apply, h, Matrix.GeneralLinearGroup.val_map_apply,
    coe_expEquivHopfIdealValuePoints_apply]
  exact (IsNilpotent.map_exp X.property.2 _).symm

/-- **The logarithm identification is natural in the value algebra.** Let `φ : A → B` be a
homomorphism of rational `R`-algebras. If a unipotent `B`-point `g'` of the closed subgroup is
the entrywise image of a unipotent `A`-point `g`, then the tangent vector of `g'` is the
entrywise image of the tangent vector of `g`. -/
theorem coe_expEquivHopfIdealValuePoints_symm_eq_mapMatrix (φ : A →ₐ[R] B)
    {g : {g : Matrix.GeneralLinearGroup (Fin n) A //
        g ∈ hopfIdealPointsSubgroup n I A ∧ IsNilpotent ((g : Matrix (Fin n) (Fin n) A) - 1)}}
    {g' : {g : Matrix.GeneralLinearGroup (Fin n) B //
        g ∈ hopfIdealPointsSubgroup n I B ∧ IsNilpotent ((g : Matrix (Fin n) (Fin n) B) - 1)}}
    (h : (g' : Matrix.GeneralLinearGroup (Fin n) B) =
      Matrix.GeneralLinearGroup.map (φ : A →+* B) g) :
    ((expEquivHopfIdealValuePoints n I).symm g' : Matrix (Fin n) (Fin n) B) =
      (φ : A →+* B).mapMatrix ((expEquivHopfIdealValuePoints n I).symm g) := by
  -- The entrywise image of the tangent vector of `g` exponentiates to `g'`, by the square above.
  have hY := coe_expEquivHopfIdealValuePoints_eq_map n I φ
    (X := (expEquivHopfIdealValuePoints n I).symm g)
    (Y := ⟨_, mapMatrix_mem_map_lieSubalgebra n I φ
        ((expEquivHopfIdealValuePoints n I).symm g).property.1,
      ((expEquivHopfIdealValuePoints n I).symm g).property.2.map _⟩) rfl
  rw [Equiv.apply_symm_apply, ← h] at hY
  rw [← Subtype.ext hY, Equiv.symm_apply_apply]

/-- **A nilpotent matrix over a rational value algebra `A` exponentiates into a closed subgroup of
`GLₙ` exactly when it lies in the scalar extension of the Lie algebra of the subgroup**, the
`A`-span of the matrices in the Lie algebra. The cotangent space of the subgroup is assumed finite
projective, as it is over a field. -/
theorem nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff_mem_span
    [Module.Finite R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n ⧸ I.toIdeal))]
    [Module.Projective R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n ⧸ I.toIdeal))]
    (hX : IsNilpotent X) :
    nilpotentExpUnit hX ∈ hopfIdealPointsSubgroup n I A ↔
      X ∈ Submodule.span A ((algebraMap R A).mapMatrix ''
        ((I.lieSubalgebra (B := R)).map (tangentLieEquivMatrix (R := R) (B := R) n).toLieHom :
          Set (Matrix (Fin n) (Fin n) R))) := by
  rw [nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff_mem_map_lieSubalgebra,
    ← toSubmodule_map_tangentLieEquivMatrix_lieSubalgebra_eq_span, LieSubalgebra.mem_toSubmodule]

end ValueAlgebra

/-- **For a nilpotent `A`-valued tangent vector `X` of a closed subgroup `H` of `GLₙ`, the whole
curve `t ↦ exp(tX)` lies in `H`**, over every rational `A`-algebra `B`. The subgroup is cut out by
the Hopf ideal `I` over `R`, and its `A`-valued tangent vectors are read inside `𝔤𝔩ₙ(A)` through
`tangentLieEquivMatrix`. Only `B` is assumed rational, so `A` may for instance be `ℤ`. -/
theorem expSMulHom_mem_hopfIdealPointsSubgroup_of_mem_map_lieSubalgebra
    {A : Type v} [CommRing A] [Algebra R A] {X : Matrix (Fin n) (Fin n) A} (hX : IsNilpotent X)
    (hXI : X ∈ (I.lieSubalgebra (B := A)).map (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom)
    {B : Type w} [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra ℚ B]
    (t : B) :
    expSMulHom B (hX.map (algebraMap A B).mapMatrix) (Multiplicative.ofAdd t) ∈
      hopfIdealPointsSubgroup n I B := by
  rw [expSMulHom_apply, nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff_mem_map_lieSubalgebra,
    toAdd_ofAdd]
  have hB := mapMatrix_mem_map_lieSubalgebra n I (IsScalarTower.toAlgHom R A B) hXI
  rw [IsScalarTower.coe_toAlgHom] at hB
  exact LieSubalgebra.smul_mem _ t hB

end TauCeti.GeneralLinear
