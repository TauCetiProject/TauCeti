/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Tangent
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap

/-!
# Tangent vectors of the similitude group of a constant form

For a square matrix `C` over a commutative ring `R`, a tangent vector at the identity of the
similitude group scheme `GSim(C) ⊆ GLₙ × 𝔾_m` is given by a matrix `M`, its image in the Lie algebra
of `GLₙ`, and a scalar `μ`, its image in the Lie algebra of `𝔾_m` under the multiplier. They satisfy
the linearized relation

```text
M C + C Mᵀ = μ C,
```

and they determine the tangent vector. Nothing is assumed about `C` or `R`.

## Main declarations

* `TauCeti.ConstantFormSimilitude.tangentMatrix` and
  `TauCeti.ConstantFormSimilitude.tangentMultiplier`: the matrix and the scalar of a tangent vector.
* `TauCeti.ConstantFormSimilitude.tangentMatrix_mul_add_mul_transpose`: the linearized relation.
* `TauCeti.ConstantFormSimilitude.derivation_ext`: a tangent vector is determined by its matrix and
  its scalar.

## References

* J. S. Milne, *Algebraic Groups* (2017), 2.10, for the groups cut out of `GLₙ` by a constant form,
  and §10.b, for Lie algebras through dual numbers.
-/

public section

open CategoryTheory Matrix
open scoped LaurentPolynomial

namespace TauCeti.ConstantFormSimilitude

universe u v

variable {R : Type u} [CommRing R] {n : ℕ} {C : Matrix (Fin n) (Fin n) R}
  {B : Type v} [CommRing B] [Algebra R B]

local notation "𝔤" => Derivation R (coordinateHopfAlgebra R n C)
  (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n C) B)

/-- **The matrix of a tangent vector** of the similitude group: its image in the Lie algebra of
`GLₙ`. -/
noncomputable def tangentMatrix : 𝔤 →ₗ[R] Matrix (Fin n) (Fin n) B :=
  ((GeneralLinear.tangentMatrix (R := R) (B := B) n).restrictScalars R).comp
    (derivationComp (B := B) (inl R n ≫ coordinateMap R n C).hom)

/-- **The scalar of a tangent vector** of the similitude group: its image in the Lie algebra of
`𝔾_m` under the multiplier. -/
noncomputable def tangentMultiplier : 𝔤 →ₗ[R] B :=
  ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).toLinearMap.restrictScalars R).comp
    (derivationComp (B := B) (multiplierCoordinateMap R n C).hom)

/-- The matrix of a tangent vector is the matrix of its image in the Lie algebra of `GLₙ`. -/
theorem tangentMatrix_eq (d : 𝔤) :
    tangentMatrix d = GeneralLinear.tangentMatrix n
      (derivationComp (B := B) (inl R n ≫ coordinateMap R n C).hom d) :=
  (rfl)

/-- The scalar of a tangent vector is the coordinate of its image in the Lie algebra of `𝔾_m`. -/
theorem tangentMultiplier_eq (d : 𝔤) :
    tangentMultiplier d = MultiplicativeGroup.tangentLinearEquiv
      (derivationComp (B := B) (multiplierCoordinateMap R n C).hom d) :=
  (rfl)

/-- The entries of the matrix of a tangent vector are its values on the matrix coordinates. -/
theorem tangentMatrix_apply (d : 𝔤) (i j : Fin n) :
    tangentMatrix d i j = Bialgebra.CounitAlgebra.algEquivSelf R (coordinateHopfAlgebra R n C) B
      (d ((coordinateMap R n C).hom ((inl R n).hom (GeneralLinear.genericMatrix R n i j)))) := by
  rw [tangentMatrix_eq, GeneralLinear.tangentMatrix_apply, algEquivSelf_derivationComp_apply,
    GeneralLinear.genericMatrix_apply, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_toAlgHom,
    BialgHom.coe_comp, Function.comp_apply]

/-- The scalar of a tangent vector is its value on the multiplier coordinate. -/
theorem tangentMultiplier_apply (d : 𝔤) :
    tangentMultiplier d = Bialgebra.CounitAlgebra.algEquivSelf R (coordinateHopfAlgebra R n C) B
      (d ((coordinateMap R n C).hom (multiplierCoord R n))) := by
  rw [tangentMultiplier_eq, MultiplicativeGroup.tangentLinearEquiv_apply,
    algEquivSelf_derivationComp_apply, multiplierCoord_def, multiplierCoordinateMap_def,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_toAlgHom, BialgHom.coe_comp,
    Function.comp_apply]

/-- **The linearized similitude relation** `M C + C Mᵀ = μ C` for the matrix `M` and the scalar `μ`
of a tangent vector. -/
theorem tangentMatrix_mul_add_mul_transpose (d : 𝔤) :
    tangentMatrix d * C.map (algebraMap R B) + C.map (algebraMap R B) * (tangentMatrix d)ᵀ =
      tangentMultiplier d • C.map (algebraMap R B) := by
  -- Pull the relation `X C Xᵀ = r C` back to `GLₙ` and differentiate it there.
  let e := derivationComp (B := B) (inl R n ≫ coordinateMap R n C).hom d
  ext i j
  have hL : Bialgebra.CounitAlgebra.algEquivSelf R (GeneralLinear.coordinateHopfAlgebra R n) B
      (e ((GeneralLinear.genericMatrix R n *
        C.map (algebraMap R (GeneralLinear.coordinateHopfAlgebra R n)) *
          (GeneralLinear.genericMatrix R n)ᵀ) i j)) =
      (tangentMatrix d * C.map (algebraMap R B) +
        C.map (algebraMap R B) * (tangentMatrix d)ᵀ) i j := by
    have h := ConstantForm.derivation_relationMatrix C e i j
    rwa [ConstantForm.relationMatrix_def, Matrix.sub_apply, map_sub, Matrix.map_apply,
      Derivation.map_algebraMap, sub_zero] at h
  rw [← hL, algEquivSelf_derivationComp_apply]
  refine (congrArg (fun x ↦ Bialgebra.CounitAlgebra.algEquivSelf R _ B (d x))
    (coordinateMap_inl_genericMatrix_mul_mul_transpose_apply R n C i j)).trans ?_
  rw [Bialgebra.CounitAlgebra.algEquivSelf_apply_mul, Derivation.map_algebraMap, map_zero, mul_zero,
    zero_add, Bialgebra.counit_algebraMap, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    tangentMultiplier_apply, mul_comm]

/-- **A tangent vector of the similitude group is determined by its matrix and its scalar.** -/
theorem derivation_ext {d e : 𝔤} (hM : tangentMatrix d = tangentMatrix e)
    (hμ : tangentMultiplier d = tangentMultiplier e) : d = e := by
  apply derivationComp_injective_of_surjective (B := B) (coordinateMap R n C).hom
    (by
      rw [coordinateMap_def]
      exact CommHopfAlgCat.mkQuotient_surjective _ _)
  set d' := derivationComp (B := B) (coordinateMap R n C).hom d with hd'
  set e' := derivationComp (B := B) (coordinateMap R n C).hom e with he'
  have hl : derivationComp (B := B) (inl R n).hom d' =
      derivationComp (B := B) (inl R n).hom e' := by
    rw [hd', he', ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← derivationComp_comp]
    exact (GeneralLinear.tangentLinearEquivMatrix (R := R) (B := B) n).injective (by
      rw [GeneralLinear.tangentLinearEquivMatrix_apply,
        GeneralLinear.tangentLinearEquivMatrix_apply]
      rwa [tangentMatrix_eq, tangentMatrix_eq, _root_.CommHopfAlgCat.hom_comp] at hM)
  have hr : derivationComp (B := B) (inr R n).hom d' =
      derivationComp (B := B) (inr R n).hom e' := by
    rw [hd', he', ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← derivationComp_comp]
    refine (MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).injective ?_
    rwa [tangentMultiplier_eq, tangentMultiplier_eq, multiplierCoordinateMap_def,
      _root_.CommHopfAlgCat.hom_comp] at hμ
  -- The two derivations agree on the two factors, which generate the ambient algebra.
  refine Derivation.ext_of_adjoin_eq_top
    (((inl R n).hom : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] ambientHopfAlgebra R n).range ∪
      ((inr R n).hom : R[T;T⁻¹] →ₐ[R] ambientHopfAlgebra R n).range : Set (ambientHopfAlgebra R n))
    ?_ ?_
  · rw [Algebra.adjoin_union, Algebra.adjoin_eq, Algebra.adjoin_eq]
    exact range_inl_sup_range_inr R n
  · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · apply (Bialgebra.CounitAlgebra.algEquivSelf R (ambientHopfAlgebra R n) B).injective
      have h := congrArg (fun f ↦ Bialgebra.CounitAlgebra.algEquivSelf R _ B (f x)) hl
      exact (algEquivSelf_derivationComp_apply (inl R n).hom d' x).symm.trans
        (h.trans (algEquivSelf_derivationComp_apply (inl R n).hom e' x))
    · apply (Bialgebra.CounitAlgebra.algEquivSelf R (ambientHopfAlgebra R n) B).injective
      have h := congrArg (fun f ↦ Bialgebra.CounitAlgebra.algEquivSelf R _ B (f x)) hr
      exact (algEquivSelf_derivationComp_apply (inr R n).hom d' x).symm.trans
        (h.trans (algEquivSelf_derivationComp_apply (inr R n).hom e' x))

end TauCeti.ConstantFormSimilitude
