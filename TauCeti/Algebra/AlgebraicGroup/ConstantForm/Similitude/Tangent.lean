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
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Product

/-!
# Tangent vectors of the similitude group of a constant form

For a square matrix `C` over a commutative ring `R`, a tangent vector at the identity of the
similitude group scheme `GSim(C) ⊆ GLₙ × 𝔾_m` is given by a matrix `M`, its image in the Lie algebra
of `GLₙ`, and a scalar `μ`, its image in the Lie algebra of `𝔾_m` under the multiplier. They satisfy
the linearized relation

```text
M C + C Mᵀ = μ C,
```

and they determine the tangent vector. Conversely, every pair `(M, μ)` with this relation comes from
a tangent vector. Nothing is assumed about `C` or `R`.

## Main declarations

* `TauCeti.ConstantFormSimilitude.tangentMatrix` and
  `TauCeti.ConstantFormSimilitude.tangentMultiplier`: the matrix and the scalar of a tangent vector,
  with their values on brackets `TauCeti.ConstantFormSimilitude.tangentMatrix_lie` and
  `TauCeti.ConstantFormSimilitude.tangentMultiplier_lie`.
* `TauCeti.ConstantFormSimilitude.derivation_relationMatrix`: the derivative of the defining
  relations at the identity of `GLₙ × 𝔾_m`.
* `TauCeti.ConstantFormSimilitude.tangentMatrix_mul_add_mul_transpose`: the linearized relation.
* `TauCeti.ConstantFormSimilitude.derivation_ext`: a tangent vector is determined by its matrix and
  its scalar.
* `TauCeti.ConstantFormSimilitude.exists_tangentMatrix_eq_and_tangentMultiplier_eq_iff`: the pairs
  `(M, μ)` of tangent vectors are those with the linearized relation.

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
noncomputable def tangentMatrix : 𝔤 →ₗ[B] Matrix (Fin n) (Fin n) B :=
  (GeneralLinear.tangentMatrix (R := R) (B := B) n).comp
    (derivationCompLieHom (B := B) (inl R n ≫ coordinateMap R n C).hom).toLinearMap

/-- **The scalar of a tangent vector** of the similitude group: its image in the Lie algebra of
`𝔾_m` under the multiplier. -/
noncomputable def tangentMultiplier : 𝔤 →ₗ[B] B :=
  (MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).toLinearMap.comp
    (derivationCompLieHom (B := B) (multiplierCoordinateMap R n C).hom).toLinearMap

/-- The matrix of a tangent vector is the matrix of its image in the Lie algebra of `GLₙ`. -/
theorem tangentMatrix_eq (d : 𝔤) :
    tangentMatrix d = GeneralLinear.tangentMatrix n
      (derivationComp (B := B) (inl R n ≫ coordinateMap R n C).hom d) := by
  rw [tangentMatrix, LinearMap.comp_apply, LieHom.coe_toLinearMap, derivationCompLieHom_apply]

/-- The scalar of a tangent vector is the coordinate of its image in the Lie algebra of `𝔾_m`. -/
theorem tangentMultiplier_eq (d : 𝔤) :
    tangentMultiplier d = MultiplicativeGroup.tangentLinearEquiv
      (derivationComp (B := B) (multiplierCoordinateMap R n C).hom d) := by
  rw [tangentMultiplier, LinearMap.comp_apply, LieHom.coe_toLinearMap, derivationCompLieHom_apply,
    LinearEquiv.coe_toLinearMap]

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

/-- The matrix of a bracket of tangent vectors is the commutator of their matrices. -/
@[simp]
theorem tangentMatrix_lie (d e : 𝔤) :
    tangentMatrix ⁅d, e⁆ = ⁅tangentMatrix d, tangentMatrix e⁆ := by
  simp only [tangentMatrix, LinearMap.comp_apply, LieHom.coe_toLinearMap, LieHom.map_lie,
    GeneralLinear.tangentMatrix_lie]

/-- The scalar of a bracket of tangent vectors is zero, since `𝔾_m` is commutative. -/
@[simp]
theorem tangentMultiplier_lie (d e : 𝔤) : tangentMultiplier ⁅d, e⁆ = 0 := by
  simp only [tangentMultiplier, LinearMap.comp_apply, LieHom.coe_toLinearMap, LieHom.map_lie,
    MultiplicativeGroup.tangent_bracket_eq_zero, map_zero]

/-! ### Tangent vectors of the ambient group -/

section Ambient

local notation "𝔞" => Derivation R (ambientHopfAlgebra R n)
  (Bialgebra.CounitAlgebra R (ambientHopfAlgebra R n) B)

/-- The matrix of a tangent vector is that of its image in the Lie algebra of `GLₙ × 𝔾_m`. -/
private theorem tangentMatrix_eq_ambient (d : 𝔤) :
    tangentMatrix d = GeneralLinear.tangentMatrix n (derivationComp (B := B) (inl R n).hom
      (derivationComp (B := B) (coordinateMap R n C).hom d)) := by
  rw [tangentMatrix_eq, _root_.CommHopfAlgCat.hom_comp, derivationComp_comp, LinearMap.comp_apply]

/-- The scalar of a tangent vector is that of its image in the Lie algebra of `GLₙ × 𝔾_m`. -/
private theorem tangentMultiplier_eq_ambient (d : 𝔤) :
    tangentMultiplier d = MultiplicativeGroup.tangentLinearEquiv
      (derivationComp (B := B) (inr R n).hom
        (derivationComp (B := B) (coordinateMap R n C).hom d)) := by
  rw [tangentMultiplier_eq, multiplierCoordinateMap_def, _root_.CommHopfAlgCat.hom_comp,
    derivationComp_comp, LinearMap.comp_apply]

/-- A tangent vector of `GLₙ × 𝔾_m` is a pair of tangent vectors of the two factors. -/
private theorem bijective_derivationComp_inl_inr :
    Function.Bijective fun e : 𝔞 ↦ (derivationComp (B := B) (inl R n).hom e,
      derivationComp (B := B) (inr R n).hom e) := by
  let φ := tensorProductIsoAmbient R n
  have hφ : Function.Bijective (derivationComp (B := B) φ.hom.hom) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨derivationComp (B := B) φ.inv.hom, fun e ↦ ?_, fun e ↦ ?_⟩ <;>
    refine derivationComp_derivationComp_eq_self_of_comp_eq_id _ _ ?_ e <;>
    rw [← _root_.CommHopfAlgCat.hom_comp]
    · rw [φ.inv_hom_id, CommHopfAlgCat.hom_id_eq_bialgHom_id]
    · rw [φ.hom_inv_id, CommHopfAlgCat.hom_id_eq_bialgHom_id]
  convert (EquivLike.bijective (Derivation.tensorProductLieEquiv (R := R) (B := B)
    (H₁ := GeneralLinear.coordinateHopfAlgebra R n) (H₂ := R[T;T⁻¹]))).comp hφ using 1
  funext e
  rw [Function.comp_apply, Derivation.tensorProductLieEquiv_apply, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← derivationComp_comp, ← derivationComp_comp,
    ← includeLeft_comp_tensorProductIsoAmbient_hom, ← includeRight_comp_tensorProductIsoAmbient_hom,
    _root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp, CommHopfAlgCat.includeLeft,
    CommHopfAlgCat.includeRight, _root_.CommHopfAlgCat.hom_ofHom, _root_.CommHopfAlgCat.hom_ofHom]

/-- Differentiating the relation `X C Xᵀ - r C` at the identity of `GLₙ × 𝔾_m` gives
`M C + C Mᵀ - μ C` entrywise. -/
theorem derivation_relationMatrix (e : 𝔞) (i j : Fin n) :
    Bialgebra.CounitAlgebra.algEquivSelf R (ambientHopfAlgebra R n) B
        (e (relationMatrix R n C i j)) =
      (GeneralLinear.tangentMatrix n (derivationComp (B := B) (inl R n).hom e) *
            C.map (algebraMap R B) +
          C.map (algebraMap R B) *
            (GeneralLinear.tangentMatrix n (derivationComp (B := B) (inl R n).hom e))ᵀ -
        MultiplicativeGroup.tangentLinearEquiv (derivationComp (B := B) (inr R n).hom e) •
          C.map (algebraMap R B)) i j := by
  -- The derivative of the entry of `X C Xᵀ` is that for the constant form `C`, where the constant
  -- term `C` of the relation has derivative zero.
  have hform : Bialgebra.CounitAlgebra.algEquivSelf R (ambientHopfAlgebra R n) B
      (e ((inl R n).hom ((GeneralLinear.genericMatrix R n *
        C.map (algebraMap R (GeneralLinear.coordinateHopfAlgebra R n)) *
          (GeneralLinear.genericMatrix R n)ᵀ) i j))) =
      (GeneralLinear.tangentMatrix n (derivationComp (B := B) (inl R n).hom e) *
          C.map (algebraMap R B) +
        C.map (algebraMap R B) *
          (GeneralLinear.tangentMatrix n (derivationComp (B := B) (inl R n).hom e))ᵀ) i j := by
    rw [← ConstantForm.derivation_relationMatrix, algEquivSelf_derivationComp_apply,
      BialgHom.coe_toAlgHom]
    simp only [ConstantForm.relationMatrix_def, Matrix.sub_apply, Matrix.map_apply, map_sub,
      AlgHomClass.commutes, Derivation.map_algebraMap, sub_zero]
  -- By the Leibniz rule, only the multiplier is differentiated in the product `r C`.
  have hmultiplier : Bialgebra.CounitAlgebra.algEquivSelf R (ambientHopfAlgebra R n) B
      (e (multiplierCoord R n * algebraMap R (ambientHopfAlgebra R n) (C i j))) =
      MultiplicativeGroup.tangentLinearEquiv (derivationComp (B := B) (inr R n).hom e) *
        algebraMap R B (C i j) := by
    simp only [Bialgebra.CounitAlgebra.algEquivSelf_apply_mul, Derivation.map_algebraMap, map_zero,
      mul_zero, zero_add, Bialgebra.counit_algebraMap, MultiplicativeGroup.tangentLinearEquiv_apply,
      algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom, multiplierCoord_def]
    exact mul_comm _ _
  rw [relationMatrix_apply, map_sub, map_sub, hform, hmultiplier, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

end Ambient

/-! ### The linearized relation -/

/-- **The linearized similitude relation** `M C + C Mᵀ = μ C` for the matrix `M` and the scalar `μ`
of a tangent vector. -/
theorem tangentMatrix_mul_add_mul_transpose (d : 𝔤) :
    tangentMatrix d * C.map (algebraMap R B) + C.map (algebraMap R B) * (tangentMatrix d)ᵀ =
      tangentMultiplier d • C.map (algebraMap R B) := by
  rw [← sub_eq_zero, tangentMatrix_eq_ambient, tangentMultiplier_eq_ambient]
  ext i j
  rw [← derivation_relationMatrix, algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
    coordinateMap_relationMatrix, map_zero, map_zero, Matrix.zero_apply]

/-- **A tangent vector of the similitude group is determined by its matrix and its scalar.** -/
theorem derivation_ext {d e : 𝔤} (hM : tangentMatrix d = tangentMatrix e)
    (hμ : tangentMultiplier d = tangentMultiplier e) : d = e := by
  apply derivationComp_injective_of_surjective (B := B) (coordinateMap R n C).hom
    (by
      rw [coordinateMap_def]
      exact CommHopfAlgCat.mkQuotient_surjective _ _)
  rw [tangentMatrix_eq_ambient, tangentMatrix_eq_ambient,
    ← GeneralLinear.tangentLinearEquivMatrix_apply,
    ← GeneralLinear.tangentLinearEquivMatrix_apply] at hM
  rw [tangentMultiplier_eq_ambient, tangentMultiplier_eq_ambient] at hμ
  exact bijective_derivationComp_inl_inr.injective
    (Prod.ext ((GeneralLinear.tangentLinearEquivMatrix n).injective hM)
      (MultiplicativeGroup.tangentLinearEquiv.injective hμ))

/-- **The Lie algebra of the similitude group of `C`** consists of the pairs `(M, μ)` with
`M C + C Mᵀ = μ C`: such a pair is the matrix and the scalar of a tangent vector, which is unique by
`derivation_ext`. -/
theorem exists_tangentMatrix_eq_and_tangentMultiplier_eq_iff {M : Matrix (Fin n) (Fin n) B}
    {μ : B} :
    (∃ d : 𝔤, tangentMatrix d = M ∧ tangentMultiplier d = μ) ↔
      M * C.map (algebraMap R B) + C.map (algebraMap R B) * Mᵀ = μ • C.map (algebraMap R B) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨d, rfl, rfl⟩
    exact tangentMatrix_mul_add_mul_transpose d
  obtain ⟨e, he⟩ := (bijective_derivationComp_inl_inr (R := R) (n := n) (B := B)).surjective
    ((GeneralLinear.tangentLinearEquivMatrix n).symm M,
      MultiplicativeGroup.tangentLinearEquiv.symm μ)
  obtain ⟨hl, hr⟩ := Prod.ext_iff.mp he
  dsimp only at hl hr
  have hM : GeneralLinear.tangentMatrix n (derivationComp (B := B) (inl R n).hom e) = M := by
    rw [hl, ← GeneralLinear.tangentLinearEquivMatrix_apply,
      LinearEquiv.apply_symm_apply]
  have hμ : MultiplicativeGroup.tangentLinearEquiv
      (derivationComp (B := B) (inr R n).hom e) = μ := by
    rw [hr, LinearEquiv.apply_symm_apply]
  -- The tangent vector `e` of `GLₙ × 𝔾_m` kills the relations, so it descends to the quotient.
  have hmem : e ∈ HopfIdeal.lieSubalgebra (B := B) (definingHopfIdeal R n C) := by
    rw [HopfIdeal.mem_lieSubalgebra_iff_of_toIdeal_eq_span _ (definingHopfIdeal_toIdeal R n C)]
    intro x hx
    obtain ⟨i, j, rfl⟩ := (mem_relationSet_iff R n C).mp hx
    apply (Bialgebra.CounitAlgebra.algEquivSelf R (ambientHopfAlgebra R n) B).injective
    rw [derivation_relationMatrix, hM, hμ, h, sub_self, Matrix.zero_apply, map_zero]
  rw [HopfIdeal.lieSubalgebra_eq_range, LieHom.mem_range] at hmem
  obtain ⟨d, hd⟩ := hmem
  have hd' : derivationComp (B := B) (coordinateMap R n C).hom d = e := by
    rw [coordinateMap_def, CommHopfAlgCat.hom_mkQuotient, ← HopfIdeal.quotientLieHom_apply, hd]
  exact ⟨d, by rw [tangentMatrix_eq_ambient, hd', hM],
    by rw [tangentMultiplier_eq_ambient, hd', hμ]⟩

end TauCeti.ConstantFormSimilitude
