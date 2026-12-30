/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Antipode
public import TauCeti.Algebra.AlgebraicGroup.ConstantMultiplication.Tangent
public import TauCeti.LinearAlgebra.Matrix.Derivation
import TauCeti.Algebra.Lie.GeneralLinear.Basic

/-!
# The Lie algebra of the projective general linear group

The tangent Lie algebra of `PGLₙ`, represented as the automorphism group of the matrix
algebra, acts on that algebra by associative derivations. Every such derivation is inner.
Thus its image in the endomorphism algebra is exactly the space of commutators with matrices,
without a restriction on the characteristic or on the rank. Coefficients may lie in any
commutative algebra over the base ring.

The construction uses the closed-subgroup tangent equivalence and the tangent-matrix
identification for `GL`. The linearized multiplication relations characterize its image.
`tangentLieEquivInnerDerivations` identifies it with the range of the adjoint action on
the matrix algebra, bundled as a Lie subalgebra of its endomorphisms.

In terms of matrices, the differential of `GLₙ → PGLₙ` sends a matrix `A` to the tangent vector
`tangentOfMatrix n A`. Every tangent vector arises in this way (`tangentOfMatrix_surjective`), and
two matrices give the same one exactly when they differ by a scalar matrix
(`tangentOfMatrix_eq_iff`). If `n` is invertible, it is given by exactly one traceless matrix
(`exists_trace_eq_zero_tangentOfMatrix_eq`, `tangentOfMatrix_eq_iff_of_trace_eq`). The construction
is natural in the coefficient algebra (`mapValue_tangentOfMatrix`) and compatible with extension of
scalars (`tangentScalarExtensionEquiv_tmul_tangentOfMatrix`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §10, tangent spaces of automorphism groups.
* N. Jacobson, *Basic Algebra II*, inner derivations of matrix algebras.
-/

public section

open Matrix
open scoped TensorProduct

namespace TauCeti.ProjectiveGeneralLinear

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable (n : ℕ) {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]

/-- The tangent action of the projective general linear group on its matrix algebra.
It is the differential of its defining inclusion into `GL_{n²}`, expressed in the
matrix-unit basis. -/
def tangentEnd :
    Derivation R (coordinateHopfAlgebra n R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) B) →ₗ⁅B⁆
        Module.End B (Matrix (Fin n) (Fin n) B) :=
  ((Matrix.toLinAlgEquiv (matrixUnitBasis n B)).toLieEquiv.toLieHom).comp
    ((GeneralLinear.tangentLieEquivMatrix (R := R) (B := B) (n * n)).toLieHom.comp
      (HopfIdeal.quotientLieHom (B := B) (definingHopfIdeal n R)))

/-- The tangent action is the endomorphism represented by the ambient tangent matrix. -/
@[simp]
theorem tangentEnd_apply
    (d : Derivation R (coordinateHopfAlgebra n R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) B)) :
    tangentEnd n d = Matrix.toLinAlgEquiv (matrixUnitBasis n B)
      (GeneralLinear.tangentMatrix (n * n)
        (HopfIdeal.quotientLieHom (definingHopfIdeal n R) d)) := by
  simp [tangentEnd, GeneralLinear.tangentLieEquivMatrix_apply]

/-- An inner representative gives the ambient tangent matrix by the two Kronecker
multiplication matrices. This formula does not require a choice of normalization. -/
theorem tangentMatrix_eq_of_tangentEnd_eq
    (d : Derivation R (coordinateHopfAlgebra n R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) B))
    (X : Matrix (Fin n) (Fin n) B)
    (hd : tangentEnd (R := R) n d = LinearMap.mulLeft B X - LinearMap.mulRight B X) :
    GeneralLinear.tangentMatrix (n * n)
        (HopfIdeal.quotientLieHom (definingHopfIdeal n R) d) =
      conjugationMatrix X 1 - conjugationMatrix 1 X := by
  apply (Matrix.toLinAlgEquiv (matrixUnitBasis n B)).injective
  rw [← tangentEnd_apply, hd, map_sub]
  simp

private theorem tangentMatrix_conjugationMap_eq_map
    (d : Derivation R (GeneralLinear.coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (GeneralLinear.coordinateHopfAlgebra R n) B)) :
    GeneralLinear.tangentMatrix (n * n)
        (HopfIdeal.quotientLieHom (definingHopfIdeal n R)
          (derivationComp (B := B) (conjugationMap n R).hom d)) =
      (conjugationMatrix (GeneralLinear.genericMatrix R n)
        (GeneralLinear.genericMatrix R n)⁻¹).map
          (fun x ↦ Bialgebra.CounitAlgebra.algEquivSelf R
            (GeneralLinear.coordinateHopfAlgebra R n) B (d x)) := by
  -- Differentiate the coordinate matrix identity before evaluating individual entries.
  rw [← map_genericMatrix_conjugationMap, Matrix.map_map]
  ext a b
  -- Use the bialgebra-hom coercion on both sides of the transported identity.
  simp only [HopfIdeal.quotientLieHom_apply, ← LinearMap.comp_apply, ← derivationComp_comp,
    GeneralLinear.tangentMatrix_apply, algEquivSelf_derivationComp_apply,
    Matrix.map_apply, Function.comp_apply, GeneralLinear.genericMatrix_apply,
    CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_mkQuotient, BialgHom.coe_comp,
    BialgHom.coe_toAlgHom]

private theorem map_derivation_conjugationMatrix_genericMatrix
    (d : Derivation R (GeneralLinear.coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (GeneralLinear.coordinateHopfAlgebra R n) B)) :
    (conjugationMatrix (GeneralLinear.genericMatrix R n)
      (GeneralLinear.genericMatrix R n)⁻¹).map
        (fun x ↦ Bialgebra.CounitAlgebra.algEquivSelf R
          (GeneralLinear.coordinateHopfAlgebra R n) B (d x)) =
      conjugationMatrix (GeneralLinear.tangentMatrix n d) 1 -
        conjugationMatrix 1 (GeneralLinear.tangentMatrix n d) := by
  classical
  ext a b
  -- Leibniz differentiates the two factors; inversion contributes the negative sign.
  rw [Matrix.map_apply, ← GeneralLinear.map_antipode_genericMatrix, conjugationMatrix_apply,
    Matrix.map_apply, HopfAlgebra.antipodeAlgHom_apply,
    Bialgebra.CounitAlgebra.algEquivSelf_apply_mul, d.apply_antipode]
  simp only [HopfAlgebra.counit_antipode, map_neg,
    ← GeneralLinear.tangentMatrix_apply, conjugationMatrix_apply, Matrix.sub_apply,
    GeneralLinear.genericMatrix_apply, GeneralLinear.coordinateHopfAlgebra_counit_X,
    Matrix.one_apply]
  split_ifs <;>
    simp only [map_one, map_zero, one_mul, zero_mul, mul_one, mul_zero,
      sub_eq_add_neg, neg_zero, zero_add, add_zero, add_comm]

/-- The differential of conjugation, in the matrix-unit basis, is the matrix of the
commutator with the general-linear tangent matrix. -/
@[simp]
theorem tangentMatrix_quotientLieHom_derivationComp_conjugationMap
    (d : Derivation R (GeneralLinear.coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (GeneralLinear.coordinateHopfAlgebra R n) B)) :
    GeneralLinear.tangentMatrix (n * n)
        (HopfIdeal.quotientLieHom (definingHopfIdeal n R)
          (derivationComp (B := B) (conjugationMap n R).hom d)) =
      conjugationMatrix (GeneralLinear.tangentMatrix n d) 1 -
        conjugationMatrix 1 (GeneralLinear.tangentMatrix n d) := by
  rw [tangentMatrix_conjugationMap_eq_map, map_derivation_conjugationMatrix_genericMatrix]

/-- The differential of `GLₙ → PGLₙ` sends a tangent matrix `X` to the inner
derivation `Y ↦ X Y - Y X` of the matrix algebra. -/
@[simp]
theorem tangentEnd_derivationComp_conjugationMap
    (d : Derivation R (GeneralLinear.coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (GeneralLinear.coordinateHopfAlgebra R n) B)) :
    tangentEnd n (derivationComp (B := B) (conjugationMap n R).hom d) =
      LinearMap.mulLeft B (GeneralLinear.tangentMatrix n d) -
        LinearMap.mulRight B (GeneralLinear.tangentMatrix n d) := by
  rw [tangentEnd_apply, tangentMatrix_quotientLieHom_derivationComp_conjugationMap]
  simp only [map_sub, toLinAlgEquiv_conjugationMatrix,
    LinearMap.mulLeft_one, LinearMap.mulRight_one, LinearMap.comp_id, LinearMap.id_comp]

/-- The action of the tangent Lie algebra on the matrix algebra is faithful. -/
theorem tangentEnd_injective : Function.Injective (tangentEnd (R := R) (B := B) n) :=
  (Matrix.toLinAlgEquiv (matrixUnitBasis n B)).injective.comp
    ((GeneralLinear.tangentLieEquivMatrix (R := R) (B := B) (n * n)).injective.comp
      (HopfIdeal.quotientLieHom_injective (B := B) (definingHopfIdeal n R)))

/-- A linear endomorphism of the matrix algebra comes from a tangent vector of `PGLₙ`
exactly when it satisfies the associative Leibniz rule. -/
theorem mem_range_tangentEnd_iff_leibniz
    (f : Module.End B (Matrix (Fin n) (Fin n) B)) :
    f ∈ Set.range (tangentEnd (R := R) n) ↔
      ∀ x y, f (x * y) = f x * y + x * f y := by
  let e := GeneralLinear.tangentLieEquivMatrix (R := R) (B := B) (n * n)
  let X := LinearMap.toMatrix (matrixUnitBasis n B) (matrixUnitBasis n B) f
  have hf : Matrix.toLinAlgEquiv (matrixUnitBasis n B) X = f := by
    exact (Matrix.toLinAlgEquiv (matrixUnitBasis n B)).apply_symm_apply f
  have hmem : e.symm X ∈ (definingHopfIdeal n R).lieSubalgebra (B := B) ↔
      ∀ x y, f (x * y) = f x * y + x * f y := by
    rw [ConstantMultiplication.mem_lieSubalgebra_definingHopfIdeal_iff]
    rw [GeneralLinear.tangentMatrix_tangentLieEquivMatrix_symm]
    exact ConstantMultiplication.toMatrix_leibniz_iff (R := R)
      (structureMatrix n R) (matrixUnitBasis n B)
      (toMatrix_mulLeft_matrixUnitBasis n B R) f
  rw [← hmem]
  constructor
  · rintro ⟨d, hd⟩
    have hmatrix : e (HopfIdeal.quotientLieHom (definingHopfIdeal n R) d) = X := by
      apply (Matrix.toLinAlgEquiv (matrixUnitBasis n B)).injective
      rw [hf]
      exact hd
    rw [← hmatrix, e.symm_apply_apply]
    rw [← HopfIdeal.quotientLieEquiv_apply_coe]
    exact ((definingHopfIdeal n R).quotientLieEquiv d).property
  · intro hd
    let q := (definingHopfIdeal n R).quotientLieEquiv (B := B)
    let d := q.symm ⟨e.symm X, hd⟩
    have hqd := (definingHopfIdeal n R).quotientLieHom_quotientLieEquiv_symm ⟨e.symm X, hd⟩
    refine ⟨d, ?_⟩
    rw [tangentEnd_apply, hqd, GeneralLinear.tangentMatrix_tangentLieEquivMatrix_symm, hf]

/-- The tangent Lie algebra of `PGLₙ` consists exactly of inner associative derivations
of the matrix algebra. This includes ranks zero and one and every characteristic. -/
theorem mem_range_tangentEnd_iff
    (f : Module.End B (Matrix (Fin n) (Fin n) B)) :
    f ∈ Set.range (tangentEnd (R := R) n) ↔
      ∃ X : Matrix (Fin n) (Fin n) B,
        f = LinearMap.mulLeft B X - LinearMap.mulRight B X := by
  rw [mem_range_tangentEnd_iff_leibniz,
    LinearMap.leibniz_iff_exists_matrix_eq_mulLeft_sub_mulRight]

/-- The tangent vector of `PGLₙ` given by a matrix: the differential of `GLₙ → PGLₙ`, with the
tangent space of `GLₙ` identified with matrices. As a connection on the trivial `PGLₙ`-torsor it is
the one induced by the connection `D + A` on the trivial `GLₙ`-torsor. -/
def tangentOfMatrix : Matrix (Fin n) (Fin n) B →ₗ⁅B⁆
    Derivation R (coordinateHopfAlgebra n R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) B) :=
  (derivationCompLieHom (B := B) (conjugationMap n R).hom).comp
    (GeneralLinear.tangentLieEquivMatrix (R := R) (B := B) n).symm.toLieHom

/-- The matrix of a tangent vector of `GLₙ` gives its image in the tangent space of `PGLₙ`. -/
@[simp]
theorem tangentOfMatrix_tangentMatrix
    (d : Derivation R (GeneralLinear.coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (GeneralLinear.coordinateHopfAlgebra R n) B)) :
    tangentOfMatrix n (GeneralLinear.tangentMatrix n d) =
      derivationComp (B := B) (conjugationMap n R).hom d := by
  rw [tangentOfMatrix, LieHom.comp_apply, derivationCompLieHom_apply, LieEquiv.coe_toLieHom,
    ← GeneralLinear.tangentLieEquivMatrix_apply, LieEquiv.symm_apply_apply]

/-- The tangent vector of a matrix `A` acts on the matrix algebra by the commutator with `A`. -/
@[simp]
theorem tangentEnd_tangentOfMatrix (A : Matrix (Fin n) (Fin n) B) :
    tangentEnd n (tangentOfMatrix (R := R) n A) =
      LinearMap.mulLeft B A - LinearMap.mulRight B A := by
  obtain ⟨d, rfl⟩ := (GeneralLinear.tangentLinearEquivMatrix (R := R) (B := B) n).surjective A
  rw [GeneralLinear.tangentLinearEquivMatrix_apply, tangentOfMatrix_tangentMatrix,
    tangentEnd_derivationComp_conjugationMap]

/-- Every tangent vector of `PGLₙ` is given by a matrix, over every coefficient ring. -/
theorem tangentOfMatrix_surjective :
    Function.Surjective (tangentOfMatrix (R := R) (B := B) n) := fun d ↦ by
  obtain ⟨A, hA⟩ := (mem_range_tangentEnd_iff n (tangentEnd (R := R) n d)).mp ⟨d, rfl⟩
  exact ⟨A, tangentEnd_injective n (by rw [tangentEnd_tangentOfMatrix, hA])⟩

/-- Two matrices give the same tangent vector of `PGLₙ` exactly when they differ by a scalar
matrix. -/
theorem tangentOfMatrix_eq_iff {A A' : Matrix (Fin n) (Fin n) B} :
    tangentOfMatrix (R := R) n A = tangentOfMatrix n A' ↔ ∃ c : B, A = A' + scalar (Fin n) c := by
  have had := Matrix.ad_eq_zero_iff (A - A')
  rw [LieAlgebra.ad_eq_lmul_left_sub_lmul_right, Pi.sub_apply] at had
  rw [← sub_eq_zero, ← map_sub, ← (tangentEnd_injective n).eq_iff, map_zero,
    tangentEnd_tangentOfMatrix, had]
  exact exists_congr fun c ↦ by rw [eq_comm, sub_eq_iff_eq_add']

/-- If `n` is invertible, every tangent vector of `PGLₙ` is given by a traceless matrix. -/
theorem exists_trace_eq_zero_tangentOfMatrix_eq (hn : IsUnit (n : B))
    (d : Derivation R (coordinateHopfAlgebra n R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) B)) :
    ∃ A : Matrix (Fin n) (Fin n) B, A.trace = 0 ∧ tangentOfMatrix n A = d := by
  obtain ⟨A, rfl⟩ := tangentOfMatrix_surjective (R := R) n d
  obtain ⟨X, c, rfl⟩ := exists_sl_add_smul_one_eq (fun _ ↦ by rwa [Fintype.card_fin]) A
  exact ⟨X, LieAlgebra.SpecialLinear.mem_sl_iff.1 X.property,
    ((tangentOfMatrix_eq_iff n).2 ⟨c, by rw [scalar_apply, smul_one_eq_diagonal]⟩).symm⟩

/-- If `n` is not a zero divisor, two matrices with the same trace give the same tangent vector of
`PGLₙ` only if they are equal. -/
theorem tangentOfMatrix_eq_iff_of_trace_eq (hn : IsLeftRegular (n : B))
    {A A' : Matrix (Fin n) (Fin n) B} (h : A.trace = A'.trace) :
    tangentOfMatrix (R := R) n A = tangentOfMatrix n A' ↔ A = A' := by
  refine ⟨fun hA ↦ ?_, congrArg _⟩
  obtain ⟨c, rfl⟩ := (tangentOfMatrix_eq_iff n).1 hA
  have hc : (n : B) * c = n * 0 := by simpa [trace_add] using h
  rw [hn hc, map_zero, add_zero]

/-- The tangent vector of a matrix is natural in the coefficient algebra. -/
@[simp]
theorem mapValue_tangentOfMatrix {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (A : Matrix (Fin n) (Fin n) B) :
    Derivation.mapValue φ (tangentOfMatrix n A) = tangentOfMatrix n (A.map φ) := by
  obtain ⟨d, rfl⟩ := (GeneralLinear.tangentLinearEquivMatrix (R := R) (B := B) n).surjective A
  rw [GeneralLinear.tangentLinearEquivMatrix_apply, tangentOfMatrix_tangentMatrix,
    Derivation.mapValue_derivationComp, ← tangentOfMatrix_tangentMatrix,
    GeneralLinear.tangentMatrix_mapValue]

/-- Under the extension of scalars of the Lie algebra of `PGLₙ` to `B`, a tangent vector given by a
matrix `X` over `R`, with coefficient `b`, becomes the tangent vector of the matrix `b X`. -/
theorem tangentScalarExtensionEquiv_tmul_tangentOfMatrix
    [Module.Projective R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra n R))]
    (b : B) (X : Matrix (Fin n) (Fin n) R) :
    Derivation.tangentScalarExtensionEquiv
        (b ⊗ₜ[R] (Derivation.cotangentLinearEquiv (R := R) (B := R)).symm (tangentOfMatrix n X)) =
      tangentOfMatrix (R := R) n (b • X.map (algebraMap R B)) := by
  rw [Derivation.tangentScalarExtensionEquiv_tmul, LinearEquiv.apply_symm_apply,
    mapValue_tangentOfMatrix, map_smul, show ⇑(Algebra.ofId R B) = algebraMap R B from
      funext (Algebra.ofId_apply B)]

/-- The tangent Lie algebra of `PGLₙ` is the Lie subalgebra of inner derivations of its
matrix algebra, bundled as the range of `LieAlgebra.ad`. This holds over every commutative
coefficient algebra, in all ranks and characteristics. -/
def tangentLieEquivInnerDerivations :
    Derivation R (coordinateHopfAlgebra n R)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) B) ≃ₗ⁅B⁆
      (LieAlgebra.ad B (Matrix (Fin n) (Fin n) B)).range :=
  (LieEquiv.ofInjective (tangentEnd (R := R) (B := B) n) (tangentEnd_injective n)).trans
    (LieEquiv.ofEq _ _ (by
      ext f
      rw [LieHom.coe_range, LieHom.coe_range, mem_range_tangentEnd_iff]
      simp only [Set.mem_range,
        LieAlgebra.ad_eq_lmul_left_sub_lmul_right, Pi.sub_apply]
      exact exists_congr fun X => eq_comm))

/-- The Lie equivalence acts by the tangent endomorphism of the matrix algebra. -/
@[simp]
theorem tangentLieEquivInnerDerivations_apply
    (d : Derivation R (coordinateHopfAlgebra n R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) B)) :
    (tangentLieEquivInnerDerivations n d : Module.End B (Matrix (Fin n) (Fin n) B)) =
      tangentEnd n d := by
  simp [tangentLieEquivInnerDerivations]

end

end TauCeti.ProjectiveGeneralLinear
