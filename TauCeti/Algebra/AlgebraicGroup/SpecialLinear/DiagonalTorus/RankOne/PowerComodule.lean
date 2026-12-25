/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RankOne.Normalizer
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.GroupLikeLine
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Power representations of the normalizer of the diagonal torus of `SL₂`

Let `T` be the diagonal torus of `SL₂` over a field `k` and `N(T)` its scheme normalizer. The
points of `N(T)` are the matrices `[[a, b], [c, d]]` with `a b = 0`, `c d = 0` and `a d - b c = 1`.
Because of the first two equations, the matrix `[[aⁿ, bⁿ], [cⁿ, dⁿ]]` of `n`-th powers is again
multiplicative for every `n ≥ 1`, so it defines a two-dimensional representation `W_n` of `N(T)`
(`powerRepresentation`). The function `a d + b c` is a character of `N(T)`, the sign character. It
is `1` on `T` and `-1` at the Weyl point `w = [[0, -1], [1, 0]]`, so it is trivial exactly when `k`
has characteristic two (`torusNormalizerSign_eq_one_iff`).

The weights of `W_n` for the cocharacter `t ↦ diag(t, t⁻¹)` are `n` and `-n`, each of multiplicity
one, and the trivial and the sign character have weight `0`.

The last section shows that a function on `N(T)` is determined by its values at the generic diagonal
point `diag(T, T⁻¹)` and at the generic antidiagonal point `diag(T, T⁻¹) w`, both with values in
the Laurent polynomials (`eq_of_torusNormalizerCocharacter_eq`).

## Main declarations

All of the following are in the namespace `TauCeti.SpecialLinear`.

* `torusNormalizer`: the coordinate Hopf algebra of `N(T)`.
* `torusNormalizerMatrix`: its coordinate matrix `[[a, b], [c, d]]`.
* `powerRepresentation`: the representation `W_n`, for `n ≥ 1`.
* `torusNormalizerSign`: the sign character `a d + b c`.
* `torusNormalizerCocharacter`, `torusNormalizerWeylPoint`: the cocharacter `t ↦ diag(t, t⁻¹)` and
  the Weyl point of `N(T)`.
* `finrank_cocharacterWeightSpace_powerRepresentation`: the weights of `W_n`.
* `eq_of_torusNormalizerCocharacter_eq`: functions on `N(T)` are determined by two generic points.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 21.2 and §4.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Lemma VI.11.2, where representations of `N(T)` occur.
-/

public section

open CategoryTheory WithConv Matrix Module
open scoped MatrixGroups TensorProduct

namespace TauCeti.SpecialLinear

universe u v w

variable (k : Type u) [Field k]

/-! ### The coordinate matrix -/

/-- The coordinate Hopf algebra of the normalizer `N(T)` of the diagonal torus of `SL₂`. -/
@[expose]
noncomputable def torusNormalizer : CommHopfAlgCat.{u} k :=
  CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) (diagonalTorusDefiningIdeal 1 k).normalizer

/-- Restriction of functions from `SL₂` to the normalizer of the diagonal torus. -/
noncomputable def torusNormalizerRestrict : coordinateHopfAlgebra k 2 →ₐc[k] torusNormalizer k :=
  (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k 2)
    (diagonalTorusDefiningIdeal 1 k).normalizer).hom

/-- Restriction of functions from `SL₂` to the normalizer of the diagonal torus is surjective. -/
theorem torusNormalizerRestrict_surjective : Function.Surjective (torusNormalizerRestrict k) :=
  CommHopfAlgCat.mkQuotient_surjective _ _

/-- The coordinate matrix `[[a, b], [c, d]]` of the normalizer of the diagonal torus of `SL₂`: the
matrix of its universal point. -/
noncomputable def torusNormalizerMatrix : Matrix (Fin 2) (Fin 2) (torusNormalizer k) :=
  pointsMulEquiv (R := k) (A := torusNormalizer k) 2 (toConv (torusNormalizerRestrict k).toAlgHom)

variable {k}

/-- The functions on `SL₂` restricting to zero on the normalizer of the diagonal torus are those in
the normalizer of the defining ideal of the torus. -/
theorem torusNormalizerRestrict_eq_zero_iff {x : coordinateHopfAlgebra k 2} :
    torusNormalizerRestrict k x = 0 ↔ x ∈ (diagonalTorusDefiningIdeal 1 k).normalizer :=
  CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _

/-- A point of the normalizer takes the coordinate matrix to its matrix. -/
theorem apply_torusNormalizerMatrix {A : Type w} [CommRing A] [Algebra k A]
    (g : WithConv (torusNormalizer k →ₐ[k] A)) (i j : Fin 2) :
    g.ofConv (torusNormalizerMatrix k i j) =
      pointsMulEquiv (R := k) (A := A) 2
        (BialgHom.mapDomain (torusNormalizerRestrict k) g) i j := by
  rw [torusNormalizerMatrix, ← pointsMulEquiv_mapValue_apply, AlgHom.mapValue_apply,
    BialgHom.mapDomain_apply, ofConv_toConv]

/-- A point of the normalizer is determined by its values on the coordinate matrix. -/
theorem torusNormalizer_point_ext {A : Type w} [CommRing A] [Algebra k A]
    {g h : WithConv (torusNormalizer k →ₐ[k] A)}
    (hgh : ∀ i j, g.ofConv (torusNormalizerMatrix k i j) = h.ofConv (torusNormalizerMatrix k i j)) :
    g = h := by
  have hmap : BialgHom.mapDomain (torusNormalizerRestrict k) g =
      BialgHom.mapDomain (torusNormalizerRestrict k) h :=
    (pointsMulEquiv (R := k) (A := A) 2).injective <| SpecialLinearGroup.ext _ _ fun i j ↦ by
      rw [← apply_torusNormalizerMatrix, hgh, apply_torusNormalizerMatrix]
  refine WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := torusNormalizerRestrict_surjective k x
  rw [← BialgHom.mapDomain_apply_apply, hmap, BialgHom.mapDomain_apply_apply]

/-- The matrix of a product of two points of the normalizer is the product of their matrices. -/
theorem mul_apply_torusNormalizerMatrix {A : Type w} [CommRing A] [Algebra k A]
    (g h : WithConv (torusNormalizer k →ₐ[k] A)) (i j : Fin 2) :
    (g * h).ofConv (torusNormalizerMatrix k i j) =
      ∑ l, g.ofConv (torusNormalizerMatrix k i l) * h.ofConv (torusNormalizerMatrix k l j) := by
  simp only [apply_torusNormalizerMatrix, map_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply]

/-- The product of the two entries of a row of the coordinate matrix is zero. -/
theorem torusNormalizerMatrix_mul_eq_zero (i : Fin 2) :
    torusNormalizerMatrix k i 0 * torusNormalizerMatrix k i 1 = 0 := by
  have h := (mem_quotientPointsSubgroup_normalizer_diagonalTorusDefiningIdeal_one_iff.{u, u}
    (toConv (torusNormalizerRestrict k).toAlgHom)).mp
      ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr
        fun _ ↦ torusNormalizerRestrict_eq_zero_iff.mpr)
  fin_cases i
  exacts [h.1, h.2]

/-- The determinant of the coordinate matrix is `1`. -/
theorem torusNormalizerMatrix_det :
    torusNormalizerMatrix k 0 0 * torusNormalizerMatrix k 1 1 -
      torusNormalizerMatrix k 0 1 * torusNormalizerMatrix k 1 0 = 1 :=
  SpecialLinearGroup.fin_two_mul_sub_mul_eq_one
    (pointsMulEquiv (R := k) (A := torusNormalizer k) 2 _)

/-- The coordinate matrix is the image of the coefficient matrix of the standard representation of
`SL₂`. -/
private theorem torusNormalizerMatrix_eq_map :
    letI := standardComodule k 2
    torusNormalizerMatrix k =
      (Comodule.coefficientMatrix (C := coordinateHopfAlgebra k 2) (Pi.basisFun k (Fin 2))).map
        (torusNormalizerRestrict k) := by
  let := standardComodule k 2
  ext i j
  rw [Matrix.map_apply, torusNormalizerMatrix, ← ofConv_coefficientMatrix, ofConv_toConv,
    BialgHom.coe_toAlgHom]

/-- The comultiplication of an entry of the coordinate matrix is given by matrix multiplication. -/
theorem comul_torusNormalizerMatrix (i j : Fin 2) :
    Coalgebra.comul (R := k) (torusNormalizerMatrix k i j) =
      ∑ l, torusNormalizerMatrix k i l ⊗ₜ[k] torusNormalizerMatrix k l j := by
  let := standardComodule k 2
  rw [torusNormalizerMatrix_eq_map]
  exact (Comodule.map_comul_iff k _).mp (Comodule.map_comul_map k _ _
    ((Comodule.map_comul_iff k _).mpr fun i j ↦ Comodule.comul_coefficientMatrix_eq_sum _ i j)) i j

/-- The counit of the entries of the coordinate matrix gives the identity matrix. -/
theorem counit_torusNormalizerMatrix (i j : Fin 2) :
    Coalgebra.counit (R := k) (torusNormalizerMatrix k i j) = if i = j then 1 else 0 := by
  let := standardComodule k 2
  rw [torusNormalizerMatrix_eq_map]
  exact (Comodule.map_counit_iff k _).mp (Comodule.map_counit_map k _ _
    ((Comodule.map_counit_iff k _).mpr fun i j ↦ Comodule.counit_coefficientMatrix _ i j)) i j

/-! ### The power representations -/

/-- The comultiplication of the `n`-th power of an entry of the coordinate matrix, for `n ≠ 0`. The
mixed terms vanish because the product of the two entries of each row is zero. -/
theorem comul_torusNormalizerMatrix_pow {n : ℕ} (hn : n ≠ 0) (i j : Fin 2) :
    Coalgebra.comul (R := k) (torusNormalizerMatrix k i j ^ n) =
      ∑ l, (torusNormalizerMatrix k i l ^ n) ⊗ₜ[k] (torusNormalizerMatrix k l j ^ n) := by
  rw [Bialgebra.comul_pow, comul_torusNormalizerMatrix, Fin.sum_univ_two, Fin.sum_univ_two,
    Commute.add_pow_eq_pow_add_pow_of_mul_eq_zero (Commute.all _ _) _ hn,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow]
  rw [Algebra.TensorProduct.tmul_mul_tmul, torusNormalizerMatrix_mul_eq_zero,
    TensorProduct.zero_tmul]

/-- The counit of the `n`-th powers of the entries of the coordinate matrix, for `n ≠ 0`. -/
theorem counit_torusNormalizerMatrix_pow {n : ℕ} (hn : n ≠ 0) (i j : Fin 2) :
    Coalgebra.counit (R := k) (torusNormalizerMatrix k i j ^ n) = if i = j then 1 else 0 := by
  rw [Bialgebra.counit_pow, counit_torusNormalizerMatrix, ite_pow, one_pow, zero_pow hn]

variable (k) in
/-- The matrix of `n`-th powers `[[aⁿ, bⁿ], [cⁿ, dⁿ]]` defines a comodule structure on `k²` over
the coordinate ring of the normalizer of the diagonal torus of `SL₂`, for `n ≥ 1`. -/
@[instance_reducible]
noncomputable def powerComodule (n : ℕ+) : Comodule k (torusNormalizer k) (Fin 2 → k) :=
  Comodule.matrixComodule k ((torusNormalizerMatrix k).map (· ^ (n : ℕ)))
    ((Comodule.map_comul_iff k _).mpr (comul_torusNormalizerMatrix_pow n.ne_zero))
    (Comodule.counit_basisFun_of_map_counit k _
      ((Comodule.map_counit_iff k _).mpr (counit_torusNormalizerMatrix_pow n.ne_zero)))

variable (k) in
/-- **The two-dimensional representation `W_n` of the normalizer `N(T)`**, for `n ≥ 1`: a point
`[[a, b], [c, d]]` acts on `k²` by the matrix `[[aⁿ, bⁿ], [cⁿ, dⁿ]]` of `n`-th powers. -/
@[expose]
noncomputable def powerRepresentation (n : ℕ+) : FGComoduleCat.{u, u, u} k (torusNormalizer k) :=
  letI := powerComodule k n
  .of (Fin 2 → k)

variable (k) in
/-- The standard basis of `W_n`. -/
noncomputable def powerRepresentationBasis (n : ℕ+) : Basis (Fin 2) k (powerRepresentation k n) :=
  Pi.basisFun k (Fin 2)

/-- The coaction of `W_n` on its standard basis is given by the matrix of `n`-th powers. -/
@[simp]
theorem coact_powerRepresentationBasis (n : ℕ+) (j : Fin 2) :
    Comodule.coact (R := k) (C := torusNormalizer k) (powerRepresentationBasis k n j) =
      ∑ i, powerRepresentationBasis k n i ⊗ₜ[k] (torusNormalizerMatrix k i j ^ (n : ℕ)) := by
  let := powerComodule k n
  exact (LinearMap.congr_fun (Comodule.matrixComodule_coact k _ _ _) _).trans
    (Comodule.matrixCoact_apply_basisFun k ((torusNormalizerMatrix k).map (· ^ (n : ℕ))) j)

/-- The representation `W_n` is two-dimensional. -/
@[simp]
theorem finrank_powerRepresentation (n : ℕ+) : finrank k (powerRepresentation k n) = 2 := by
  rw [finrank_eq_card_basis (powerRepresentationBasis k n), Fintype.card_fin]

/-! ### The sign character -/

variable (k) in
/-- **The sign character of the normalizer of the diagonal torus of `SL₂`**: the group-like
function `a d + b c`. It is `1` on the diagonal matrices and `-1` on the antidiagonal ones. -/
noncomputable def torusNormalizerSign : GroupLike k (torusNormalizer k) where
  val := torusNormalizerMatrix k 0 0 * torusNormalizerMatrix k 1 1 +
    torusNormalizerMatrix k 0 1 * torusNormalizerMatrix k 1 0
  isGroupLikeElem_val := by
    have h₀ := torusNormalizerMatrix_mul_eq_zero (k := k) 0
    have h₁ := torusNormalizerMatrix_mul_eq_zero (k := k) 1
    refine ⟨?_, ?_⟩
    · rw [map_add, Bialgebra.counit_mul, Bialgebra.counit_mul, counit_torusNormalizerMatrix,
        counit_torusNormalizerMatrix, counit_torusNormalizerMatrix]
      simp
    · rw [map_add, Bialgebra.comul_mul, Bialgebra.comul_mul, comul_torusNormalizerMatrix,
        comul_torusNormalizerMatrix, comul_torusNormalizerMatrix, comul_torusNormalizerMatrix]
      simp only [Fin.sum_univ_two, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        TensorProduct.tmul_add, TensorProduct.add_tmul, h₀, h₁,
        mul_comm (torusNormalizerMatrix k 0 1) (torusNormalizerMatrix k 0 0),
        mul_comm (torusNormalizerMatrix k 1 1) (torusNormalizerMatrix k 1 0),
        mul_comm (torusNormalizerMatrix k 1 1) (torusNormalizerMatrix k 0 0),
        mul_comm (torusNormalizerMatrix k 1 0) (torusNormalizerMatrix k 0 1),
        TensorProduct.tmul_zero]
      abel

/-- The sign character is the function `a d + b c`. -/
theorem coe_torusNormalizerSign :
    (torusNormalizerSign k : torusNormalizer k) =
      torusNormalizerMatrix k 0 0 * torusNormalizerMatrix k 1 1 +
        torusNormalizerMatrix k 0 1 * torusNormalizerMatrix k 1 0 :=
  (rfl)

/-! ### The torus and the Weyl point -/

variable (k) in
/-- The coroot cocharacter `t ↦ diag(t, t⁻¹)` of `SL₂` lands in the diagonal torus, hence in its
normalizer. -/
private theorem normalizer_toIdeal_le_ker_simpleCorootCocharacter :
    (diagonalTorusDefiningIdeal 1 k).normalizer.toIdeal ≤
      RingHom.ker (simpleCorootCocharacter 1 k 0).toAlgHom.toRingHom := by
  intro x hx
  have hmem : Cocharacter.genericPoint k (simpleCorootCocharacter 1 k 0) ∈
      CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k 2)
        (diagonalTorusDefiningIdeal 1 k) (CommAlgCat.of k _) := by
    rw [mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_one_iff,
      Cocharacter.genericPoint_eq_pointsHom, pointsMulEquiv_pointsHom_simpleCorootCocharacter]
    simp
  rw [BialgHom.genericPoint_self] at hmem
  exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hmem x
    (HopfIdeal.normalizer_le _ (HopfIdeal.mem_toIdeal.mp hx))

/-- The Weyl point of `SL₂` lies in the normalizer of the diagonal torus. -/
private theorem weylPoint_apply_eq_zero (x : coordinateHopfAlgebra k 2)
    (hx : x ∈ (diagonalTorusDefiningIdeal 1 k).normalizer) : (weylPoint k).ofConv x = 0 := by
  refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ (CommAlgCat.of k k) _).mp ?_ x hx
  rw [mem_quotientPointsSubgroup_normalizer_diagonalTorusDefiningIdeal_one_iff.{u, u},
    pointsMulEquiv_weylPoint]
  simp

variable (k) in
/-- The cocharacter `t ↦ diag(t, t⁻¹)` of the normalizer of the diagonal torus of `SL₂`. -/
noncomputable def torusNormalizerCocharacter : torusNormalizer k →ₐc[k] LaurentPolynomial k :=
  Bialgebra.Quotient.liftBialgHom _ (simpleCorootCocharacter 1 k 0)
    (normalizer_toIdeal_le_ker_simpleCorootCocharacter k)

variable (k) in
/-- The Weyl point `w = [[0, -1], [1, 0]]`, as a point of the normalizer of the diagonal torus of
`SL₂`. -/
noncomputable def torusNormalizerWeylPoint : WithConv (torusNormalizer k →ₐ[k] k) :=
  CommHopfAlgCat.liftQuotientPoint _ _ (CommAlgCat.of k k) (weylPoint k) weylPoint_apply_eq_zero

/-- The cocharacter `t ↦ diag(t, t⁻¹)` of the normalizer is the coroot cocharacter of `SL₂`. -/
theorem torusNormalizerCocharacter_torusNormalizerRestrict (x : coordinateHopfAlgebra k 2) :
    torusNormalizerCocharacter k (torusNormalizerRestrict k x) =
      simpleCorootCocharacter 1 k 0 x :=
  Bialgebra.Quotient.liftBialgHom_mk _ _ (normalizer_toIdeal_le_ker_simpleCorootCocharacter k) x

/-- The Weyl point of the normalizer is the Weyl point of `SL₂`. -/
theorem torusNormalizerWeylPoint_torusNormalizerRestrict (x : coordinateHopfAlgebra k 2) :
    (torusNormalizerWeylPoint k).ofConv (torusNormalizerRestrict k x) =
      (weylPoint k).ofConv x :=
  CommHopfAlgCat.liftQuotientPoint_mk _ _ _ _ weylPoint_apply_eq_zero x

variable (k) in
/-- The generic antidiagonal point `diag(T, T⁻¹) w = [[0, -T], [T⁻¹, 0]]` of the normalizer of the
diagonal torus of `SL₂`, with values in the Laurent polynomials. -/
noncomputable def torusNormalizerAntidiagonal :
    WithConv (torusNormalizer k →ₐ[k] LaurentPolynomial k) :=
  Cocharacter.genericPoint k (torusNormalizerCocharacter k) *
    AlgHom.mapValue (Algebra.ofId k _) (torusNormalizerWeylPoint k)

variable (k) in
/-- The generic antidiagonal point is the product of the generic point of the torus and the Weyl
point. -/
theorem torusNormalizerAntidiagonal_eq_mul :
    torusNormalizerAntidiagonal k = Cocharacter.genericPoint k (torusNormalizerCocharacter k) *
      AlgHom.mapValue (Algebra.ofId k _) (torusNormalizerWeylPoint k) :=
  (rfl)

section Points

variable {A : Type w} [CommRing A] [Algebra k A]

/-- The value at `s` of the cocharacter of the normalizer, as a point of `SL₂`. -/
private theorem mapDomain_pointsHom_torusNormalizerCocharacter (s : Aˣ) :
    BialgHom.mapDomain (torusNormalizerRestrict k)
      (Cocharacter.pointsHom A (torusNormalizerCocharacter k) s) =
        Cocharacter.pointsHom A (simpleCorootCocharacter 1 k 0) s := by
  ext x
  simp [Cocharacter.pointsHom_apply,
    torusNormalizerCocharacter_torusNormalizerRestrict (k := k)]

/-- The Weyl point of the normalizer over an algebra, as a point of `SL₂`. -/
private theorem mapDomain_mapValue_torusNormalizerWeylPoint :
    BialgHom.mapDomain (torusNormalizerRestrict k)
      (AlgHom.mapValue (Algebra.ofId k A) (torusNormalizerWeylPoint k)) =
        AlgHom.mapValue (Algebra.ofId k A) (weylPoint k) := by
  ext x
  simp [AlgHom.mapValue_apply, torusNormalizerWeylPoint_torusNormalizerRestrict (k := k)]

/-- The value at a unit `s` of the cocharacter `t ↦ diag(t, t⁻¹)` sends the coordinate matrix to
`diag(s, s⁻¹)`. -/
theorem pointsHom_torusNormalizerCocharacter_torusNormalizerMatrix (s : Aˣ) (i j : Fin 2) :
    (Cocharacter.pointsHom A (torusNormalizerCocharacter k) s).ofConv
      (torusNormalizerMatrix k i j) = !![(s : A), 0; 0, (s⁻¹ : Aˣ)] i j := by
  rw [apply_torusNormalizerMatrix, mapDomain_pointsHom_torusNormalizerCocharacter,
    pointsMulEquiv_pointsHom_simpleCorootCocharacter]
  fin_cases i <;> fin_cases j <;> simp

end Points

/-- The generic antidiagonal point sends the coordinate matrix to `[[0, -T], [T⁻¹, 0]]`. -/
@[simp]
theorem torusNormalizerAntidiagonal_torusNormalizerMatrix (i j : Fin 2) :
    (torusNormalizerAntidiagonal k).ofConv (torusNormalizerMatrix k i j) =
      !![0, -LaurentPolynomial.T 1; LaurentPolynomial.T (-1), 0] i j := by
  rw [apply_torusNormalizerMatrix, torusNormalizerAntidiagonal, map_mul,
    Cocharacter.genericPoint_eq_pointsHom, mapDomain_pointsHom_torusNormalizerCocharacter,
    mapDomain_mapValue_torusNormalizerWeylPoint, map_mul,
    pointsMulEquiv_pointsHom_simpleCorootCocharacter, pointsMulEquiv_mapValue_weylPoint]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The cocharacter `t ↦ diag(t, t⁻¹)` sends the coordinate matrix to `diag(T, T⁻¹)`. -/
@[simp]
theorem torusNormalizerCocharacter_torusNormalizerMatrix (i j : Fin 2) :
    torusNormalizerCocharacter k (torusNormalizerMatrix k i j) =
      !![LaurentPolynomial.T 1, 0; 0, LaurentPolynomial.T (-1)] i j := by
  have h := pointsHom_torusNormalizerCocharacter_torusNormalizerMatrix (k := k)
    (LaurentPolynomial.genericUnit k) i j
  rw [← Cocharacter.genericPoint_eq_pointsHom, BialgHom.genericPoint_self] at h
  simpa using h

/-- The Weyl point sends the coordinate matrix to `[[0, -1], [1, 0]]`. -/
@[simp]
theorem torusNormalizerWeylPoint_torusNormalizerMatrix (i j : Fin 2) :
    (torusNormalizerWeylPoint k).ofConv (torusNormalizerMatrix k i j) = !![0, -1; 1, 0] i j := by
  have h : BialgHom.mapDomain (torusNormalizerRestrict k) (torusNormalizerWeylPoint k) =
      weylPoint k := by
    ext x
    rw [BialgHom.mapDomain_apply_apply, torusNormalizerWeylPoint_torusNormalizerRestrict]
  rw [apply_torusNormalizerMatrix, h, pointsMulEquiv_weylPoint,
    TauCeti.Matrix.SpecialLinearGroup.coe_modularGroup_S]

/-- The sign character is trivial on the torus. -/
@[simp]
theorem torusNormalizerCocharacter_torusNormalizerSign :
    torusNormalizerCocharacter k (torusNormalizerSign k) = 1 := by
  rw [coe_torusNormalizerSign]
  simp only [map_add, map_mul, torusNormalizerCocharacter_torusNormalizerMatrix]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, zero_mul, add_zero]
  rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

/-- The sign character takes the value `-1` at the Weyl point. -/
@[simp]
theorem torusNormalizerWeylPoint_torusNormalizerSign :
    (torusNormalizerWeylPoint k).ofConv (torusNormalizerSign k) = -1 := by
  simp [coe_torusNormalizerSign]

/-- **The sign character is trivial exactly in characteristic two.** -/
@[simp]
theorem torusNormalizerSign_eq_one_iff : torusNormalizerSign k = 1 ↔ (2 : k) = 0 := by
  constructor
  · intro h
    have h' := torusNormalizerWeylPoint_torusNormalizerSign (k := k)
    rw [h, GroupLike.val_one, map_one] at h'
    linear_combination h'
  · intro h
    refine GroupLike.val_injective ?_
    have h₂ : (2 : torusNormalizer k) = 0 := by
      rw [← map_ofNat (algebraMap k (torusNormalizer k)) 2, h, map_zero]
    rw [coe_torusNormalizerSign, GroupLike.val_one]
    linear_combination torusNormalizerMatrix_det (k := k) +
      torusNormalizerMatrix k 0 1 * torusNormalizerMatrix k 1 0 * h₂

/-! ### Weights -/

/-- The first basis vector of `W_n` has weight `n` and the second has weight `-n`. -/
theorem powerRepresentationBasis_mem_cocharacterWeightSpace (n : ℕ+) (j : Fin 2) :
    powerRepresentationBasis k n j ∈ (torusNormalizerCocharacter k).cocharacterWeightSpace
      (powerRepresentation k n) (![(n : ℤ), -n] j) := by
  rw [BialgHom.mem_cocharacterWeightSpace, coact_powerRepresentationBasis, map_sum]
  fin_cases j <;> simp [LaurentPolynomial.T_pow, zero_pow n.ne_zero]

/-- The weights of `W_n` are `n` and `-n`, each of multiplicity one. -/
theorem finrank_cocharacterWeightSpace_powerRepresentation (n : ℕ+) (m : ℤ) :
    finrank k ((torusNormalizerCocharacter k).cocharacterWeightSpace
      (powerRepresentation k n) m) = if m.natAbs = n then 1 else 0 := by
  have hn := n.pos
  rw [(powerRepresentationBasis k n).finrank_cocharacterWeightSpace_eq_card _
    (powerRepresentationBasis_mem_cocharacterWeightSpace n), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
  simp only [cons_val_zero, cons_val_one]
  grind

/-- The trivial character has weight `0`. -/
theorem cocharacterWeightSpace_one_line (m : ℤ) :
    (torusNormalizerCocharacter k).cocharacterWeightSpace
      (1 : GroupLike k (torusNormalizer k)).line m = if m = 0 then ⊤ else ⊥ :=
  BialgHom.cocharacterWeightSpace_groupLike _ k _ (by simp) m

/-- The sign character has weight `0`, like the trivial character. -/
theorem cocharacterWeightSpace_torusNormalizerSign_line (m : ℤ) :
    (torusNormalizerCocharacter k).cocharacterWeightSpace (torusNormalizerSign k).line m =
      if m = 0 then ⊤ else ⊥ :=
  BialgHom.cocharacterWeightSpace_groupLike _ k _ (by simp) m

/-! ### Functions on the normalizer -/

/-- Every diagonal point of `SL₂` is a value of the coroot cocharacter. -/
private theorem exists_eq_pointsHom_simpleCorootCocharacter {A : Type w} [CommRing A] [Algebra k A]
    {g : HopfAlgebra.points (R := k) (H := coordinateHopfAlgebra k 2) (CommAlgCat.of k A)}
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k 2)
      (diagonalTorusDefiningIdeal 1 k) (CommAlgCat.of k A)) :
    ∃ s : Aˣ, g = Cocharacter.pointsHom A (simpleCorootCocharacter 1 k 0) s := by
  rw [mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_one_iff] at hg
  let M := pointsMulEquiv (R := k) (A := A) 2 g
  have hdet : M 0 0 * M 1 1 = 1 := by
    linear_combination SpecialLinearGroup.fin_two_mul_sub_mul_eq_one M + M 1 0 * hg.1
  refine ⟨⟨M 0 0, M 1 1, hdet, by rw [mul_comm, hdet]⟩,
    (pointsMulEquiv (R := k) (A := A) 2).injective ?_⟩
  rw [pointsMulEquiv_pointsHom_simpleCorootCocharacter]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, hg.1, hg.2]

/-- **The coordinate ring of the normalizer embeds into two copies of that of the torus.** A
function on the normalizer of the diagonal torus of `SL₂` is determined by its values at the generic
diagonal point `diag(T, T⁻¹)` and at the generic antidiagonal point `[[0, -T], [T⁻¹, 0]]`. -/
theorem eq_of_torusNormalizerCocharacter_eq {x y : torusNormalizer k}
    (h : torusNormalizerCocharacter k x = torusNormalizerCocharacter k y)
    (h' : (torusNormalizerAntidiagonal k).ofConv x = (torusNormalizerAntidiagonal k).ofConv y) :
    x = y := by
  obtain ⟨z, hz⟩ := torusNormalizerRestrict_surjective k (x - y)
  rw [← sub_eq_zero, ← map_sub, ← hz] at h h'
  rw [← sub_eq_zero, ← hz, torusNormalizerRestrict_eq_zero_iff,
    mem_normalizer_diagonalTorusDefiningIdeal_one_iff]
  -- The universal point of the torus is `diag(s, s⁻¹)` for a unit `s`.
  obtain ⟨s, hs⟩ := exists_eq_pointsHom_simpleCorootCocharacter
    (CommHopfAlgCat.universalPoint_mem_quotientPointsSubgroup (coordinateHopfAlgebra k 2)
      (diagonalTorusDefiningIdeal 1 k))
  refine ⟨(CommHopfAlgCat.universalPoint_apply_eq_zero_iff _ _).mp ?_, ?_⟩
  · rw [hs, Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply_apply,
      ← torusNormalizerCocharacter_torusNormalizerRestrict, h, map_zero]
  · -- `diag(s, s⁻¹) w⁻¹` is the value of the generic antidiagonal point at `T = -s`.
    have hw : CommHopfAlgCat.universalPoint (coordinateHopfAlgebra k 2)
        (diagonalTorusDefiningIdeal 1 k) * (AlgHom.mapValue (Algebra.ofId k _) (weylPoint k))⁻¹ =
          AlgHom.mapValue (laurentEval (R := k) (-s)) (BialgHom.mapDomain
            (torusNormalizerRestrict k) (torusNormalizerAntidiagonal k)) := by
      refine (pointsMulEquiv (R := k) 2).injective ?_
      ext i j
      rw [pointsMulEquiv_mapValue_apply, ← apply_torusNormalizerMatrix,
        torusNormalizerAntidiagonal_torusNormalizerMatrix, hs, map_mul, map_inv,
        pointsMulEquiv_mapValue_weylPoint, pointsMulEquiv_pointsHom_simpleCorootCocharacter,
        SpecialLinearGroup.SL2_inv_expl]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    rw [hw, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      BialgHom.mapDomain_apply_apply, h', map_zero]

end TauCeti.SpecialLinear
