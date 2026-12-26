/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RankOne.Normalizer
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.GroupLikeLine
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.GroupLike

/-!
# Power representations of the normalizer of the diagonal torus of `SL₂`

Let `T` be the diagonal torus of `SL₂` over a field `k` and `N(T)` its scheme normalizer. The
points of `N(T)` are the matrices `[[a, b], [c, d]]` with `a b = 0`, `c d = 0` and `a d - b c = 1`.
Because of the first two equations, the matrix `[[aⁿ, bⁿ], [cⁿ, dⁿ]]` of `n`-th powers is again
multiplicative for every `n ≥ 1`, so it defines a two-dimensional representation `W_n` of `N(T)`
(`torusNormalizerPowerRepresentation`). The function `a d + b c` is a character of `N(T)`, the sign
character. It is `1` on `T` and `-1` at the Weyl point `w = [[0, -1], [1, 0]]`, so it is trivial
exactly when `k` has characteristic two (`torusNormalizerSign_eq_one_iff`).

The weights of `W_n` for the cocharacter `t ↦ diag(t, t⁻¹)` are `n` and `-n`, each of multiplicity
one, and the sign character has weight `0`, like the trivial character.

The coordinate ring of `N(T)`, its coordinate matrix, its cocharacter and its Weyl point are defined
in `TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RankOne.Normalizer`.

## Main declarations

All of the following are in the namespace `TauCeti.SpecialLinear`.

* `torusNormalizerPowerRepresentation`: the representation `W_n`, for `n ≥ 1`.
* `basePointsRepresentation_torusNormalizerWeylPoint_torusNormalizerPowerRepresentationBasis_zero`,
  `basePointsRepresentation_torusNormalizerWeylPoint_torusNormalizerPowerRepresentationBasis_one`:
  the action of the Weyl point on the standard basis of `W_n`.
* `torusNormalizerSign`: the sign character `a d + b c`.
* `finrank_cocharacterWeightSpace_torusNormalizerPowerRepresentation`,
  `cocharacterWeightSpace_torusNormalizerPowerRepresentation_eq_bot_iff`: the weights of `W_n`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 21.2 and §4.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Lemma VI.11.2, where representations of `N(T)` occur.
-/

public section

open Matrix Module
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u

variable {k : Type u} [Field k]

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
private noncomputable def torusNormalizerPowerComodule (n : ℕ+) :
    Comodule k (diagonalTorusNormalizerCoordinateHopfAlgebra k) (Fin 2 → k) :=
  Comodule.matrixComodule k ((torusNormalizerMatrix k).map (· ^ (n : ℕ)))
    ((Comodule.map_comul_iff k _).mpr (comul_torusNormalizerMatrix_pow n.ne_zero))
    (Comodule.counit_basisFun_of_map_counit k _
      ((Comodule.map_counit_iff k _).mpr (counit_torusNormalizerMatrix_pow n.ne_zero)))

variable (k) in
/-- **The two-dimensional representation `W_n` of the normalizer `N(T)`**, for `n ≥ 1`: a point
`[[a, b], [c, d]]` acts on `k²` by the matrix `[[aⁿ, bⁿ], [cⁿ, dⁿ]]` of `n`-th powers. -/
noncomputable def torusNormalizerPowerRepresentation (n : ℕ+) :
    FGComoduleCat.{u, u, u} k (diagonalTorusNormalizerCoordinateHopfAlgebra k) :=
  letI := torusNormalizerPowerComodule k n
  .of (Fin 2 → k)

variable (k) in
/-- The standard basis of `W_n`. -/
noncomputable def torusNormalizerPowerRepresentationBasis (n : ℕ+) :
    Basis (Fin 2) k (torusNormalizerPowerRepresentation k n) :=
  Pi.basisFun k (Fin 2)

/-- The coaction of `W_n` on its standard basis is given by the matrix of `n`-th powers. -/
@[simp]
theorem coact_torusNormalizerPowerRepresentationBasis (n : ℕ+) (j : Fin 2) :
    Comodule.coact (R := k) (C := diagonalTorusNormalizerCoordinateHopfAlgebra k)
        (torusNormalizerPowerRepresentationBasis k n j) =
      ∑ i, torusNormalizerPowerRepresentationBasis k n i ⊗ₜ[k]
        (torusNormalizerMatrix k i j ^ (n : ℕ)) := by
  -- By definition `W_n` is `k²` with the comodule structure `torusNormalizerPowerComodule k n`.
  let := torusNormalizerPowerComodule k n
  exact (LinearMap.congr_fun (Comodule.matrixComodule_coact k _ _ _) _).trans
    (Comodule.matrixCoact_apply_basisFun k ((torusNormalizerMatrix k).map (· ^ (n : ℕ))) j)

/-- The Weyl point sends the first basis vector of `W_n` to the second. -/
@[simp]
theorem
    basePointsRepresentation_torusNormalizerWeylPoint_torusNormalizerPowerRepresentationBasis_zero
    (n : ℕ+) :
    Comodule.basePointsRepresentation (torusNormalizerPowerRepresentation k n)
      (torusNormalizerWeylPoint k) (torusNormalizerPowerRepresentationBasis k n 0) =
        torusNormalizerPowerRepresentationBasis k n 1 := by
  rw [Comodule.basePointsRepresentation_apply, Comodule.endOfPoint_tmul,
    coact_torusNormalizerPowerRepresentationBasis]
  simp [Fin.sum_univ_two, zero_pow n.ne_zero]

/-- The Weyl point sends the second basis vector of `W_n` to `(-1)ⁿ` times the first. -/
@[simp]
theorem
    basePointsRepresentation_torusNormalizerWeylPoint_torusNormalizerPowerRepresentationBasis_one
    (n : ℕ+) :
    Comodule.basePointsRepresentation (torusNormalizerPowerRepresentation k n)
      (torusNormalizerWeylPoint k) (torusNormalizerPowerRepresentationBasis k n 1) =
        (-1 : k) ^ (n : ℕ) • torusNormalizerPowerRepresentationBasis k n 0 := by
  rw [Comodule.basePointsRepresentation_apply, Comodule.endOfPoint_tmul,
    coact_torusNormalizerPowerRepresentationBasis]
  simp [Fin.sum_univ_two, zero_pow n.ne_zero]

/-- The representation `W_n` is two-dimensional. -/
@[simp]
theorem finrank_torusNormalizerPowerRepresentation (n : ℕ+) :
    finrank k (torusNormalizerPowerRepresentation k n) = 2 := by
  rw [finrank_eq_card_basis (torusNormalizerPowerRepresentationBasis k n), Fintype.card_fin]

/-! ### The sign character -/

variable (k) in
/-- **The sign character of the normalizer of the diagonal torus of `SL₂`**: the group-like
function `a d + b c`. It is `1` on the diagonal matrices and `-1` on the antidiagonal ones. -/
noncomputable def torusNormalizerSign :
    GroupLike k (diagonalTorusNormalizerCoordinateHopfAlgebra k) where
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
theorem val_torusNormalizerSign :
    (torusNormalizerSign k : diagonalTorusNormalizerCoordinateHopfAlgebra k) =
      torusNormalizerMatrix k 0 0 * torusNormalizerMatrix k 1 1 +
        torusNormalizerMatrix k 0 1 * torusNormalizerMatrix k 1 0 :=
  (rfl)

/-- The sign character is trivial on the torus. -/
@[simp]
theorem torusNormalizerCocharacter_torusNormalizerSign :
    torusNormalizerCocharacter k (torusNormalizerSign k) = 1 := by
  rw [val_torusNormalizerSign]
  simp only [map_add, map_mul, torusNormalizerCocharacter_torusNormalizerMatrix]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, zero_mul, add_zero]
  rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

/-- The sign character takes the value `-1` at the Weyl point. -/
@[simp]
theorem torusNormalizerWeylPoint_torusNormalizerSign :
    (torusNormalizerWeylPoint k).ofConv (torusNormalizerSign k) = -1 := by
  simp [val_torusNormalizerSign]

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
    have h₂ : (2 : diagonalTorusNormalizerCoordinateHopfAlgebra k) = 0 := by
      rw [← map_ofNat (algebraMap k (diagonalTorusNormalizerCoordinateHopfAlgebra k)) 2, h,
        map_zero]
    rw [val_torusNormalizerSign, GroupLike.val_one]
    linear_combination torusNormalizerMatrix_mul_sub_mul_eq_one (k := k) +
      torusNormalizerMatrix k 0 1 * torusNormalizerMatrix k 1 0 * h₂

/-! ### Weights -/

/-- The first basis vector of `W_n` has weight `n` and the second has weight `-n`. -/
theorem torusNormalizerPowerRepresentationBasis_mem_cocharacterWeightSpace (n : ℕ+) (j : Fin 2) :
    torusNormalizerPowerRepresentationBasis k n j ∈
      (torusNormalizerCocharacter k).cocharacterWeightSpace
        (torusNormalizerPowerRepresentation k n) (![(n : ℤ), -n] j) := by
  rw [BialgHom.mem_cocharacterWeightSpace, coact_torusNormalizerPowerRepresentationBasis, map_sum]
  fin_cases j <;> simp [LaurentPolynomial.T_pow, zero_pow n.ne_zero]

/-- The weights of `W_n` are `n` and `-n`, each of multiplicity one. -/
@[simp]
theorem finrank_cocharacterWeightSpace_torusNormalizerPowerRepresentation (n : ℕ+) (m : ℤ) :
    finrank k ((torusNormalizerCocharacter k).cocharacterWeightSpace
      (torusNormalizerPowerRepresentation k n) m) = if m.natAbs = n then 1 else 0 := by
  have hn := n.pos
  rw [(torusNormalizerPowerRepresentationBasis k n).finrank_cocharacterWeightSpace_eq_card _
    (torusNormalizerPowerRepresentationBasis_mem_cocharacterWeightSpace n),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
  simp only [cons_val_zero, cons_val_one]
  grind

/-- An integer `m` is not a weight of `W_n` exactly when `m` is different from `n` and `-n`. -/
@[simp]
theorem cocharacterWeightSpace_torusNormalizerPowerRepresentation_eq_bot_iff (n : ℕ+) (m : ℤ) :
    (torusNormalizerCocharacter k).cocharacterWeightSpace
        (torusNormalizerPowerRepresentation k n) m = ⊥ ↔ m.natAbs ≠ n := by
  rw [← Submodule.finrank_eq_zero,
    finrank_cocharacterWeightSpace_torusNormalizerPowerRepresentation]
  simp

/-- The sign character has weight `0`, like the trivial character. -/
@[simp]
theorem cocharacterWeightSpace_line_torusNormalizerSign (m : ℤ) :
    (torusNormalizerCocharacter k).cocharacterWeightSpace (torusNormalizerSign k).line m =
      if m = 0 then ⊤ else ⊥ :=
  BialgHom.cocharacterWeightSpace_line _ _ (by simp) m

end TauCeti.SpecialLinear
