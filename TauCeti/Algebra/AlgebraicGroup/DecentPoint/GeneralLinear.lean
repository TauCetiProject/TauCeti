/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Points

/-!
# Decent points of the general linear group

Let `σ` be an automorphism of a commutative `E`-algebra `L` and `π` a unit of `L`. A matrix
`b ∈ GL_n(L)` for which the product `b σ(b) ⋯ σ^(r-1)(b)` is the diagonal matrix with entries
`π ^ w i` is a decent point of `GL_n` of period `r`, with the weight cocharacter
`T ↦ diag(T ^ w i)`.

Two examples in `GL₂` are the diagonal matrix `diag(π, 1)`, of period `1`, and, if `σ π = π`, the
matrix with rows `(0, 1)` and `(π, 0)`, of period `2`, whose cocharacter is the scalar one. If `σ`
is the Frobenius of the completed maximal unramified extension of a local field and `π` is a
uniformizer, their isocrystals have the slopes `1, 0` and `1/2, 1/2`.

## Main results

* `TauCeti.GeneralLinear.isDecentPoint_of_twistedNorm_eq_diagonal`: the criterion above.
* `TauCeti.GeneralLinear.isDecentPoint_of_eq_diagonal`: diagonal matrices.
* `TauCeti.GeneralLinear.isDecentPoint_of_eq_antidiagonal`: the example of period `2` in `GL₂`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
-/

public section

open WithConv

namespace TauCeti.GeneralLinear

universe u v

variable {E : Type u} {L : Type v} [CommRing E] [CommRing L] [Algebra E L] {σ : L ≃ₐ[E] L} {π : Lˣ}
  {n r : ℕ}

/-- If `b σ(b) ⋯ σ^(r-1)(b)` is the diagonal matrix with entries `π ^ w i`, then the matrix `b` is a
decent point of `GL_n` of period `r`, with cocharacter `T ↦ diag(T ^ w i)`. -/
theorem isDecentPoint_of_twistedNorm_eq_diagonal
    {b : WithConv (coordinateHopfAlgebra E n →ₐ[E] L)} {w : Fin n → ℤ} (hr : 0 < r)
    (hb : (pointsMulEquiv n ((AlgHom.mapValue (σ : L →ₐ[E] L)).twistedNorm r b) :
      Matrix (Fin n) (Fin n) L) = Matrix.diagonal fun i ↦ ((π ^ w i : Lˣ) : L)) :
    IsDecentPoint σ π b r ((weightCocharacter (R := E) w).baseChangeCocharacter L) := by
  refine isDecentPoint_of_twistedNorm_eq_pointsHom hr
    ((pointsMulEquiv n).injective (Units.ext (hb.trans ?_)))
  rw [pointsMulEquiv_pointsHom_weightCocharacter, Matrix.GeneralLinearGroup.coe_diagonal_apply]
  simp only [weightDiagonalUnits_apply]

/-- The diagonal matrix with entries `π ^ w i` is a decent point of `GL_n` of period `1`. -/
theorem isDecentPoint_of_eq_diagonal {b : WithConv (coordinateHopfAlgebra E n →ₐ[E] L)}
    {w : Fin n → ℤ} (hb : (pointsMulEquiv n b : Matrix (Fin n) (Fin n) L) =
      Matrix.diagonal fun i ↦ ((π ^ w i : Lˣ) : L)) :
    IsDecentPoint σ π b 1 ((weightCocharacter (R := E) w).baseChangeCocharacter L) :=
  isDecentPoint_of_twistedNorm_eq_diagonal one_pos (by simpa using hb)

/-- If `σ π = π`, the matrix `b ∈ GL₂(L)` with rows `(0, 1)` and `(π, 0)` satisfies `b σ(b) = π`. It
is a decent point of period `2`, with the scalar cocharacter `T ↦ diag(T, T)`. -/
theorem isDecentPoint_of_eq_antidiagonal {b : WithConv (coordinateHopfAlgebra E 2 →ₐ[E] L)}
    (hσπ : σ π = π) (hb : (pointsMulEquiv 2 b : Matrix (Fin 2) (Fin 2) L) = !![0, 1; (π : L), 0]) :
    IsDecentPoint σ π b 2 ((weightCocharacter (R := E) fun _ ↦ 1).baseChangeCocharacter L) := by
  refine isDecentPoint_of_twistedNorm_eq_diagonal two_pos ?_
  rw [MonoidHom.twistedNorm_succ, MonoidHom.twistedNorm_succ, MonoidHom.twistedNorm_zero, map_one,
    mul_one, map_mul, pointsMulEquiv_mapValue, Units.val_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, hb, hσπ, -pointsMulEquiv_apply]

end TauCeti.GeneralLinear
