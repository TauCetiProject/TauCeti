/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Witt
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# The standard position in the split unitary group

Let `J` be the split form `TauCeti.splitGram ϱ (TauCeti.middleGram 1)` on the basis
`e₀, …, e_{ϱ-1}, x_i (i ∈ κ), z, e*₀, …, e*_{ϱ-1}`: `ϱ` hyperbolic planes, the identity form on
`X₀` (spanned by the `x_i`) and a line of norm `-1`. The standard frame `e₀, …, e_{ϱ-1}, z`
(`TauCeti.besselFrame`, as the identity columns `E` of `TauCeti.besselFrame_selfGram`) and the
inclusion of `X₀` form a position of `U(κ)` in `U(J)` (`TauCeti.isUnitaryPosition_besselFrame`).
Over a field whose involution is not the identity, Witt's theorem for positions then carries
every position of `U(κ)` in `U(J)` whose last vector has norm `-1` to this standard one by an
element of `U(J)` (`TauCeti.IsUnitaryPosition.exists_mul_eq_besselFrame`).

This is the first step in the construction of a point at which the Bessel period is large:
a stationary position, carried to the standard frame, gives that point.

## Attribution

Adapted from the first half of
`New.DiscreteSeries.IsPosition.exists_mul_eq_frameCols_and_besselLength_le` in
`grh/src/New/Spanning/Bessel/LargeFunction.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC). There the position is given in sign coordinates, moved to the
split basis by a frame of signs, and the target columns are `New.Shape.frameCols` and
`New.Shape.definiteCols`; here the position is in the split basis.
-/

public section

open Matrix

namespace TauCeti

variable {K : Type*} [Field K] [StarRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "E" => Matrix.submatrix (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
  (Equiv.refl _) (besselFrame (ϱ := ϱ) (κ := κ))

local notation "D" => Matrix.submatrix (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
  (Equiv.refl _) (fun i : κ ↦ (Sum.inr (Sum.inl (Sum.inl i)) : BesselIndex ϱ κ))

variable (K ϱ κ) in
/-- The standard frame `e₀, …, e_{ϱ-1}, z` and the inclusion of `X₀` form a position of `U(κ)`
in the unitary group of the split form `splitGram ϱ (middleGram 1)`. -/
theorem isUnitaryPosition_besselFrame :
    IsUnitaryPosition (splitGram ϱ (middleGram (κ := κ) (1 : K))) (1 : Matrix κ κ K) ϱ E D where
  card_eq := by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; ring
  linearIndependent := by
    convert (Pi.basisFun K (BesselIndex ϱ κ)).linearIndependent.comp _ besselFrame_injective
    ext a i
    simp [Matrix.one_apply, Pi.single_apply]
  gram_eq_zero a b hab := by
    rw [besselFrame_selfGram, single_apply_of_ne]
    tauto
  gram_last := Or.inr <| by
    rw [besselFrame_selfGram]
    simp
  isometry := by
    simp only [conjTranspose_submatrix, conjTranspose_one, Equiv.coe_refl,
      Matrix.submatrix_mul_mul_submatrix, Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp [Matrix.one_apply]
  orthogonal := by
    simp only [conjTranspose_submatrix, conjTranspose_one, Equiv.coe_refl,
      Matrix.submatrix_mul_mul_submatrix, Matrix.one_mul, Matrix.mul_one]
    ext i a
    induction a using Fin.lastCases <;> simp

/-- **Carrying a position to the standard frame.** Over a field whose involution is not the
identity, every position `(v, i₀)` of `U(κ)` in the unitary group of `splitGram ϱ (middleGram 1)`
whose last vector has norm `-1` is carried by some `x` of that unitary group to the standard
position: `x i₀` is the inclusion of `X₀` and `x v` is the standard frame `e₀, …, e_{ϱ-1}, z`. -/
theorem IsUnitaryPosition.exists_mul_eq_besselFrame (hσ : ∃ z : K, star z ≠ z)
    {v : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K} {i₀ : Matrix (BesselIndex ϱ κ) κ K}
    (hP : IsUnitaryPosition (splitGram ϱ (middleGram (κ := κ) (1 : K))) 1 ϱ v i₀)
    (h : (vᴴ * splitGram ϱ (middleGram (κ := κ) (1 : K)) * v) (Fin.last ϱ) (Fin.last ϱ) = -1) :
    ∃ x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : K))),
      ((x : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * i₀ = D ∧
        ((x : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * v = E :=
  hP.exists_mul_eq_of_gram_last_eq hσ (isHermitian_splitGram (isHermitian_middleGram (by simp)))
    ((isUnit_iff_isUnit_det _).mp (isUnit_splitGram ϱ (isUnit_middleGram isUnit_one)))
    (by simp) (isUnitaryPosition_besselFrame K ϱ κ) (by rw [h, besselFrame_selfGram]; simp)

end TauCeti
