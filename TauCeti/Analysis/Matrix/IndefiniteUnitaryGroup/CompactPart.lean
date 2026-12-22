/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Accretive
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Strict accretivity of `a_g⁻¹ g` in an indefinite unitary group

Let `ε : n → ℤˣ` be a sign assignment and `J = diagonal (fun i ↦ (ε i : ℂ))`. For a complex
matrix `g` preserving the hermitian form of `J` (`gᴴ * J * g = J`), the compact part
`a_g = Matrix.compactPart ε g`, the block diagonal part of `g` for the splitting of the indices by
sign, is invertible and `a_g⁻¹ * g` is strictly accretive. Indeed `J * g * J = g⁻¹ᴴ`, so
`a_g = (g + J * g * J) / 2` and `g⁻¹ * a_g = (1 + (g * J)ᴴ * (g * J)) / 2` is positive definite;
hence `a_g⁻¹ * g`, the inverse of a strictly accretive matrix, is strictly accretive.

This factorization `g = a_g * (a_g⁻¹ * g)` of `g` into an invertible block diagonal matrix and a
strictly accretive one is what makes the products of principal minors
`Matrix.principalMinorProd (kᴴ * (a_g⁻¹ * g) * k) w`, for unitary block diagonal `k`, nonzero
(`Matrix.IsStrictlyAccretive.principalMinorProd_ne_zero`), and it persists for matrices near `g`
(`Matrix.IsStrictlyAccretive.eventually_nhds_mul_left`).

## Main results

* `Matrix.PosDef.posDef_compactPart`: the compact part of a positive definite matrix is positive
  definite.
* `Matrix.isStrictlyAccretive_inv_compactPart_mul`: if `gᴴ * J * g = J`, then
  `(compactPart ε g)⁻¹ * g` is strictly accretive.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): `Matrix.isStrictlyAccretive_inv_compactPart_mul`
  is adapted from `New.isAccretive_blockDiagPart_inv_mul` in
  `src/Lib/General/LinearAlgebra/PolarDecomposition.lean`, with `New.blockDiagPart` replaced by
  `Matrix.compactPart` and `New.USign ε` by the hypothesis `gᴴ * J * g = J`.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- The compact part of a positive definite matrix is positive definite. -/
theorem PosDef.posDef_compactPart [Finite n] {z : Matrix n n ℂ} (hz : z.PosDef) (ε : n → ℤˣ) :
    (compactPart ε z).PosDef := by
  classical
  have := Fintype.ofFinite n
  -- It is the mean of `z` and its conjugate by the sign matrix.
  have hc : compactPart ε z = (2 : ℂ)⁻¹ • (z + (diagonal (fun i ↦ (ε i : ℂ)))ᴴ * z *
      diagonal (fun i ↦ (ε i : ℂ))) := by
    ext i j
    rcases Int.units_eq_one_or (ε i) with hi | hi <;>
      rcases Int.units_eq_one_or (ε j) with hj | hj <;>
        simp [compactPart_apply, hi, hj, diagonal_conjTranspose] <;> ring
  rw [hc]
  refine (hz.add (hz.conjTranspose_mul_mul_same ?_)).smul (by simp)
  exact mulVec_injective_of_isUnit
    (IsUnit.of_mul_eq_one _ (TauCeti.diagonal_intCast_units_mul_self ε))

/-- For `g` preserving `J = diagonal (fun i ↦ (ε i : ℂ))` (`gᴴ * J * g = J`) and its compact part
`a_g = compactPart ε g`, the matrix `a_g⁻¹ * g` is strictly accretive. In particular its
determinant is nonzero, so `a_g` is invertible. -/
theorem isStrictlyAccretive_inv_compactPart_mul (ε : n → ℤˣ) {g : Matrix n n ℂ}
    (hg : gᴴ * diagonal (fun i ↦ (ε i : ℂ)) * g = diagonal (fun i ↦ (ε i : ℂ))) :
    ((compactPart ε g)⁻¹ * g).IsStrictlyAccretive := by
  set J : Matrix n n ℂ := diagonal fun i ↦ (ε i : ℂ) with hJ
  -- Each sign squares to one and is real.
  have hJJ : J * J = 1 := TauCeti.diagonal_intCast_units_mul_self ε
  have hJ_star : Jᴴ = J := by simp [hJ, diagonal_conjTranspose]
  -- The compact part keeps the entries on which `g` and `J * g * J` agree.
  have hc : compactPart ε g = (2 : ℂ)⁻¹ • (g + J * g * J) := by
    have h := compactPart_add_noncompactPart ε (J * g * J)
    rw [hJ, compactPart_diagonal_mul_mul_diagonal, noncompactPart_diagonal_mul_mul_diagonal] at h
    rw [hJ, ← h]
    calc compactPart ε g = (2 : ℂ)⁻¹ • ((compactPart ε g + noncompactPart ε g) +
          (compactPart ε g + -noncompactPart ε g)) := by module
      _ = _ := by rw [compactPart_add_noncompactPart]
  have hleft : J * gᴴ * J * g = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ, hg, hJJ]
  have hleft' : J * (gᴴ * (J * g)) = 1 := by simpa only [Matrix.mul_assoc] using hleft
  have hJJ' (M : Matrix n n ℂ) : J * (J * M) = M := by rw [← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  have key : g⁻¹ * compactPart ε g = (2 : ℂ)⁻¹ • (1 + (g * J)ᴴ * (g * J)) := by
    rw [inv_eq_left_inv hleft, hc]
    simp only [Matrix.mul_smul, Matrix.mul_add, conjTranspose_mul, hJ_star, Matrix.mul_assoc,
      hleft', hJJ']
  have hpos : (g⁻¹ * compactPart ε g).PosDef := by
    rw [key]
    exact (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self _)).smul (by norm_num)
  exact isStrictlyAccretive_inv_mul_comm.mp hpos.isStrictlyAccretive

end Matrix
