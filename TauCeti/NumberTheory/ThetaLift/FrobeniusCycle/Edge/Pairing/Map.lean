/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Edge.Pairing.Basic
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.HalfwayLattice
import TauCeti.LinearAlgebra.Matrix.Kronecker.BlockDiagonal

/-!
# The pairing map of an edge pairing

Let `B` be an integral edge pairing with clearing scalar `c` for a Frobenius cycle `T`. The matrix
`B.pairingMap u Q'` pairs functions on edges against the columns of `Q'`, using the invertible
matrices `u e` on the extra factor and the diagonal weights `B.weight` on forms. In the opposite
direction, `B.nearInverse u Av R'` applies `R'ᵀ`, undoes `u e`, multiplies by `B.dualWeight`, and
applies a matrix `Av` on forms.

Suppose that `R'` is a left inverse of `Q'`. For `Av = 1`, the composite
`B.pairingMap u Q' * B.nearInverse u 1 R'` is `c • 1`. For general `Av`, it is `c ^ 2 • 1` modulo
`w ^ s` if the columns of `Q'` have edge slices in `T.allEdgesForms k n r` and pairing with
`Av *ᵥ x` agrees on these forms with `c` times pairing with `x`, modulo `w ^ s`.

## Main definitions

* `TauCeti.FrobeniusCycle.EdgePairing.pairingMap`: the matrix pairing edge functions against
  the columns of `Q'`.
* `TauCeti.FrobeniusCycle.EdgePairing.nearInverse`: the opposite matrix applying `R'ᵀ`,
  inverting `u`, multiplying by `B.dualWeight`, and applying `Av`.

## Main results

* `TauCeti.FrobeniusCycle.EdgePairing.pairingMap_mul_nearInverse_apply`: the entries of
  `B.pairingMap u Q' * B.nearInverse u Av R'` as sums over edge slices, in which `u` cancels.
* `TauCeti.FrobeniusCycle.EdgePairing.pairingMap_mul_nearInverse_one`: if `R' * Q' = 1`, then
  `B.pairingMap u Q' * B.nearInverse u 1 R' = c • 1`.
* `TauCeti.FrobeniusCycle.EdgePairing.pow_dvd_pairingMap_mul_nearInverse_sub`: if `R' * Q' = 1`,
  the columns of `Q'` have edge slices in `allEdgesForms`, and `Av` satisfies the averaging
  congruence modulo `w ^ s` on `allEdgesForms`, then `B.nearInverse u Av R'` is a right inverse of
  `B.pairingMap u Q'` up to `c ^ 2` modulo `w ^ s`.

## Provenance

Adapted from [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC),
`grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean`
(`New.pairingMap`, `New.nearInverse`,
`New.FrobeniusCycle.IsEdgePairing.pairingMap_mul_nearInverse_one`,
`New.FrobeniusCycle.IsEdgeCondition.pow_dvd_mul_sub_smul_one`).
-/

public section

open Matrix
open scoped Kronecker

namespace TauCeti.FrobeniusCycle.EdgePairing

variable {W R H Ed ι : Type*} [CommRing W] [IsLocalRing W] [CommRing R]
  [Fintype H] [DecidableEq H] [Fintype Ed] [DecidableEq Ed]
  {N k n : ℕ} {T : FrobeniusCycle W R N} {c : R} (B : EdgePairing T k n c)

/-- The edge pairing matrix: pairs functions on `(H × Ed) × Exponent N k n` against the columns
of `Q'` using `u e` on the `H`-factor at edge `e` and the diagonal weights `B.weight` on forms. -/
noncomputable def pairingMap (u : Ed → GL H R)
    (Q' : Matrix ((H × Ed) × Exponent N k n) ι R) : Matrix ι ((H × Ed) × Exponent N k n) R := by
  classical
  exact Q'ᵀ * (blockDiagonal (fun e ↦ (u e : Matrix H H R)) ⊗ₖ diagonal B.weight)

/-- The defining matrix product for `pairingMap`. -/
theorem pairingMap_def [DecidableEq (Exponent N k n)] (u : Ed → GL H R)
    (Q' : Matrix ((H × Ed) × Exponent N k n) ι R) :
    B.pairingMap u Q' =
      Q'ᵀ * (blockDiagonal (fun e ↦ (u e : Matrix H H R)) ⊗ₖ diagonal B.weight) := by
  unfold pairingMap; congr; exact Subsingleton.elim _ _

/-- The opposite matrix to `pairingMap`: applies `R'ᵀ`, inverts `u e` on the `H`-factor at edge
`e`, multiplies forms by `B.dualWeight`, and applies the averaging matrix `Av`. -/
noncomputable def nearInverse (u : Ed → GL H R)
    (Av : Matrix (Exponent N k n) (Exponent N k n) R)
    (R' : Matrix ι ((H × Ed) × Exponent N k n) R) : Matrix ((H × Ed) × Exponent N k n) ι R := by
  classical
  exact (blockDiagonal (fun e ↦ (((u e)⁻¹ : GL H R) : Matrix H H R)) ⊗ₖ
    (Av * diagonal B.dualWeight)) * R'ᵀ

/-- The defining matrix product for `nearInverse`. -/
theorem nearInverse_def [DecidableEq (Exponent N k n)] (u : Ed → GL H R)
    (Av : Matrix (Exponent N k n) (Exponent N k n) R)
    (R' : Matrix ι ((H × Ed) × Exponent N k n) R) :
    B.nearInverse u Av R' =
      (blockDiagonal (fun e ↦ (((u e)⁻¹ : GL H R) : Matrix H H R)) ⊗ₖ
        (Av * diagonal B.dualWeight)) * R'ᵀ := by
  unfold nearInverse; congr; exact Subsingleton.elim _ _

/-- The `(i, j)` entry of `B.pairingMap u Q' * B.nearInverse u Av R'`: the matrices `u e` cancel,
and the weighted pairings of the edge slices of column `i` of `Q'` and row `j` of `R'` are summed
over `H × Ed`. -/
theorem pairingMap_mul_nearInverse_apply [DecidableEq (Exponent N k n)] (u : Ed → GL H R)
    (Av : Matrix (Exponent N k n) (Exponent N k n) R)
    (Q' : Matrix ((H × Ed) × Exponent N k n) ι R) (R' : Matrix ι ((H × Ed) × Exponent N k n) R)
    (i j : ι) :
    (B.pairingMap u Q' * B.nearInverse u Av R') i j =
      ∑ x : H × Ed, (fun β ↦ Q' (x, β) i) ⬝ᵥ
        (diagonal B.weight *ᵥ (Av *ᵥ (diagonal B.dualWeight *ᵥ fun β ↦ R' j (x, β)))) := by
  rw [B.pairingMap_def, B.nearInverse_def,
    Matrix.mul_blockDiagonal_kronecker_mul_apply (fun e ↦ Units.mul_inv (u e))]
  simp only [transpose_apply, ← mulVec_mulVec]

/-- With `Av = 1` and a left inverse `R'` of `Q'`, `nearInverse` followed by `pairingMap` is
scalar multiplication by the clearing scalar `c`. -/
theorem pairingMap_mul_nearInverse_one [DecidableEq ι]
    (u : Ed → GL H R) {Q' : Matrix ((H × Ed) × Exponent N k n) ι R}
    {R' : Matrix ι ((H × Ed) × Exponent N k n) R} (hR' : R' * Q' = 1) :
    B.pairingMap u Q' * B.nearInverse u 1 R' = c • (1 : Matrix ι ι R) := by
  classical
  ext i j
  have hsum : ∑ x : H × Ed, (fun β ↦ Q' (x, β) i) ⬝ᵥ (fun β ↦ R' j (x, β)) =
      (1 : Matrix ι ι R) i j := by
    rw [← transpose_one, ← hR']
    simp only [dotProduct, transpose_apply, Matrix.mul_apply, Fintype.sum_prod_type, mul_comm]
  simp only [B.pairingMap_mul_nearInverse_apply, one_mulVec, B.dotProduct_diagonal_dualWeight,
    ← Finset.mul_sum, hsum, Matrix.smul_apply, smul_eq_mul]

/-- If the columns of `Q'` have edge slices in `allEdgesForms` and `Av` pairs against
`allEdgesForms` as multiplication by `c` modulo `w ^ s`, then `B.nearInverse u Av R'` is a
right inverse of `B.pairingMap u Q'` up to `c ^ 2` modulo `w ^ s`. -/
theorem pow_dvd_pairingMap_mul_nearInverse_sub
    [DecidableEq ι] {r s : ℕ} (u : Ed → GL H R)
    {Av : Matrix (Exponent N k n) (Exponent N k n) R}
    {Q' : Matrix ((H × Ed) × Exponent N k n) ι R}
    {R' : Matrix ι ((H × Ed) × Exponent N k n) R} (hR' : R' * Q' = 1)
    (hQ' : ∀ (i : ι) (x : H × Ed), (fun β ↦ Q' (x, β) i) ∈ T.allEdgesForms k n r)
    (hAv : ∀ (x y : Exponent N k n → R), y ∈ T.allEdgesForms k n r →
      T.w ^ s ∣ y ⬝ᵥ (diagonal B.weight *ᵥ (Av *ᵥ x)) - c * (y ⬝ᵥ (diagonal B.weight *ᵥ x)))
    (i j : ι) :
    T.w ^ s ∣ (B.pairingMap u Q' * B.nearInverse u Av R' - c ^ 2 • (1 : Matrix ι ι R)) i j := by
  classical
  have hsc : c ^ 2 • (1 : Matrix ι ι R) = c • (B.pairingMap u Q' * B.nearInverse u 1 R') := by
    rw [B.pairingMap_mul_nearInverse_one u hR', sq, mul_smul]
  rw [hsc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [B.pairingMap_mul_nearInverse_apply, one_mulVec, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x _ ↦ ?_
  exact hAv (diagonal B.dualWeight *ᵥ fun β ↦ R' j (x, β)) (fun β ↦ Q' (x, β) i) (hQ' i x)

end TauCeti.FrobeniusCycle.EdgePairing
