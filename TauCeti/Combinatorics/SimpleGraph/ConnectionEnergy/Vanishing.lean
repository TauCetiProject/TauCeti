/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.ConnectionEnergy.Defect

/-!
# Parallel and anti-parallel fields

Let `A` be a family of links on the edges of a finite simple graph `G`
(`SimpleGraph.IsLinkFamily`) and `D` a field of `n × n` vertex matrices. The field is *parallel*
if `D i = A i j * D j * (A i j)ᴴ` on every edge, and *anti-parallel* if
`D i = -(A i j * D j * (A i j)ᴴ)` on every edge. These are the zeros of the connection energy and
of the opposite energy of `D`.

For real or complex entries and a Hermitian field, `8` times the two energies are the squared
Frobenius norms of the self-commutator of the connection matrix `H` (`TauCeti.connectionMatrix`)
and of the Hermitian defect `H ^ 2 - Hᴴ ^ 2` of its square. So `H` is normal exactly when `D` is
parallel, and `H ^ 2` is Hermitian exactly when `D` is anti-parallel.

## Main results

* `SimpleGraph.connectionEnergy_eq_zero_iff`, `SimpleGraph.oppositeEnergy_eq_zero_iff`: the
  connection energy vanishes exactly on the parallel fields, the opposite energy exactly on the
  anti-parallel ones.
* `SimpleGraph.IsLinkFamily.isStarNormal_connectionMatrix_iff`: the connection matrix of a
  Hermitian field is normal if and only if the field is parallel.
* `SimpleGraph.IsLinkFamily.isHermitian_connectionMatrix_sq_iff`: the square of the connection
  matrix of a Hermitian field is Hermitian if and only if the field is anti-parallel.

## References

* J. Beasley, *Non-Normality Is Connection Energy*, v15, https://zenodo.org/records/23787997,
  and its Lean companion `dicipler-pixel/nonnormality-connection-energy-lean`, commit `b6d82acd`
  (`isStarNormal_iff_isParallel` and `mul_self_eq_conjTranspose_mul_self_iff_isAntiParallel`).
-/

public section

open Matrix Finset TauCeti
open scoped Matrix Matrix.Norms.Frobenius

namespace SimpleGraph

variable {V n 𝕜 : Type*} [Fintype V] [Fintype n]

section Energy

variable [NonUnitalNormedRing 𝕜] [Star 𝕜] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Matrix V V (Matrix n n 𝕜)} {D : V → Matrix n n 𝕜}

/-- The connection energy vanishes exactly on the parallel fields. -/
theorem connectionEnergy_eq_zero_iff :
    G.connectionEnergy A D = 0 ↔ ∀ i j, G.Adj i j → D i = A i j * D j * (A i j)ᴴ := by
  have h0 (i j : V) :
      0 ≤ if G.Adj i j then ‖D i - A i j * D j * (A i j)ᴴ‖ ^ 2 else 0 := by positivity
  simp [connectionEnergy_def, sum_eq_zero_iff_of_nonneg, sum_nonneg, h0, sub_eq_zero]

/-- The opposite energy vanishes exactly on the anti-parallel fields. -/
theorem oppositeEnergy_eq_zero_iff :
    G.oppositeEnergy A D = 0 ↔ ∀ i j, G.Adj i j → D i = -(A i j * D j * (A i j)ᴴ) := by
  have h0 (i j : V) :
      0 ≤ if G.Adj i j then ‖D i + A i j * D j * (A i j)ᴴ‖ ^ 2 else 0 := by positivity
  simp [oppositeEnergy_def, sum_eq_zero_iff_of_nonneg, sum_nonneg, h0, add_eq_zero_iff_eq_neg]

end Energy

namespace IsLinkFamily

variable [RCLike 𝕜] [DecidableEq V] [DecidableEq n] {G : SimpleGraph V}
  {A : Matrix V V (Matrix n n 𝕜)} {D : V → Matrix n n 𝕜}

/-- The connection matrix of a Hermitian field is normal if and only if the connection energy of
the field vanishes. -/
theorem isStarNormal_connectionMatrix_iff_connectionEnergy_eq_zero [DecidableRel G.Adj]
    (hA : G.IsLinkFamily A) (hD : ∀ i, (D i).IsHermitian) :
    IsStarNormal (connectionMatrix D A) ↔ G.connectionEnergy A D = 0 := by
  have h := hA.frobenius_norm_sq_connectionMatrix_mul_conjTranspose_sub_conjTranspose_mul hD
  rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose, eq_comm, ← sub_eq_zero,
    ← norm_eq_zero, ← sq_eq_zero_iff, h]
  simp

/-- The square of the connection matrix of a Hermitian field is Hermitian if and only if the
opposite energy of the field vanishes. -/
theorem isHermitian_connectionMatrix_sq_iff_oppositeEnergy_eq_zero [DecidableRel G.Adj]
    (hA : G.IsLinkFamily A) (hD : ∀ i, (D i).IsHermitian) :
    (connectionMatrix D A ^ 2).IsHermitian ↔ G.oppositeEnergy A D = 0 := by
  have h := hA.frobenius_norm_sq_connectionMatrix_sq_sub_conjTranspose_sq hD
  rw [IsHermitian, conjTranspose_pow, eq_comm, ← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, h]
  simp

/-- **Normal connection matrices.** The connection matrix of a Hermitian field `D` is normal if
and only if `D` is parallel: `D i = A i j * D j * (A i j)ᴴ` on every edge. -/
theorem isStarNormal_connectionMatrix_iff (hA : G.IsLinkFamily A)
    (hD : ∀ i, (D i).IsHermitian) :
    IsStarNormal (connectionMatrix D A) ↔
      ∀ i j, G.Adj i j → D i = A i j * D j * (A i j)ᴴ := by
  classical
  rw [hA.isStarNormal_connectionMatrix_iff_connectionEnergy_eq_zero hD,
    connectionEnergy_eq_zero_iff]

/-- **Connection matrices with Hermitian square.** The square of the connection matrix of a
Hermitian field `D` is Hermitian if and only if `D` is anti-parallel:
`D i = -(A i j * D j * (A i j)ᴴ)` on every edge. -/
theorem isHermitian_connectionMatrix_sq_iff (hA : G.IsLinkFamily A)
    (hD : ∀ i, (D i).IsHermitian) :
    (connectionMatrix D A ^ 2).IsHermitian ↔
      ∀ i j, G.Adj i j → D i = -(A i j * D j * (A i j)ᴴ) := by
  classical
  rw [hA.isHermitian_connectionMatrix_sq_iff_oppositeEnergy_eq_zero hD,
    oppositeEnergy_eq_zero_iff]

end IsLinkFamily

end SimpleGraph
