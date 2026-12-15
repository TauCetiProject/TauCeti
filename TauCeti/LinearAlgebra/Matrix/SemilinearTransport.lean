/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.Ring

/-!
# Semilinear transport of matrix factorizations

This module transports a scaled matrix factorization across a pair of intertwined ring
endomorphisms `mA : A →+* A` and `mB : B →+* B` (`mB ∘ f = f ∘ mA`), such as a Frobenius or
Galois twist (`Matrix.mul_smul_mul_map_eq_smul_map_of_mul_eq`).

Mathematically, if `U` factors `Q` up to `E ^ h` via `U * Z = f E ^ h • Q.map f`, and the
endomorphism action transforms `U` by `ρ.map f * U.map mB = U * F` while changing `mA E` to
`E * r` via `w * f (mA E) = f (E * r)`, then the twisted frame `w ^ h • (F * Z.map mB)` factors
the twisted matrix `r ^ h • (ρ * Q.map mA)` up to `E ^ h`. This is applied in period-matrix and
semilinear frame constructions to transport integrality and divisibility of a matrix factorization
under Frobenius and Galois actions.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean` (`mul_smul_mul_smul_eq_smul_map_of_mul_eq`).
-/

public section

namespace Matrix

/-- Semilinear transport of a scaled matrix factorization along intertwined endomorphisms `mA`
and `mB` (`mB ∘ f = f ∘ mA`): if `U` factors `Q` up to `E ^ h` (`U * Z = f E ^ h • Q.map f`),
`U` intertwines `ρ` and `F` (`ρ.map f * U.map mB = U * F`), and `w * f (mA E) = f (E * r)`,
then the twisted frame `w ^ h • (F * Z.map mB)` factors `r ^ h • (ρ * Q.map mA)` up to
`E ^ h`. -/
theorem mul_smul_mul_map_eq_smul_map_of_mul_eq {d A B : Type*} [Fintype d]
    [Semiring A] [CommSemiring B] (f : A →+* B) (mA : A →+* A) (mB : B →+* B)
    (hm : ∀ a : A, mB (f a) = f (mA a)) {U Z F : Matrix d d B} {Q ρ : Matrix d d A}
    {E r : A} {w : B} {h : ℕ} (hUZ : U * Z = f E ^ h • Q.map f)
    (hU : ρ.map f * U.map mB = U * F) (hE : w * f (mA E) = f (E * r)) :
    U * (w ^ h • (F * Z.map mB)) = f E ^ h • (r ^ h • (ρ * Q.map mA)).map f := by
  have hUZm : U.map mB * Z.map mB = (f E ^ h • Q.map f).map mB := by
    rw [← Matrix.map_mul (f := mB), hUZ]
  rw [mul_smul_comm, ← Matrix.mul_assoc, ← hU, Matrix.mul_assoc, hUZm]
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul, Finset.mul_sum,
    map_sum, map_pow, map_mul, hm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc w ^ h * (f (ρ i k) * (f (mA E) ^ h * f (mA (Q k j))))
      = (w * f (mA E)) ^ h * (f (ρ i k) * f (mA (Q k j))) := by rw [mul_pow]; ring
    _ = f (E * r) ^ h * (f (ρ i k) * f (mA (Q k j))) := by rw [hE]
    _ = f E ^ h * (f r ^ h * (f (ρ i k) * f (mA (Q k j)))) := by rw [map_mul, mul_pow]; ring

end Matrix
