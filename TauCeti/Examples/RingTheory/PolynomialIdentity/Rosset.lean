/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Module
import TauCeti.RingTheory.PolynomialIdentity.AmitsurLevitzki

/-!
# Rosset's argument on explicit matrices

Rosset's proof of the Amitsur–Levitzki theorem puts `m` matrices of size `n × n` into one Grassmann
matrix `G = ∑ᵢ xᵢ εᵢ` over an exterior algebra. The even powers of `G` are traceless, and `G^{2n}`
vanishes. Here we compute with four `2 × 2` and six `3 × 3` integer matrices.

The odd powers need not be traceless: for the four `2 × 2` matrices, `G` and `G³` have nonzero
trace. The exponent `2n` cannot be lowered: for the six `3 × 3` matrices, `G⁵ ≠ 0` although
`G⁶ = 0`. Four of these matrices show that `S₄`, an identity of the `2 × 2` matrices, is not an
identity of the `3 × 3` matrices.

The argument deduces the nilpotency of `G²` from its traceless powers, for which `n!` must not be a
zero divisor. Over the field with two elements, half of the `2 × 2` matrices whose first two powers
are traceless do not square to zero.
-/

public section

open FreeAlgebra Matrix

namespace TauCeti.RossetExample

/-- Four `2 × 2` integer matrices. -/
abbrev x : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 2; 0, -1], !![0, 1; 3, 2], !![2, -1; 1, 1], !![1, 0; 2, 3]]

/-- Six `3 × 3` integer matrices. -/
abbrev y : Fin 6 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![1, 2, 0; 0, -1, 1; 3, 0, 2], !![0, 1, 1; 3, 2, 0; 1, 0, 1],
    !![2, -1, 0; 1, 1, 1; 0, 2, 1], !![1, 0, 2; 2, 3, 0; 0, 1, 1],
    !![0, 0, 1; 1, 0, 0; 2, 1, 3], !![1, 1, 1; 0, 2, 1; 1, 0, 0]]

/-- The standard generators of the exterior algebra of `ℤ⁴`. -/
noncomputable abbrev ε (i : Fin 4) : ExteriorAlgebra ℤ (Fin 4 → ℤ) :=
  ExteriorAlgebra.ι ℤ (Pi.single i 1)

-- The Grassmann matrix itself is not traceless.
example : trace (grassmannMatrix x) = 2 • ε 1 + 3 • ε 2 + 4 • ε 3 := by
  simp only [trace_fin_two, grassmannMatrix_apply, Fin.sum_univ_four, ← Algebra.smul_def,
    of_apply, cons_val]
  module

-- Its even powers are traceless.
example : trace (grassmannMatrix x ^ 2) = 0 :=
  trace_grassmannMatrix_pow_two_mul_eq_zero x one_pos

-- Its cube is not: the coefficients are the traces of `S₃` at three of the four matrices.
example : trace (grassmannMatrix x ^ 3) =
    54 • (ε 0 * ε 1 * ε 2) - 36 • (ε 0 * ε 2 * ε 3) - 18 • (ε 1 * ε 2 * ε 3) := by
  -- The three-element subsets are the complements of the points.
  let e : Fin 4 ≃ {s : Finset (Fin 4) // s.card = 3} :=
    Equiv.ofBijective (fun i => ⟨{i}ᶜ, by simp [Finset.card_compl]⟩) (by decide)
  have htrace (i : Fin 4) : trace (lift ℤ (x ∘ i.succAbove) (standardPolynomial ℤ 3)) =
      ![-18, -36, 0, 54] i := by
    rw [lift_standardPolynomial]
    revert i
    decide +kernel
  rw [trace_grassmannMatrix_pow, ← e.sum_comp]
  have he (i : Fin 4) : ⇑((e i).val.orderEmbOfFin (e i).prop) = i.succAbove := by
    ext1 j
    simp only [e, Equiv.ofBijective_apply, Finset.orderEmbOfFin_compl_singleton_apply,
      Fin.cast_eq_self]
  have hε (i : Fin 4) : (ExteriorAlgebra.ιMulti ℤ 3 fun j => Pi.single (i.succAbove j) 1) =
      ![ε 1 * ε 2 * ε 3, ε 0 * ε 2 * ε 3, ε 0 * ε 1 * ε 3, ε 0 * ε 1 * ε 2] i := by
    fin_cases i <;> simp [ExteriorAlgebra.ιMulti_apply, Fin.succAbove, vecTail, mul_assoc]
  simp only [he, htrace, hε, Fin.sum_univ_four, cons_val]
  module

-- The fourth power vanishes, and with it `S₄` at the four matrices.
example : grassmannMatrix x ^ 4 = 0 ∧ lift ℤ x (standardPolynomial ℤ 4) = 0 := by
  rw [← grassmannMatrix_pow_self_eq_zero_iff, and_self]
  exact grassmannMatrix_pow_eq_zero_of_two_mul_le x (by simp)

-- For six `3 × 3` matrices the sixth power vanishes, and with it `S₆`.
example : grassmannMatrix y ^ 6 = 0 ∧ lift ℤ y (standardPolynomial ℤ 6) = 0 := by
  rw [← grassmannMatrix_pow_self_eq_zero_iff, and_self]
  exact grassmannMatrix_pow_eq_zero_of_two_mul_le y (by simp)

-- The fifth power does not vanish, since `S₅` does not vanish at the first five matrices.
example : grassmannMatrix y ^ 5 ≠ 0 := fun h => by
  have h5 := (grassmannMatrix_pow_eq_zero_iff y 5).1 h (Fin.castLEOrderEmb (by decide))
  rw [lift_standardPolynomial] at h5
  revert h5
  decide +kernel

-- `S₄` does not vanish at the first four, so it is not an identity of the `3 × 3` matrices.
example : lift ℤ (y ∘ Fin.castLE (by decide)) (standardPolynomial ℤ 4) =
    !![4, 4, 29; -33, -8, 0; 4, -41, 4] := by
  rw [lift_standardPolynomial]
  decide +kernel

-- Eight `2 × 2` matrices over the field with two elements have traceless first and second powers;
-- four of them do not square to zero.
example :
    (Finset.univ.filter fun B : Matrix (Fin 2) (Fin 2) (ZMod 2) =>
      trace B = 0 ∧ trace (B ^ 2) = 0).card = 8 ∧
    (Finset.univ.filter fun B : Matrix (Fin 2) (Fin 2) (ZMod 2) =>
      trace B = 0 ∧ trace (B ^ 2) = 0 ∧ B ^ 2 ≠ 0).card = 4 := by
  decide +kernel

end TauCeti.RossetExample
