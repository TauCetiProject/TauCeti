/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Induction.Basic

/-!
# The Buzzard–Gee involution for the split general linear group in dimension two

Induce the identity character of the complex Weil group. In the standard induced basis the
dual coordinate of the real parameter restricts to the real points of the split torus map
`A(x,y) = diag(x,y)`. The matrix `J` of the Weil generator squares to minus the identity.
The square of `A(x,y) J` is scalar with entry `-xy`, so evaluating on the diagonal at a square
root of minus one gives an involution. The two choices differ by conjugation by `A(-1,1)`.

See Buzzard and Gee, *The conjectural connections between automorphic representations and
Galois representations*, Lemma 2.3.2.
-/

noncomputable section

namespace TauCeti.ClassFieldTheory.WeilGroupReal

open Matrix

example : Continuous (induceCharacter (MonoidHom.id ℂˣ)) :=
  continuous_induceCharacter _ continuous_id

example (z : ℂˣ) :
    induceCharacter (MonoidHom.id ℂˣ) (includeComplex z) =
      GeneralLinearGroup.diagonal ![z, star z] := by
  apply Units.ext
  simp

example : (induceCharacter (MonoidHom.id ℂˣ) j : Matrix (Fin 2) (Fin 2) ℂ) =
    !![0, -1; 1, 0] := by simp

example : induceCharacter (MonoidHom.id ℂˣ) j ^ 2 = -1 := by
  rw [← map_pow, j_sq]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

example (i : ℂˣ) (hi : i ^ 2 = -1) :
    (GeneralLinearGroup.diagonal ![i, i] * induceCharacter (MonoidHom.id ℂˣ) j) ^ 2 = 1 := by
  have square (x y : ℂˣ) :
      (GeneralLinearGroup.diagonal ![x, y] * induceCharacter (MonoidHom.id ℂˣ) j) ^ 2 =
        GeneralLinearGroup.diagonal ![-(x * y), -(x * y)] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [square, ← sq, hi, neg_neg]
  convert map_one (GeneralLinearGroup.diagonal : (Fin 2 → ℂˣ) →* GL (Fin 2) ℂ) using 2
  funext a
  fin_cases a <;> rfl

example (i : ℂˣ) :
    GeneralLinearGroup.diagonal ![-1, 1] *
        (GeneralLinearGroup.diagonal ![i, i] * induceCharacter (MonoidHom.id ℂˣ) j) *
        (GeneralLinearGroup.diagonal ![-1, 1])⁻¹ =
      GeneralLinearGroup.diagonal ![-i, -i] * induceCharacter (MonoidHom.id ℂˣ) j := by
  rw [mul_inv_eq_iff_eq_mul]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

end TauCeti.ClassFieldTheory.WeilGroupReal
