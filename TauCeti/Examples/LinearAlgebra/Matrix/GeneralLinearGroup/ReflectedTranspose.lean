/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Group.Subgroup.RangeOpposite
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ReflectedTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose

/-!
# Regression examples: the reflected transpose

These examples exercise `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ReflectedTranspose` and
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose`.

* In rank four the reflected transpose exchanges the endpoints `0` and `3` and fixes the interior
  indices `1` and `2`. So it sends `e₀₁(t)` to `e₁₃(t)`, whereas the reflection in the
  antidiagonal, which reverses all four indices, would give `e₂₃(t)`; and it sends `e₁₂(t)` to
  `e₂₁(t)`. The lower left elementary matrix `e₃₀(t)` is fixed.
* The determinant on the group `GL_m(A, I)` of invertible matrices congruent to the identity
  modulo `I` does not change under transposition, so its kernel is stable under transposition, and
  the induced anti-automorphism of its range is the identity.
-/

open Matrix TauCeti

-- In rank four, the reflected transpose sends `e₀₁(t)` to `e₁₃(t)`.
example {A : Type*} [CommRing A] (t : A) :
    (GeneralLinearGroup.reflectedTranspose 3
        (transvectionUnit (i := 0) (j := 1) (by decide) t)).unop =
      transvectionUnit (i := 1) (j := 3) (by decide) t := by
  rw [GeneralLinearGroup.unop_reflectedTranspose_transvectionUnit]
  exact transvectionUnit_congr _ _ (by decide) (by decide) t

-- In rank four, the reflected transpose of `e₀₁(1)` over `ℤ` is not `e₂₃(1)`, the reflection of
-- `e₀₁(1)` in the antidiagonal: its `(1, 3)` entry is `1`.
example :
    (GeneralLinearGroup.reflectedTranspose 3
        (transvectionUnit (i := 0) (j := 1) (by decide) (1 : ℤ))).unop ≠
      transvectionUnit (i := 2) (j := 3) (by decide) 1 := by
  intro h
  have := congr_arg (fun g : GL (Fin 4) ℤ ↦ (g : Matrix (Fin 4) (Fin 4) ℤ) 1 3) h
  simp [coe_transvectionUnit_eq_one_add_single, Equiv.swap_apply_of_ne_of_ne] at this

-- The interior elementary matrix `e₁₂(t)` is sent to `e₂₁(t)`.
example {A : Type*} [CommRing A] (t : A) :
    (GeneralLinearGroup.reflectedTranspose 3
        (transvectionUnit (i := 1) (j := 2) (by decide) t)).unop =
      transvectionUnit (i := 2) (j := 1) (by decide) t := by
  rw [GeneralLinearGroup.unop_reflectedTranspose_transvectionUnit]
  exact transvectionUnit_congr _ _ (by decide) (by decide) t

-- The lower left elementary matrix `e₃₀(t)` is fixed.
example {A : Type*} [CommRing A] (t : A) :
    (GeneralLinearGroup.reflectedTranspose 3
        (transvectionUnit (i := 3) (j := 0) (by decide) t)).unop =
      transvectionUnit (i := 3) (j := 0) (by decide) t :=
  GeneralLinearGroup.unop_reflectedTranspose_transvectionUnit_last_zero _ t

-- For the determinant on `GL_m(A, I)`, the anti-automorphism of the range induced by
-- transposition is the identity.
example {A : Type*} [CommRing A] (I : Ideal A) (m : ℕ)
    (x : (GeneralLinearGroup.map (n := Fin m) (Ideal.Quotient.mk I)).ker) :
    let κ := GeneralLinearGroup.det.comp
      (GeneralLinearGroup.map (n := Fin m) (Ideal.Quotient.mk I)).ker.subtype
    κ.rangeOpMulEquiv (GeneralLinearGroup.transposeMulEquivKerMap (Fin m) (Ideal.Quotient.mk I))
        (GeneralLinearGroup.unop_transposeMulEquivKerMap_unop_transposeMulEquivKerMap _)
        (fun y hy ↦ by simpa [κ, Units.ext_iff] using hy) (κ.rangeRestrict x) =
      MulOpposite.op (κ.rangeRestrict x) := by
  intro κ
  rw [MonoidHom.rangeOpMulEquiv_rangeRestrict]
  exact congrArg MulOpposite.op (Subtype.ext (Units.ext (by simp [κ])))
