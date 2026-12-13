/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Antitranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Transpose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ReflectedTranspose

/-!
# The reflected transpose in rank four, and the determinant

The reflected transpose `τ` of `GL 4 A` (`Matrix.GeneralLinearGroup.reflectedTranspose`)
transposes and then exchanges the indices `0` and `3`, fixing the interior indices `1` and `2`. So
it sends `e₀₁(t)` to `e₁₃(t)`. The reflection in the antidiagonal, `Matrix.antitranspose`,
reverses all four indices instead and sends `e₀₁(t)` to `e₂₃(t)`; over `ℤ` the two differ already
for `t = 1`.

The determinant on the group `GL_m(A, I)` of invertible matrices congruent to the identity modulo
`I` does not change under transposition, so its kernel is stable under transposition, and the
transpose on its image (`Ideal.transposeMrangeEquiv`) is the identity.
-/

public section

open Matrix MulOpposite TauCeti

namespace TauCeti.Examples.ReflectedTranspose

variable {A : Type*} [CommRing A]

/-- In rank four the reflected transpose sends `e₀₁(t)` to `e₁₃(t)`. -/
theorem unop_reflectedTranspose_transvectionUnit_zero_one (t : A) :
    (GeneralLinearGroup.reflectedTranspose 3
        (transvectionUnit (i := 0) (j := 1) (by decide) t)).unop =
      transvectionUnit (i := 1) (j := 3) (by decide) t := by
  rw [GeneralLinearGroup.unop_reflectedTranspose_transvectionUnit]
  exact transvectionUnit_congr _ _ (by decide) (by decide) t

/-- In rank four the reflection in the antidiagonal sends `e₀₁(t)` to `e₂₃(t)`. -/
theorem antitranspose_transvectionUnit_zero_one {R : Type*} [Ring R] (t : R) :
    (transvectionUnit (i := (0 : Fin 4)) (j := 1) (by decide) t :
        Matrix (Fin 4) (Fin 4) R).antitranspose =
      (transvectionUnit (i := (2 : Fin 4)) (j := 3) (by decide) t : Matrix (Fin 4) (Fin 4) R) := by
  rw [coe_transvectionUnit_eq_one_add_single, coe_transvectionUnit_eq_one_add_single,
    antitranspose_add, antitranspose_one, antitranspose_single]
  rfl

/-- Over `ℤ`, the reflected transpose and the reflection in the antidiagonal of `e₀₁(1)` differ in
rank four. -/
theorem coe_unop_reflectedTranspose_ne_antitranspose :
    ((GeneralLinearGroup.reflectedTranspose 3
        (transvectionUnit (i := 0) (j := 1) (by decide) (1 : ℤ))).unop :
          Matrix (Fin 4) (Fin 4) ℤ) ≠
      (transvectionUnit (i := (0 : Fin 4)) (j := 1) (by decide) (1 : ℤ) :
        Matrix (Fin 4) (Fin 4) ℤ).antitranspose := by
  rw [unop_reflectedTranspose_transvectionUnit_zero_one, antitranspose_transvectionUnit_zero_one]
  intro h
  simpa [coe_transvectionUnit_eq_one_add_single, Matrix.single_apply, Matrix.one_apply] using
    congr_fun (congr_fun h 1) 3

variable {m : ℕ} (I : Ideal A)

/-- The determinant on the group of invertible matrices congruent to the identity modulo `I`. -/
abbrev detHom : (GeneralLinearGroup.map (n := Fin m) (Ideal.Quotient.mk I)).ker →* Aˣ :=
  GeneralLinearGroup.det.comp (Subgroup.subtype _)

/-- The determinant does not change under transposition. -/
theorem detHom_unop_transposeMulEquiv
    (x : (GeneralLinearGroup.map (n := Fin m) (Ideal.Quotient.mk I)).ker) :
    detHom I (I.transposeMulEquiv (Fin m) x).unop = detHom I x :=
  Units.ext <| by simp

/-- For the determinant, the transpose on the image is the identity. -/
theorem unop_transposeMrangeEquiv_detHom (c : MonoidHom.mrange (detHom (m := m) I)) :
    (I.transposeMrangeEquiv (detHom I)
      (fun x hx ↦ (detHom_unop_transposeMulEquiv I x).trans hx) c).unop = c := by
  obtain ⟨_, x, rfl⟩ := c
  exact Subtype.ext <| (Ideal.coe_unop_transposeMrangeEquiv_mk I _ _ x).trans
    (detHom_unop_transposeMulEquiv I x)

end TauCeti.Examples.ReflectedTranspose
