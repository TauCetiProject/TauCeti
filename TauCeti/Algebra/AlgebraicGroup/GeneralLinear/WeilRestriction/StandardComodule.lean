/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.WeilRestriction
public import TauCeti.LinearAlgebra.TensorProduct.Pi.RightComm

/-!
# The action of `Res_{B/R} GLₙ` on `Bⁿ`

Let `B` be a commutative algebra over a commutative ring `R` that is finitely generated and
projective as an `R`-module. The Weil restriction `Res_{B/R} GLₙ` acts on the `R`-module `Bⁿ`. Over
an `R`-algebra `T` this is the action of the matrices in `GLₙ(B ⊗[R] T)` on `(B ⊗[R] T)ⁿ`, which is
identified with `T ⊗[R] Bⁿ` by `TensorProduct.piRightComm`.

## Main declarations

* `TauCeti.Algebra.WeilRestriction.standardComodule`: the action of `Res_{B/R} GLₙ` on `Bⁿ`.
* `TauCeti.Algebra.WeilRestriction.piRightComm_endOfPoint`: in coordinates a point of
  `Res_{B/R} GLₙ` acts through its invertible matrix.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.Algebra.WeilRestriction

section Action

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] [Module.Finite R B]
  [Module.Projective R B] (n : ℕ)

/-- The action of `Res_{B/R} GLₙ` on the `R`-module `Bⁿ`: the Weil restriction of the standard
representation of `GLₙ` over `B`. -/
@[expose, instance_reducible]
noncomputable def standardComodule :
    Comodule R (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)) (Fin n → B) :=
  letI := GeneralLinear.standardComodule B n
  comodule R B (GeneralLinear.coordinateHopfAlgebra B n) (Fin n → B)

attribute [local instance] standardComodule

variable {R B n} {T : Type*} [CommRing T] [Algebra R T]

/-- **The action of `Res_{B/R} GLₙ` on `Bⁿ`.** In coordinates, a point over `T` acts on `T ⊗[R] Bⁿ`
as the invertible matrix over `B ⊗[R] T` that it classifies. -/
theorem piRightComm_endOfPoint
    (g : WithConv (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[R] T))
    (x : T ⊗[R] (Fin n → B)) :
    TensorProduct.piRightComm R T (fun _ ↦ B) (Comodule.endOfPoint (Fin n → B) g.ofConv x) =
      (generalLinearPoints R B n T g : Matrix (Fin n) (Fin n) (B ⊗[R] T)).mulVec
        (TensorProduct.piRightComm R T (fun _ ↦ B) x) := by
  let := GeneralLinear.standardComodule B n
  obtain ⟨y, rfl⟩ := (TensorProduct.cancelBaseChangeLeft R B T (Fin n → B)).surjective x
  have h := LinearMap.congr_fun (GeneralLinear.piScalarRight_comp_endOfPoint B n
    (pointsMulEquiv R B (GeneralLinear.coordinateHopfAlgebra B n) T g)) y
  have hg : GeneralLinear.pointToGeneralLinear n
      (pointsMulEquiv R B (GeneralLinear.coordinateHopfAlgebra B n) T g) =
        generalLinearPoints R B n T g := by
    ext i j
    simp [GeneralLinear.pointToGeneralLinear_apply]
  rw [hg, pointsMulEquiv_apply, ofConv_toConv] at h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply] at h
  rw [← cancelBaseChangeLeft_endOfPoint, TensorProduct.piRightComm_cancelBaseChangeLeft (B ⊗[R] T),
    TensorProduct.piRightComm_cancelBaseChangeLeft (B ⊗[R] T), h]

end Action

end TauCeti.Algebra.WeilRestriction
