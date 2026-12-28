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

* `TauCeti.Algebra.WeilRestriction.generalLinearStandardComodule`: the action of `Res_{B/R} GLₙ`
  on `Bⁿ`.
* `TauCeti.Algebra.WeilRestriction.piRightComm_endOfPoint_generalLinear`: in coordinates a point of
  `Res_{B/R} GLₙ` acts through its invertible matrix.
* `TauCeti.Algebra.WeilRestriction.mem_range_pointsAction_generalLinear_iff`: the points of
  `Res_{B/R} GLₙ` act through exactly the automorphisms that commute with `B`.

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
noncomputable def generalLinearStandardComodule :
    Comodule R (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)) (Fin n → B) :=
  letI := GeneralLinear.standardComodule B n
  comodule R B (GeneralLinear.coordinateHopfAlgebra B n) (Fin n → B)

attribute [local instance] generalLinearStandardComodule

variable {R B n} {T : Type*} [CommRing T] [Algebra R T]

/-- **The action of `Res_{B/R} GLₙ` on `Bⁿ`.** In coordinates, a point over `T` acts on `T ⊗[R] Bⁿ`
as the invertible matrix over `B ⊗[R] T` that it classifies. -/
theorem piRightComm_endOfPoint_generalLinear
    (g : WithConv (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[R] T))
    (x : T ⊗[R] (Fin n → B)) :
    TensorProduct.piRightComm R T (fun _ ↦ B) (Comodule.endOfPoint (Fin n → B) g.ofConv x) =
      (generalLinearPoints R B n T g : Matrix (Fin n) (Fin n) (B ⊗[R] T)).mulVec
        (TensorProduct.piRightComm R T (fun _ ↦ B) x) := by
  let := GeneralLinear.standardComodule B n
  obtain ⟨y, rfl⟩ := (TensorProduct.cancelBaseChangeLeft R B T (Fin n → B)).surjective x
  have h := GeneralLinear.piScalarRight_endOfPoint B n
    (pointsMulEquiv R B (GeneralLinear.coordinateHopfAlgebra B n) T g) y
  have hg : GeneralLinear.pointToGeneralLinear n
      (pointsMulEquiv R B (GeneralLinear.coordinateHopfAlgebra B n) T g) =
        generalLinearPoints R B n T g := by
    ext i j
    simp [GeneralLinear.pointToGeneralLinear_apply]
  rw [hg, pointsMulEquiv_apply, ofConv_toConv] at h
  rw [← cancelBaseChangeLeft_endOfPoint, TensorProduct.piRightComm_cancelBaseChangeLeft (B ⊗[R] T),
    TensorProduct.piRightComm_cancelBaseChangeLeft (B ⊗[R] T), h]

/-- **The points of `Res_{B/R} GLₙ` are the `B`-linear automorphisms.** A `T`-linear automorphism of
`T ⊗[R] Bⁿ` is the action of a point of `Res_{B/R} GLₙ` over `T` exactly when it commutes with the
multiplications by the elements of `B`. -/
theorem mem_range_pointsAction_generalLinear_iff
    (f : (T ⊗[R] (Fin n → B)) ≃ₗ[T] T ⊗[R] (Fin n → B)) :
    f ∈ (Comodule.pointsAction (R := R) (H := WeilRestriction R B
        (GeneralLinear.coordinateHopfAlgebra B n)) (A := T) (Fin n → B)).range ↔
      ∀ (b : B) x, f ((Algebra.lsmul R R (Fin n → B) b).baseChange T x) =
        (Algebra.lsmul R R (Fin n → B) b).baseChange T (f x) := by
  -- in coordinates, multiplication by `b` is multiplication by the scalar `b ⊗ 1` of `B ⊗[R] T`
  have hc (b : B) (c : T) (x : T ⊗[R] (Fin n → B)) :
      TensorProduct.piRightComm R T (fun _ ↦ B) (c • (Algebra.lsmul R R _ b).baseChange T x) =
        (b ⊗ₜ[R] c) • TensorProduct.piRightComm R T (fun _ ↦ B) x := by
    induction x with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul d v => ext i; simp [TensorProduct.smul_tmul']
  have hc' (b : B) (x : T ⊗[R] (Fin n → B)) := (hc b 1 x).symm.trans (by rw [one_smul])
  have hp (g : WithConv (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[R] T))
      (x) : Comodule.pointsAction (Fin n → B) g x = Comodule.endOfPoint (Fin n → B) g.ofConv x :=
    LinearMap.congr_fun (Comodule.pointsAction_toLinearMap _ g) x
  constructor
  · rintro ⟨g, rfl⟩ b x
    refine (TensorProduct.piRightComm R T fun _ ↦ B).injective ?_
    rw [hp, hp, piRightComm_endOfPoint_generalLinear, ← hc', ← hc',
      piRightComm_endOfPoint_generalLinear, Matrix.mulVec_smul]
  · intro hf
    let P := TensorProduct.piRightComm R T fun _ : Fin n ↦ B
    let F : (Fin n → B ⊗[R] T) ≃ₗ[B ⊗[R] T] (Fin n → B ⊗[R] T) :=
      { (P.symm.trans (f.restrictScalars R)).trans P with
        map_smul' := fun s v ↦ by
          obtain ⟨x, rfl⟩ := P.surjective v
          induction s with
          | add s t hs ht => simp_all [add_smul]
          | tmul b c => simp [P, ← hc, hf] }
    refine ⟨(generalLinearPoints R B n T).symm
      (Matrix.GeneralLinearGroup.toLin.symm (.ofLinearEquiv F)), LinearEquiv.ext fun x ↦ ?_⟩
    refine P.injective ?_
    rw [hp, piRightComm_endOfPoint_generalLinear, MulEquiv.apply_symm_apply,
      ← Matrix.mulVecLin_apply]
    -- the linear map underlying `Matrix.GeneralLinearGroup.toLin M` is by definition `M.mulVecLin`
    refine (LinearMap.congr_fun (congrArg Units.val
      (Matrix.GeneralLinearGroup.toLin.apply_symm_apply (.ofLinearEquiv F))) (P x)).trans ?_
    simp [F]

end Action

end TauCeti.Algebra.WeilRestriction
