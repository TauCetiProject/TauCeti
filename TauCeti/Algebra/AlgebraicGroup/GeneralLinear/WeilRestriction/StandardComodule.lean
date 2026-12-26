/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.WeilRestriction
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The action of `Res_{B/R} GLₙ` on `Bⁿ`

Let `B` be a commutative algebra over a commutative ring `R` that is finitely generated and
projective as an `R`-module. The Weil restriction `Res_{B/R} GLₙ` acts on the `R`-module `Bⁿ`. Over
an `R`-algebra `T` this is the action of the matrices in `GLₙ(B ⊗[R] T)` on `(B ⊗[R] T)ⁿ`. If
`B' = B ⊗[R] R'`, then `B'ⁿ` is the base change of `Bⁿ` to `R'`, and the coordinates of vectors over
`B'` and over `B` agree.

## Main declarations

* `TauCeti.Algebra.WeilRestriction.standardComodule`: the action of `Res_{B/R} GLₙ` on `Bⁿ`.
* `TauCeti.Algebra.WeilRestriction.coordinatesEquiv`: the identification of `T ⊗[R] Bⁿ` with
  `(B ⊗[R] T)ⁿ`.
* `TauCeti.Algebra.WeilRestriction.coordinatesEquiv_endOfPoint`: in these coordinates a point of
  `Res_{B/R} GLₙ` acts through its invertible matrix.
* `TauCeti.Algebra.WeilRestriction.coordinatesEquiv_cancelBaseChange`: the coordinates are
  compatible with base change.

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

omit [Module.Finite R B] [Module.Projective R B] in
variable (R B n T) in
/-- The coordinates of a vector of `T ⊗[R] Bⁿ`: the isomorphism with `(B ⊗[R] T)ⁿ` sending `t ⊗ v`
to the vector with entries `v i ⊗ t`. -/
noncomputable def coordinatesEquiv : T ⊗[R] (Fin n → B) ≃ₗ[R] (Fin n → B ⊗[R] T) :=
  (TensorProduct.cancelBaseChangeLeft R B T (Fin n → B)).symm.trans
    ((TensorProduct.piScalarRight B (B ⊗[R] T) (B ⊗[R] T) (Fin n)).restrictScalars R)

omit [Module.Finite R B] [Module.Projective R B] in
/-- The coordinates of `t ⊗ v` are the `v i ⊗ t`. -/
@[simp]
theorem coordinatesEquiv_tmul (t : T) (v : Fin n → B) (i : Fin n) :
    coordinatesEquiv R B n T (t ⊗ₜ v) i = v i ⊗ₜ t := by
  simp [coordinatesEquiv, Algebra.smul_def]

/-- **The action of `Res_{B/R} GLₙ` on `Bⁿ`.** In coordinates, a point over `T` acts on `T ⊗[R] Bⁿ`
as the invertible matrix over `B ⊗[R] T` that it classifies. -/
theorem coordinatesEquiv_endOfPoint
    (g : WithConv (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[R] T))
    (x : T ⊗[R] (Fin n → B)) :
    coordinatesEquiv R B n T (Comodule.endOfPoint (Fin n → B) g.ofConv x) =
      (generalLinearPoints R B n T g : Matrix (Fin n) (Fin n) (B ⊗[R] T)).mulVec
        (coordinatesEquiv R B n T x) := by
  let := GeneralLinear.standardComodule B n
  obtain ⟨y, rfl⟩ := (TensorProduct.cancelBaseChangeLeft R B T (Fin n → B)).surjective x
  have h := cancelBaseChangeLeft_endOfPoint (M := Fin n → B) g.ofConv y
  have h' := LinearMap.congr_fun (GeneralLinear.piScalarRight_comp_endOfPoint B n
    (pointsMulEquiv R B (GeneralLinear.coordinateHopfAlgebra B n) T g)) y
  have hg : GeneralLinear.pointToGeneralLinear n
      (pointsMulEquiv R B (GeneralLinear.coordinateHopfAlgebra B n) T g) =
        generalLinearPoints R B n T g := by
    ext i j
    simp [GeneralLinear.pointToGeneralLinear_apply]
  rw [hg, pointsMulEquiv_apply, ofConv_toConv] at h'
  refine (congrArg (coordinatesEquiv R B n T) h.symm).trans ?_
  simp only [coordinatesEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.restrictScalars_apply]
  exact h'

end Action

section BaseChange

variable {R B R' B' : Type u} [CommRing R] [CommRing B] [CommRing R'] [CommRing B'] [Algebra R B]
  [Algebra R R'] [Algebra R' B'] [Algebra R B'] [Algebra B B'] [IsScalarTower R R' B']
  [IsScalarTower R B B'] [Algebra.IsPushout R B R' B'] {n : ℕ}

variable (R B R' B' n) in
/-- If `B' = B ⊗[R] R'`, then `B'ⁿ` is the base change of `Bⁿ` to `R'`. -/
theorem isBaseChange_compLeft : IsBaseChange R'
    ((IsScalarTower.toAlgHom R B B').toLinearMap.compLeft (Fin n)) :=
  .finitePow (Fin n) (Algebra.IsPushout.symm ‹Algebra.IsPushout R B R' B'›).out

/-- The coordinates over `B` of a vector of `T ⊗[R'] B'ⁿ = T ⊗[R] Bⁿ` are its coordinates over `B'`,
under the identification `B' ⊗[R'] T = B ⊗[R] T`. -/
theorem coordinatesEquiv_cancelBaseChange {T : Type u} [CommRing T] [Algebra R' T] [Algebra R T]
    [IsScalarTower R R' T] (y : T ⊗[R'] (Fin n → B')) (i : Fin n) :
    coordinatesEquiv R B n T ((isBaseChange_compLeft R B R' B' n).cancelBaseChange T T y) i =
      Algebra.IsPushout.cancelBaseChangeAlg R B R' B' T (coordinatesEquiv R' B' n T y i) := by
  induction y using (isBaseChange_compLeft R B R' B' n).tensorProduct_induction T with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul t v =>
    rw [IsBaseChange.cancelBaseChange_tmul, coordinatesEquiv_tmul, coordinatesEquiv_tmul,
      ← AlgEquiv.symm_apply_eq, Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul]
    -- `compLeft` applies the algebra map `B → B'` to every entry
    rfl

end BaseChange

end TauCeti.Algebra.WeilRestriction
