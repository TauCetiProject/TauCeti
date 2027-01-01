/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Antipode
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic

/-!
# Evaluation at characters and the antipode

Let `O` be a commutative semiring and `G` a commutative group. The antipode `x ↦ x^#` of the
group ring `O[G]` is the `O`-algebra automorphism `g ↦ g⁻¹` (`MonoidAlgebra.antipode_single`),
called the *sharp involution* by Dasgupta and Kakde. Evaluating `x^#` at a character `ψ` is
evaluating `x` at the inverse character: `ψ(x^#) = ψ⁻¹(x)`.

## Main results

* `MonoidHom.charEval_antipode`: `ψ(x^#) = ψ⁻¹(x)` for every character `ψ`.
* `MonoidHom.charEval_comp_antipodeAlgHom`: the same statement as `O`-algebra homomorphisms.

## References

* S. Dasgupta, M. Kakde, *On the Brumer–Stark conjecture*, Ann. of Math. 197 (2023), §1.1 and
  §6.1.
-/

public section

variable {O G : Type*} [CommSemiring O] [CommGroup G]

namespace MonoidHom

/-- **The sharp involution inverts characters**: evaluating the antipode `x^#` of `x ∈ O[G]` at a
character `ψ` is evaluating `x` at the inverse character, `ψ(x^#) = ψ⁻¹(x)`. -/
@[simp]
theorem charEval_antipode (ψ : G →* Oˣ) (x : MonoidAlgebra O G) :
    ψ.charEval (HopfAlgebra.antipode O x) = ψ⁻¹.charEval x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a => simp

/-- Evaluation at `ψ` after the antipode is evaluation at `ψ⁻¹`, as `O`-algebra homomorphisms. -/
@[simp]
theorem charEval_comp_antipodeAlgHom (ψ : G →* Oˣ) :
    ψ.charEval.comp (HopfAlgebra.antipodeAlgHom O (MonoidAlgebra O G)) = ψ⁻¹.charEval :=
  AlgHom.ext fun x ↦ by simp

end MonoidHom
