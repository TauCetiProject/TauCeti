/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.Hopf
public import TauCeti.Examples.Algebra.Lie.Kostant.FullLattice

/-!
# Hopf operations and sign transport on the full-lattice Kostant basis of A₁ × A₁

For A₁ × A₁ with a supplied table of Chevalley constants, with the roots `α, -α, β, -β` before the
two toral directions, these examples evaluate the antipode and the transport by a sign twist on
basis vectors of the Kostant form.

* The antipode sends the basis vector `E_α F_α E_β` to `-E_β F_α E_α`: it reverses the order and
  each root vector changes sign.
* The antipode sends the toral binomial `H₁` to `-H₁`.
* The twist of the table by the sign `-1` on every root sends the basis vector `E_α F_α E_β` to its
  negative, and fixes `E_α F_α`.
-/

public section

open Module RootPairing RootPairing.ChevalleyLieAlgebra TauCeti.Associative
  TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace TauCeti.Examples.KostantFullHopf

open RootComponents

attribute [local instance] TauCeti.moduleNNRat

variable (c : datum.ChevalleyConstants)

local notation "x[" c ", " i "]" =>
  _root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] root c (i : Fin 4))
local notation "B[" c "]" =>
  kostantFormBasis c (Pi.basisFun ℤ (Fin 2)) (Equiv.symm (finSumFinEquiv (m := 4) (n := 2)))

/-- The antipode reverses `E_α F_α E_β` and changes the sign of each of its three factors. -/
example : ((HopfAlgebra.antipode ℤ (B[c] ![1, 1, 1, 0, 0, 0]) : kostantForm _ _) :
      _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c)) =
    -(x[c, 2] * x[c, 1] * x[c, 0]) := by
  rw [coe_antipode_kostantForm, KostantFullLattice.coe_kostantFormBasis_datum]
  simp [_root_.UniversalEnvelopingAlgebra.antipode_mul_antidistrib, mul_assoc]

/-- The antipode sends the binomial coefficient `H₁ = binom(H₁, 1)` to `-H₁`. -/
example : ((HopfAlgebra.antipode ℤ (B[c] ![0, 0, 0, 0, 1, 0]) : kostantForm _ _) :
      _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c)) =
    -_root_.UniversalEnvelopingAlgebra.ι ℚ
      ((1 : ℚ) ⊗ₜ[ℤ] cartan c (Pi.basisFun ℤ (Fin 2) 0)) := by
  rw [coe_antipode_kostantForm, KostantFullLattice.coe_kostantFormBasis_datum]
  simp

/-- The sign `-1` on every root is invariant under opposition. -/
theorem neg_one_reflectionPerm (i : Fin 4) :
    (fun _ : Fin 4 ↦ (-1 : ℤˣ)) (datum.reflectionPerm i i) = (fun _ ↦ -1) i :=
  (rfl)

/-- The transport along the twist by `-1` on every root, as a Hopf isomorphism of Kostant forms. -/
noncomputable abbrev negTwistEquiv :=
  kostantFormSignEquiv (Pi.basisFun ℤ (Fin 2))
    (twistLieEquiv c (fun _ ↦ -1) neg_one_reflectionPerm) (fun _ ↦ -1)
    (twistLieEquiv_cartan c (fun _ ↦ -1) neg_one_reflectionPerm)
    (twistLieEquiv_root c (fun _ ↦ -1) neg_one_reflectionPerm)

/-- The twist by `-1` sends the basis vector `E_α F_α E_β` of odd root degree to its negative. -/
example : negTwistEquiv c (B[c.twist (fun _ ↦ -1) neg_one_reflectionPerm] ![1, 1, 1, 0, 0, 0]) =
    -B[c] ![1, 1, 1, 0, 0, 0] := by
  have h : (∏ k : Fin 6, ((Sum.elim (fun _ : Fin 4 ↦ (-1 : ℤˣ)) 1
      ((finSumFinEquiv (m := 4) (n := 2)).symm k) : ℤˣ) : ℤ) ^
        (![1, 1, 1, 0, 0, 0] : Fin 6 → ℕ) k) = -1 := by
    decide
  rw [kostantFormSignEquiv_kostantFormBasis, h, neg_one_zsmul]

/-- The twist by `-1` fixes the basis vector `E_α F_α` of even root degree. -/
example : negTwistEquiv c (B[c.twist (fun _ ↦ -1) neg_one_reflectionPerm] ![1, 1, 0, 0, 0, 0]) =
    B[c] ![1, 1, 0, 0, 0, 0] := by
  have h : (∏ k : Fin 6, ((Sum.elim (fun _ : Fin 4 ↦ (-1 : ℤˣ)) 1
      ((finSumFinEquiv (m := 4) (n := 2)).symm k) : ℤˣ) : ℤ) ^
        (![1, 1, 0, 0, 0, 0] : Fin 6 → ℕ) k) = 1 := by
    decide
  rw [kostantFormSignEquiv_kostantFormBasis, h, one_smul]

end TauCeti.Examples.KostantFullHopf
