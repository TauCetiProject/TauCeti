/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.AdjointAction.Derivation

/-!
# The adjoint connection of a Lie algebra with derivation

Let `D` be a derivation of a Lie algebra `L` and let `A ∈ L`. The connection `D + A` acts on `L` by
the derivation `∇ x = D x + ⁅A, x⁆`, its **adjoint connection**. For `L = B ⊗ 𝔤`, with `D` the
extension of a derivation of the commutative algebra `B`, this is the connection induced by `D + A`
on the adjoint bundle. The infinitesimal gauge transformation by `x` changes `A` by
`⁅x, A⁆ - D x = -∇ x`; the gauge transformations by exponentials are in
`TauCeti.Algebra.Lie.Derivation.Gauge.Basic`.

## Main definitions

* `LieDerivation.adConnection`: the adjoint connection `x ↦ D x + ⁅A, x⁆` of the connection
  `D + A`.

## Main results

* `LieHom.map_adConnection`: the adjoint connection is natural in the Lie algebra with derivation.
-/

public section

namespace LieDerivation

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] (D : LieDerivation K L L)

/-- **The adjoint connection** `∇ x = D x + ⁅A, x⁆` of the connection `D + A`, as a derivation of
the Lie algebra. Infinitesimal gauge transformations change `A` by `-∇ x`. -/
def adConnection (A : L) : LieDerivation K L L :=
  D + LieDerivation.ad K L A

@[simp]
theorem adConnection_apply (A x : L) : D.adConnection A x = D x + ⁅A, x⁆ := by
  simp [adConnection]

@[simp]
theorem adConnection_zero : D.adConnection 0 = D := by
  ext; simp

/-- The adjoint connection is natural in the Lie algebra with derivation. -/
theorem _root_.LieHom.map_adConnection {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (g : L →ₗ⁅K⁆ L') {D : LieDerivation K L L} {D' : LieDerivation K L' L'} {x : L}
    (hD : D' (g x) = g (D x)) (A : L) :
    g (D.adConnection A x) = D'.adConnection (g A) (g x) := by
  simp [hD]

end LieDerivation
