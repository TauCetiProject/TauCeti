/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Datum
public import TauCeti.LinearAlgebra.RootSystem.HodgeInvariants

/-!
# The fundamental group of split `GL_n`

The algebraic fundamental group of `GL_n` is the quotient of the cocharacter lattice `ℤ ^ n` by the
coroot lattice, the vectors with sum `0`. So for the trivial action the integral invariant `x^♯` of
a cocharacter `x` (`RootPairing.hodgeSharp`) is determined by the coordinate sum of `x`.

## Main results

* `TauCeti.GeneralLinear.hodgeSharp_diagonalRootDatum_one_eq_zero_iff`: `x^♯ = 0` if and only if the
  coordinate sum of `x` is `0`.
* `TauCeti.GeneralLinear.hasUniqueDiv_coinvariants_diagonalRootDatum_one`: the group of these
  invariants is torsion-free.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ} {Γ : Type*} [Monoid Γ]

/-- **The fundamental group of split `GL_n`**: the invariant `x^♯` of a cocharacter `x`
(`RootPairing.hodgeSharp`) for the trivial action vanishes if and only if the coordinate sum of `x`
is `0`. -/
theorem hodgeSharp_diagonalRootDatum_one_eq_zero_iff {x : ULift.{u} (Fin n) → ℤ} :
    (diagonalRootDatum.{u} n).hodgeSharp (1 : Γ →* (diagonalRootDatum.{u} n).Aut) x = 0 ↔
      ∑ i, x i = 0 := by
  rw [← LinearMap.mem_ker, RootPairing.ker_hodgeSharp, Representation.coinvariantsKer_eq_bot,
    sup_bot_eq, mem_corootSpan_diagonalRootDatum_iff]

/-- **The fundamental group of split `GL_n` is torsion-free**, for the trivial action. -/
instance hasUniqueDiv_coinvariants_diagonalRootDatum_one :
    HasUniqueDiv (Representation.Coinvariants
      ((diagonalRootDatum.{u} n).fundamentalGroupRepresentation
        (1 : Γ →* (diagonalRootDatum.{u} n).Aut))) where
  nsmul_right_injective m hm := by
    refine (injective_iff_map_eq_zero (nsmulAddMonoidHom (α := Representation.Coinvariants _) m)).2
      fun c hc ↦ ?_
    obtain ⟨x, rfl⟩ := RootPairing.hodgeSharp_surjective _ _ c
    rw [nsmulAddMonoidHom_apply, ← map_nsmul, hodgeSharp_diagonalRootDatum_one_eq_zero_iff] at hc
    rw [hodgeSharp_diagonalRootDatum_one_eq_zero_iff]
    simpa [← Finset.mul_sum, hm] using hc

end TauCeti.GeneralLinear
