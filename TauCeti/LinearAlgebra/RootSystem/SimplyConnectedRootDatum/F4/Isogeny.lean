/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.SpecialMap

/-!
# The special permutation and parameter exponents on the pinned F₄ roots

As for `b2SpecialRootPerm`, we use the index type of the assembled root datum. The tabulated
`Fin 48` agrees with `Fin F4.numRoots` only after unfolding `DynkinType.numRoots`, which blocks
rewriting a second time inside a Chevalley root subgroup. The exponent on a root parameter
is the squared length of the *image* root in the normalization with short roots of length
squared one (Steinberg, *Lectures on Chevalley Groups*, Chapter 10, Theorem 28).
-/

public section

namespace TauCeti.DynkinType

/-- The length-exchanging permutation on the root indices of the pinned F₄ datum. -/
def f4SpecialRootPerm : Equiv.Perm (Fin F4.numRoots) := f4SpecialIsogenyIndexEquiv

/-- The permutation agrees with the special isogeny table. -/
theorem f4SpecialRootPerm_apply (γ : Fin F4.numRoots) :
    f4SpecialRootPerm γ = f4SpecialIsogenyIndex γ :=
  f4SpecialIsogenyIndexEquiv_apply γ

-- Simplify before the index type reduces to Fin 48.
/-- Exchanging root lengths twice restores the original root. -/
@[simp↓] theorem f4SpecialRootPerm_apply_apply (γ : Fin F4.numRoots) :
    f4SpecialRootPerm (f4SpecialRootPerm γ) = γ :=
  f4SpecialIsogenyIndexEquiv_f4SpecialIsogenyIndexEquiv γ

/-- The exponent on the root parameter for the exceptional isogeny in characteristic two. -/
def f4SpecialRootExponent (γ : Fin F4.numRoots) : ℕ :=
  (f4Length (f4SpecialRootPerm γ)).toNat

/-- The exponent is the squared length of the image root. -/
theorem f4SpecialRootExponent_def (γ : Fin F4.numRoots) :
    f4SpecialRootExponent γ = (f4Length (f4SpecialRootPerm γ)).toNat := (rfl)

/-- Long roots have exponent one and short roots have exponent two. -/
theorem f4SpecialRootExponent_eq_ite (γ : Fin F4.numRoots) :
    f4SpecialRootExponent γ = if f4Length γ = 2 then 1 else 2 := by
  rw [f4SpecialRootExponent_def, f4SpecialRootPerm_apply]
  rcases f4Length_eq_one_or_eq_two γ with h | h
  · rw [(f4Length_specialIsogenyIndex_eq_two_iff γ).mpr h, h]
    decide
  · rw [(f4Length_specialIsogenyIndex_eq_one_iff γ).mpr h, h]
    decide

/-- The two successive parameter exponents multiply to the characteristic. -/
@[simp↓] theorem f4SpecialRootExponent_mul_f4SpecialRootExponent (γ : Fin F4.numRoots) :
    f4SpecialRootExponent γ * f4SpecialRootExponent (f4SpecialRootPerm γ) = 2 := by
  rw [f4SpecialRootExponent_def, f4SpecialRootExponent_def, f4SpecialRootPerm_apply_apply,
    f4SpecialRootPerm_apply, mul_comm]
  exact (Int.toNat_mul (f4Length_pos γ).le (f4Length_pos (f4SpecialIsogenyIndex γ)).le).symm.trans
    (congrArg Int.toNat (f4Length_mul_f4Length_specialIsogenyIndex γ))

end TauCeti.DynkinType
