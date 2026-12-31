/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Rational.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.SpecialMap
public import TauCeti.LinearAlgebra.RootSystem.SpecialNodePermutations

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

/-- **The length-exchanging permutation of the F₄ roots preserves positivity**: a root is
positive for the pinned base exactly when its image is. So the exceptional isogeny carries positive
root subgroups to positive root subgroups. It is tagged `simp↓ high` so that it fires before
`TauCeti.DynkinType.mem_posRoots_rationalRootSystem_F4_iff` turns positivity into an index bound. -/
@[simp↓ high] theorem f4SpecialRootPerm_mem_posRoots_iff (ht : F4.Valid) {γ : Fin F4.numRoots} :
    f4SpecialRootPerm γ ∈ posRoots (F4.rationalRootSystem ht) (F4.rationalBase ht) ↔
      γ ∈ posRoots (F4.rationalRootSystem ht) (F4.rationalBase ht) := by
  rw [mem_posRoots_rationalRootSystem_F4_iff, mem_posRoots_rationalRootSystem_F4_iff,
    f4SpecialRootPerm_apply]
  exact f4SpecialIsogenyIndex_lt_twentyFour_iff γ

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

-- Keep the assembled index type on the left when passing to the reflection table.
private theorem reflectionPerm_eq_f4ReflectionIndex (ht : F4.Valid) (γ δ : Fin F4.numRoots) :
    (F4.simplyConnectedRootDatum ht).reflectionPerm γ δ = f4ReflectionIndex γ δ := by
  rw [simplyConnectedRootDatum_F4]
  exact f4SimplyConnectedRootDatum_reflectionPerm γ δ

/-- The special permutation intertwines reflection in a root with reflection in its image. -/
theorem f4SpecialRootPerm_reflectionPerm (ht : F4.Valid) (γ δ : Fin F4.numRoots) :
    f4SpecialRootPerm ((F4.simplyConnectedRootDatum ht).reflectionPerm γ δ) =
      (F4.simplyConnectedRootDatum ht).reflectionPerm (f4SpecialRootPerm γ)
        (f4SpecialRootPerm δ) := by
  rw [f4SpecialRootPerm_apply, reflectionPerm_eq_f4ReflectionIndex,
    reflectionPerm_eq_f4ReflectionIndex, f4SpecialRootPerm_apply, f4SpecialRootPerm_apply]
  exact f4SpecialIsogenyIndex_f4ReflectionIndex γ δ

/-- Opposite roots have the same parameter exponent. -/
theorem f4SpecialRootExponent_reflectionPerm_self (ht : F4.Valid) (γ : Fin F4.numRoots) :
    f4SpecialRootExponent ((F4.simplyConnectedRootDatum ht).reflectionPerm γ γ) =
      f4SpecialRootExponent γ := by
  rw [f4SpecialRootExponent_eq_ite, f4SpecialRootExponent_eq_ite,
    reflectionPerm_eq_f4ReflectionIndex]
  exact if_congr (iff_of_eq (congrArg (· = 2) (f4Length_f4ReflectionIndex γ γ))) rfl rfl

/-- On simple roots the special permutation induces the special node permutation. -/
theorem f4SpecialRootPerm_simpleIndex (ht : F4.Valid) {σ : Equiv.Perm (Fin F4.rank)}
    (hσ : F4.IsSpecialNodePerm σ) (i : Fin F4.rank) :
    f4SpecialRootPerm (F4.simpleIndex ht i) = F4.simpleIndex ht (σ i) := by
  rw [hσ.unique ht isSpecialNodePerm_F4, f4SpecialRootPerm_apply]
  exact (congrArg f4SpecialIsogenyIndex (simpleIndex_F4 ht i)).trans
    ((f4SpecialIsogenyIndex_castAdd i).trans (simpleIndex_F4 ht _).symm)

/-- The exponent is one on long simple roots and two on short simple roots. -/
theorem f4SpecialRootExponent_simpleIndex (ht : F4.Valid) (i : Fin F4.rank) :
    f4SpecialRootExponent (F4.simpleIndex ht i) = if F4.IsLongSimpleRoot i then 1 else 2 := by
  rw [f4SpecialRootExponent_eq_ite, simpleIndex_F4 ht i]
  exact if_congr (isLongSimpleRoot_iff_f4Length_eq_two i).symm rfl rfl

end TauCeti.DynkinType
