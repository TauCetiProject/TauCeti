/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.SpecialMap
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.RankTwo.Transport
public import TauCeti.LinearAlgebra.RootSystem.SpecialNodePermutations
import Mathlib.Algebra.CharP.Two

/-!
# The special permutation on the assembled type `B₂` root datum

This file transports the special isogeny's root permutation and exponents to the root numbering
of `(B 2).simplyConnectedRootDatum`. It records involutivity, compatibility with negation and the
simple roots, and the exponent identities used to construct the exceptional Chevalley isogeny
in characteristic two, without importing the group construction.

The conventions follow Steinberg, *Lectures on Chevalley Groups*, Chapter 10, Theorem 28.
-/

public section

namespace TauCeti.DynkinType

universe v

/-! ## The root data of the special isogeny of type `B₂` -/

section RootData

/-- The special permutation `γ ↦ γ'` of the roots of type `B₂`, which exchanges long and short
roots, on the root numbering `Fin (B 2).numRoots` of the pinned datum `B 2`. It is the index
bijection `TauCeti.DynkinType.b2SpecialIsogenyIndexEquiv` of the root-datum isogeny
`TauCeti.DynkinType.b2SpecialIsogeny`, which is stated on `Fin (2 * 2 ^ 2)`; that type agrees
with `Fin (B 2).numRoots` only after unfolding `TauCeti.DynkinType.numRoots`, which blocks
rewriting inside the root subgroups of a Chevalley datum of type `B₂`. -/
noncomputable def b2SpecialRootPerm : Equiv.Perm (Fin (B 2).numRoots) :=
  b2SpecialIsogenyIndexEquiv

/-- The exponent `q(γ)` of the special isogeny of type `B₂` at a root `γ`: `1` at a long root and
`2` at a short one. It is the exponent `TauCeti.DynkinType.b2SpecialIsogenyExponent` at the image
`γ'`, so that the special matrix carries `γ'` to `q(γ) γ`
(`TauCeti.DynkinType.b2SpecialIsogenyMatrix_mulVec_root`). -/
noncomputable def b2SpecialRootExponent (γ : Fin (B 2).numRoots) : ℕ :=
  (b2SpecialIsogenyExponent (b2SpecialRootPerm γ)).toNat

/-- The special permutation is `TauCeti.DynkinType.b2SpecialIsogenyIndexEquiv`. -/
theorem b2SpecialRootPerm_apply (γ : Fin (B 2).numRoots) :
    b2SpecialRootPerm γ = b2SpecialIsogenyIndexEquiv γ :=
  (rfl)

/-- The exponent at `γ` is the exponent of the special matrix at `γ'`. -/
theorem b2SpecialRootExponent_def (γ : Fin (B 2).numRoots) :
    b2SpecialRootExponent γ = (b2SpecialIsogenyExponent (b2SpecialRootPerm γ)).toNat :=
  (rfl)

/-- The special permutation on a tabulated root is the tabulated special permutation. -/
theorem b2SpecialRootPerm_b2RootIndex (a : Fin 8) :
    b2SpecialRootPerm (b2RootIndex a) = b2RootIndex (b2SpecialIsogenyTableIndex a) := by
  rw [b2SpecialRootPerm_apply]
  simpa only [numRoots, b2RootIndex_def] using b2SpecialIsogenyIndexEquiv_b2Index a

/-- The exponent at a tabulated root is the length of its image under the special permutation. -/
theorem b2SpecialRootExponent_b2RootIndex (a : Fin 8) :
    b2SpecialRootExponent (b2RootIndex a) =
      (b2Length (b2SpecialIsogenyTableIndex a)).toNat := by
  rw [b2SpecialRootExponent_def, b2SpecialRootPerm_b2RootIndex, b2RootIndex_def]
  exact congrArg Int.toNat (b2SpecialIsogenyExponent_b2Index _)

private theorem reflectionPerm_b2RootIndex_self (ht : (B 2).Valid) (a : Fin 8) :
    ((B 2).simplyConnectedRootDatum ht).reflectionPerm (b2RootIndex a) (b2RootIndex a) =
      b2RootIndex (a + 4) :=
  ((B 2).simplyConnectedRootDatum ht).root.injective (by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, root_b2RootIndex,
      root_b2RootIndex, b2Root_add_four]
    -- Negation on both presentations of the rank-two lattice is pointwise.
    ext i
    rfl)

private theorem simpleIndex_eq_b2RootIndex (ht : (B 2).Valid) (i : Fin (B 2).rank) :
    (B 2).simpleIndex ht i = b2RootIndex (Fin.castLE (by decide) i) := by
  apply Fin.ext
  rw [val_simpleIndex]
  fin_cases i <;> simp [b2RootIndex_def, b2Index, typeBSimpleIndex_val]

/-- The special permutation is an involution. This is not a `simp` lemma: `simp` rewrites the
index type `Fin (B 2).numRoots` with `TauCeti.DynkinType.numRoots_B`, so the left-hand side is not
in normal form. -/
theorem b2SpecialRootPerm_apply_apply (γ : Fin (B 2).numRoots) :
    b2SpecialRootPerm (b2SpecialRootPerm γ) = γ :=
  b2SpecialIsogenyIndexEquiv_apply_apply γ

/-- The special permutation of the roots of type `B₂` commutes with negation. -/
theorem b2SpecialRootPerm_reflectionPerm_self (ht : (B 2).Valid) (γ : Fin (B 2).numRoots) :
    b2SpecialRootPerm (((B 2).simplyConnectedRootDatum ht).reflectionPerm γ γ) =
      ((B 2).simplyConnectedRootDatum ht).reflectionPerm (b2SpecialRootPerm γ)
        (b2SpecialRootPerm γ) := by
  obtain ⟨a, rfl⟩ := b2RootIndex_surjective γ
  rw [reflectionPerm_b2RootIndex_self, b2SpecialRootPerm_b2RootIndex,
    b2SpecialRootPerm_b2RootIndex, reflectionPerm_b2RootIndex_self,
    b2SpecialIsogenyTableIndex_add_four]

/-- The exponent of the special isogeny at the negative of a root is its exponent at the root. -/
theorem b2SpecialRootExponent_reflectionPerm_self (ht : (B 2).Valid) (γ : Fin (B 2).numRoots) :
    b2SpecialRootExponent (((B 2).simplyConnectedRootDatum ht).reflectionPerm γ γ) =
      b2SpecialRootExponent γ := by
  obtain ⟨a, rfl⟩ := b2RootIndex_surjective γ
  rw [reflectionPerm_b2RootIndex_self, b2SpecialRootExponent_b2RootIndex,
    b2SpecialRootExponent_b2RootIndex, b2SpecialIsogenyTableIndex_add_four, b2Length_add_four]

/-- Every exponent of the special isogeny is `1` or `2`. -/
theorem b2SpecialRootExponent_eq_one_or_eq_two (γ : Fin (B 2).numRoots) :
    b2SpecialRootExponent γ = 1 ∨ b2SpecialRootExponent γ = 2 := by
  rcases b2SpecialIsogenyExponent_eq_one_or_eq_two (b2SpecialRootPerm γ) with h | h
  · exact Or.inl (congrArg Int.toNat h)
  · exact Or.inr (congrArg Int.toNat h)

/-- The exponents at a root and at its image multiply to the characteristic `2`. -/
theorem b2SpecialRootExponent_mul_b2SpecialRootExponent (γ : Fin (B 2).numRoots) :
    b2SpecialRootExponent γ * b2SpecialRootExponent (b2SpecialRootPerm γ) = 2 := by
  rw [b2SpecialRootExponent_def, b2SpecialRootExponent_def, b2SpecialRootPerm_apply_apply]
  exact (mul_comm _ _).trans
    ((Int.toNat_mul (b2SpecialIsogenyExponent_pos γ).le
      (b2SpecialIsogenyExponent_pos (b2SpecialIsogenyIndexEquiv γ)).le).symm.trans
      (congrArg Int.toNat (b2SpecialIsogenyExponent_mul_exponent γ)))

/-- A special node permutation of `B₂` exchanges the two nodes. -/
private theorem val_apply_of_isSpecialNodePerm_B_two {σ : Equiv.Perm (Fin (B 2).rank)}
    (hσ : (B 2).IsSpecialNodePerm σ) (i : Fin (B 2).rank) : (σ i : ℕ) = 1 - i := by
  have h := hσ.isLongSimpleRoot_apply i
  have hi := i.isLt
  have hσi := (σ i).isLt
  simp only [isLongSimpleRoot_B, rank] at h hi hσi
  omega

/-- On the simple roots, the special permutation is the length-exchanging permutation of the two
nodes of `B₂`. -/
theorem b2SpecialRootPerm_simpleIndex (ht : (B 2).Valid) {σ : Equiv.Perm (Fin (B 2).rank)}
    (hσ : (B 2).IsSpecialNodePerm σ) (i : Fin (B 2).rank) :
    b2SpecialRootPerm ((B 2).simpleIndex ht i) = (B 2).simpleIndex ht (σ i) := by
  rw [simpleIndex_eq_b2RootIndex, simpleIndex_eq_b2RootIndex, b2SpecialRootPerm_b2RootIndex]
  congr 1
  apply Fin.ext
  rw [Fin.val_castLE, val_apply_of_isSpecialNodePerm_B_two hσ, b2SpecialIsogenyTableIndex_def]
  fin_cases i <;> rfl

/-- On the simple roots, the exponent of the special isogeny is `1` at the long and `2` at the
short simple root. -/
theorem b2SpecialRootExponent_simpleIndex (ht : (B 2).Valid) (i : Fin (B 2).rank) :
    b2SpecialRootExponent ((B 2).simpleIndex ht i) =
      if (B 2).IsLongSimpleRoot i then 1 else 2 := by
  rw [simpleIndex_eq_b2RootIndex, b2SpecialRootExponent_b2RootIndex, b2SpecialIsogenyTableIndex_def]
  fin_cases i <;> simp [b2Length]

/-- In characteristic two, raising to an exponent of the special isogeny of type `B₂` is
additive. -/
theorem add_pow_b2SpecialRootExponent {A : Type v} [CommSemiring A] [CharP A 2]
    (γ : Fin (B 2).numRoots) (u v : A) :
    (u + v) ^ b2SpecialRootExponent γ =
      u ^ b2SpecialRootExponent γ + v ^ b2SpecialRootExponent γ := by
  rcases b2SpecialRootExponent_eq_one_or_eq_two γ with h | h <;> rw [h]
  · simp only [pow_one]
  · exact CharTwo.add_sq u v

/-- No exponent of the special isogeny of type `B₂` vanishes. -/
theorem b2SpecialRootExponent_ne_zero (γ : Fin (B 2).numRoots) : b2SpecialRootExponent γ ≠ 0 := by
  rcases b2SpecialRootExponent_eq_one_or_eq_two γ with h | h <;> rw [h] <;> norm_num

end RootData

end TauCeti.DynkinType
