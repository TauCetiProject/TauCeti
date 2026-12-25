/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.RankTwo
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly

/-!
# The coordinate table of the assembled type `B₂` root datum

These transport lemmas let root-subgroup calculations use the `b2Root` coordinate table with
`(B 2).simplyConnectedRootDatum`, whose index and lattice types are written using `numRoots`
and `rank`. They serve both positive-root collection and the exceptional isogeny.
-/

public section

namespace TauCeti.DynkinType

/-- The coordinate-table index with the assembled datum's index type, retained by rewriting. -/
def b2RootIndex (a : Fin 8) : Fin (B 2).numRoots := b2Index a

/-- The assembled table index is the native coordinate-table index. -/
theorem b2RootIndex_def (a : Fin 8) : b2RootIndex a = b2Index a := (rfl)

/-- The assembled coordinate-table indices exhaust the root indices. -/
theorem b2RootIndex_surjective : Function.Surjective b2RootIndex :=
  b2Index_bijective.surjective

/-- A tabulated root has the same coordinates in the assembled type `B₂` datum. -/
theorem root_b2RootIndex (ht : (B 2).Valid) (a : Fin 8) :
    ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex a) = b2Root a := by
  -- Unfold rank and numRoots to align the assembled lattice and index types with the table.
  simp +instances only [b2RootIndex, simplyConnectedRootDatum_B, rank, numRoots, root_b2Index]

/-- A tabulated coroot has the same coordinates in the assembled type `B₂` datum. -/
theorem coroot_b2RootIndex (ht : (B 2).Valid) (a : Fin 8) :
    ((B 2).simplyConnectedRootDatum ht).coroot (b2RootIndex a) = b2Coroot a := by
  -- Unfold rank and numRoots to align the assembled lattice and index types with the table.
  simp +instances only [b2RootIndex, simplyConnectedRootDatum_B, rank, numRoots, coroot_b2Index]

/-- The pairing of assembled roots is the dot product of their root and coroot coordinates. -/
theorem pairing_b2RootIndex (ht : (B 2).Valid) (a b : Fin 8) :
    ((B 2).simplyConnectedRootDatum ht).pairing (b2RootIndex a) (b2RootIndex b) =
      b2Root a ⬝ᵥ b2Coroot b := by
  -- Unfold the rank and number of roots to align the assembled and coordinate datum types.
  simp +instances only [b2RootIndex_def, simplyConnectedRootDatum_B, rank, numRoots,
    pairing_b2Index]

/-- Reflecting a tabulated root in itself advances its index by four, giving its negative. -/
theorem reflectionPerm_b2RootIndex_self (ht : (B 2).Valid) (a : Fin 8) :
    ((B 2).simplyConnectedRootDatum ht).reflectionPerm (b2RootIndex a) (b2RootIndex a) =
      b2RootIndex (a + 4) :=
  ((B 2).simplyConnectedRootDatum ht).root.injective (by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, root_b2RootIndex,
      root_b2RootIndex, b2Root_add_four]
    -- Negation on both presentations of the rank-two lattice is pointwise.
    ext i
    rfl)

/-- Membership in the assembled root range can be checked on the eight-root table. -/
theorem mem_range_root_B_two_iff (ht : (B 2).Valid) {v : Fin 2 → ℤ} :
    v ∈ Set.range ((B 2).simplyConnectedRootDatum ht).root ↔ ∃ e, b2Root e = v := by
  -- The dispatcher uses Fin (B 2).rank and Fin (B 2).numRoots; the table uses Fin 2 and Fin 8.
  simp +instances only [simplyConnectedRootDatum_B, rank, numRoots,
    range_root_typeBSimplyConnectedRootDatum_two, Set.mem_range]

/-- A tabulated root with no preceding root has chain-bottom coefficient zero in the
assembled datum. -/
theorem chainBotCoeff_b2RootIndex_eq_zero (ht : (B 2).Valid) {a b : Fin 8}
    (h : ∀ e, b2Root e ≠ b2Root b - b2Root a) :
    ((B 2).simplyConnectedRootDatum ht).chainBotCoeff (b2RootIndex a) (b2RootIndex b) = 0 :=
  RootPairing.chainBotCoeff_eq_zero_iff.2 (Or.inr (by
    rw [root_b2RootIndex, root_b2RootIndex]
    exact (mem_range_root_B_two_iff ht).not.2 (not_exists.2 h)))

/-- A linear combination equation between assembled roots is an equation in the coordinate table. -/
theorem root_b2RootIndex_eq_nsmul_add_nsmul_iff (ht : (B 2).Valid) (a b c : Fin 8) (m n : ℕ) :
    ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex c) =
        m • ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex a) +
          n • ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex b) ↔
      b2Root c = m • b2Root a + n • b2Root b := by
  simp only [root_b2RootIndex]
  -- Addition and scalar multiplication on both function lattices are pointwise.
  rfl

/-- A linear combination of assembled roots is a root exactly when its coordinates are tabulated. -/
theorem nsmul_add_nsmul_mem_range_root_B_two_iff (ht : (B 2).Valid) (a b : Fin 8) (m n : ℕ) :
    m • ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex a) +
        n • ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex b) ∈
          Set.range ((B 2).simplyConnectedRootDatum ht).root ↔
      m • b2Root a + n • b2Root b ∈ Set.range b2Root := by
  -- Unfold rank and numRoots before rewriting under the function-lattice operations.
  simp +instances only [b2RootIndex, simplyConnectedRootDatum_B, rank, numRoots, root_b2Index,
    range_root_typeBSimplyConnectedRootDatum_two]

/-- An equation between an assembled root and a sum is an equation in the coordinate table. -/
theorem root_b2RootIndex_eq_add_iff (ht : (B 2).Valid) (a b c : Fin 8) :
    ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex c) =
        ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex a) +
          ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex b) ↔
      b2Root c = b2Root a + b2Root b := by
  simpa only [one_smul] using root_b2RootIndex_eq_nsmul_add_nsmul_iff ht a b c 1 1

/-- An assembled root equals a root plus a multiple exactly when its table coordinates do. -/
theorem root_b2RootIndex_eq_add_nsmul_iff (ht : (B 2).Valid) (a b c : Fin 8) (n : ℕ) :
    ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex c) =
        ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex a) +
          n • ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex b) ↔
      b2Root c = b2Root a + n • b2Root b := by
  simpa only [one_smul] using root_b2RootIndex_eq_nsmul_add_nsmul_iff ht a b c 1 n

/-- An assembled root equals a multiple plus a root exactly when its table coordinates do. -/
theorem root_b2RootIndex_eq_nsmul_add_iff (ht : (B 2).Valid) (a b c : Fin 8) (m : ℕ) :
    ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex c) =
        m • ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex a) +
          ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex b) ↔
      b2Root c = m • b2Root a + b2Root b := by
  simpa only [one_smul] using root_b2RootIndex_eq_nsmul_add_nsmul_iff ht a b c m 1

/-- A sum of assembled roots is a root exactly when its coordinates are tabulated. -/
theorem add_mem_range_root_B_two_iff (ht : (B 2).Valid) (a b : Fin 8) :
    ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex a) +
        ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex b) ∈
          Set.range ((B 2).simplyConnectedRootDatum ht).root ↔
      b2Root a + b2Root b ∈ Set.range b2Root := by
  simpa only [one_smul] using nsmul_add_nsmul_mem_range_root_B_two_iff ht a b 1 1

/-- A root plus a multiple of an assembled root is a root exactly when its coordinates are
tabulated. -/
theorem add_nsmul_mem_range_root_B_two_iff (ht : (B 2).Valid) (a b : Fin 8) (n : ℕ) :
    ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex a) +
        n • ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex b) ∈
          Set.range ((B 2).simplyConnectedRootDatum ht).root ↔
      b2Root a + n • b2Root b ∈ Set.range b2Root := by
  simpa only [one_smul] using nsmul_add_nsmul_mem_range_root_B_two_iff ht a b 1 n

/-- A multiple of an assembled root plus a root is a root exactly when its coordinates are
tabulated. -/
theorem nsmul_add_mem_range_root_B_two_iff (ht : (B 2).Valid) (a b : Fin 8) (m : ℕ) :
    m • ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex a) +
        ((B 2).simplyConnectedRootDatum ht).root (b2RootIndex b) ∈
          Set.range ((B 2).simplyConnectedRootDatum ht).root ↔
      m • b2Root a + b2Root b ∈ Set.range b2Root := by
  simpa only [one_smul] using nsmul_add_nsmul_mem_range_root_B_two_iff ht a b m 1

end TauCeti.DynkinType
