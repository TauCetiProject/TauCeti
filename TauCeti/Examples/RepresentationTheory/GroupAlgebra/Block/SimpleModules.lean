/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.PrincipalBlock
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.SimpleModules
public import TauCeti.RepresentationTheory.Symmetric.Standard
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
import Mathlib.Algebra.Field.ZMod
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Symmetric.Modular.Three.CharTwo
import TauCeti.RepresentationTheory.Symmetric.Modular.Three.Irreducible

/-!
# Regression examples: the simple modules of the blocks of `S₃`

With `TauCeti.blockSimpleClasses`:

* at `p = 2`, the block `1 + ρ + ρ²` of `𝔽₂[S₃]` has the trivial module as its only simple module,
  and the block `ρ + ρ²` has the two-dimensional standard module as its only simple module;
* at `p = 3`, the single block `1` of `𝔽₃[S₃]` has exactly two simple modules, the trivial and the
  sign module, so the simple modules are not in bijection with the blocks.
-/

public section

open CategoryTheory
open TauCeti.GroupAlgebraBlockExamples TauCeti.PrincipalBlockExamples

namespace TauCeti.BlockSimpleModulesExamples

/-- An irreducible representation as a simple object of `FDRep`. -/
theorem simple_of {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ρ : Representation k G V} (hρ : ρ.IsIrreducible) :
    Simple (FDRep.of ρ) :=
  (FDRep.simple_iff_isIrreducible _).mpr ((FDRep.of_ρ' ρ).symm ▸ hρ)

/-- The class of the trivial representation of `S₃` over `𝔽_p`. -/
noncomputable def trivialClass (p : ℕ) [Fact p.Prime] : SimpleFDRepClasses (ZMod p) S₃ :=
  have := simple_of (ρ := Representation.trivial (ZMod p) S₃ (ZMod p)) inferInstance
  .mk (FDRep.of (Representation.trivial (ZMod p) S₃ (ZMod p)))

/-- The class of a simple representation is the class of the trivial representation exactly when
the two representations are equivalent. -/
theorem mk_eq_trivialClass_iff {p : ℕ} [Fact p.Prime] (X : FDRep (ZMod p) S₃) [Simple X] :
    SimpleFDRepClasses.mk X = trivialClass p ↔
      Nonempty (Representation.Equiv X.ρ (Representation.trivial (ZMod p) S₃ (ZMod p))) := by
  rw [trivialClass, SimpleFDRepClasses.mk_eq_mk_iff, nonempty_fdRepIso_iff, FDRep.of_ρ']

/-! ### `p = 2` -/

/-- The standard representation of `S₃` over `𝔽₂` is irreducible. -/
theorem isIrreducible_standard : (standardRepresentation (ZMod 2) (Fin 3)).IsIrreducible :=
  isIrreducible_standardRepresentation_fin_three (show (3 : ZMod 2) ≠ 0 by decide)

/-- The class of the standard representation of `S₃` over `𝔽₂`. -/
noncomputable def standardClass : SimpleFDRepClasses (ZMod 2) S₃ :=
  have := simple_of isIrreducible_standard
  .mk (FDRep.of (standardRepresentation (ZMod 2) (Fin 3)))

/-- The simple modules of `S₃` over `𝔽₂` are the trivial and the standard module. -/
theorem eq_trivialClass_or_eq_standardClass (c : SimpleFDRepClasses (ZMod 2) S₃) :
    c = trivialClass 2 ∨ c = standardClass := by
  induction c using SimpleFDRepClasses.ind with
  | h X hX =>
    rw [mk_eq_trivialClass_iff, standardClass, SimpleFDRepClasses.mk_eq_mk_iff,
      nonempty_fdRepIso_iff, FDRep.of_ρ']
    exact (FDRep.isIrreducible_of_simple X).nonempty_equiv_trivial_or_standard_perm_fin_three

/-- The trivial module belongs to the block `1 + ρ + ρ²` of `𝔽₂[S₃]`, its principal block. -/
theorem trivialClass_mem_blockOneS₃ :
    trivialClass 2 ∈ blockSimpleClasses (ZMod 2) (blockOneS₃ : MonoidAlgebra (ZMod 2) S₃) := by
  have := simple_of (ρ := Representation.trivial (ZMod 2) S₃ (ZMod 2)) inferInstance
  rw [blockOneS₃_eq_principalBlockIdempotent]
  exact mem_blockSimpleClasses_principalBlockIdempotent _ (.refl _)

/-- The only simple module of the block `ρ + ρ²` of `𝔽₂[S₃]` is the standard module. -/
theorem blockSimpleClasses_blockTwoS₃ :
    blockSimpleClasses (ZMod 2) (blockTwoS₃ : MonoidAlgebra (ZMod 2) S₃) = {standardClass} := by
  have hne : blockOneS₃ ≠ blockTwoS₃ := fun h ↦
    blockTwoS₃_ne_principalBlockIdempotent (h ▸ blockOneS₃_eq_principalBlockIdempotent)
  have hd := isBlockIdempotent_blockOneS₃.disjoint_blockSimpleClasses
    isBlockIdempotent_blockTwoS₃ hne
  refine Set.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨blockSimpleClasses_nonempty isBlockIdempotent_blockTwoS₃.isIdempotentElem
      isBlockIdempotent_blockTwoS₃.ne_zero, fun c hc ↦ ?_⟩
  refine (eq_trivialClass_or_eq_standardClass c).resolve_left fun h ↦ ?_
  exact Set.disjoint_left.mp hd trivialClass_mem_blockOneS₃ (h ▸ hc)

/-- The only simple module of the block `1 + ρ + ρ²` of `𝔽₂[S₃]` is the trivial module. -/
theorem blockSimpleClasses_blockOneS₃ :
    blockSimpleClasses (ZMod 2) (blockOneS₃ : MonoidAlgebra (ZMod 2) S₃) = {trivialClass 2} := by
  have hne : blockOneS₃ ≠ blockTwoS₃ := fun h ↦
    blockTwoS₃_ne_principalBlockIdempotent (h ▸ blockOneS₃_eq_principalBlockIdempotent)
  have hd := isBlockIdempotent_blockOneS₃.disjoint_blockSimpleClasses
    isBlockIdempotent_blockTwoS₃ hne
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨trivialClass_mem_blockOneS₃, fun c hc ↦ ?_⟩
  refine (eq_trivialClass_or_eq_standardClass c).resolve_right fun h ↦ ?_
  exact Set.disjoint_left.mp hd hc (by rw [blockSimpleClasses_blockTwoS₃, h]; rfl)

/-! ### `p = 3` -/

/-- The class of the sign representation of `S₃` over `𝔽₃`. -/
noncomputable def signClass : SimpleFDRepClasses (ZMod 3) S₃ :=
  have := simple_of
    (ρ := Representation.ofLinearCharacter (signLinearCharacter (ZMod 3) (Fin 3))) inferInstance
  .mk (FDRep.of (Representation.ofLinearCharacter (signLinearCharacter (ZMod 3) (Fin 3))))

/-- The trivial and the sign module of `S₃` over `𝔽₃` are not isomorphic. -/
theorem trivialClass_ne_signClass : trivialClass 3 ≠ signClass := by
  have : NeZero (2 : ZMod 3) := ⟨by decide⟩
  rw [trivialClass, signClass, Ne, SimpleFDRepClasses.mk_eq_mk_iff, nonempty_fdRepIso_iff,
    FDRep.of_ρ', FDRep.of_ρ']
  exact not_nonempty_equiv_trivial_sign (ZMod 3) (Fin 3)

/-- **The single block of `𝔽₃[S₃]` has exactly two simple modules**, the trivial and the sign
module. -/
theorem blockSimpleClasses_of_isBlockIdempotent_zmod_three
    {b : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) S₃)} (hb : IsBlockIdempotent b) :
    blockSimpleClasses (ZMod 3) (b : MonoidAlgebra (ZMod 3) S₃) = {trivialClass 3, signClass} := by
  obtain rfl := (isBlockIdempotent_iff_eq_one_zmod_three_s₃ b).mp hb
  rw [OneMemClass.coe_one, blockSimpleClasses_one]
  refine (Set.eq_univ_of_forall fun c ↦ ?_).symm
  induction c using SimpleFDRepClasses.ind with
  | h X hX =>
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, mk_eq_trivialClass_iff, signClass,
      SimpleFDRepClasses.mk_eq_mk_iff, nonempty_fdRepIso_iff, FDRep.of_ρ']
    exact (FDRep.isIrreducible_of_simple X).nonempty_equiv_trivial_or_sign_perm_fin_three

end TauCeti.BlockSimpleModulesExamples
