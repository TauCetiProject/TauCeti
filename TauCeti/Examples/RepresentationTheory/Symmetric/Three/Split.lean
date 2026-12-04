/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.RepresentationTheory.Symmetric.Modular.Three.CharTwo
public import TauCeti.RepresentationTheory.Symmetric.Three.Endomorphism
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Examples: every field of characteristic `2` splits `S₃`

A Check for ModularCharactersAndBlocks §2.3. At `p = 2` the `p'`-exponent of `S₃` is `e' = 3`, but
`𝔽₂`, which contains no primitive cube root of unity, already splits `S₃`: its simple modules are
the trivial line and the two-dimensional standard representation
(`Representation.IsIrreducible.nonempty_equiv_trivial_or_standard_perm_fin_three`), and both have
only scalar endomorphisms (`TauCeti.finrank_intertwiningMap_standardRepresentation_fin_three` for
the standard one). So the root-of-unity hypothesis of the residue-field splitting theorem is
sufficient, not necessary.

* `TauCeti.Examples.SymmetricThreeSplit.scalarSchur_perm_fin_three`: over every field of
  characteristic `2`, every simple finite-dimensional representation of `S₃` has a
  one-dimensional endomorphism space.
-/

public section

open CategoryTheory Representation

namespace TauCeti.Examples.SymmetricThreeSplit

variable {k : Type} [Field k]

/-- The trivial line has a one-dimensional space of endomorphisms: every linear map of `k`
intertwines the trivial representation. -/
theorem finrank_intertwiningMap_trivial_self {G : Type} [Monoid G] :
    Module.finrank k (IntertwiningMap (trivial k G k) (trivial k G k)) = 1 := by
  let e : IntertwiningMap (trivial k G k) (trivial k G k) ≃ₗ[k] (k →ₗ[k] k) :=
    { toFun f := f.toLinearMap
      invFun l := ⟨l, fun g ↦ by ext; simp⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [e.finrank_eq, Module.finrank_linearMap, Module.finrank_self, one_mul]

/-- **Every field of characteristic `2` splits `S₃`**: every simple finite-dimensional
representation of `S₃` over it has a one-dimensional endomorphism space, although the field need
not contain a primitive cube root of unity (for instance `𝔽₂`). -/
theorem scalarSchur_perm_fin_three [CharP k 2] (V : FDRep k (Equiv.Perm (Fin 3))) [Simple V] :
    Module.finrank k (V ⟶ V) = 1 := by
  have hirr : Representation.IsIrreducible V.ρ := (FDRep.simple_iff_isIrreducible V).1 inferInstance
  rw [FDRep.finrank_end_eq_finrank_moduleEnd,
    ← (IntertwiningMap.equivAlgEnd V.ρ).toLinearEquiv.finrank_eq]
  rcases hirr.nonempty_equiv_trivial_or_standard_perm_fin_three with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · rw [(Equiv.intertwiningMapCongr e e).finrank_eq, finrank_intertwiningMap_trivial_self]
  · rw [(Equiv.intertwiningMapCongr e e).finrank_eq,
      finrank_intertwiningMap_standardRepresentation_fin_three]

end TauCeti.Examples.SymmetricThreeSplit
