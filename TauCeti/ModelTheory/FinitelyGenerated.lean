/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.FinitelyGenerated

/-!
# Finitely generated structures

Additions to Mathlib's `Mathlib.ModelTheory.FinitelyGenerated`.

## Main results

* `FirstOrder.Language.Structure.FG.exists_fg_forall_mem`: finitely many embeddings of a finitely
  generated structure have their ranges in a common finitely generated substructure.
-/

public section

namespace FirstOrder

namespace Language

/-- **Finitely many embeddings of a finitely generated structure** into `N` have their ranges in a
common finitely generated substructure of `N`. -/
theorem Structure.FG.exists_fg_forall_mem {L : Language} {M N : Type*} [L.Structure M]
    [L.Structure N] (hM : Structure.FG L M) (s : Finset (M ↪[L] N)) :
    ∃ S : L.Substructure N, S.FG ∧ ∀ f ∈ s, ∀ x, f x ∈ S :=
  ⟨s.sup fun f => f.toHom.range,
    Finset.sup_induction Substructure.fg_bot (fun _ h _ h' => h.sup h') fun f _ => hM.range f.toHom,
    fun f hf x => Finset.le_sup (f := fun f : M ↪[L] N => f.toHom.range) hf
      (f.toHom.mem_range_self x)⟩

end Language

end FirstOrder
