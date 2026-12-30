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

* `FirstOrder.Language.Structure.FG.exists_fg_forall_mem`: finitely many homomorphisms from a
  finitely generated structure have their ranges in a common finitely generated substructure.
-/

public section

namespace FirstOrder

namespace Language

/-- **Finitely many homomorphisms from a finitely generated structure** to `N` have their ranges in
a common finitely generated substructure of `N`. -/
theorem Structure.FG.exists_fg_forall_mem {L : Language} {M N ι : Type*} [L.Structure M]
    [L.Structure N] (hM : Structure.FG L M) (s : Finset ι) (f : ι → M →[L] N) :
    ∃ S : L.Substructure N, S.FG ∧ ∀ i ∈ s, ∀ x, f i x ∈ S :=
  ⟨s.sup fun i => (f i).range,
    Finset.sup_induction Substructure.fg_bot (fun _ h _ h' => h.sup h') fun i _ => hM.range (f i),
    fun i hi x => Finset.le_sup (f := fun i => (f i).range) hi ((f i).mem_range_self x)⟩

end Language

end FirstOrder
