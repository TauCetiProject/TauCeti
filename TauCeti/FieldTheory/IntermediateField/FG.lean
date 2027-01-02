/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Finitely generated subextensions form a directed order

The intermediate fields of `K / k` that are finitely generated over `k` are closed under
binary suprema (`IntermediateField.fg_sup`), so they form a directed order under inclusion
(`TauCeti.IntermediateField.isDirectedOrder_fg`). It is nonempty, since it contains `⊥`
(`TauCeti.IntermediateField.nonempty_fg`), and its supremum is `K`
(`TauCeti.IntermediateField.iSup_fg_eq_top`). This is the index set of the directed union
expressing `K` (or a base change along `K / k`) through its finitely generated subextensions.
-/

public section

namespace TauCeti.IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The finitely generated subextensions of `K / k` form a directed order. -/
instance isDirectedOrder_fg : IsDirectedOrder {L : IntermediateField k K // L.FG} :=
  ⟨fun L M ↦ ⟨⟨L.val ⊔ M.val, IntermediateField.fg_sup L.property M.property⟩,
    le_sup_left (a := L.val), le_sup_right (a := L.val)⟩⟩

/-- There is a finitely generated subextension of `K / k`, namely `⊥`. -/
instance nonempty_fg : Nonempty {L : IntermediateField k K // L.FG} :=
  ⟨⟨⊥, IntermediateField.fg_bot⟩⟩

/-- The finitely generated subextensions of `K / k` exhaust `K`: every `x` lies in `k⟮x⟯`. -/
theorem iSup_fg_eq_top : ⨆ L : {L : IntermediateField k K // L.FG}, L.val = ⊤ :=
  eq_top_iff.mpr fun x _ ↦
    le_iSup (fun L : {L : IntermediateField k K // L.FG} ↦ L.val)
      ⟨_, IntermediateField.fg_adjoin_of_finite (Set.finite_singleton x)⟩
      (IntermediateField.mem_adjoin_simple_self k x)

end TauCeti.IntermediateField
