/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Order.MaximalDisjoint

/-!
# Splitting independent sums over left Noetherian rings

Suppose every submodule maximal disjoint from a summand is a complement of that summand.
This condition passes to arbitrary independent sums in a fixed module over a left Noetherian
ring. The finite generation used in the proof concerns submodules of cyclic modules only.
-/

public section

open Submodule

/-- If every maximal disjoint submodule gives a complement for each member of an independent
family, the same holds for the whole sum over a left Noetherian ring. -/
theorem iSupIndep.isCompl_iSup_of_maximal_disjoint {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [IsNoetherianRing R] {U : ι → Submodule R M} (hind : iSupIndep U)
    (hs : ∀ i, ∀ K : Submodule R M, Maximal (Disjoint (U i)) K → IsCompl (U i) K)
    {K : Submodule R M} (hK : Maximal (Disjoint (⨆ i, U i)) K) :
    IsCompl (⨆ i, U i) K := by
  refine ⟨hK.prop, codisjoint_iff.mpr (eq_top_iff'.mpr fun x ↦ ?_)⟩
  rw [← span_singleton_le_iff_mem]
  refine hind.le_sup_of_maximal_disjoint ?_ hK
    ((fg_iff_compact _).mp ((fg_span_singleton x).of_le inf_le_left))
  intro i L hL
  obtain ⟨C, hLC, hC⟩ := hL.exists_le_maximal_disjoint
  exact ⟨C, hLC, hs i C hC⟩
