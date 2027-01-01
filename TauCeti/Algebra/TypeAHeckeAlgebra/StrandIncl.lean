/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.ReducedWord
public import TauCeti.GroupTheory.Perm.Parabolic

/-!
# Strand inclusion on the permutation basis

Appending a fixed point preserves reduced words after reindexing the generators. This
identifies the image of each basis element under the inclusion adding a last strand.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open Equiv.Perm

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

/-- Adding the last strand extends the permutation indexing a basis element by a fixed point. -/
@[simp]
theorem strandIncl_Tw (w : Equiv.Perm (Fin n)) :
    strandIncl R q n (Tw q (permCoxeterSystem n) w) =
      Tw q (permCoxeterSystem (n + 1)) (finSumPerm w 1) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  have hnil : (permCoxeterSystem 1).IsReduced [] := by simp [CoxeterSystem.IsReduced]
  have hw := permCoxeterSystem_wordProd_append_map (k := n) (l := 1) ω []
  simp only [CoxeterSystem.wordProd_nil] at hw
  rw [← hw, Tw_wordProd _ (hω.append_map_finSumPerm hnil), Tw_wordProd _ hω, map_list_prod]
  simp [List.map_map, Function.comp_def, strandIncl_T, Fin.castLE]

end TauCeti.TypeAHeckeAlgebra
