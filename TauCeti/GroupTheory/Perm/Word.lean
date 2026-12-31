/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Sym.Content
public import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.Algebra.Group.Action.End

/-!
# Place permutations of words

Open the scope `TauCeti.TensorWord` to let a permutation act on a word by precomposing
with its inverse. The scope keeps this action separate from pointwise actions on functions.
The stabilizer permutes the positions of each letter, and two words of length `n` lie in
one orbit exactly when they have the same letter counts.
-/

public section

namespace TauCeti.TensorWord

/-- Place permutations act on words by inverse precomposition. -/
scoped instance mulAction (ι κ : Type*) : MulAction (Equiv.Perm ι) (ι → κ) :=
  arrowAction

/-- A place permutation reindexes a word by the inverse permutation. -/
theorem smul_eq_comp {ι κ : Type*} (σ : Equiv.Perm ι) (I : ι → κ) :
    σ • I = I ∘ ⇑σ⁻¹ := by
  simpa only [Equiv.Perm.smul_def] using arrowAction_smul_eq_comp σ I

/-- The letter at a given place of a permuted word. -/
@[simp]
theorem smul_apply {ι κ : Type*} (σ : Equiv.Perm ι) (I : ι → κ) (t : ι) :
    (σ • I) t = I (σ.symm t) := by
  rw [smul_eq_comp, Equiv.Perm.inv_def, Function.comp_apply]

/-- The stabilizer permutes the positions of each letter independently. -/
theorem stabilizer_eq_fiberSubgroup {α ι : Type*} (I : α → ι) :
    MulAction.stabilizer (Equiv.Perm α) I = fiberSubgroup I := by
  ext σ
  rw [MulAction.mem_stabilizer_iff, smul_eq_comp, Equiv.Perm.inv_def,
    comp_symm_eq_self_iff_mem_fiberSubgroup]

/-- Two words have equal content exactly when one is a place permutation of the other. -/
theorem content_eq_iff_mem_orbit {ι : Type*} {n : ℕ} {I J : Fin n → ι} :
    Sym.content I = Sym.content J ↔ J ∈ MulAction.orbit (Equiv.Perm (Fin n)) I := by
  rw [Sym.content_eq_content_iff, MulAction.mem_orbit_iff]
  refine exists_congr fun σ ↦ ?_
  rw [smul_eq_iff_eq_inv_smul]
  simp only [funext_iff, smul_apply, Equiv.Perm.inv_def, Equiv.symm_symm, Function.comp_apply]

end TauCeti.TensorWord
