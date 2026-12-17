/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Spanning families of eigenvectors

An eigenbasis gives a spanning family of eigenspaces.
-/

public section

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The eigenspaces indexed by an eigenbasis span the whole module. -/
theorem iSup_eigenspace_eq_top_of_basis {κ : Type*} {f : End K V}
    (b : Basis κ K V)
    {d : κ → K} (hb : ∀ i, f (b i) = d i • b i) :
    (⨆ i, f.eigenspace (d i)) = ⊤ := by
  rw [← top_le_iff, ← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact (le_iSup (fun i ↦ f.eigenspace (d i)) i) (End.mem_eigenspace_iff.mpr (hb i))

end Module.End
