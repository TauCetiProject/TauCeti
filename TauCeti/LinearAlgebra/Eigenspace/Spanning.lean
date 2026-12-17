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

A spanning family of subspaces contained in eigenspaces detects every eigenvalue.
A basis of eigenvectors gives such a family.
-/

public section

namespace Module.End

variable {K V τ : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The eigenspaces indexed by an eigenbasis span the whole module. -/
theorem iSup_eigenspace_eq_top_of_basis {κ : Type*} {f : End K V}
    (b : Basis κ K V)
    {d : κ → K} (hb : ∀ i, f (b i) = d i • b i) :
    (⨆ i, f.eigenspace (d i)) = ⊤ := by
  rw [← top_le_iff, ← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact (le_iSup (fun i ↦ f.eigenspace (d i)) i) (End.mem_eigenspace_iff.mpr (hb i))

/-- For a spanning family of subspaces in eigenspaces, every eigenvalue
occurs on at least one nonzero member of the family. -/
theorem exists_ne_bot_and_eq_of_iSup_eq_top
    {W : τ → Submodule K V} {f : End K V} {d : τ → K}
    (hs : (⨆ i, W i) = ⊤) (hd : ∀ i, W i ≤ f.eigenspace (d i))
    {v : V} {r : K} (hv : v ≠ 0) (he : f v = r • v) :
    ∃ i, W i ≠ ⊥ ∧ d i = r := by
  by_contra! h
  have hle : ⊤ ≤ ⨆ j, ⨆ _ : j ≠ r, f.eigenspace j := by
    rw [← hs]
    refine iSup_le fun i ↦ ?_
    by_cases hi : W i = ⊥
    · rw [hi]
      exact bot_le
    exact (hd i).trans (le_iSup₂_of_le (d i) (h i hi) le_rfl)
  exact hv (Submodule.disjoint_def.mp (f.eigenspaces_iSupIndep r) v
    (End.mem_eigenspace_iff.mpr he) (hle Submodule.mem_top))

/-- An operator commuting with a family preserves each common eigenspace. -/
theorem mapsTo_iInf_eigenspace_of_comm {f : τ → End K V} {g : End K V}
    (hc : ∀ i, Commute (f i) g) (χ : τ → K) :
    Set.MapsTo g (⨅ i, (f i).eigenspace (χ i) : Submodule K V)
      (⨅ i, (f i).eigenspace (χ i) : Submodule K V) := by
  intro v hv
  exact (Submodule.mem_iInf _).mpr fun i ↦
    mapsTo_genEigenspace_of_comm (hc i) (χ i) 1 ((Submodule.mem_iInf _).mp hv i)

end Module.End
