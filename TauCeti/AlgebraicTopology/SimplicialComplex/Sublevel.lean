/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

/-!
# Sublevel complexes

A function on the faces of a precomplex that is monotone under inclusion defines a filtration
by sublevel complexes (Dey–Wang, *Computational Topology for Data Analysis*, 2022, Def. 3.1,
p. 64). A one-sided bound on two functions gives an inclusion after shifting the threshold.
-/

public section

namespace PreAbstractSimplicialComplex

variable {α : Type*} [Preorder α]

/-- A function on the faces of `K` is monotone if its value on a face is at most its value on every
coface in `K` (Dey–Wang, Def 3.1, p. 64, simplex-wise monotone functions). -/
abbrev IsMonotoneOn {ι : Type*} (K : PreAbstractSimplicialComplex ι) (f : Finset ι → α) : Prop :=
  MonotoneOn f K.faces

/-- The sublevel complex `{σ ∈ K | f σ ≤ t}` of a monotone function `f` on the faces of `K`. -/
def sublevelComplex {ι : Type*} (K : PreAbstractSimplicialComplex ι) (f : Finset ι → α)
    (hf : IsMonotoneOn K f) (t : α) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ ∈ K ∧ f σ ≤ t}
  isRelLowerSet_faces := fun _ hσ ↦
    ⟨K.isRelLowerSet_faces.prop_of_mem hσ.1, fun _ hτσ hτ ↦
      have hmem := K.isRelLowerSet_faces.mem_of_le hσ.1 hτσ hτ
      ⟨hmem, (hf hmem hσ.1 hτσ).trans hσ.2⟩⟩

/-- The faces of a sublevel complex are the faces below the threshold. -/
theorem sublevelComplex_faces {ι : Type*} (K : PreAbstractSimplicialComplex ι) (f : Finset ι → α)
    (hf : IsMonotoneOn K f) (t : α) :
    (K.sublevelComplex f hf t).faces = {σ | σ ∈ K ∧ f σ ≤ t} := (rfl)

@[simp]
theorem mem_sublevelComplex {ι : Type*} {K : PreAbstractSimplicialComplex ι} {f : Finset ι → α}
    {hf : IsMonotoneOn K f} {t : α} {σ : Finset ι} :
    σ ∈ sublevelComplex K f hf t ↔ σ ∈ K ∧ f σ ≤ t :=
  Iff.rfl

/-- A sublevel complex of `K` is a subcomplex of `K`. -/
theorem sublevelComplex_le {ι : Type*} (K : PreAbstractSimplicialComplex ι) (f : Finset ι → α)
    (hf : IsMonotoneOn K f) (t : α) : sublevelComplex K f hf t ≤ K :=
  fun _ h ↦ h.1

theorem sublevelComplex_mono {ι : Type*} {K : PreAbstractSimplicialComplex ι} {f : Finset ι → α}
    (hf : IsMonotoneOn K f) : Monotone (sublevelComplex K f hf) :=
  fun _ _ h _ hσ ↦ ⟨hσ.1, hσ.2.trans h⟩

/-- If `g σ ≤ f σ + δ` on the faces of `K`, the sublevel complex of `f` at `t` is contained in
that of `g` at `t + δ`. -/
theorem sublevelComplex_le_sublevelComplex_add {ι : Type*} [Add α] [AddRightMono α]
    {K : PreAbstractSimplicialComplex ι} {f g : Finset ι → α}
    (hf : IsMonotoneOn K f) (hg : IsMonotoneOn K g) {δ : α}
    (h : ∀ σ ∈ K, g σ ≤ f σ + δ) (t : α) :
    sublevelComplex K f hf t ≤ sublevelComplex K g hg (t + δ) := fun σ ⟨hσ, ht⟩ ↦
  ⟨hσ, (h σ hσ).trans (add_le_add_left ht δ)⟩

end PreAbstractSimplicialComplex
