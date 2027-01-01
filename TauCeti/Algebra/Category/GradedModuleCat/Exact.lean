/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Basic

/-!
# Exactness on homogeneous components

A homogeneous element in the image of a graded morphism has a preimage of the same degree.
Since the kernel and the image are homogeneous, it suffices to check exactness in each degree.

Adapted from the unpublished `KoszulHomogeneousExact.lean` by The Tau Ceti contributors.
-/

public section

namespace TauCeti.GradedModuleCat

open CategoryTheory

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} {M N P : GradedModuleCat.{w} 𝒜}

/-- A homogeneous vector in the image has a preimage of the same degree. -/
theorem mem_range_iff_exists_mem_piece (f : M ⟶ N) (p : ℤ) {y : N} (hy : y ∈ N.grading.piece p) :
    y ∈ Set.range f.hom ↔ ∃ x ∈ M.grading.piece p, f.hom x = y := by
  constructor
  · intro h
    have hm : y ∈ (M.grading.piece p).map (f.hom.restrictScalars k) := by
      rw [(f.isHomogeneous.restrictScalars k).map_piece_eq_inf_range_of_degree_zero p]
      exact ⟨hy, h⟩
    exact Submodule.mem_map.mp hm
  · rintro ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩

/-- Two graded morphisms are exact precisely when each homogeneous vector killed by the
second morphism comes from the same degree under the first, and conversely. -/
theorem exact_iff_forall_mem_piece (f : M ⟶ N) (g : N ⟶ P) :
    Function.Exact f.hom g.hom ↔
      ∀ p, ∀ y ∈ N.grading.piece p, (g.hom y = 0 ↔ ∃ x ∈ M.grading.piece p, f.hom x = y) := by
  constructor
  · intro h p y hy
    exact (h y).trans (mem_range_iff_exists_mem_piece f p hy)
  · intro h
    apply LinearMap.exact_iff.mpr
    apply _root_.DirectSum.AddSubmonoidClass.IsHomogeneous.ext
      g.isHomogeneous.isHomogeneous_ker f.isHomogeneous.isHomogeneous_range
    intro p y hy
    exact (h p y hy).trans (mem_range_iff_exists_mem_piece f p hy).symm

end TauCeti.GradedModuleCat
