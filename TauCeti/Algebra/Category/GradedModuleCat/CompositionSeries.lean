/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.CategoryTheory.Abelian.Subobject.Modular

/-!
# Graded composition series of graded modules of finite length

The graded submodules of a graded module `M` are its subobjects in the abelian category of graded
modules. They form a modular lattice, so a graded composition series of `M` is a Mathlib
`CompositionSeries (Subobject M)`: a finite chain of graded submodules, each maximal among the
graded submodules strictly contained in the next. This file shows that a graded module whose
underlying module is Noetherian and Artinian has a graded composition series from `⊥` to `⊤`. This
applies to every graded module that is finite-dimensional over a base field, whatever the algebra.

## Main results

* `TauCeti.GradedModuleCat.exists_compositionSeries_of_isNoetherian_isArtinian`: a graded module
  that is Noetherian and Artinian as a module has a graded composition series from `⊥` to `⊤`.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics
  1836, Springer (2004), Section 2.3, for graded modules and their graded submodules.
-/

public section

namespace TauCeti.GradedModuleCat

open CategoryTheory

universe uk uA v

/-- **A graded module of finite length has a graded composition series**: if the underlying module
of `M` is Noetherian and Artinian, there is a maximal chain of graded submodules of `M` from `⊥` to
`⊤`. -/
theorem exists_compositionSeries_of_isNoetherian_isArtinian {k : Type uk} [CommRing k]
    {A : Type uA} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A} (M : GradedModuleCat.{v} 𝒜)
    [IsNoetherian A M] [IsArtinian A M] :
    ∃ s : CompositionSeries (Subobject M), s.head = ⊥ ∧ s.last = ⊤ := by
  -- The underlying submodule of a graded submodule is a strictly monotone function of it, so the
  -- lattice of graded submodules satisfies both chain conditions.
  have hinj (B : Subobject M) : Function.Injective B.arrow.hom :=
    (mono_iff_injective B.arrow).1 inferInstance
  let f (B : Subobject M) : Submodule A M := LinearMap.range B.arrow.hom
  have hcomp {B B' : Subobject M} (h : B ≤ B') (x : (B : GradedModuleCat.{v} 𝒜)) :
      B'.arrow.hom ((Subobject.ofLE B B' h).hom x) = B.arrow.hom x := by
    rw [← LinearMap.comp_apply, ← hom_comp, Subobject.ofLE_arrow]
  have hf : StrictMono f := by
    refine fun B B' h ↦ lt_of_le_of_ne ?_ fun hB ↦ h.not_ge ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨(Subobject.ofLE B B' h.le).hom x, hcomp h.le x⟩
    · have hsurj : Function.Surjective (Subobject.ofLE B B' h.le).hom := fun y ↦ by
        obtain ⟨x, hx⟩ : B'.arrow.hom y ∈ f B := hB ▸ ⟨y, rfl⟩
        exact ⟨x, hinj B' ((hcomp h.le x).trans hx)⟩
      have : IsIso (Subobject.ofLE B B' h.le) := (isIso_iff_bijective _).2
        ⟨(mono_iff_injective _).1 inferInstance, hsurj⟩
      exact Subobject.le_of_comm (inv (Subobject.ofLE B B' h.le)) (by simp)
  have := hf.wellFoundedLT
  have := hf.wellFoundedGT
  obtain ⟨a, h0, n, hn, h⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT (Subobject M)
  exact ⟨⟨n, fun i ↦ a i, fun i ↦ h i i.isLt⟩, h0.eq_bot, hn.eq_top⟩

end TauCeti.GradedModuleCat
