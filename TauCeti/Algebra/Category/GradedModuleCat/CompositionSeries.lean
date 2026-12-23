/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.CategoryTheory.Abelian.Subobject.JordanHolder

/-!
# Graded composition series of graded modules

The graded submodules of a graded module `M` are its subobjects in the abelian category of graded
modules. They form a modular lattice, so a graded composition series of `M` is a Mathlib
`CompositionSeries (Subobject M)`: a finite chain of graded submodules, each maximal among the
graded submodules strictly contained in the next. As in any abelian category, `M` has one from `⊥`
to `⊤` as soon as its graded submodules satisfy both chain conditions, that is, as soon as `M` is a
Noetherian and Artinian object of the category of graded modules
(`CategoryTheory.exists_compositionSeries_of_isNoetherianObject_isArtinianObject`).

The chain conditions on all submodules of the underlying module imply those on graded submodules, so
that theorem applies to every graded module whose underlying module is Noetherian and Artinian.
This covers every graded module that is finite-dimensional over a base field, whatever the
algebra. The descending chain condition on graded submodules is strictly weaker than the one on all
submodules: for a field `k`, the regular module over `k[x, x⁻¹]` with `x` in degree one is simple as
a graded module, but its underlying module is not Artinian.

## Main results

* `TauCeti.GradedModuleCat.range_subobject_arrow_strictMono`: the underlying submodule of a graded
  submodule is a strictly monotone function of it.
* `TauCeti.GradedModuleCat.isNoetherianObject_of_isNoetherian` and
  `TauCeti.GradedModuleCat.isArtinianObject_of_isArtinian`: a graded module that is Noetherian
  (Artinian) as a module is a Noetherian (Artinian) object.
* `TauCeti.GradedModuleCat.isNoetherianObject_of_isNoetherian_base` and
  `TauCeti.GradedModuleCat.isArtinianObject_of_isArtinian_base`: the same for a graded module that
  is Noetherian (Artinian) over the base ring.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics
  1836, Springer (2004), Section 2.3, for graded modules and their graded submodules.
-/

public section

namespace TauCeti.GradedModuleCat

open CategoryTheory

universe uk uA v

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  (M : GradedModuleCat.{v} 𝒜)

/-- The underlying submodule of a graded submodule of `M` is a strictly monotone function of it. -/
theorem range_subobject_arrow_strictMono :
    StrictMono fun B : Subobject M ↦ LinearMap.range B.arrow.hom := by
  have hinj (B : Subobject M) : Function.Injective B.arrow.hom :=
    (mono_iff_injective B.arrow).1 inferInstance
  have hcomp {B B' : Subobject M} (h : B ≤ B') (x : (B : GradedModuleCat.{v} 𝒜)) :
      B'.arrow.hom ((Subobject.ofLE B B' h).hom x) = B.arrow.hom x := by
    rw [← LinearMap.comp_apply, ← hom_comp, Subobject.ofLE_arrow]
  refine fun B B' h ↦ lt_of_le_of_ne ?_
    fun (hB : LinearMap.range B.arrow.hom = LinearMap.range B'.arrow.hom) ↦ h.not_ge ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨(Subobject.ofLE B B' h.le).hom x, hcomp h.le x⟩
  · have hsurj : Function.Surjective (Subobject.ofLE B B' h.le).hom := fun y ↦ by
      obtain ⟨x, hx⟩ : B'.arrow.hom y ∈ LinearMap.range B.arrow.hom := hB ▸ ⟨y, rfl⟩
      exact ⟨x, hinj B' ((hcomp h.le x).trans hx)⟩
    have : IsIso (Subobject.ofLE B B' h.le) := (isIso_iff_bijective _).2
      ⟨(mono_iff_injective _).1 inferInstance, hsurj⟩
    exact Subobject.le_of_comm (inv (Subobject.ofLE B B' h.le)) (by simp)

/-- A graded module that is Noetherian as a module is a Noetherian object: its graded submodules
satisfy the ascending chain condition. -/
instance isNoetherianObject_of_isNoetherian [IsNoetherian A M] : IsNoetherianObject M :=
  ⟨(range_subobject_arrow_strictMono M).wellFoundedGT⟩

/-- A graded module that is Artinian as a module is an Artinian object: its graded submodules
satisfy the descending chain condition. -/
instance isArtinianObject_of_isArtinian [IsArtinian A M] : IsArtinianObject M :=
  ⟨(range_subobject_arrow_strictMono M).wellFoundedLT⟩

/-- A graded module that is Noetherian over the base ring is a Noetherian object. In particular a
graded module finite over a Noetherian base ring is one, whatever the algebra. -/
instance isNoetherianObject_of_isNoetherian_base [IsNoetherian k M] : IsNoetherianObject M :=
  have : IsNoetherian A M := isNoetherian_of_tower k inferInstance
  isNoetherianObject_of_isNoetherian M

/-- A graded module that is Artinian over the base ring is an Artinian object. In particular a
graded module finite over an Artinian base ring is one, whatever the algebra. -/
instance isArtinianObject_of_isArtinian_base [IsArtinian k M] : IsArtinianObject M :=
  have : IsArtinian A M := isArtinian_of_tower k inferInstance
  isArtinianObject_of_isArtinian M

end TauCeti.GradedModuleCat
