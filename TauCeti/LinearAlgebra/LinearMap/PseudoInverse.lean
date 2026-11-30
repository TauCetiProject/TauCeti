/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Pseudo-inverses of linear maps of semisimple modules

A **pseudo-inverse** of a linear map `f` is a linear map `g` in the opposite direction with
`f ∘ g ∘ f = f`. Every linear map between semisimple modules has one, in particular every linear
map of vector spaces over a division ring: the corestriction of `f` to its range splits because
`ker f` has a complement, and a section of it extends to the whole target because the range of
`f` has a complement.

A pseudo-inverse concretely splits the exact sequence from `ker f` through the range of `f`:
`1 - g ∘ f` takes values in `ker f` and fixes it. Additive functors preserve split exact
sequences; in particular, extension of scalars carries this splitting along.

The same splitting lifts any linear map `ι : V → N` through a linear map `f : M → N` out of a
semisimple module on the subspace of the vectors that `ι` sends into the range of `f`
(`LinearMap.exists_comp_eq_comp_subtype_comap_range`).
-/

public section

/-- **Every linear map of semisimple modules has a pseudo-inverse**: a linear map `g` in the
opposite direction with `f ∘ g ∘ f = f`. This applies in particular to linear maps of vector
spaces over a division ring. -/
theorem LinearMap.exists_comp_comp_eq_self {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [IsSemisimpleModule R M] [IsSemisimpleModule R N]
    (f : M →ₗ[R] N) : ∃ g : N →ₗ[R] M, f ∘ₗ g ∘ₗ f = f := by
  obtain ⟨s, hs⟩ :=
    IsSemisimpleModule.lifting_property f.rangeRestrict f.surjective_rangeRestrict .id
  obtain ⟨g, hg⟩ :=
    IsSemisimpleModule.extension_property f.range.subtype f.range.injective_subtype s
  refine ⟨g, LinearMap.ext fun x ↦ ?_⟩
  have hgx : g (f x) = s (f.rangeRestrict x) := by
    simpa using LinearMap.congr_fun hg (f.rangeRestrict x)
  simpa [hgx] using congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))

/-- A linear map `ι : V → N` lifts through a linear map `f : M → N` out of a semisimple module on
the subspace `(range f).comap ι` of the vectors that `ι` sends into the range of `f`. This applies
in particular to linear maps of vector spaces over a division ring.

This packages Mathlib's `IsSemisimpleModule.lifting_property`, applied to the surjection
`f.rangeRestrict : M → range f` and to the corestriction of `ι` to `range f` on that subspace. -/
theorem LinearMap.exists_comp_eq_comp_subtype_comap_range {R M N V : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [IsSemisimpleModule R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid V] [Module R V] (f : M →ₗ[R] N) (ι : V →ₗ[R] N) :
    ∃ A : (range f).comap ι →ₗ[R] M, f ∘ₗ A = ι ∘ₗ ((range f).comap ι).subtype := by
  -- A module over a ring is an additive group, as `lifting_property` needs for its target and
  -- source; the negation `(-1 : R) • x` extends the given additive monoid structure.
  let := Module.addCommMonoidToAddCommGroup R (M := N)
  let := Module.addCommMonoidToAddCommGroup R (M := V)
  let W := (range f).comap ι
  -- By definition of `W`, `ι` sends every vector of `W` into `range f`.
  have hW (φ : W) : (ι ∘ₗ W.subtype) φ ∈ range f := by
    simpa only [W, Submodule.mem_comap, comp_apply, Submodule.subtype_apply] using φ.property
  -- `ι` on `W`, corestricted to `range f`; projecting back to `N` recovers `ι` on `W`.
  let ιW : W →ₗ[R] range f := (ι ∘ₗ W.subtype).codRestrict _ hW
  have hιW : (range f).subtype ∘ₗ ιW = ι ∘ₗ W.subtype := subtype_comp_codRestrict _ _ _
  -- Lift `ιW` through the surjection `f.rangeRestrict`, which splits since `M` is semisimple.
  obtain ⟨A, hA⟩ : ∃ A : W →ₗ[R] M, f.rangeRestrict ∘ₗ A = ιW :=
    IsSemisimpleModule.lifting_property f.rangeRestrict f.surjective_rangeRestrict ιW
  refine ⟨A, ?_⟩
  calc f ∘ₗ A = (range f).subtype ∘ₗ (f.rangeRestrict ∘ₗ A) := by
        rw [← comp_assoc, f.subtype_comp_rangeRestrict]
    _ = (range f).subtype ∘ₗ ιW := by rw [hA]
    _ = ι ∘ₗ W.subtype := hιW
