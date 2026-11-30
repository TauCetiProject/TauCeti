/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Isomorphisms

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

The first splitting alone lifts any linear map `ι : V → N` through a linear map `f : M → N` whose
kernel has a complement, such as any linear map out of a semisimple module, on the subspace of the
vectors that `ι` sends into the range of `f` (`LinearMap.exists_comp_eq_comp_subtype_comap_range`).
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

/-- A linear map `ι : V → N` lifts through a linear map `f : M → N` whose kernel has a complement,
on the subspace `(range f).comap ι` of the vectors that `ι` sends into the range of `f`. Every
submodule of a semisimple module has a complement (`exists_isCompl`), so this applies to every
linear map out of a semisimple module, in particular out of a vector space over a division ring.

A complement `C` of `ker f` maps isomorphically onto `range f` through `M ⧸ ker f`
(`Submodule.quotientEquivOfIsCompl` and `LinearMap.quotKerEquivRange`), as in the proof of
Mathlib's `IsSemisimpleModule.lifting_property`; the lift is the inverse of this isomorphism after
`ι.submoduleComap (range f)`, the corestriction of `ι` to `range f` on that subspace. -/
theorem LinearMap.exists_comp_eq_comp_subtype_comap_range {R M N V : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid V] [Module R V]
    (f : M →ₗ[R] N) (hf : IsComplemented (ker f)) (ι : V →ₗ[R] N) :
    ∃ A : (range f).comap ι →ₗ[R] M, f ∘ₗ A = ι ∘ₗ ((range f).comap ι).subtype := by
  -- A module over a ring is an additive group, as `quotKerEquivRange` needs for its target; the
  -- negation `(-1 : R) • x` extends the given additive monoid structure.
  let := Module.addCommMonoidToAddCommGroup R (M := N)
  obtain ⟨C, hC⟩ := hf
  -- `C ≃ M ⧸ ker f ≃ range f`, and this isomorphism is `f` on `C`.
  let e : C ≃ₗ[R] range f :=
    (Submodule.quotientEquivOfIsCompl _ C hC).symm ≪≫ₗ f.quotKerEquivRange
  have he (c : C) : (e c : N) = f c := by
    simp only [e, LinearEquiv.trans_apply, Submodule.quotientEquivOfIsCompl_symm_apply,
      quotKerEquivRange_apply_mk]
  -- The lift is `e⁻¹` after the corestriction `ι.submoduleComap (range f)` of `ι` to `range f`.
  refine ⟨C.subtype ∘ₗ e.symm.toLinearMap ∘ₗ ι.submoduleComap (range f), ext fun φ ↦ ?_⟩
  simp only [comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, ← he, e.apply_symm_apply,
    submoduleComap_apply_coe]
