/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Category.Basic

/-!
# Unitary splittings in the categories of Hilbert spaces

A self-adjoint idempotent `p` of a Hilbert space `X` over `ℝ` or `ℂ` is the orthogonal projection
onto its range, which is closed. The inclusion `v` of the range is an isometry whose adjoint is the
corestriction of `p`, so `v† v = 1` and `v v† = p`. Hence Hilbert spaces, and likewise
finite-dimensional Hilbert spaces, have unitary splittings.

## Main declarations

* `TauCeti.HilbertCat.instHasUnitarySplittings`: self-adjoint idempotents of Hilbert spaces have
  unitary splittings.
* `TauCeti.FDHilbertCat.instHasUnitarySplittings`: the same for finite-dimensional Hilbert spaces.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Hilbert spaces have unitary splittings: a self-adjoint idempotent is split by the inclusion of
its range. -/
instance HilbertCat.instHasUnitarySplittings : HasUnitarySplittings (HilbertCat.{u, v} 𝕜) where
  exists_isometry X p hp hpp := by
    -- `HilbertCat` takes its morphisms, composition and dagger from continuous linear maps, so the
    -- statements about `p` are statements about the operator `q`.
    let q : X →L[𝕜] X := p
    have hq : IsStarProjection q := ⟨hpp, hp⟩
    obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.1 hq
    have : CompleteSpace q.range :=
      (ContinuousLinearMap.IsIdempotentElem.isClosed_range hq.isIdempotentElem).completeSpace_coe
    have hv : (ContinuousLinearMap.adjoint q.range.subtypeL).comp q.range.subtypeL =
        .id 𝕜 q.range := by
      ext; simp [Submodule.adjoint_subtypeL]
    have hvq : q.range.subtypeL.comp (ContinuousLinearMap.adjoint q.range.subtypeL) = q := by
      rw [Submodule.adjoint_subtypeL]
      exact h.symm
    exact ⟨of 𝕜 q.range, ofHom q.range.subtypeL, hv, hvq⟩

/-- Finite-dimensional Hilbert spaces have unitary splittings. -/
instance FDHilbertCat.instHasUnitarySplittings : HasUnitarySplittings (FDHilbertCat.{u, v} 𝕜) where
  exists_isometry X p hp hpp := by
    obtain ⟨Y, v, hv, hvp⟩ := HasUnitarySplittings.exists_isometry X.obj p.hom
      (congrArg (·.hom) hp) (congrArg (·.hom) hpp)
    have hinj : Function.Injective v :=
      Function.LeftInverse.injective (g := dagger v) fun y =>
        congrArg (fun f : Y ⟶ Y => f y) hv
    have : FiniteDimensional 𝕜 Y := .of_injective v.toLinearMap hinj
    exact ⟨⟨Y, this⟩, ObjectProperty.homMk v, ObjectProperty.hom_ext _ hv,
      ObjectProperty.hom_ext _ hvp⟩

end TauCeti
