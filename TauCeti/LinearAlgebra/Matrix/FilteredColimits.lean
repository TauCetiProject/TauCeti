/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
public import Mathlib.Data.Matrix.Basic

/-!
# Finite matrices over filtered colimits of semirings

A finite family of finite matrices lifts entry by entry to a single stage of a filtered
diagram. Any finite family of equalities among matrices at one stage that holds in the
colimit holds simultaneously at a later stage.

The lifting argument uses Mathlib's
`Types.FilteredColimit.jointly_surjective_of_isColimit_of_hasCardinalLT` at `ℵ₀`.
Equality detection uses `Types.FilteredColimit.isColimit_eq_iff'` and
`IsFiltered.wideSpan` to make finitely many entry equalities hold along one arrow.
These arguments are adapted from the closed Tau Ceti PR #55719,
<https://github.com/TauCetiProject/TauCeti/pull/55719>.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Limits.IsColimit

variable {J : Type v} [SmallCategory J] [IsFiltered J]
  {F : J ⥤ SemiRingCat.{max v u}} {c : Cocone F}

/-- A finite family of finite matrices over a filtered colimit of semirings descends to a common
stage. Row and column index types may be empty. -/
theorem exists_matrix_lift_family (hc : IsColimit c)
    {ν ι κ : Type*} [Finite ν] [Finite ι] [Finite κ] (M : ν → Matrix ι κ c.pt) :
    ∃ (j : J) (N : ν → Matrix ι κ (F.obj j)), ∀ a, (N a).map (c.ι.app j).hom = M a := by
  have := (isCardinalFiltered_aleph0_iff.{0} J).2 (inferInstance : IsFiltered J)
  let : PreservesFilteredColimitsOfSize.{v, v} (forget SemiRingCat.{max v u}) :=
    preservesFilteredColimitsOfSize_shrink _
  let ht := isColimitOfPreserves (forget SemiRingCat) hc
  obtain ⟨j, entries, h⟩ :=
    Types.FilteredColimit.jointly_surjective_of_isColimit_of_hasCardinalLT Cardinal.aleph0.{0} ht
      ((hasCardinalLT_aleph0_iff (ν × ι × κ)).2 inferInstance)
      (fun p : ν × ι × κ ↦ M p.1 p.2.1 p.2.2)
  refine ⟨j, fun a r s ↦ entries (a, r, s), fun a ↦ Matrix.ext fun r s ↦ ?_⟩
  exact h (a, r, s)

/-- A finite family of matrix equalities that holds in a filtered colimit of semirings
already holds at a common later stage. -/
theorem exists_matrix_map_family_eq (hc : IsColimit c)
    {ν ι κ : Type*} [Finite ν] [Finite ι] [Finite κ] {i : J}
    {M N : ν → Matrix ι κ (F.obj i)}
    (h : ∀ a, (M a).map (c.ι.app i).hom = (N a).map (c.ι.app i).hom) :
    ∃ (j : J) (f : i ⟶ j), ∀ a, (M a).map (F.map f).hom = (N a).map (F.map f).hom := by
  let : PreservesFilteredColimitsOfSize.{v, v} (forget SemiRingCat.{max v u}) :=
    preservesFilteredColimitsOfSize_shrink _
  let ht := isColimitOfPreserves (forget SemiRingCat) hc
  have hentry (p : ν × ι × κ) :=
    (Types.FilteredColimit.isColimit_eq_iff' ht (M p.1 p.2.1 p.2.2) (N p.1 p.2.1 p.2.2)).mp
      (congr_fun (congr_fun (h p.1) p.2.1) p.2.2)
  choose k f hf using hentry
  obtain ⟨j, g, t, ht'⟩ := IsFiltered.wideSpan f
  refine ⟨j, g, fun a ↦ Matrix.ext fun r s ↦ ?_⟩
  simpa [Matrix.map_apply, ← ht' (a, r, s), Functor.map_comp, SemiRingCat.comp_apply] using
    congrArg (F.map (t (a, r, s))) (hf (a, r, s))

end CategoryTheory.Limits.IsColimit
