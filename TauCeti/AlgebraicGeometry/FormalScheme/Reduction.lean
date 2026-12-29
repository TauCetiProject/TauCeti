/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Quotient
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Properties

/-!
# Vanishing of sections on formal schemes

For an ideal of definition of a formal scheme, `mem_radical_sections_iff` identifies the
radical over a quasi-compact open with the sections vanishing at every point.
For a reduced quotient, `mem_sections_iff_of_isReduced` identifies the ideal itself on
arbitrary opens, and `isGreatest_of_isReduced` shows it is the largest ideal of definition.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I,
  Proposition 10.5.4, p. 187.
-/

public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open TauCeti.SheafOfModules

namespace TauCeti.FormalScheme.IdealSheafData.IsIdealOfDefinition

open SheafOfModules.Submodule

universe u

variable {X : FormalScheme.{u}} {𝒥 : X.IdealSheafData} (h : 𝒥.IsIdealOfDefinition)
  {U : Opens X} {s : X.presheaf.obj (op U)}

include h

/-- The quotient projection kills exactly the sections of the ideal of definition. -/
private theorem quotientι_app_eq_zero_iff :
    h.quotientι.hom.c.app (op U) s = 0 ↔ s ∈ 𝒥.sections (op U) := by
  rw [← mem_ker_sections_iff, h.ker_quotientι]

/-- The basic open of the image is empty exactly for sections vanishing pointwise. -/
private theorem basicOpen_quotientι_app_eq_bot_iff :
    h.quotientScheme.basicOpen (h.quotientι.hom.c.app (op U) s) = ⊥ ↔
      ∀ x : U, X.toLocallyRingedSpace.evaluation x s = 0 := by
  rw [← X.toLocallyRingedSpace.basicOpen_eq_bot_iff_forall_evaluation_eq_zero]
  have e := LocallyRingedSpace.preimage_basicOpen h.quotientι.hom s
  exact iff_of_eq (congrArg (· = ⊥) (e.symm.trans (by
    ext x
    exact iff_of_eq (congrArg (· ∈ X.toRingedSpace.basicOpen s) (h.quotientι_base_apply x)))))

/-- On a quasi-compact open, a section vanishes at every point precisely when some
single power belongs to the ideal of definition over the entire open. -/
theorem mem_radical_sections_iff (hU : IsCompact (U : Set X)) :
    s ∈ (𝒥.sections (op U)).radical ↔ ∀ x : U, X.toLocallyRingedSpace.evaluation x s = 0 := by
  let V : h.quotientScheme.Opens := (Opens.map h.quotientι.hom.base).obj U
  have hV : IsCompact (V : Set h.quotientScheme) :=
    h.isHomeomorph_quotientι.isProperMap.isCompact_preimage hU
  refine Iff.trans ?_ ((Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact
    (X := h.quotientScheme) (U := V) hV (h.quotientι.hom.c.app (op U) s)).trans
      (h.basicOpen_quotientι_app_eq_bot_iff (s := s)))
  rw [Ideal.mem_radical_iff]
  refine exists_congr fun n ↦ ?_
  rw [← h.quotientι_app_eq_zero_iff, map_pow]
  exact Iff.rfl

/-- If the quotient is reduced, membership in the ideal of definition is equivalent to
pointwise vanishing on any open. -/
theorem mem_sections_iff_of_isReduced [IsReduced h.quotientScheme] :
    s ∈ 𝒥.sections (op U) ↔ ∀ x : U, X.toLocallyRingedSpace.evaluation x s = 0 := by
  exact (h.quotientι_app_eq_zero_iff (s := s)).symm.trans
    ((basicOpen_eq_bot_iff (X := h.quotientScheme)
      (h.quotientι.hom.c.app (op U) s)).symm.trans (h.basicOpen_quotientι_app_eq_bot_iff (s := s)))

/-- An ideal of definition with reduced quotient is the greatest ideal of definition. -/
theorem isGreatest_of_isReduced [IsReduced h.quotientScheme] :
    IsGreatest {ℐ : X.IdealSheafData | ℐ.IsIdealOfDefinition} 𝒥 := by
  refine ⟨h, fun ℐ (i : ℐ.IsIdealOfDefinition) ↦
    (le_iff_sections (R := X.sheaf) (N₁ := ℐ)).mpr fun U s hs ↦ ?_⟩
  refine (mem_sections_iff_of_isReduced (X := X) h (U := U.unop) (s := s)).mpr ?_
  refine (i.basicOpen_quotientι_app_eq_bot_iff (U := U.unop) (s := s)).mp ?_
  have he := (i.quotientι_app_eq_zero_iff (U := U.unop) (s := s)).mpr hs
  rw [he]
  exact Scheme.basicOpen_zero _ _

end TauCeti.FormalScheme.IdealSheafData.IsIdealOfDefinition
