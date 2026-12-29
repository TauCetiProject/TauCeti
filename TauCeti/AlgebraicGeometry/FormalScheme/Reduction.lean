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

For any ideal of definition, `evaluation_eq_zero_of_mem_sections` shows that its sections
vanish at every point of their domain. The theorem `mem_radical_sections_iff` identifies the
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

/-- The basic open of the image is empty exactly for sections vanishing pointwise. -/
private theorem basicOpen_quotientι_app_eq_bot_iff :
    h.quotientScheme.basicOpen (h.quotientι.hom.c.app (op U) s) = ⊥ ↔
      ∀ x : U, X.toLocallyRingedSpace.evaluation x s = 0 := by
  rw [← X.toLocallyRingedSpace.basicOpen_eq_bot_iff_forall_evaluation_eq_zero]
  have preimage_bot (W : Opens X) : (Opens.map h.quotientι.hom.base).obj W = ⊥ ↔ W = ⊥ := by
    rw [← Opens.coe_eq_empty, Opens.map_coe, ← Opens.coe_eq_empty]
    rw [← Set.preimage_empty (f := h.quotientι.hom.base)]
    exact h.isHomeomorph_quotientι.surjective.preimage_injective.eq_iff
  -- The quotient scheme has the underlying locally ringed space of the quotient.
  refine Iff.trans ?_ (preimage_bot _)
  exact iff_of_eq (congrArg (· = ⊥) (LocallyRingedSpace.preimage_basicOpen h.quotientι.hom s).symm)

-- The ideal of definition cannot be inferred from the evaluation alone, so this is not a simp rule.
/-- A section of an ideal of definition vanishes at every point of its domain. -/
theorem evaluation_eq_zero_of_mem_sections (hs : s ∈ 𝒥.sections (op U)) (x : U) :
    X.toLocallyRingedSpace.evaluation x s = 0 := by
  refine (h.basicOpen_quotientι_app_eq_bot_iff (s := s)).mp ?_ x
  rw [← h.ker_quotientι, mem_ker_sections_iff] at hs
  rw [hs]
  -- The pushforward zero over U is the zero section on its preimage in the quotient.
  exact Scheme.basicOpen_zero _ _

/-- On a quasi-compact open, a section vanishes at every point precisely when some
single power belongs to the ideal of definition over the entire open. -/
theorem mem_radical_sections_iff (hU : IsCompact (U : Set X)) :
    s ∈ (𝒥.sections (op U)).radical ↔ ∀ x : U, X.toLocallyRingedSpace.evaluation x s = 0 := by
  rw [← h.ker_quotientι, Ideal.mem_radical_iff]
  let V : h.quotientScheme.Opens := (Opens.map h.quotientι.hom.base).obj U
  have hV : IsCompact (V : Set h.quotientScheme) :=
    h.isHomeomorph_quotientι.isProperMap.isCompact_preimage hU
  refine Iff.trans ?_ ((Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact
    (X := h.quotientScheme) (U := V) hV (h.quotientι.hom.c.app (op U) s)).trans
      (h.basicOpen_quotientι_app_eq_bot_iff (s := s)))
  refine exists_congr fun n ↦ ?_
  rw [mem_ker_sections_iff, map_pow]
  -- Pushforward sections over U are sections over V, with the same powers and zero.
  exact Iff.rfl

/-- If the quotient is reduced, membership in the ideal of definition is equivalent to
pointwise vanishing on any open. -/
theorem mem_sections_iff_of_isReduced [IsReduced h.quotientScheme] :
    s ∈ 𝒥.sections (op U) ↔ ∀ x : U, X.toLocallyRingedSpace.evaluation x s = 0 := by
  rw [← h.ker_quotientι, mem_ker_sections_iff]
  -- Pushforward sections over U are sections of the quotient over the preimage of U.
  exact (basicOpen_eq_bot_iff (X := h.quotientScheme)
      (h.quotientι.hom.c.app (op U) s)).symm.trans (h.basicOpen_quotientι_app_eq_bot_iff (s := s))

/-- An ideal of definition with reduced quotient is the greatest ideal of definition. -/
theorem isGreatest_of_isReduced [IsReduced h.quotientScheme] :
    IsGreatest {ℐ : X.IdealSheafData | ℐ.IsIdealOfDefinition} 𝒥 := by
  refine ⟨h, fun ℐ (i : ℐ.IsIdealOfDefinition) ↦
    (le_iff_sections (R := X.sheaf) (N₁ := ℐ)).mpr fun U s hs ↦ ?_⟩
  refine (mem_sections_iff_of_isReduced (X := X) h (U := U.unop) (s := s)).mpr ?_
  exact i.evaluation_eq_zero_of_mem_sections (U := U.unop) hs

end TauCeti.FormalScheme.IdealSheafData.IsIdealOfDefinition
