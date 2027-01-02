/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Final
public import TauCeti.AlgebraicTopology.CosimplicialObject.CechExtraDegeneracy

/-!
# Initiality of the Čech functor

A coproduct nerve is an initial functor precisely when its generating object is weakly
initial. In particular, diagrams indexed by the ambient category have limits whenever
cosimplicial diagrams do, even if the ambient category is large.
-/

public noncomputable section

open CategoryTheory Limits
open scoped Simplicial

universe u v w w'

namespace CategoryTheory.CechCoproduct

variable {C : Type u} [Category.{v} C] {U T : C} (X : CechCoproduct U)

/-- Each simplex of a costructured arrow category is connected to any chosen vertex
through the simplex obtained by prepending that vertex. -/
theorem zigzag_vertex (f : U ⟶ T) (g : CostructuredArrow X.cosimplicial T) :
    Zigzag g (CostructuredArrow.mk (Y := ⦋0⦌) (X.desc fun _ ↦ f)) := by
  let z : CostructuredArrow X.cosimplicial T :=
    CostructuredArrow.mk (Y := ⦋g.left.len + 1⦌) (X.prepend f g.hom)
  refine Zigzag.trans (j₂ := z) (Zigzag.of_hom ?_) (Zigzag.of_inv ?_)
  · refine CostructuredArrow.homMk (SimplexCategory.δ 0) ?_
    apply X.hom_ext
    intro i
    rw [ι_map_assoc]
    change X.ι ((0 : Fin (g.left.len + 2)).succAbove i) ≫ X.prepend f g.hom = _
    rw [Fin.succAbove_zero, ι_prepend_succ]
  · refine CostructuredArrow.homMk (SimplexCategory.const _ _ 0) ?_
    apply X.hom_ext
    intro i
    rw [ι_map_assoc]
    change X.ι 0 ≫ X.prepend f g.hom = X.ι i ≫ X.desc (fun _ ↦ f)
    rw [ι_prepend_zero, ι_desc]

/-- Weak initiality is exactly initiality of the whole cosimplicial diagram. -/
theorem initial_iff : X.cosimplicial.Initial ↔ ∀ T : C, Nonempty (U ⟶ T) := by
  constructor
  · intro h T
    obtain ⟨g⟩ := (h.out T).is_nonempty
    exact ⟨X.ι 0 ≫ g.hom⟩
  · intro h
    refine ⟨fun T ↦ ?_⟩
    obtain ⟨f⟩ := h T
    have : Nonempty (CostructuredArrow X.cosimplicial T) :=
      ⟨CostructuredArrow.mk (Y := ⦋0⦌) (X.desc fun _ ↦ f)⟩
    exact zigzag_isConnected fun g g' ↦
      (X.zigzag_vertex f g).trans (X.zigzag_vertex f g').symm

variable (h : ∀ T : C, Nonempty (U ⟶ T)) {D : Type w} [Category.{w'} D]

include X h in
/-- Existence of ordinary limits via the small Čech diagram. -/
theorem hasLimits [HasLimitsOfShape SimplexCategory D] : HasLimitsOfShape C D :=
  letI := X.initial_iff.mpr h
  Functor.Initial.hasLimitsOfShape_of_initial X.cosimplicial

/-- Restriction to the nerve computes ordinary limits. -/
def limitIso (F : C ⥤ D) [HasLimit F] :
    letI := X.initial_iff.mpr h
    limit (X.cosimplicial ⋙ F) ≅ limit F :=
  letI := X.initial_iff.mpr h
  Functor.Initial.limitIso X.cosimplicial F

end CategoryTheory.CechCoproduct
