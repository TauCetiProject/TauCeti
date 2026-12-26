/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.SliceBaseChange

/-!
# The slice of admissible arrows

Base change along an arbitrary edge is defined on the entire full subcategory
of admissible objects of the slice. It comes with a Cartesian transformation
of the underlying diagrams and actual pullback squares computing its values.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace SSet

variable {C : SSet.{u}} {x y : C _⦋0⦌} {E : Set (C _⦋1⦌)}

/-- The full subcategory of the slice spanned by the arrows in the setup. -/
def admissibleSlice (E : Set (C _⦋1⦌)) (x : C _⦋0⦌) :
    (slice (yonedaEquiv.symm x)).Subcomplex :=
  fullEnhancedSubcategory _ fun a ↦ slice.arrow a ∈ E

namespace admissibleSlice

instance [Quasicategory C] : Quasicategory (admissibleSlice E x : SSet) := by
  unfold admissibleSlice
  infer_instance

/-- The underlying object of an admissible arrow. -/
noncomputable def π (E : Set (C _⦋1⦌)) (x : C _⦋0⦌) : (admissibleSlice E x : SSet) ⟶ C :=
  (admissibleSlice E x).ι ≫ slice.π _

lemma mem (a : (admissibleSlice E x : SSet) _⦋0⦌) : slice.arrow a.val ∈ E :=
  (mem_fullEnhancedSubcategory_obj_zero_iff (fun a ↦ slice.arrow a ∈ E) a.val).mp a.property

/-- Right cancellation forces all morphisms of this slice to be admissible. -/
lemma π_mem [Quasicategory C] (hE : IsGeometricSetup C E)
    (e : (admissibleSlice E x : SSet) _⦋1⦌) : (π E x).app _ e ∈ E := by
  let η := (Edge.mk' e).map (admissibleSlice E x).ι
  exact hE.mem_of_postcomp (slice.legCompStruct η (stdSimplex.obj₀Equiv.symm 0))
    (mem ((admissibleSlice E x : SSet).δ 0 e)) (mem ((admissibleSlice E x : SSet).δ 1 e))

/-- A base change of the inclusion factors through the admissible slice. -/
noncomputable def lift {f : C.Edge x y} (B : SliceBaseChange (admissibleSlice E y).ι f)
    (hE : IsGeometricSetup C E) :
    (admissibleSlice E y : SSet) ⟶ (admissibleSlice E x : SSet) :=
  Subcomplex.lift B.map ((range_le_fullEnhancedSubcategory_iff
    (fun a ↦ slice.arrow a ∈ E) _).mpr (B.arrow_mem hE mem))

@[reassoc (attr := simp)]
lemma lift_ι {f : C.Edge x y} (B : SliceBaseChange (admissibleSlice E y).ι f)
    (hE : IsGeometricSetup C E) : lift B hE ≫ (admissibleSlice E x).ι = B.map :=
  Subcomplex.lift_ι _ _

lemma lift_π {f : C.Edge x y} (B : SliceBaseChange (admissibleSlice E y).ι f)
    (hE : IsGeometricSetup C E) : lift B hE ≫ π E x = B.family.diagram := by
  rw [π, lift_ι_assoc, B.map_π]

/-- Base change between the admissible slices, with Cartesian naturality of
the projection and explicit pullback formulas at all objects. -/
theorem exists_baseChange [Quasicategory C] (hE : IsGeometricSetup C E) (f : C.Edge x y) :
    ∃ F : (admissibleSlice E y : SSet) ⟶ (admissibleSlice E x : SSet),
      (∃ H : Homotopy (F ≫ π E x) (π E y), H.IsCartesian) ∧
      ∀ a : (admissibleSlice E y : SSet) _⦋0⦌,
        ∃ s : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare s ∧
          (square.edgeFst s 1).edge = slice.arrow a.val ∧
          (square.edgeSnd s 1).edge = f.edge ∧
          (square.edgeFst s 0).edge = slice.arrow (F.app _ a).val := by
  obtain ⟨B⟩ := hE.exists_sliceBaseChange (admissibleSlice E y).ι f mem
  refine ⟨lift B hE, ?_, fun a ↦ ?_⟩
  · rw [lift_π]
    exact ⟨B.family.projection, B.family.isCartesian_projection⟩
  · exact B.pullback a

end admissibleSlice

end SSet
