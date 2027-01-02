/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Functor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import TauCeti.Analysis.CStarAlgebra.Category.Hom.Space
import TauCeti.Analysis.Normed.Module.Basic

/-!
# C*-categories from closed subspaces of Hom spaces

Let `F : D ⥤ C` be a faithful complex linear dagger functor to a C*-category. If the image of every
Hom space of `D` is closed, then `D` is a C*-category for the norms `‖f‖ = ‖F.map f‖`. This applies
to categories of objects with structure whose morphisms are the arrows of `C` that commute with the
structure.

Closedness of the images is needed only for completeness of the Hom spaces and for positivity of
`f†f`. For the latter, the image of `End X` is a closed star subalgebra of `End (F.obj X)`, hence a
C*-algebra with the induced order, in which a positive element is of the form `b†b`.

## Main declarations

* `CategoryTheory.Functor.cStarCategory_of_faithful_of_isClosed_range`: the statement above.
-/

public section

open TauCeti TauCeti.CStarCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear ℂ D]
  [DaggerCategory D] [DaggerPreadditive D] [DaggerLinear ℂ D]
variable (F : D ⥤ C) [F.Additive] [F.Linear ℂ] [F.PreservesDagger] [F.Faithful]

section

attribute [local instance] normedAddCommGroup

omit [DaggerLinear ℂ D] [F.Faithful] in
/-- If the image of `End X` under `F` is closed, then for `f : X ⟶ Y` the positive element
`F (f ≫ dagger f)` is of the form `F (g ≫ dagger g)` with `g : X ⟶ X`. -/
private theorem exists_map_comp_dagger_eq {X Y : D} (f : X ⟶ Y)
    (hF : IsClosed (Set.range (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)))) :
    ∃ g : X ⟶ X, F.map f ≫ dagger (F.map f) = F.map g ≫ dagger (F.map g) := by
  let S : StarSubalgebra ℂ (End (F.obj X)) := (F.mapEndStarAlgHom ℂ X).range
  have hmem (a : End (F.obj X)) : a ∈ S ↔ ∃ g : X ⟶ X, F.map g = a.asHom := by
    refine ⟨?_, fun ⟨g, hg⟩ => ⟨End.of g, End.ext ((F.mapEndStarAlgHom_asHom X _).trans hg)⟩⟩
    rintro ⟨g, rfl⟩
    exact ⟨g.asHom, (F.mapEndStarAlgHom_asHom X g).symm⟩
  have hS : IsClosed (S : Set (End (F.obj X))) := by
    convert hF.preimage (End.linearIsometryEquiv (F.obj X)).continuous using 1
    ext a
    simpa using hmem a
  have ha : End.of (F.map f ≫ dagger (F.map f)) ∈ S := (hmem _).2 ⟨f ≫ dagger f, by simp⟩
  -- A closed star subalgebra is a C*-algebra with the induced order.
  have := hS
  have : StarOrderedRing S := Subtype.starOrderedRing (𝕜 := ℂ) S
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
    (show 0 ≤ (⟨_, ha⟩ : S) from End.self_comp_dagger_nonneg (F.map f))
  obtain ⟨g, hg⟩ := (hmem b).1 b.property
  refine ⟨g, ?_⟩
  have h := congrArg (fun a : S ↦ (a : End (F.obj X)).asHom) hb
  simpa [← hg] using h

end

/-- Let `F : D ⥤ C` be a faithful complex linear dagger functor to a C*-category such that the image
of every Hom space of `D` is closed. If the Hom spaces of `D` have the norms `‖f‖ = ‖F.map f‖`, then
`D` is a C*-category. -/
theorem cStarCategory_of_faithful_of_isClosed_range [∀ X Y : D, Norm (X ⟶ Y)]
    (hn : ∀ {X Y : D} (f : X ⟶ Y), ‖f‖ = ‖F.map f‖)
    (hF : ∀ X Y : D, letI := normedAddCommGroup (F.obj X) (F.obj Y)
      IsClosed (Set.range (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)))) : CStarCategory D := by
  have hcore (X Y : D) : NormedSpace.Core ℂ (X ⟶ Y) :=
    (normedSpaceCore (F.obj X) (F.obj Y)).induced (F.mapLinearMap ℂ)
      (fun _ _ h => F.map_injective h) fun f => (hn f).symm
  refine ⟨hcore, fun X Y => ?_, fun f g => ?_, fun f => ?_, fun {X Y} f => ?_⟩
  · let := NormedAddCommGroup.ofCore (hcore X Y)
    let := normedAddCommGroup (F.obj X) (F.obj Y)
    have : CompleteSpace (F.obj X ⟶ F.obj Y) := completeSpace _ _
    have hι : Isometry (F.mapAddHom : (X ⟶ Y) →+ _) :=
      AddMonoidHomClass.isometry_of_norm _ fun f => (hn f).symm
    rw [completeSpace_iff_isComplete_range hι.isUniformInducing]
    exact (hF X Y).isComplete
  · simpa only [hn, F.map_comp] using norm_comp_le (F.map f) (F.map g)
  · simpa only [hn, F.map_comp, F.map_dagger] using norm_mul_self_le (F.map f)
  · obtain ⟨g, hg⟩ := exists_map_comp_dagger_eq F f (hF X X)
    exact ⟨g, F.map_injective (by simpa only [F.map_comp, F.map_dagger] using hg)⟩

end CategoryTheory.Functor
