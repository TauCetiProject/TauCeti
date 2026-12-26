/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import TauCeti.CategoryTheory.Preadditive.Telescope
import TauCeti.CategoryTheory.Triangulated.CoproductTriangle
import TauCeti.CategoryTheory.Triangulated.LocalizingClosure

/-!
# Sequences with a trivial homotopy colimit

Let `D₀ ⟶ D₁ ⟶ ⋯` be a sequence in a triangulated category with countable coproducts. Its homotopy
colimit is the cone of the telescope map `∐ Dₙ ⟶ ∐ Dₙ`, so it is zero exactly when the telescope map
is an isomorphism. Let `P` be a triangulated subcategory closed under countable coproducts that
contains the cone of every step `Dₙ ⟶ Dₙ₊₁`. If the telescope map is an isomorphism, then `P`
contains `D₀`. This is the last step in proofs that a class of objects generates a triangulated
category: one maps an object to a sequence that dies in the colimit.

## Main results

* `CategoryTheory.ObjectProperty.prop_obj_zero_of_isIso_telescopeMap`: the statement above.

## References

* A. Neeman, *Triangulated categories*, Section 1.6, for homotopy colimits and the constant
  sequence.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated Triangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- Let `P` be an isomorphism-closed triangulated subcategory closed under countable coproducts,
and let `D` be a sequential diagram such that each step `D.obj n ⟶ D.obj (n + 1)` has a cone in `P`.
If the telescope map of `D` is an isomorphism, then `D.obj 0` is in `P`. -/
theorem prop_obj_zero_of_isIso_telescopeMap [HasCoproductsOfShape ℕ C] (P : ObjectProperty C)
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderColimitsOfShape (Discrete ℕ)]
    {D : ℕ ⥤ C} (hD : ∀ n : ℕ, P.trW (D.map (homOfLE (n.le_add_right 1)))) [IsIso D.telescopeMap] :
    P (D.obj 0) := by
  let K : ℕ ⥤ C := (Functor.const ℕ).obj (D.obj 0)
  -- The morphism from the constant sequence `K` to `D` has its cone in `P`.
  let a : ∐ K.obj ⟶ ∐ D.obj := Limits.Sigma.map fun n ↦ D.map (homOfLE n.zero_le)
  have ha : P.trW a := by
    refine MorphismProperty.colimMap _ fun ⟨n⟩ ↦ ?_
    induction n with
    | zero => simpa using P.trW_of_isIso (𝟙 (D.obj 0))
    | succ n ih =>
      have := P.trW.comp_mem _ _ ih (hD n)
      simpa [← Functor.map_comp] using this
  have hcomm : K.telescopeMap ≫ a = a ≫ D.telescopeMap := by
    refine Sigma.hom_ext _ _ fun n ↦ ?_
    simp [a, K, ← Functor.map_comp_assoc]
  -- By the octahedral axiom, the cone `Z` of the telescope map of `K` is in `P`.
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle K.telescopeMap
  obtain ⟨A, _, _, hA, hPA⟩ := (P.trW_iff a).1 ha
  obtain ⟨B, _, _, hB, hPB⟩ := (P.trW_iff (a ≫ D.telescopeMap)).1
    (P.trW.comp_mem _ _ ha (P.trW_of_isIso _))
  have hZ : P Z := P.ext_of_isTriangulatedClosed₁ _ (someOctahedron hcomm hT hA hB).mem hPB hPA
  -- The object `D.obj 0` is a retract of `Z`.
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT (Sigma.desc fun _ ↦ 𝟙 (D.obj 0))
    (Sigma.hom_ext _ _ fun n ↦ by simp [K])
  have := P.isStableUnderRetracts_of_isClosedUnderCoproducts_nat
  refine P.prop_of_retract ⟨Sigma.ι K.obj 0 ≫ g, r, ?_⟩ hZ
  simpa using (congrArg (Sigma.ι K.obj 0 ≫ ·) hr).symm

end CategoryTheory.ObjectProperty
