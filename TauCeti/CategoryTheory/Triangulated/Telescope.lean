/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import TauCeti.CategoryTheory.Preadditive.Telescope
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

import TauCeti.CategoryTheory.Functor.InverseSystem
import TauCeti.CategoryTheory.Triangulated.CoproductTriangle
import TauCeti.CategoryTheory.Triangulated.LocalizingClosure

/-!
# Sequential homotopy colimits

For a triangulated functor preserving the coproduct of the stages,
`CategoryTheory.Functor.exists_telescopeIso` compares a chosen sequential homotopy
colimit with one for the image sequence. Only the coproduct of that image sequence
is required in the target. The isomorphism respects all stage maps.

Let `D₀ ⟶ D₁ ⟶ ⋯` be a sequence in a triangulated category with countable coproducts. Its homotopy
colimit is the cone of the telescope map `∐ Dₙ ⟶ ∐ Dₙ`, so it is zero exactly when the telescope map
is an isomorphism. Let `P` be a triangulated subcategory closed under countable coproducts that
contains the cone of every step `Dₙ ⟶ Dₙ₊₁`. If the telescope map has a cone in `P`, then `P`
contains `D₀`. This is the last step in proofs that a class of objects generates a triangulated
category: one maps an object to a sequence that dies in the colimit.

## Main results

* `CategoryTheory.ObjectProperty.prop_obj_zero_of_trW_telescopeMap`: the statement above.

## References

* J. Lurie, *Higher Algebra*, Proposition 1.4.4.1 and its proof, p. 154.
* Mathlib, `CategoryTheory.Pretriangulated.isoTriangleOfIso₁₂`.
* A. Neeman, *Triangulated categories*, Section 1.6, for the constant sequence.
-/

public section

namespace CategoryTheory.Functor

open Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) (X : ℕ ⥤ C) [HasCoproduct X.obj] [hX : HasCoproduct (X ⋙ F).obj]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [F.CommShift ℤ] [F.IsTriangulated]
  [PreservesColimit (Discrete.functor X.obj) F]

/-- The image of a sequential homotopy colimit is isomorphic to any chosen
homotopy colimit of the image sequence, compatibly with all stage maps. -/
theorem exists_telescopeIso {H : C} {p : ∐ X.obj ⟶ H} {δ : H ⟶ (∐ X.obj)⟦(1 : ℤ)⟧}
    {K : D} {q : ∐ (X ⋙ F).obj ⟶ K} {ε : K ⟶ (∐ (X ⋙ F).obj)⟦(1 : ℤ)⟧}
    (h : Triangle.mk X.telescopeMap p δ ∈ distTriang C)
    (k : Triangle.mk (X ⋙ F).telescopeMap q ε ∈ distTriang D) :
    ∃ e : K ≅ F.obj H, ∀ n, Sigma.ι (X ⋙ F).obj n ≫ q ≫ e.hom =
      F.map (Sigma.ι X.obj n ≫ p) := by
  let _ : HasCoproduct (fun n ↦ F.obj (X.obj n)) := hX
  have hF := F.map_distinguished _ h
  let c := asIso (sigmaComparison F X.obj)
  let t := isoTriangleOfIso₁₂ _ _ k hF c c (telescopeMap_sigmaComparison F X)
  refine ⟨Triangle.π₃.mapIso t, fun n ↦ ?_⟩
  have hc : q ≫ t.hom.hom₃ = sigmaComparison F X.obj ≫ F.map p := by
    simpa only [t, c, isoTriangleOfIso₁₂_hom_hom₂, asIso_hom, mapTriangle_obj,
      Triangle.mk] using t.hom.comm₂
  dsimp only [mapIso_hom, Triangle.π₃_map]
  rw [hc]
  dsimp only [Functor.comp]
  simp

end CategoryTheory.Functor

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated Triangulated

/-- A property that contains a zero object and is closed under countable coproducts is closed under
isomorphisms: if `X ≅ Y`, then `Y` is a coproduct of `X` and countably many zero objects. -/
private theorem isClosedUnderIsomorphisms_of_isClosedUnderCoproducts_nat {C : Type*} [Category* C]
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderColimitsOfShape (Discrete ℕ)] :
    P.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
    let G : ℕ → C := fun n ↦ n.casesOn X fun _ ↦ Z
    let c : Cofan G := .mk Y fun | 0 => e.hom | _ + 1 => hZ.to_ Y
    refine P.prop_of_isColimit (Cofan.IsColimit.mk c (fun s ↦ e.inv ≫ s.inj 0) ?_ ?_) ?_
    · rintro s (_ | _)
      · exact e.hom_inv_id_assoc _
      · exact hZ.eq_of_src _ _
    · intro s m hm
      exact (e.inv_comp_eq.2 (hm 0).symm).symm
    · rintro ⟨_ | _⟩
      · exact hX
      · exact hPZ

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- Let `P` be a triangulated subcategory closed under countable coproducts, and let `D` be
a sequential diagram such that each step `D.obj n ⟶ D.obj (n + 1)` has a cone in `P`. If the
telescope map of `D` has a cone in `P`, then `D.obj 0` is in `P`. -/
theorem prop_obj_zero_of_trW_telescopeMap [HasCoproductsOfShape ℕ C] (P : ObjectProperty C)
    [P.IsTriangulated] [P.IsClosedUnderColimitsOfShape (Discrete ℕ)]
    {D : ℕ ⥤ C} (hD : ∀ n : ℕ, P.trW (D.map (homOfLE (n.le_add_right 1))))
    (hTel : P.trW D.telescopeMap) :
    P (D.obj 0) := by
  have := P.isClosedUnderIsomorphisms_of_isClosedUnderCoproducts_nat
  let K : ℕ ⥤ C := (Functor.const ℕ).obj (D.obj 0)
  -- The morphism from the constant sequence `K` to `D` has its cone in `P`.
  let a : ∐ K.obj ⟶ ∐ D.obj := Limits.Sigma.map fun n ↦ D.map (homOfLE n.zero_le)
  have ha : P.trW a := by
    refine MorphismProperty.colimMap _ fun ⟨n⟩ ↦ ?_
    exact Functor.map_homOfLE_op_mem (F := D.op) P.trW.op n.zero_le fun m _ _ ↦ hD m
  have hcomm : K.telescopeMap ≫ a = a ≫ D.telescopeMap := by
    refine Sigma.hom_ext _ _ fun n ↦ ?_
    simp [a, K, ← Functor.map_comp_assoc]
  -- By the octahedral axiom, the cone `Z` of the telescope map of `K` is in `P`.
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle K.telescopeMap
  obtain ⟨A, _, _, hA, hPA⟩ := (P.trW_iff a).1 ha
  obtain ⟨B, _, _, hB, hPB⟩ := (P.trW_iff (a ≫ D.telescopeMap)).1
    (P.trW.comp_mem _ _ ha hTel)
  have hZ : P Z := P.ext_of_isTriangulatedClosed₁ _ (someOctahedron hcomm hT hA hB).mem hPB hPA
  -- The object `D.obj 0` is a retract of `Z`.
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT (Sigma.desc fun _ ↦ 𝟙 (D.obj 0))
    (Sigma.hom_ext _ _ fun n ↦ by simp [K])
  have := P.isStableUnderRetracts_of_isClosedUnderCoproducts_nat
  refine P.prop_of_retract ⟨Sigma.ι K.obj 0 ≫ g, r, ?_⟩ hZ
  simpa using (congrArg (Sigma.ι K.obj 0 ≫ ·) hr).symm

end CategoryTheory.ObjectProperty
