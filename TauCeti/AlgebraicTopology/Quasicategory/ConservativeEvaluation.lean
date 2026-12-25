/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Conservative
public import TauCeti.AlgebraicTopology.SimplicialSet.HoFunctorIhom
import Mathlib.CategoryTheory.MorphismProperty.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Detecting equivalences of coherent actions

If `K` is a connected Kan complex, evaluation at any vertex of `K` detects equivalences in
`Fun(K, C)` for each quasicategory `C`. In particular, a map of coherent actions indexed by a
classifying space `BG` is an equivalence exactly when its underlying map is one.

More generally, restriction along a map essentially surjective on homotopy categories detects
equivalences. For a Kan target this requires only surjectivity on connected components. The
comparison from coherent diagrams to diagrams in the homotopy category lets us transport
invertibility of components along isomorphisms of the indexing homotopy category.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, §I.1, Definition I.1.13.
-/

public section

universe u

open CategoryTheory MonoidalClosed Simplicial

namespace SSet

variable {K L C : SSet.{u}}

/-- In the comparison from coherent diagrams to diagrams in the homotopy category, the
component at `x` is invertible precisely when evaluation at `x` has invertible class. -/
lemma isIso_ihomHoFunctor_map_homMk_app_iff {F G : ((ihom K).obj C) _⦋0⦌}
    (α : Edge F G) (x : K _⦋0⦌) :
    IsIso (((ihomHoFunctor K C).map (HomotopyCategory.homMk α)).app (.mk x)) ↔
      IsIso (HomotopyCategory.homMk (α.map (evalAt x C))) := by
  rw [ihomHoFunctor_map_homMk_app, isIso_comp_left_iff, isIso_comp_right_iff]
  apply Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq
  rw [Edge.map_edge, Edge.map_edge, evalAt_eq, NatTrans.comp_app_apply, lift_const_id_app_one]
  rfl

/-- A map into a Kan complex is essentially surjective on homotopy categories if and only
if it is surjective on connected components. -/
lemma essSurj_mapHomotopyCategory_iff_surjective_mapπ₀ [KanComplex K] (f : L ⟶ K) :
    (mapHomotopyCategory f).EssSurj ↔ Function.Surjective (mapπ₀ f) := by
  rw [essSurj_mapHomotopyCategory_iff]
  constructor
  · intro h c
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    obtain ⟨y, e, -⟩ := h x
    exact ⟨π₀.mk y, π₀.sound e⟩
  · intro h x
    obtain ⟨c, hc⟩ := h (π₀.mk x)
    obtain ⟨y, rfl⟩ := π₀.mk_surjective c
    obtain ⟨e⟩ := (π₀.mk_eq_mk_iff_nonempty_edge (f.app _ y) x).1 hc
    exact ⟨y, e, e.isEquivalence_of_kanComplex⟩

variable [Quasicategory C]

/-- Whether a component of a coherent natural transformation is an equivalence depends
only on the isomorphism class of its index in the homotopy category. -/
lemma Edge.isEquivalence_map_evalAt_iff_of_iso {F G : ((ihom K).obj C) _⦋0⦌}
    (α : Edge F G) {x y : K _⦋0⦌} (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    (α.map (evalAt x C)).IsEquivalence ↔ (α.map (evalAt y C)).IsEquivalence := by
  rw [isEquivalence_iff_isIso_homotopyCategoryHomMk, isEquivalence_iff_isIso_homotopyCategoryHomMk,
    ← isIso_ihomHoFunctor_map_homMk_app_iff, ← isIso_ihomHoFunctor_map_homMk_app_iff]
  exact NatTrans.isIso_app_iff_of_iso _ e

/-- Restriction of coherent diagrams along an essentially surjective map is conservative. -/
instance reflectsIsomorphisms_mapHomotopyCategory_pre_app (f : L ⟶ K)
    [(mapHomotopyCategory f).EssSurj] :
    (mapHomotopyCategory ((pre f).app C)).ReflectsIsomorphisms := by
  rw [reflectsIsomorphisms_mapHomotopyCategory_iff]
  intro F G α hα
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  intro x
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory f) (HomotopyCategory.mk x)
  induction a with | mk y => ?_
  refine (α.isEquivalence_map_evalAt_iff_of_iso (x := f.app _ y) e).1 ?_
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hα.map (evalAt y C))
  simp only [Edge.map_edge, ← NatTrans.comp_app_apply, pre_app_comp_evalAt]

/-- For a Kan indexing space it suffices to restrict to any family meeting each connected
component, even if that family has no lift of the paths between its image vertices. -/
lemma Edge.isEquivalence_map_pre_iff_of_surjective_mapπ₀ [KanComplex K]
    (f : L ⟶ K) (hf : Function.Surjective (mapπ₀ f)) {F G : ((ihom K).obj C) _⦋0⦌}
    (α : Edge F G) : (α.map ((pre f).app C)).IsEquivalence ↔ α.IsEquivalence := by
  have := (essSurj_mapHomotopyCategory_iff_surjective_mapπ₀ f).2 hf
  exact ⟨(reflectsIsomorphisms_mapHomotopyCategory_iff _).1
    (reflectsIsomorphisms_mapHomotopyCategory_pre_app f) α, fun h ↦ h.map _⟩

/-- A map of coherent actions indexed by a connected Kan complex is an equivalence exactly
when its component at the chosen basepoint is an equivalence. -/
lemma Edge.isEquivalence_iff_isEquivalence_map_evalAt [KanComplex K] [K.IsPreconnected]
    {F G : ((ihom K).obj C) _⦋0⦌} (α : Edge F G) (x : K _⦋0⦌) :
    α.IsEquivalence ↔ (α.map (evalAt x C)).IsEquivalence := by
  refine ⟨fun h ↦ h.map _, fun h ↦ (isEquivalence_iff_forall_isEquivalence_map_evalAt α).2
    fun y ↦ ?_⟩
  obtain ⟨e⟩ := (π₀.mk_eq_mk_iff_nonempty_edge x y).1 (Subsingleton.elim _ _)
  have := e.isEquivalence_of_kanComplex.isIso_homotopyCategoryHomMk
  exact (α.isEquivalence_map_evalAt_iff_of_iso (asIso (HomotopyCategory.homMk e))).1 h

/-- Forgetting a coherent group action by evaluation at the basepoint is conservative. -/
instance reflectsIsomorphisms_mapHomotopyCategory_evalAt [KanComplex K] [K.IsPreconnected]
    (x : K _⦋0⦌) : (mapHomotopyCategory (evalAt x C)).ReflectsIsomorphisms :=
  (reflectsIsomorphisms_mapHomotopyCategory_iff _).2 fun _ _ α ↦
    (α.isEquivalence_iff_isEquivalence_map_evalAt x).2

end SSet
