/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Invariance
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Underlying limits and colimits of coherent actions

For a connected Kan complex `S` and a quasicategory `C`, evaluation at any vertex reflects
limits and colimits in `Fun(S, C)`. Applied to the classifying space of a group, this detects
limit cones and colimit cocones on diagrams of actions after forgetting the action. In
particular it applies to the pullbacks and pushouts used to form fibres and cofibres.

More generally, let `f : L ⟶ S` be essentially surjective on homotopy categories. For any
indexing simplicial set `S` it suffices to check the universal property on the image of
`f`. If the pointwise limits or colimits exist at those vertices, they exist throughout
`S` and in `Fun(S, C)`, and the evaluations at the image vertices also preserve them.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 5.1.2.3.
* T. Nikolaus and P. Scholze, *On topological cyclic homology*, §I.1, Definition I.1.13.
-/

public section

universe u

open CategoryTheory MonoidalClosed Simplicial

namespace SSet

variable {C K S : SSet.{u}} [Quasicategory C]

/-- Evaluating a family of diagrams at equivalent vertices gives equivalent diagrams. -/
private lemma exists_equivalence_evalAt (f : K ⟶ (ihom S).obj C) {s t : S _⦋0⦌}
    (i : HomotopyCategory.mk s ≅ HomotopyCategory.mk t) {p q : K ⟶ C}
    (hp : p = f ≫ evalAt s C) (hq : q = f ≫ evalAt t C) :
    ∃ a : Edge ((ihomObj₀Equiv K C).symm p) ((ihomObj₀Equiv K C).symm q), a.IsEquivalence := by
  subst p q
  exact HomotopyCategory.nonempty_iso_mk_iff.mp
    (HomotopyCategory.nonempty_iso_mk_evalAt_of_iso f i)

variable {p : K ⟶ (ihom S).obj C}

/-- Transport existence of a pointwise limit along an isomorphism in the homotopy category. -/
lemma slice.exists_isLimit_evalAt_of_iso (f : K ⟶ (ihom S).obj C) {s t : S _⦋0⦌}
    (i : HomotopyCategory.mk s ≅ HomotopyCategory.mk t)
    (h : ∃ c, IsLimit (f ≫ evalAt s C) c) :
    ∃ d, IsLimit (f ≫ evalAt t C) d := by
  obtain ⟨a, ha⟩ := exists_equivalence_evalAt f i rfl rfl
  exact exists_isLimit_of_isEquivalence a ha h

/-- Transport existence of a pointwise colimit along an isomorphism in the homotopy category. -/
lemma coslice.exists_isColimit_evalAt_of_iso (f : K ⟶ (ihom S).obj C) {s t : S _⦋0⦌}
    (i : HomotopyCategory.mk s ≅ HomotopyCategory.mk t)
    (h : ∃ c, IsColimit (f ≫ evalAt s C) c) :
    ∃ d, IsColimit (f ≫ evalAt t C) d := by
  obtain ⟨a, ha⟩ := exists_equivalence_evalAt f i rfl rfl
  exact exists_isColimit_of_isEquivalence a ha h

/-- Evaluations of a fixed cone at isomorphic vertices are simultaneously
limit cones. -/
lemma slice.isLimit_evalAt_iff_of_iso (c : (slice p) _⦋0⦌) {s t : S _⦋0⦌}
    (i : HomotopyCategory.mk s ≅ HomotopyCategory.mk t) :
    IsLimit (p ≫ evalAt s C)
        ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c) ↔
      IsLimit (p ≫ evalAt t C)
        ((map (𝟙 K) (evalAt t C) (Category.id_comp _)).app _ c) := by
  have transport {s t : S _⦋0⦌} (i : HomotopyCategory.mk s ≅ HomotopyCategory.mk t)
      (h : IsLimit (p ≫ evalAt s C)
        ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c)) :
      IsLimit (p ≫ evalAt t C)
        ((map (𝟙 K) (evalAt t C) (Category.id_comp _)).app _ c) := by
    obtain ⟨a, ha⟩ := exists_equivalence_evalAt (objEquiv c).val i.symm
      (p := (objEquiv ((map (𝟙 K) (evalAt t C) (Category.id_comp _)).app _ c)).val)
      (q := (objEquiv ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c)).val)
      (by rw [objEquiv_map_app_coe, join.map_id, Category.id_comp])
      (by rw [objEquiv_map_app_coe, join.map_id, Category.id_comp])
    exact h.of_isEquivalence a ha
  exact ⟨transport i, transport i.symm⟩

/-- Evaluations of a fixed cocone at isomorphic vertices are simultaneously
colimit cocones. -/
lemma coslice.isColimit_evalAt_iff_of_iso (c : (coslice p) _⦋0⦌) {s t : S _⦋0⦌}
    (i : HomotopyCategory.mk s ≅ HomotopyCategory.mk t) :
    IsColimit (p ≫ evalAt s C)
        ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c) ↔
      IsColimit (p ≫ evalAt t C)
        ((map (𝟙 K) (evalAt t C) (Category.id_comp _)).app _ c) := by
  have transport {s t : S _⦋0⦌} (i : HomotopyCategory.mk s ≅ HomotopyCategory.mk t)
      (h : IsColimit (p ≫ evalAt s C)
        ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c)) :
      IsColimit (p ≫ evalAt t C)
        ((map (𝟙 K) (evalAt t C) (Category.id_comp _)).app _ c) := by
    obtain ⟨a, ha⟩ := exists_equivalence_evalAt (objEquiv c).val i
      (p := (objEquiv ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c)).val)
      (q := (objEquiv ((map (𝟙 K) (evalAt t C) (Category.id_comp _)).app _ c)).val)
      (by rw [objEquiv_map_app_coe, join.map_id, Category.id_comp])
      (by rw [objEquiv_map_app_coe, join.map_id, Category.id_comp])
    exact h.of_isEquivalence a ha
  exact ⟨transport i, transport i.symm⟩

section EssSurj

variable {L : SSet.{u}} (f : L ⟶ S) [(mapHomotopyCategory f).EssSurj]

/-- Evaluations at the image of an essentially surjective map jointly reflect limits. -/
theorem slice.isLimit_of_forall_evalAt_of_essSurj (c : (slice p) _⦋0⦌)
    (h : ∀ s : L _⦋0⦌, IsLimit (p ≫ evalAt (f.app _ s) C)
      ((map (𝟙 K) (evalAt (f.app _ s) C) (Category.id_comp _)).app _ c)) :
    IsLimit p c := by
  refine isLimit_of_forall_evalAt c fun t ↦ ?_
  obtain ⟨s, ⟨i⟩⟩ := (essSurj_mapHomotopyCategory_iff_exists_iso f).1 inferInstance t
  exact (isLimit_evalAt_iff_of_iso c i).mp (h s)

/-- Evaluations at the image of an essentially surjective map jointly reflect colimits. -/
theorem coslice.isColimit_of_forall_evalAt_of_essSurj (c : (coslice p) _⦋0⦌)
    (h : ∀ s : L _⦋0⦌, IsColimit (p ≫ evalAt (f.app _ s) C)
      ((map (𝟙 K) (evalAt (f.app _ s) C) (Category.id_comp _)).app _ c)) :
    IsColimit p c := by
  refine isColimit_of_forall_evalAt c fun t ↦ ?_
  obtain ⟨s, ⟨i⟩⟩ := (essSurj_mapHomotopyCategory_iff_exists_iso f).1 inferInstance t
  exact (isColimit_evalAt_iff_of_iso c i).mp (h s)

/-- Limits at vertices in the image of an essentially surjective map suffice for existence
of a limit in the functor quasicategory. -/
theorem slice.exists_isLimit_of_forall_evalAt_of_essSurj
    (h : ∀ s : L _⦋0⦌, ∃ c, IsLimit (p ≫ evalAt (f.app _ s) C) c) :
    ∃ c, IsLimit p c := by
  refine exists_isLimit_of_forall_evalAt fun t ↦ ?_
  obtain ⟨s, ⟨i⟩⟩ := (essSurj_mapHomotopyCategory_iff_exists_iso f).1 inferInstance t
  exact exists_isLimit_evalAt_of_iso p i (h s)

/-- Colimits at vertices in the image of an essentially surjective map suffice for existence
of a colimit in the functor quasicategory. -/
theorem coslice.exists_isColimit_of_forall_evalAt_of_essSurj
    (h : ∀ s : L _⦋0⦌, ∃ c, IsColimit (p ≫ evalAt (f.app _ s) C) c) :
    ∃ c, IsColimit p c := by
  refine exists_isColimit_of_forall_evalAt fun t ↦ ?_
  obtain ⟨s, ⟨i⟩⟩ := (essSurj_mapHomotopyCategory_iff_exists_iso f).1 inferInstance t
  exact exists_isColimit_evalAt_of_iso p i (h s)

/-- If pointwise limits exist on the image of an essentially surjective map,
evaluation there jointly preserves and reflects limits. -/
theorem slice.isLimit_iff_forall_evalAt_of_essSurj
    (h : ∀ s : L _⦋0⦌, ∃ c, IsLimit (p ≫ evalAt (f.app _ s) C) c)
    (c : (slice p) _⦋0⦌) :
    IsLimit p c ↔ ∀ s : L _⦋0⦌, IsLimit (p ≫ evalAt (f.app _ s) C)
      ((map (𝟙 K) (evalAt (f.app _ s) C) (Category.id_comp _)).app _ c) := by
  refine ⟨fun hc s ↦ (isLimit_iff_forall_evalAt ?_ c).1 hc (f.app _ s),
    isLimit_of_forall_evalAt_of_essSurj f c⟩
  intro t
  obtain ⟨u, ⟨i⟩⟩ := (essSurj_mapHomotopyCategory_iff_exists_iso f).1 inferInstance t
  exact exists_isLimit_evalAt_of_iso p i (h u)

/-- If pointwise colimits exist on the image of an essentially surjective map,
evaluation there jointly preserves and reflects colimits. -/
theorem coslice.isColimit_iff_forall_evalAt_of_essSurj
    (h : ∀ s : L _⦋0⦌, ∃ c, IsColimit (p ≫ evalAt (f.app _ s) C) c)
    (c : (coslice p) _⦋0⦌) :
    IsColimit p c ↔ ∀ s : L _⦋0⦌, IsColimit (p ≫ evalAt (f.app _ s) C)
      ((map (𝟙 K) (evalAt (f.app _ s) C) (Category.id_comp _)).app _ c) := by
  refine ⟨fun hc s ↦ (isColimit_iff_forall_evalAt ?_ c).1 hc (f.app _ s),
    isColimit_of_forall_evalAt_of_essSurj f c⟩
  intro t
  obtain ⟨u, ⟨i⟩⟩ := (essSurj_mapHomotopyCategory_iff_exists_iso f).1 inferInstance t
  exact exists_isColimit_evalAt_of_iso p i (h u)

end EssSurj

variable [KanComplex S] [S.IsPreconnected]

private lemma exists_essSurj_constant (s : S _⦋0⦌) :
    ∃ f : S ⟶ S, (mapHomotopyCategory f).EssSurj ∧ ∀ t : S _⦋0⦌, f.app _ t = s := by
  refine ⟨const s, (essSurj_mapHomotopyCategory_iff_surjective_mapπ₀ _).2
    (fun _ ↦ ⟨π₀.mk s, Subsingleton.elim _ _⟩), fun t ↦ ?_⟩
  simp [const_app, SimplexCategory.const_eq_id]

/-- Evaluation at one vertex of a connected Kan complex reflects limits of coherent diagrams. -/
theorem slice.isLimit_of_evalAt (c : (slice p) _⦋0⦌) (s : S _⦋0⦌)
    (h : IsLimit (p ≫ evalAt s C) ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c)) :
    IsLimit p c := by
  obtain ⟨f, hf, hs⟩ := exists_essSurj_constant s
  exact isLimit_of_forall_evalAt_of_essSurj f c fun t ↦ by rwa [hs t]

/-- Evaluation at one vertex of a connected Kan complex reflects colimits of coherent diagrams. -/
theorem coslice.isColimit_of_evalAt (c : (coslice p) _⦋0⦌) (s : S _⦋0⦌)
    (h : IsColimit (p ≫ evalAt s C) ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c)) :
    IsColimit p c := by
  obtain ⟨f, hf, hs⟩ := exists_essSurj_constant s
  exact isColimit_of_forall_evalAt_of_essSurj f c fun t ↦ by rwa [hs t]

/-- For a connected Kan complex, a limit at one vertex suffices for existence of a limit
in the functor quasicategory. -/
theorem slice.exists_isLimit_of_evalAt (s : S _⦋0⦌) (h : ∃ c, IsLimit (p ≫ evalAt s C) c) :
    ∃ c, IsLimit p c := by
  obtain ⟨f, hf, hs⟩ := exists_essSurj_constant s
  exact exists_isLimit_of_forall_evalAt_of_essSurj f fun t ↦ by rwa [hs t]

/-- For a connected Kan complex, a colimit at one vertex suffices for existence of a colimit
in the functor quasicategory. -/
theorem coslice.exists_isColimit_of_evalAt (s : S _⦋0⦌)
    (h : ∃ c, IsColimit (p ≫ evalAt s C) c) : ∃ c, IsColimit p c := by
  obtain ⟨f, hf, hs⟩ := exists_essSurj_constant s
  exact exists_isColimit_of_forall_evalAt_of_essSurj f fun t ↦ by rwa [hs t]

/-- For a connected Kan complex, evaluation at one vertex preserves and reflects limits
of diagrams admitting a pointwise limit at that vertex. -/
theorem slice.isLimit_iff_evalAt (s : S _⦋0⦌) (h : ∃ c, IsLimit (p ≫ evalAt s C) c)
    (c : (slice p) _⦋0⦌) :
    IsLimit p c ↔ IsLimit (p ≫ evalAt s C)
      ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c) := by
  obtain ⟨f, hf, hs⟩ := exists_essSurj_constant s
  rw [isLimit_iff_forall_evalAt_of_essSurj f (fun t ↦ by rwa [hs t]) c]
  refine ⟨fun hc ↦ ?_, fun hc t ↦ by rwa [hs t]⟩
  specialize hc s
  rwa [hs s] at hc

/-- For a connected Kan complex, evaluation at one vertex preserves and reflects colimits
of diagrams admitting a pointwise colimit at that vertex. -/
theorem coslice.isColimit_iff_evalAt (s : S _⦋0⦌) (h : ∃ c, IsColimit (p ≫ evalAt s C) c)
    (c : (coslice p) _⦋0⦌) :
    IsColimit p c ↔ IsColimit (p ≫ evalAt s C)
      ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c) := by
  obtain ⟨f, hf, hs⟩ := exists_essSurj_constant s
  rw [isColimit_iff_forall_evalAt_of_essSurj f (fun t ↦ by rwa [hs t]) c]
  refine ⟨fun hc ↦ ?_, fun hc t ↦ by rwa [hs t]⟩
  specialize hc s
  rwa [hs s] at hc

end SSet
