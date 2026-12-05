/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosedSubfunctor
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The ideal cutting out a closed subfunctor at a point

Let `G` be a closed subfunctor of a presheaf `F` on the algebraic affine site `(CommAlgCat R)ᵒᵖ`.
At a point `x ∈ F(A)`, the restrictions of `x` lying in `G` are those along the maps killing an
ideal of `A`. This ideal is unique, so it can be named, and it is compatible with restricting the
point. Since an element of `A` vanishing on a principal localization cover of `A` is zero,
membership in a closed subfunctor is Zariski-local.

## Main declarations

* `TauCeti.FunctorOfPoints.closedIdeal`: the ideal of `A` cutting out a closed subfunctor at a
  point `x ∈ F(A)`, characterized by `map_mem_iff_closedIdeal` and unique by `closedIdeal_eq`.
* `TauCeti.FunctorOfPoints.mem_iff_closedIdeal_eq_bot`: `x` lies in `G` iff its ideal is `⊥`.
* `TauCeti.FunctorOfPoints.closedIdeal_map`: restricting a point maps its ideal.
* `TauCeti.FunctorOfPoints.mem_iff_forall_principalLocalizationMap_mem`: membership in a closed
  subfunctor is Zariski-local.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {G : Subfunctor F}

/-- The ideal of `A` cutting out a closed subfunctor `G` at a point `x ∈ F(A)`: the restriction of
`x` along `φ` lies in `G` iff `φ` kills it. It is unique (`closedIdeal_eq`). -/
noncomputable def closedIdeal (hG : IsClosedSubfunctor G) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) : Ideal A :=
  ((isClosedSubfunctor_iff G).1 hG A x).choose

theorem map_mem_iff_closedIdeal (hG : IsClosedSubfunctor G) {A B : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) (φ : A ⟶ B) :
    F.map φ.op.op x ∈ G.obj _ ↔ ∀ a ∈ closedIdeal hG x, φ a = 0 :=
  ((isClosedSubfunctor_iff G).1 hG A x).choose_spec B φ

theorem mem_iff_closedIdeal_eq_bot (hG : IsClosedSubfunctor G) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) : x ∈ G.obj _ ↔ closedIdeal hG x = ⊥ := by
  rw [Submodule.eq_bot_iff]
  simpa using map_mem_iff_closedIdeal hG x (𝟙 _)

/-- The ideal cutting out a closed subfunctor at a point is unique. -/
theorem closedIdeal_eq (hG : IsClosedSubfunctor G) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) (K : Ideal A)
    (hK : ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B), F.map φ.op.op x ∈ G.obj _ ↔ ∀ a ∈ K, φ a = 0) :
    closedIdeal hG x = K := by
  have key (J J' : Ideal A) (h : ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B),
      (∀ a ∈ J, φ a = 0) ↔ ∀ a ∈ J', φ a = 0) : J ≤ J' := by
    intro a ha
    have := (h _ (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R J'))).2 fun b hb ↦
      Ideal.Quotient.eq_zero_iff_mem.2 hb
    exact Ideal.Quotient.eq_zero_iff_mem.1 (this a ha)
  have h B φ := (map_mem_iff_closedIdeal hG x φ).symm.trans (hK B φ)
  exact le_antisymm (key _ _ h) (key _ _ fun B φ ↦ (h B φ).symm)

/-- Restricting a point along `ψ` maps the ideal cutting out a closed subfunctor along `ψ`. -/
theorem closedIdeal_map (hG : IsClosedSubfunctor G) {A A' : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) (ψ : A ⟶ A') :
    closedIdeal hG (F.map ψ.op.op x) = (closedIdeal hG x).map ψ.hom := by
  refine closedIdeal_eq hG _ _ fun B φ ↦ ?_
  rw [← Functor.map_comp_apply, ← op_comp, ← op_comp, map_mem_iff_closedIdeal hG]
  refine ⟨fun h b hb ↦ ?_, fun h a ha ↦ h _ (Ideal.mem_map_of_mem _ ha)⟩
  have hle : (closedIdeal hG x).map ψ.hom ≤ RingHom.ker φ.hom :=
    Ideal.map_le_iff_le_comap.2 fun a ha ↦ (RingHom.mem_ker).2 (h a ha)
  exact (RingHom.mem_ker).1 (hle hb)

/-- **Membership in a closed subfunctor is Zariski-local.** A point lies in a closed subfunctor iff
its restrictions to all members of a principal localization cover do. -/
theorem mem_iff_forall_principalLocalizationMap_mem (hG : IsClosedSubfunctor G)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) {ι : Type*} (g : ι → A)
    (hg : Ideal.span (Set.range g) = ⊤) :
    x ∈ G.obj _ ↔ ∀ k, F.map (principalLocalizationMap A (g k)).op.op x ∈ G.obj _ := by
  rw [mem_iff_closedIdeal_eq_bot hG, Submodule.eq_bot_iff]
  simp only [map_mem_iff_closedIdeal hG]
  refine ⟨fun h k a ha ↦ by rw [h a ha, map_zero], fun h a ha ↦ ?_⟩
  refine Localization.algebraMap_injective_of_span_eq_top _ hg ?_
  rw [map_zero]
  funext ⟨_, k, rfl⟩
  exact (principalLocalizationMap_apply A (g k) a).symm.trans (h k a ha)

end TauCeti.FunctorOfPoints
