/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Extending diagrams on cosimplicial simplicial sets

For a cosimplicial simplicial set `G` and a quasicategory `Q`, consider the simplicial set
of maps `G n ⟶ Q`. A pointwise inclusion `F ⟶ G` gives a trivial fibration on these simplicial
sets of maps if the relative latching inclusions are inner anodyne and the cofaces of `G`
intersect as expected. We check this by retracting each indexing ordinal onto the support
of the given simplex.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace SSet

section

variable {X Q : SSet.{u}} [Q.Quasicategory]

/-- Extend compatible maps across an inner anodyne union of ranges. -/
private lemma extend_family {ι : Type*} {Z : ι → SSet.{u}}
    (f : ∀ i, Z i ⟶ X) (g : ∀ i, Z i ⟶ Q)
    (h : ∀ i j m (z : (Z i).obj m) (w : (Z j).obj m), (f i).app m z = (f j).app m w →
      (g i).app m z = (g j).app m w)
    (ha : innerAnodyneExtensions (⨆ i, Subcomplex.range (f i)).ι) :
    ∃ l : X ⟶ Q, ∀ i, f i ≫ l = g i := by
  obtain ⟨φ, hφ⟩ := Subfunctor.exists_desc_iSup_range f g h
  let S := ⨆ i, Subcomplex.range (f i)
  have : InnerFibration (terminal.from Q) := (quasicategory_iff_innerFibration Q).mp inferInstance
  have := ha _ (mem_innerFibrations (terminal.from Q))
  have sq : CommSq φ S.ι (terminal.from Q) (terminal.from X) := ⟨by simp⟩
  refine ⟨sq.lift, fun i ↦ ?_⟩
  have e := congr(Subfunctor.lift (f i) (le_iSup (fun i ↦ Subcomplex.range (f i)) i) ≫
    $sq.fac_left)
  rwa [hφ i, Subfunctor.lift_ι_assoc] at e

end

private lemma exists_retraction_δ {n : ℕ} (i : Fin (n + 2)) :
    ∃ r, SimplexCategory.δ i ≫ r = 𝟙 ⦋n⦌ := by
  by_cases h : i = Fin.last (n + 1)
  · subst i
    exact ⟨_, SimplexCategory.δ_comp_σ_succ' (Fin.succ_last _).symm⟩
  obtain ⟨j, rfl⟩ := i.eq_castSucc_of_ne_last h
  exact ⟨_, SimplexCategory.δ_comp_σ_self⟩

variable {F G : SimplexCategory ⥤ SSet.{u}} {n : ℕ} {Q : SSet.{u}}

/-- Restrict two presentations of a simplex in intersecting cofaces to its support. -/
private lemma face_agreement
    (hs : ∀ (m : SimplexCategoryᵒᵖ) (x : (G.obj ⦋n + 1⦌).obj m),
      ∃ r : ⦋n + 1⦌ ⟶ ⦋n + 1⦌, (G.map r).app m x = x ∧ ∀ f : ⦋n + 1⦌ ⟶ ⦋n + 1⦌,
        (G.map f).app m x = x → r ≫ f = r)
    (a : (∂Δ[n + 1] : SSet.{u}) ⟶ G.op ⋙ yoneda.obj Q)
    (i j : Fin (n + 2)) (m : SimplexCategoryᵒᵖ) (z w : (G.obj ⦋n⦌).obj m)
    (h : (G.map (SimplexCategory.δ i)).app m z = (G.map (SimplexCategory.δ j)).app m w) :
    (SSet.yonedaEquiv (boundary.ι i ≫ a) : G.obj ⦋n⦌ ⟶ Q).app m z =
      (SSet.yonedaEquiv (boundary.ι j ≫ a) : G.obj ⦋n⦌ ⟶ Q).app m w := by
  let x := (G.map (SimplexCategory.δ i)).app m z
  obtain ⟨r, hr, hr'⟩ := hs m x
  have fac (k : Fin (n + 2)) (y : (G.obj ⦋n⦌).obj m)
      (hy : (G.map (SimplexCategory.δ k)).app m y = x) :
      ∃ t : ⦋n + 1⦌ ⟶ ⦋n⦌, t ≫ SimplexCategory.δ k = r ∧ (G.map t).app m x = y := by
    obtain ⟨s, hs⟩ := exists_retraction_δ k
    have hs' : (G.map s).app m x = y := by
      rw [← hy, ← types_comp_apply, ← NatTrans.comp_app, ← G.map_comp, hs, G.map_id]
      rfl
    refine ⟨r ≫ s, ?_, ?_⟩
    · rw [Category.assoc]
      apply hr'
      rw [G.map_comp, NatTrans.comp_app, types_comp_apply, hs', hy]
    · rw [G.map_comp, NatTrans.comp_app, types_comp_apply, hr, hs']
  obtain ⟨t, ht, htz⟩ := fac i z rfl
  obtain ⟨s, hs, hsw⟩ := fac j w h.symm
  have e : stdSimplex.map t ≫ boundary.ι i = stdSimplex.map s ≫ boundary.ι j := by
    rw [← cancel_mono (∂Δ[n + 1].ι), Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
    exact (stdSimplex.map_comp _ _).symm.trans
      ((congrArg stdSimplex.map (ht.trans hs.symm)).trans (stdSimplex.map_comp _ _))
  have he := congrArg SSet.yonedaEquiv (e =≫ a)
  rw [Category.assoc, Category.assoc, ← yonedaEquiv_naturality, ← yonedaEquiv_naturality] at he
  rw [← htz, ← hsw]
  exact congr(($he : G.obj ⦋n + 1⦌ ⟶ Q).app m x)

/-- Natural monomorphisms pull back along split monomorphisms in the indexing category. -/
private lemma agreement_on_face (i : F ⟶ G) (hi : Mono (i.app ⦋n + 1⦌))
    (k : Fin (n + 2)) (u : F.obj ⦋n + 1⦌ ⟶ Q) (v : G.obj ⦋n⦌ ⟶ Q)
    (hu : i.app ⦋n⦌ ≫ v = F.map (SimplexCategory.δ k) ≫ u)
    (m : SimplexCategoryᵒᵖ) (z : (F.obj ⦋n + 1⦌).obj m) (w : (G.obj ⦋n⦌).obj m)
    (h : (i.app ⦋n + 1⦌).app m z = (G.map (SimplexCategory.δ k)).app m w) :
    u.app m z = v.app m w := by
  obtain ⟨r, hr⟩ := exists_retraction_δ k
  let y := (F.map r).app m z
  have hy : (i.app ⦋n⦌).app m y = w := by
    dsimp only [y]
    rw [← types_comp_apply, ← NatTrans.comp_app, i.naturality, NatTrans.comp_app,
      types_comp_apply, h, ← types_comp_apply, ← NatTrans.comp_app, ← G.map_comp, hr, G.map_id]
    rfl
  have hz : (F.map (SimplexCategory.δ k)).app m y = z := by
    apply (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp hi m)
    rw [← types_comp_apply, ← NatTrans.comp_app, i.naturality, NatTrans.comp_app,
      types_comp_apply, hy, h]
  rw [← hz, ← hy]
  exact congr($(hu.symm).app m y)

private lemma restriction_face (i : F ⟶ G)
    {a : (∂Δ[n + 1] : SSet.{u}) ⟶ G.op ⋙ yoneda.obj Q}
    {b : Δ[n + 1] ⟶ F.op ⋙ yoneda.obj Q}
    (sq : CommSq a ∂Δ[n + 1].ι (Functor.whiskerRight (NatTrans.op i) (yoneda.obj Q)) b)
    (k : Fin (n + 2)) :
    i.app ⦋n⦌ ≫ SSet.yonedaEquiv (boundary.ι k ≫ a) =
      F.map (SimplexCategory.δ k) ≫ SSet.yonedaEquiv b := by
  have e := congrArg SSet.yonedaEquiv (boundary.ι k ≫= sq.w)
  rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, yonedaEquiv_comp,
    stdSimplex.yonedaEquiv_δ_comp] at e
  exact e

private lemma lift_boundary_succ [Q.Quasicategory] (i : F ⟶ G)
    (hi : Mono (i.app ⦋n + 1⦌))
    (ha : innerAnodyneExtensions
      (Subcomplex.range (i.app ⦋n + 1⦌) ⊔ ⨆ k : Fin (n + 2),
        Subcomplex.range (G.map (SimplexCategory.δ k))).ι)
    (hs : ∀ (m : SimplexCategoryᵒᵖ) (x : (G.obj ⦋n + 1⦌).obj m),
      ∃ r : ⦋n + 1⦌ ⟶ ⦋n + 1⦌, (G.map r).app m x = x ∧ ∀ f : ⦋n + 1⦌ ⟶ ⦋n + 1⦌,
        (G.map f).app m x = x → r ≫ f = r) :
    HasLiftingProperty ∂Δ[n + 1].ι
      (Functor.whiskerRight (NatTrans.op i) (yoneda.obj Q)) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let Z : Option (Fin (n + 2)) → SSet.{u} := fun o ↦ o.elim (F.obj ⦋n + 1⦌) fun _ ↦ G.obj ⦋n⦌
  let f : ∀ o, Z o ⟶ G.obj ⦋n + 1⦌
    | none => i.app _
    | some k => G.map (SimplexCategory.δ k)
  let g : ∀ o, Z o ⟶ Q
    | none => SSet.yonedaEquiv b
    | some k => SSet.yonedaEquiv (boundary.ι k ≫ a)
  have hf : innerAnodyneExtensions (⨆ o, Subcomplex.range (f o)).ι := by
    rw [iSup_option]
    exact ha
  obtain ⟨l, hl⟩ := extend_family f g (fun o p m z w h ↦ by
    match o, p with
    | none, none =>
      exact congrArg ((g none).app m) ((mono_iff_injective _).mp
        ((NatTrans.mono_iff_mono_app _).mp hi m) h)
    | none, some k => exact agreement_on_face i hi k _ _ (restriction_face i sq k) m z w h
    | some k, none =>
      exact (agreement_on_face i hi k _ _ (restriction_face i sq k) m w z h.symm).symm
    | some k, some j => exact face_agreement hs a k j m z w h) hf
  refine ⟨⟨SSet.yonedaEquiv.symm l, boundary.hom_ext fun k ↦ ?_, ?_⟩⟩
  · rw [← Category.assoc, boundary.ι_ι]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact hl (some k)
  · apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hl none

/-- Suppose every simplex of `G n` admits an endomorphism of `[n]` fixing it and taking
values in the fixed points of every endomorphism fixing that simplex. If the inclusion of
`F n` together with the cofaces of `G n` is inner anodyne in every degree, then restriction
from `G` to `F` gives a trivial fibration of simplicial sets of diagrams in a quasicategory. -/
public theorem rlp_monomorphisms_whiskerRight_op_of_innerAnodyne (i : F ⟶ G)
    (h₀ : innerAnodyneExtensions (i.app ⦋0⦌))
    (hi : ∀ n : ℕ, Mono (i.app ⦋n + 1⦌))
    (ha : ∀ n : ℕ, innerAnodyneExtensions
      (Subcomplex.range (i.app ⦋n + 1⦌) ⊔ ⨆ k : Fin (n + 2),
        Subcomplex.range (G.map (SimplexCategory.δ k))).ι)
    (hs : ∀ (n : ℕ) (m : SimplexCategoryᵒᵖ) (x : (G.obj ⦋n + 1⦌).obj m),
      ∃ r : ⦋n + 1⦌ ⟶ ⦋n + 1⦌, (G.map r).app m x = x ∧ ∀ f : ⦋n + 1⦌ ⟶ ⦋n + 1⦌,
        (G.map f).app m x = x → r ≫ f = r)
    (Q : SSet.{u}) [Q.Quasicategory] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (Functor.whiskerRight (NatTrans.op i) (yoneda.obj Q)) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  obtain _ | n := n
  · refine ⟨fun {a b} _ ↦ ?_⟩
    have : InnerFibration (terminal.from Q) := (quasicategory_iff_innerFibration Q).mp inferInstance
    have := h₀ _ (mem_innerFibrations (terminal.from Q))
    have sq : CommSq (SSet.yonedaEquiv b) (i.app ⦋0⦌) (terminal.from Q)
        (terminal.from _) := ⟨by simp⟩
    refine ⟨⟨SSet.yonedaEquiv.symm sq.lift, boundary.hom_ext₀, ?_⟩⟩
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact sq.fac_left
  · exact lift_boundary_succ i (hi n) (ha n) (hs n)

end SSet
