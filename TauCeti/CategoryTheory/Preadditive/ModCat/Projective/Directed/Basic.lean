/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule

import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.Data.Fintype.Order
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation
import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Projective directed functors in `ModCat`

Let `C` be a preadditive category and let `M` be a module in `ModCat.{v} C` presented as the
union of a directed family of representable subobjects `φ i : Hom(-, Y i) ↪ M`, such that every
transition morphism `r : Y i ⟶ Y j` with `Hom(-, r) ≫ φ j = φ i` is an epimorphism in `C`
(the categorical analogue of having no zero divisors).

When `M` is projective, Mitchell's dual-basis argument shows that `M` is zero or coincides with
one of the representables (`isZero_or_exists_isIso_of_projective_of_directed_yoneda`), so `⊤` is
compact in `Submodule M` (`isCompactElement_top_of_projective_of_directed_yoneda`). This is the
base case for the projective-dimension lower bound in
`TauCeti.CategoryTheory.Preadditive.ModCat.Projective.Directed.Dimension`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §36, Lemma 36.7, p. 148.
* B. L. Osofsky, *Homological dimension and the continuum hypothesis*, Trans. Amer. Math. Soc. 132
  (1968), 217–230, Lemma 7.3.
-/

public section

noncomputable section

universe w v u

open CategoryTheory Limits Opposite

namespace TauCeti.ModCat

section Helpers

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism from a finitely generated module into a coproduct equals a finite sum of
projections followed by coproduct inclusions. -/
private lemma exists_finset_eq_sum_π
    {ι' : Type v} [DecidableEq ι'] (F : ι' → ModCat.{v} C) {U : ModCat.{v} C}
    (hU : IsFinitelyGeneratedFunctor U.obj) (f : U ⟶ ∐ F) :
    ∃ G : Finset ι', f = ∑ j ∈ G, (f ≫ Sigma.π F j) ≫ Sigma.ι F j := by
  obtain ⟨G, g, hg⟩ := exists_factorization_through_finiteSubcoproduct_of_isFinitelyGeneratedFunctor
    F hU f
  have hincl : Sigma.map' Subtype.val (fun a : G ↦ 𝟙 (F a.val)) ≫
      ∑ j ∈ G, Sigma.π F j ≫ Sigma.ι F j = Sigma.map' Subtype.val fun a : G ↦ 𝟙 (F a.val) :=
    Sigma.hom_ext _ _ fun a ↦ by
      rw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_sum_π_comp_ι F a.property,
        Sigma.ι_comp_map', Category.id_comp]
  refine ⟨G, ?_⟩
  simp_rw [Category.assoc]
  rw [← Preadditive.comp_sum, ← hg, Category.assoc, hincl]

/-- The range of a finite sum of morphisms is contained in the supremum of their ranges. -/
private lemma range_sum_le_iSup {A M : ModCat.{v} C} {α : Type*} (s : Finset α)
    (g : α → (A ⟶ M)) :
    Submodule.range (∑ i ∈ s, g i) ≤ ⨆ i ∈ s, Submodule.range (g i) := by
  have h {f : A ⟶ M} {N : Submodule M} :
      Submodule.range f ≤ N ↔ (Submodule.orderIsoSubobject M N).Factors f := by
    rw [← (Submodule.orderIsoSubobject M).le_iff_le, Submodule.orderIsoSubobject_range,
      imageSubobject_le_iff_factors]
  exact h.2 <| Finset.sum_induction g _ (fun f₁ f₂ ↦ Subobject.factors_add f₁ f₂)
    Subobject.factors_zero fun i hi ↦ h.1 (le_biSup (fun i ↦ Submodule.range (g i)) hi)

private lemma isZero_of_bot_eq_top_submodule {M : ModCat.{v} C}
    (h : (⊥ : Submodule M) = ⊤) : IsZero M := by
  have h2 : Submodule.range (𝟙 M) = ⊥ := by
    rw [(Submodule.range_eq_top_iff (𝟙 M)).2 inferInstance, h]
  exact (IsZero.iff_id_eq_zero M).mpr ((Submodule.range_eq_bot_iff _).1 h2)

end Helpers

section BaseCase

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A representable morphism `f : M ⟶ Hom(-, Z)` vanishing on one member `φ i₀` of a directed
family of representables with epimorphic transitions vanishes everywhere. -/
private lemma eq_zero_of_comp_eq_zero_of_directed_yoneda
    {M : ModCat.{v} C} {ι : Type w} {Y : ι → C}
    (φ : ∀ i, (yoneda C).obj (Y i) ⟶ M) [∀ i, Mono (φ i)]
    (hdir : Directed (· ≤ ·) fun i ↦ Submodule.range (φ i))
    (hsup : ⨆ i, Submodule.range (φ i) = ⊤)
    (hepi : ∀ {i j : ι} (r : Y i ⟶ Y j), (yoneda C).map r ≫ φ j = φ i → Epi r)
    {i₀ : ι} {Z : C} {f : M ⟶ (yoneda C).obj Z} (hf : φ i₀ ≫ f = 0) : f = 0 := by
  have hle_mk {i j : ι} (h : Submodule.range (φ i) ≤ Submodule.range (φ j)) :
      Subobject.mk (φ i) ≤ Subobject.mk (φ j) := by
    let e := (Submodule.orderIsoSubobject M).monotone h
    rwa [Submodule.orderIsoSubobject_range, Submodule.orderIsoSubobject_range, imageSubobject_mono,
      imageSubobject_mono] at e
  have hall (i : ι) : φ i ≫ f = 0 := by
    obtain ⟨j, h₀, hi⟩ := hdir i₀ i
    obtain ⟨r₀, hr₀⟩ := (yoneda C).map_surjective (Subobject.ofMkLEMk _ _ (hle_mk h₀))
    obtain ⟨r, hr⟩ := (yoneda C).map_surjective (Subobject.ofMkLEMk _ _ (hle_mk hi))
    have hr₀_eq : (yoneda C).map r₀ ≫ φ j = φ i₀ := by rw [hr₀, Subobject.ofMkLEMk_comp]
    have hr_eq : (yoneda C).map r ≫ φ j = φ i := by rw [hr, Subobject.ofMkLEMk_comp]
    have : Epi r₀ := hepi r₀ hr₀_eq
    obtain ⟨g, hg⟩ := (yoneda C).map_surjective (φ j ≫ f)
    have hcomp : (yoneda C).map (r₀ ≫ g) = (yoneda C).map 0 := by
      rw [Functor.map_comp, Functor.map_zero, hg, ← Category.assoc, hr₀_eq, hf]
    have hg0 : g = 0 := (cancel_epi r₀).mp (by simpa using (yoneda C).map_injective hcomp)
    have hjf : φ j ≫ f = 0 := by rw [← hg, hg0, Functor.map_zero]
    rw [← hr_eq, Category.assoc, hjf, comp_zero]
  have hle : (⊤ : Submodule M) ≤ Submodule.ker f := by
    rw [← hsup]
    exact iSup_le fun i ↦ (Submodule.range_le_ker_iff (φ i) f).2 (hall i)
  have htop : Submodule.ker f = ⊤ := eq_top_iff.mpr hle
  ext X x
  have hx : x ∈ (Submodule.ker f).carrier X := by rw [htop]; trivial
  exact (Submodule.mem_ker f).1 hx

/-- **Mitchell's Lemma 36.7** (Osofsky's Lemma 7.3 in a functor category): let `M` be a
projective module in `ModCat.{v} C` presented as the union of a directed family of representable
submodules `φ i : Hom(-, Y i) ↪ M` with epimorphic transitions. Then `M` is zero or coincides with
one of the representables. -/
theorem isZero_or_exists_isIso_of_projective_of_directed_yoneda
    {M : ModCat.{v} C} [Projective M]
    {ι : Type w} [Small.{v} ι] {Y : ι → C}
    (φ : ∀ i, (yoneda C).obj (Y i) ⟶ M) [∀ i, Mono (φ i)]
    (hdir : Directed (· ≤ ·) fun i ↦ Submodule.range (φ i))
    (hsup : ⨆ i, Submodule.range (φ i) = ⊤)
    (hepi : ∀ {i j : ι} (r : Y i ⟶ Y j), (yoneda C).map r ≫ φ j = φ i → Epi r) :
    IsZero M ∨ ∃ i : ι, IsIso (φ i) := by
  classical
  by_cases hne : Nonempty ι
  · have i₀ : ι := hne.some
    let e := equivShrink.{v} ι
    let F (j : Shrink.{v} ι) : ModCat.{v} C := (yoneda C).obj (Y (e.symm j))
    let p : (∐ F) ⟶ M := Sigma.desc fun j ↦ φ (e.symm j)
    have : Epi p := (Submodule.range_eq_top_iff p).1 <| by
      rw [Submodule.range_sigma, ← hsup]
      refine le_antisymm
        (iSup_le fun j ↦ by simpa [p] using le_iSup (fun i ↦ Submodule.range (φ i)) (e.symm j))
        (iSup_le fun i ↦ le_iSup_of_le (e i) ?_)
      rw [Sigma.ι_comp_desc]
      exact (congrArg (fun k ↦ Submodule.range (φ k)) (e.symm_apply_apply i)).ge
    let σ : M ⟶ ∐ F := Projective.factorThru (𝟙 M) p
    obtain ⟨G₀, hG₀⟩ := exists_finset_eq_sum_π F
      (isFinitelyGeneratedFunctor_preadditiveYoneda_obj (Y i₀)) (φ i₀ ≫ σ)
    have hzero (k : Shrink.{v} ι) (hk : k ∉ G₀) : σ ≫ Sigma.π F k = 0 := by
      refine eq_zero_of_comp_eq_zero_of_directed_yoneda φ hdir hsup hepi (i₀ := i₀) ?_
      rw [← Category.assoc, hG₀, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Category.assoc, Sigma.ι_π_of_ne F (show j ≠ k from fun h ↦ hk (h ▸ hj)), comp_zero]
    have htop : (⊤ : Submodule M) ≤ ⨆ j ∈ G₀, Submodule.range (φ (e.symm j)) := by
      rw [← hsup]; refine iSup_le fun i ↦ ?_
      obtain ⟨G, hG⟩ := exists_finset_eq_sum_π F
        (isFinitelyGeneratedFunctor_preadditiveYoneda_obj (Y i)) (φ i ≫ σ)
      have hφi_eq : φ i = ∑ j ∈ G ∩ G₀, (φ i ≫ σ ≫ Sigma.π F j) ≫ φ (e.symm j) := by
        calc φ i = (φ i ≫ σ) ≫ p := by
              rw [Category.assoc, Projective.factorThru_comp, Category.comp_id]
          _ = ∑ j ∈ G, (φ i ≫ σ ≫ Sigma.π F j) ≫ φ (e.symm j) := by
                rw [hG, Preadditive.sum_comp]
                exact Finset.sum_congr rfl fun j _ ↦ by simp [p, Category.assoc]
          _ = ∑ j ∈ G ∩ G₀, (φ i ≫ σ ≫ Sigma.π F j) ≫ φ (e.symm j) := by
                symm; exact Finset.sum_subset Finset.inter_subset_left fun j hj hnot ↦ by
                  rw [hzero j fun h ↦ hnot (Finset.mem_inter.mpr ⟨hj, h⟩), comp_zero, zero_comp]
      rw [hφi_eq]
      exact (range_sum_le_iSup (G ∩ G₀) _).trans (iSup₂_le fun j hj ↦
        (Submodule.range_comp_le _ _).trans
          (le_biSup (fun j ↦ Submodule.range (φ (e.symm j))) (Finset.mem_inter.mp hj).2))
    obtain ⟨m, hm⟩ := hdir.finite_le fun j : G₀ ↦ e.symm j.val
    have := (Submodule.range_eq_top_iff (φ m)).1
      (eq_top_iff.mpr (htop.trans (iSup₂_le fun j hj ↦ hm ⟨j, hj⟩)))
    exact Or.inr ⟨m, isIso_of_mono_of_epi (φ m)⟩
  · left; have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [iSup_of_empty] at hsup; exact isZero_of_bot_eq_top_submodule hsup

/-- Under the hypotheses of `isZero_or_exists_isIso_of_projective_of_directed_yoneda`, the top
submodule of `M` is compact. -/
theorem isCompactElement_top_of_projective_of_directed_yoneda
    {M : ModCat.{v} C} [Projective M]
    {ι : Type w} [Small.{v} ι] {Y : ι → C}
    (φ : ∀ i, (yoneda C).obj (Y i) ⟶ M) [∀ i, Mono (φ i)]
    (hdir : Directed (· ≤ ·) fun i ↦ Submodule.range (φ i))
    (hsup : ⨆ i, Submodule.range (φ i) = ⊤)
    (hepi : ∀ {i j : ι} (r : Y i ⟶ Y j), (yoneda C).map r ≫ φ j = φ i → Epi r) :
    IsCompactElement (⊤ : Submodule M) := by
  rcases isZero_or_exists_isIso_of_projective_of_directed_yoneda φ hdir hsup hepi with h0 | ⟨i, hi⟩
  · have htop : (⊤ : Submodule M) = ⊥ := by
      rw [← (Submodule.range_eq_top_iff (𝟙 M)).2 inferInstance,
        h0.eq_of_src (𝟙 M) 0, (Submodule.range_eq_bot_iff _).2 rfl]
    rw [htop]
    exact IsCompactElement.bot
  · have htop : Submodule.range (φ i) = ⊤ := (Submodule.range_eq_top_iff (φ i)).2 inferInstance
    rw [← htop, Submodule.range_yoneda]
    exact Submodule.isCompactElement_spanSingleton _

end BaseCase

end TauCeti.ModCat
