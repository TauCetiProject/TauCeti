/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule

import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import TauCeti.CategoryTheory.Preadditive.ModCat.CompactSubobjects
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation
import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck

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

/-- The coproduct projection onto the `k`-th summand. -/
private def sigmaProj {ι' : Type v} (F : ι' → ModCat.{v} C) (k : ι') : (∐ F) ⟶ F k :=
  letI := Classical.decEq ι'
  Sigma.desc fun j ↦ if h : j = k then eqToHom (by rw [h]) else 0

@[reassoc (attr := simp)]
private lemma ι_sigmaProj_self {ι' : Type v} (F : ι' → ModCat.{v} C) (k : ι') :
    Sigma.ι F k ≫ sigmaProj F k = 𝟙 (F k) := by classical simp [sigmaProj]
@[reassoc (attr := simp)]
private lemma ι_sigmaProj_ne {ι' : Type v} (F : ι' → ModCat.{v} C) {j k : ι'} (h : j ≠ k) :
    Sigma.ι F j ≫ sigmaProj F k = 0 := by classical simp [sigmaProj, h]

/-- A morphism from a finitely generated module into a coproduct equals a finite sum of
projections followed by coproduct inclusions. -/
private lemma exists_finset_eq_sum_sigmaProj
    {ι' : Type v} (F : ι' → ModCat.{v} C) {U : ModCat.{v} C}
    (hU : IsFinitelyGeneratedFunctor U.obj) (f : U ⟶ ∐ F) :
    ∃ G : Finset ι', f = ∑ j ∈ G, (f ≫ sigmaProj F j) ≫ Sigma.ι F j := by
  classical
  obtain ⟨G, g, hg⟩ := exists_factorization_through_finiteSubcoproduct_of_isFinitelyGeneratedFunctor
    F hU f
  let F_G (k : G) : ModCat.{v} C := F k.val
  let proj (j : G) : (∐ F_G) ⟶ F_G j := sigmaProj F_G j
  have hid : ∑ j : G, proj j ≫ Sigma.ι F_G j = 𝟙 (∐ F_G) := by
    refine Sigma.hom_ext _ _ fun k ↦ ?_
    rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single k]
    · simp [proj]
    · intro j _ hjk
      rw [← Category.assoc, ι_sigmaProj_ne F_G hjk.symm, zero_comp]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hfac (j : G) : g ≫ proj j = f ≫ sigmaProj F j.val := by
    rw [← hg, Category.assoc]
    congr 1
    refine Sigma.hom_ext _ _ fun k ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp [proj, F_G]
    · have hval : k.val ≠ j.val := fun h ↦ hkj (Subtype.ext h)
      simp [proj, F_G, hkj, hval]
  refine ⟨G, ?_⟩
  have hsum : ∑ j : G, (f ≫ sigmaProj F j.val) ≫ Sigma.ι F j.val =
      ∑ j ∈ G, (f ≫ sigmaProj F j) ≫ Sigma.ι F j :=
    Finset.sum_coe_sort G (fun j ↦ (f ≫ sigmaProj F j) ≫ Sigma.ι F j)
  rw [← hsum]
  calc f = g ≫ Sigma.map' Subtype.val (fun a : G ↦ 𝟙 (F a.val)) := hg.symm
    _ = g ≫ (∑ j : G, proj j ≫ Sigma.ι F_G j) ≫
          Sigma.map' Subtype.val (fun a : G ↦ 𝟙 (F a.val)) := by rw [hid, Category.id_comp]
    _ = ∑ j : G, (g ≫ proj j) ≫ (Sigma.ι F_G j ≫
          Sigma.map' Subtype.val (fun a : G ↦ 𝟙 (F a.val))) := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = ∑ j : G, (f ≫ sigmaProj F j.val) ≫ Sigma.ι F j.val := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hfac j]
          simp [F_G, Sigma.ι_comp_map']

private lemma range_sum_le_iSup {A M : ModCat.{v} C} {α : Type*} (s : Finset α)
    (g : α → (A ⟶ M)) :
    Submodule.range (∑ i ∈ s, g i) ≤ ⨆ i ∈ s, Submodule.range (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, (Submodule.range_eq_bot_iff _).mpr rfl]
    exact bot_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.iSup_insert]
    intro X x hx
    obtain ⟨y, hy⟩ := (Submodule.mem_range _).1 hx
    have hadd : (g a + ∑ i ∈ s, g i).hom.app X y =
        (g a).hom.app X y + (∑ i ∈ s, g i).hom.app X y := rfl
    rw [hadd] at hy
    rw [← hy]
    have h1 := (le_sup_left : Submodule.range (g a) ≤
        Submodule.range (g a) ⊔ ⨆ i ∈ s, Submodule.range (g i)) X
        ((Submodule.mem_range (g a)).2 ⟨y, rfl⟩)
    have h2 := (le_sup_right : (⨆ i ∈ s, Submodule.range (g i)) ≤
        Submodule.range (g a) ⊔ ⨆ i ∈ s, Submodule.range (g i)) X
        (ih X ((Submodule.mem_range (∑ i ∈ s, g i)).2 ⟨y, rfl⟩))
    exact add_mem h1 h2

private lemma isZero_of_bot_eq_top_submodule {M : ModCat.{v} C}
    (h : (⊥ : Submodule M) = ⊤) : IsZero M := by
  have h2 : Submodule.range (𝟙 M) = ⊥ := by
    rw [(Submodule.range_eq_top_iff (𝟙 M)).2 inferInstance, h]
  exact (IsZero.iff_id_eq_zero M).mpr ((Submodule.range_eq_bot_iff _).1 h2)

private lemma isCompactElement_range_yoneda {M : ModCat.{v} C} {X : C}
    (f : (yoneda C).obj X ⟶ M) : IsCompactElement (Submodule.range f) := by
  rw [Submodule.isCompactElement_iff_isFinitelyGeneratedFunctor]
  let q : (yoneda C).obj X ⟶ (Submodule.range f).toModCat := (Submodule.range f).lift f le_rfl
  have : Epi q := ((Submodule.range f).range_comp_ι_eq_iff q).1 (by simp [q])
  have : Epi q.hom := ((additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι.epi_map_iff_epi q).2 inferInstance
  exact (isFinitelyGeneratedFunctor_preadditiveYoneda_obj X).of_epi q.hom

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

/-- In a directed family of submodules, any finite subfamily has an upper bound in the family. -/
private lemma exists_upper_bound_finset {M : ModCat.{v} C} {ι : Type w} {ι' : Type v}
    {Y : ι → C} (φ : ∀ i, (yoneda C).obj (Y i) ⟶ M) (e : ι ≃ ι')
    (hdir : Directed (· ≤ ·) fun i ↦ Submodule.range (φ i))
    {s : Finset ι'} (hs : s.Nonempty) :
    ∃ m : ι, ∀ j ∈ s, Submodule.range (φ (e.symm j)) ≤ Submodule.range (φ m) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s _ ih =>
    by_cases hs' : s.Nonempty
    · obtain ⟨m, hm⟩ := ih hs'
      obtain ⟨m', h1, h2⟩ := hdir (e.symm a) m
      exact ⟨m', fun k hk ↦ by
        rcases Finset.mem_insert.1 hk with rfl | hks
        · exact h1
        · exact (hm k hks).trans h2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      exact ⟨e.symm a, fun k hk ↦ by rw [Finset.mem_singleton.1 hk]⟩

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
  · obtain ⟨i₀⟩ := hne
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
    obtain ⟨G₀, hG₀⟩ := exists_finset_eq_sum_sigmaProj F
      (isFinitelyGeneratedFunctor_preadditiveYoneda_obj (Y i₀)) (φ i₀ ≫ σ)
    have hzero (k : Shrink.{v} ι) (hk : k ∉ G₀) : σ ≫ sigmaProj F k = 0 := by
      refine eq_zero_of_comp_eq_zero_of_directed_yoneda φ hdir hsup hepi (i₀ := i₀) ?_
      rw [← Category.assoc, hG₀, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Category.assoc, ι_sigmaProj_ne F (show j ≠ k from fun h ↦ hk (h ▸ hj)), comp_zero]
    have htop : (⊤ : Submodule M) ≤ ⨆ j ∈ G₀, Submodule.range (φ (e.symm j)) := by
      rw [← hsup]; refine iSup_le fun i ↦ ?_
      obtain ⟨G, hG⟩ := exists_finset_eq_sum_sigmaProj F
        (isFinitelyGeneratedFunctor_preadditiveYoneda_obj (Y i)) (φ i ≫ σ)
      have hφi_eq : φ i = ∑ j ∈ G ∩ G₀, (φ i ≫ σ ≫ sigmaProj F j) ≫ φ (e.symm j) := by
        calc φ i = (φ i ≫ σ) ≫ p := by
              rw [Category.assoc, Projective.factorThru_comp, Category.comp_id]
          _ = ∑ j ∈ G, (φ i ≫ σ ≫ sigmaProj F j) ≫ φ (e.symm j) := by
                rw [hG, Preadditive.sum_comp]
                exact Finset.sum_congr rfl fun j _ ↦ by simp [p, Category.assoc]
          _ = ∑ j ∈ G ∩ G₀, (φ i ≫ σ ≫ sigmaProj F j) ≫ φ (e.symm j) := by
                symm; exact Finset.sum_subset Finset.inter_subset_left fun j hj hnot ↦ by
                  rw [hzero j fun h ↦ hnot (Finset.mem_inter.mpr ⟨hj, h⟩), comp_zero, zero_comp]
      rw [hφi_eq]
      exact (range_sum_le_iSup (G ∩ G₀) _).trans (iSup₂_le fun j hj ↦
        (Submodule.range_comp_le _ _).trans
          (le_biSup (fun j ↦ Submodule.range (φ (e.symm j))) (Finset.mem_inter.mp hj).2))
    by_cases hG₀ne : G₀.Nonempty
    · obtain ⟨m, hm⟩ := exists_upper_bound_finset φ e hdir hG₀ne
      have := (Submodule.range_eq_top_iff (φ m)).1 (eq_top_iff.mpr (htop.trans (iSup₂_le hm)))
      exact Or.inr ⟨m, isIso_of_mono_of_epi (φ m)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hG₀ne; subst hG₀ne
      exact Or.inl (isZero_of_bot_eq_top_submodule (le_bot_iff.mp (by simpa using htop)).symm)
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
    rw [← htop]
    exact isCompactElement_range_yoneda (φ i)

end BaseCase

end TauCeti.ModCat
