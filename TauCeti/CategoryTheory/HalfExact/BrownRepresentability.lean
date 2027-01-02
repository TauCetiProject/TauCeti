/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.RepresentedBy
public import TauCeti.CategoryTheory.HalfExact.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import TauCeti.CategoryTheory.HalfExact.WeakColimits
import TauCeti.CategoryTheory.Limits.Types.Products
import TauCeti.CategoryTheory.Limits.WeakLimits.WeakCoequalizers

/-!
# Brown representability for half-exact functors

Let `C` be a category with coproducts and weak pushouts, and `G` a family of objects of `C` that
detects isomorphisms: a morphism `f : X ⟶ Y` is an isomorphism as soon as composition with `f` is a
bijection `(G i ⟶ X) → (G i ⟶ Y)` for every `i`. Suppose that every sequence `X₀ ⟶ X₁ ⟶ ⋯` has a
weak colimit such that every morphism from a `G i` to it factors through a stage. Then every
half-exact contravariant functor `F` to types which takes coproducts to products, and whose values
on the `G i` are small, is representable: there are an object `X` and an element `u` of `F(X)` such
that `f ↦ F(f)(u)` is a bijection `(Y ⟶ X) → F(Y)` for every `Y`.

The family `G` may be indexed by any type that is small relative to the morphisms of `C`, for
instance by `ℕ`.

The categorical form of the theorem is due to Brown and Heller. The form given here is the case
`n = 1` of a theorem of Nguyen, Raptis and Schrade on compactly generated `n`-categories. It is
meant for the homotopy category of connected pointed CW complexes, with the spheres of positive
dimension as `G`. No zero object, group structure or triangulation is used, so this is not a case of
Brown representability for triangulated categories,
`CategoryTheory.Functor.exists_bijective_of_isHomological`.

## The proof

Call `(X, u)` *universal on `G`* if `f ↦ F(f)(u)` is a bijection `(G i ⟶ X) → F(G i)` for every
`i`. Every `(Y, v)` maps to a pair which is universal on `G`: starting from the coproduct of `Y` and
copies of the `G i`, one for each element of `F(G i)`, identify at each step all pairs of morphisms
from a `G i` along which the element has the same pullback, by a weak coequalizer, and pass to the
weak colimit of the sequence. A morphism between pairs universal on `G` is an isomorphism. Apply
the construction to `(Y ⨿ X, (v, u))` to see that `v` is a pullback of `u`, and to a weak
coequalizer of `f, g : Y ⟶ X` with `F(f)(u) = F(g)(u)` to see that `f = g`.

The two steps on weak coequalizers and on weak sequential colimits are in
`TauCeti.CategoryTheory.HalfExact.WeakColimits`.

## Main result

* `CategoryTheory.Functor.IsHalfExact.exists_isRepresentedBy`: the representability theorem.

## References

* E. H. Brown, *Abstract homotopy theory*, Trans. Amer. Math. Soc. 119 (1965), 79–85, Theorem 2.8.
* A. Heller, *On the representability of homotopy functors*, J. London Math. Soc. (2) 23 (1981),
  551–562.
* H. K. Nguyen, G. Raptis, C. Schrade, *Higher weak (co)limits, adjoint functor theorems, and higher
  Brown representability*, arXiv:2103.06003, Theorem 4.2.11.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.E, for the proof in
  the case of CW complexes.
-/

public section

universe w v u

open CategoryTheory Limits Opposite TauCeti

namespace CategoryTheory.Functor

section Construction

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] {F : Cᵒᵖ ⥤ Type w}
  [∀ J : Type v, PreservesLimitsOfShape (Discrete J) F] {ι : Type v} (G : ι → C)

/-- The first stage of the construction: an element `u` over some `X` which pulls back to `v` and of
which every element over every `G i` is a pullback. -/
private lemma exists_surjective [HasBinaryCoproducts C]
    [PreservesLimitsOfShape (Discrete WalkingPair) F] [∀ i, Small.{v} (F.obj (op (G i)))] {Y : C}
    (v : F.obj (op Y)) :
    ∃ (X : C) (u : F.obj (op X)) (h : Y ⟶ X), F.map h.op u = v ∧
      ∀ i, Function.Surjective fun g : G i ⟶ X ↦ F.map g.op u := by
  let A : (Σ i, Shrink.{v} (F.obj (op (G i)))) → C := fun p ↦ G p.1
  obtain ⟨x, hx⟩ := (F.bijective_map_op_sigma_ι A).2 fun p ↦ (equivShrink _).symm p.2
  obtain ⟨u, hu⟩ := (F.bijective_map_op_coprod_inl_coprod_inr Y (∐ A)).2 (v, x)
  obtain ⟨hv, hu⟩ := Prod.ext_iff.1 hu
  dsimp only at hv hu
  refine ⟨Y ⨿ ∐ A, u, coprod.inl, hv, fun i y ↦ ⟨Sigma.ι A ⟨i, equivShrink _ y⟩ ≫ coprod.inr, ?_⟩⟩
  simpa [hu] using (congrFun hx ⟨i, equivShrink _ y⟩).trans (Equiv.symm_apply_apply _ y)

variable [HasWeakPullbacks Cᵒᵖ]

/-- The inductive step of the construction: a morphism `X ⟶ Y` which identifies all morphisms from
some `G i` along which `u` has the same pullback, and an element over `Y` pulling back to `u`. -/
private lemma IsHalfExact.exists_step (hF : F.IsHalfExact) (X : C) (u : F.obj (op X)) :
    ∃ (Y : C) (j : X ⟶ Y) (v : F.obj (op Y)), F.map j.op v = u ∧
      ∀ i (g g' : G i ⟶ X), F.map g.op u = F.map g'.op u → g ≫ j = g' ≫ j := by
  let J := Σ i, {p : (G i ⟶ X) × (G i ⟶ X) // F.map p.1.op u = F.map p.2.op u}
  obtain ⟨Y, j, hj, hd⟩ := exists_weakCoequalizer (A := fun p : J ↦ G p.1)
    (fun p ↦ p.2.val.1) (fun p ↦ p.2.val.2)
  obtain ⟨v, hv⟩ := hF.exists_map_eq_of_weakCoequalizer hj hd u fun p ↦ p.2.property
  exact ⟨Y, j, v, hv, fun i g g' hg ↦ hj ⟨i, (g, g'), hg⟩⟩

/-- The iteration of the inductive step: a sequence `X ⟶ X₀ ⟶ X₁ ⟶ ⋯` and compatible elements over
its objects, the first pulling back to `u`, such that each step identifies all morphisms from some
`G i` along which the element has the same pullback. -/
private lemma IsHalfExact.exists_sequence (hF : F.IsHalfExact) {X : C} (u : F.obj (op X)) :
    ∃ (D : ℕ ⥤ C) (x : ∀ n, F.obj (op (D.obj n))) (k : X ⟶ D.obj 0), F.map k.op (x 0) = u ∧
      (∀ n, F.map (D.map (homOfLE n.le_succ)).op (x (n + 1)) = x n) ∧
      ∀ n i (g g' : G i ⟶ D.obj n), F.map g.op (x n) = F.map g'.op (x n) →
        g ≫ D.map (homOfLE n.le_succ) = g' ≫ D.map (homOfLE n.le_succ) := by
  choose Z j w hw hj using hF.exists_step G
  let S : ℕ → Σ X : C, F.obj (op X) := fun n ↦ Nat.rec ⟨X, u⟩ (fun _ p ↦ ⟨Z p.1 p.2, w p.1 p.2⟩) n
  let D : ℕ ⥤ C := Functor.ofSequence fun n ↦ j (S n).1 (S n).2
  have hD (n : ℕ) : D.map (homOfLE n.le_succ) = j (S n).1 (S n).2 :=
    Functor.ofSequence_map_homOfLE_succ _ n
  refine ⟨D, fun n ↦ (S n).2, 𝟙 X, ConcreteCategory.congr_hom (F.map_id (op X)) u,
    fun n ↦ ?_, fun n i g g' h ↦ ?_⟩
  · rw [hD]
    exact hw _ _
  · rw [hD]
    exact hj _ _ i g g' h

/-- Every element `v` over `Y` is the pullback of an element `u` over some `X` for which
`g ↦ F(g)(u)` is a bijection `(G i ⟶ X) → F(G i)` for every `i`. -/
private lemma IsHalfExact.exists_hom_bijective [HasBinaryCoproducts C]
    [PreservesLimitsOfShape (Discrete WalkingPair) F] (hF : F.IsHalfExact)
    (hseq : ∀ D : ℕ ⥤ C, ∃ c : Cocone D,
      (∀ s : Cocone D, ∃ d : c.pt ⟶ s.pt, ∀ n, c.ι.app n ≫ d = s.ι.app n) ∧
      ∀ i (g : G i ⟶ c.pt), ∃ (n : ℕ) (g' : G i ⟶ D.obj n), g' ≫ c.ι.app n = g)
    [∀ i, Small.{v} (F.obj (op (G i)))] {Y : C} (v : F.obj (op Y)) :
    ∃ (X : C) (u : F.obj (op X)) (h : Y ⟶ X), F.map h.op u = v ∧
      ∀ i, Function.Bijective fun g : G i ⟶ X ↦ F.map g.op u := by
  obtain ⟨X₀, u₀, h₀, hv, hu₀⟩ := exists_surjective G v
  obtain ⟨D, x, k, hk, hx, hD⟩ := hF.exists_sequence G u₀
  obtain ⟨c, hc, hG⟩ := hseq D
  have := hasCoproductsOfShape_of_small.{v} C ℕ
  have : PreservesLimitsOfShape (Discrete ℕ) F :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{v}) F
  obtain ⟨u, hu⟩ := hF.exists_map_ι_eq c hc x hx
  have hN (N : ℕ) {A : C} (p : A ⟶ D.obj N) : F.map (p ≫ c.ι.app N).op u = F.map p.op (x N) := by
    rw [op_comp, map_comp_apply, hu]
  refine ⟨c.pt, u, h₀ ≫ k ≫ c.ι.app 0, by simp [hu, hk, hv],
    fun i ↦ ⟨fun g g' hg ↦ ?_, fun y ↦ ?_⟩⟩
  · -- Two morphisms `G i ⟶ X` factor through a common stage, and the next step identifies them.
    obtain ⟨n, p, rfl⟩ := hG i g
    obtain ⟨m, p', rfl⟩ := hG i g'
    obtain ⟨N, hn, hm⟩ : ∃ N, n ≤ N ∧ m ≤ N := ⟨_, le_max_left n m, le_max_right n m⟩
    rw [← c.w (homOfLE hn), ← c.w (homOfLE hm), ← Category.assoc, ← Category.assoc] at hg ⊢
    have h := hD N i _ _ ((hN N _).symm.trans (hg.trans (hN N _)))
    simpa only [Category.assoc, c.w] using h =≫ c.ι.app (N + 1)
  · obtain ⟨g, hg⟩ := hu₀ i y
    exact ⟨g ≫ k ≫ c.ι.app 0, by simp [hu, hk, hg]⟩

/-- Brown representability for a family `G` indexed by a type in the universe of the morphisms. -/
private lemma IsHalfExact.exists_isRepresentedBy_of_type [∀ i, Small.{v} (F.obj (op (G i)))]
    (hF : F.IsHalfExact)
    (hG : (ObjectProperty.ofObj G).IsDetecting)
    (hseq : ∀ D : ℕ ⥤ C, ∃ c : Cocone D,
      (∀ s : Cocone D, ∃ d : c.pt ⟶ s.pt, ∀ n, c.ι.app n ≫ d = s.ι.app n) ∧
      ∀ i (g : G i ⟶ c.pt), ∃ (n : ℕ) (g' : G i ⟶ D.obj n), g' ≫ c.ι.app n = g) :
    ∃ (X : C) (u : F.obj (op X)), F.IsRepresentedBy u := by
  have := hasFiniteCoproducts_of_hasCoproducts.{v} C
  have : PreservesLimitsOfShape (Discrete WalkingPair) F :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{v}) F
  -- A morphism between two pairs which are universal on `G` is an isomorphism.
  have key {X X' : C} {u : F.obj (op X)} {u' : F.obj (op X')} (k : X ⟶ X')
      (hk : F.map k.op u' = u) (hu : ∀ i, Function.Bijective fun g : G i ⟶ X ↦ F.map g.op u)
      (hu' : ∀ i, Function.Bijective fun g : G i ⟶ X' ↦ F.map g.op u') : IsIso k := by
    refine hG k fun _ ⟨i⟩ ↦ (Function.bijective_iff_existsUnique _).1
      ((Function.Bijective.of_comp_iff' (hu' i) _).1 ?_)
    simpa [Function.comp_def, hk] using hu i
  obtain ⟨x₀, -⟩ := (F.bijective_map_op_sigma_ι fun i : PEmpty.{v + 1} ↦ i.elim).2 fun i ↦ i.elim
  obtain ⟨X, u, -, -, hu⟩ := hF.exists_hom_bijective G hseq x₀
  refine ⟨X, u, ⟨fun {Y} ↦ ⟨fun f g hfg ↦ ?_, fun v ↦ ?_⟩⟩⟩
  · obtain ⟨Q, q, hq, hd⟩ := exists_weakCoequalizer (fun _ : PUnit.{v + 1} ↦ f) (fun _ ↦ g)
    obtain ⟨x, hx⟩ := hF.exists_map_eq_of_weakCoequalizer hq hd u fun _ ↦ hfg
    obtain ⟨X', u', h, hh, hu'⟩ := hF.exists_hom_bijective G hseq x
    have := key (q ≫ h) (by simp [hh, hx]) hu hu'
    exact (cancel_mono (q ≫ h)).1 (by rw [reassoc_of% hq ⟨⟩])
  · obtain ⟨w, hw⟩ := (F.bijective_map_op_coprod_inl_coprod_inr Y X).2 (v, u)
    obtain ⟨hv, hw⟩ := Prod.ext_iff.1 hw
    dsimp only at hv hw
    obtain ⟨X', u', h, hh, hu'⟩ := hF.exists_hom_bijective G hseq w
    obtain ⟨l, -, hl⟩ := (key (coprod.inr ≫ h) (by simp [hh, hw]) hu hu').out
    have hl' : F.map l.op u = u' := by
      simp [← hw, ← hh, ← map_comp_apply, ← op_comp, hl]
    exact ⟨coprod.inl ≫ h ≫ l, by simp [hl', hh, hv]⟩

end Construction

/-- **Brown representability for half-exact functors.** Let `C` be a category with coproducts and
weak pushouts, `G` a small family of objects detecting isomorphisms, and suppose that every sequence
in `C` has a weak colimit such that every morphism from a `G i` to it factors through a stage. Let
`F` be a half-exact contravariant functor to types taking coproducts to products, with small values
on the `G i`. Then `F` has a universal element: there are an object `X` and an element `u` of `F(X)`
such that `f ↦ F(f)(u)` is a bijection `(Y ⟶ X) → F(Y)` for every object `Y`. By
`CategoryTheory.Functor.IsRepresentable.iff_exists_isRepresentedBy` this says that `F` is
representable; the converse is `CategoryTheory.Functor.RepresentableBy.isHalfExact`. -/
theorem IsHalfExact.exists_isRepresentedBy {C : Type u} [Category.{v} C] [HasCoproducts.{v} C]
    [HasWeakPullbacks Cᵒᵖ] {F : Cᵒᵖ ⥤ Type w} [∀ J : Type v, PreservesLimitsOfShape (Discrete J) F]
    {ι : Type*} [Small.{v} ι] {G : ι → C} [∀ i, Small.{v} (F.obj (op (G i)))] (hF : F.IsHalfExact)
    (hG : (ObjectProperty.ofObj G).IsDetecting)
    (hseq : ∀ D : ℕ ⥤ C, ∃ c : Cocone D,
      (∀ s : Cocone D, ∃ d : c.pt ⟶ s.pt, ∀ n, c.ι.app n ≫ d = s.ι.app n) ∧
      ∀ i (g : G i ⟶ c.pt), ∃ (n : ℕ) (g' : G i ⟶ D.obj n), g' ≫ c.ι.app n = g) :
    ∃ (X : C) (u : F.obj (op X)), F.IsRepresentedBy u :=
  have (i : Shrink.{v} ι) : Small.{v} (F.obj (op ((G ∘ (equivShrink.{v} ι).symm) i))) :=
    inferInstanceAs (Small.{v} (F.obj (op (G ((equivShrink.{v} ι).symm i)))))
  hF.exists_isRepresentedBy_of_type (G ∘ (equivShrink.{v} ι).symm)
    (hG.of_le fun _ ⟨i⟩ ↦ by
      simpa using ObjectProperty.ofObj_apply (G ∘ (equivShrink.{v} ι).symm) (equivShrink.{v} ι i))
    fun D ↦ (hseq D).imp fun _ h ↦ ⟨h.1, fun i ↦ h.2 _⟩

end CategoryTheory.Functor
