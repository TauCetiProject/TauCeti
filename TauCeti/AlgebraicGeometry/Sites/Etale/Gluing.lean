/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.AlgebraicGeometry.Over.Opens
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.AlgebraicGeometry.Sites.Zariski.Pair
import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Gluing along an open and an étale neighbourhood of its complement

Let `W` be an open subscheme of a scheme `T` and `f : V ⟶ T` an étale morphism that is an
isomorphism over the complement of `W`: there is a morphism `i : Y ⟶ T` whose image contains
`T ∖ W` and for which the base change `V ×_T Y ⟶ Y` of `f` is an isomorphism, for example the
inclusion of a closed subscheme with underlying set `T ∖ W`. The square formed by `W`, `V`, `T` and
`W ×_T V` is then an elementary distinguished square of the Nisnevich topology.

For a topology `J` on schemes finer than the étale topology, sections of a sheaf on the big site
`J.over S` over `W` and over `V` that agree on `W ×_T V` glue uniquely to a section over `T`
(`AlgebraicGeometry.Scheme.existsUnique_map_eq_of_etale`). No agreement on `V ×_T V` has to be
required, because `V ×_T V` is covered by its diagonal, which is open, and the preimage of `W`
(`AlgebraicGeometry.Scheme.mem_range_diagonal_of_mono_pullback_snd`).

For an open immersion `f` this is gluing along two opens
(`AlgebraicGeometry.Scheme.existsUnique_map_eq_of_sup_eq_top`).
-/

public section

open CategoryTheory Limits Opposite

universe w u

namespace AlgebraicGeometry.Scheme

/-- Let `f : V ⟶ T` be a morphism whose base change along `i : Y ⟶ T` is a monomorphism. Then every
point of `V ×_T V` lying over the image of `i` lies on the diagonal. -/
theorem mem_range_diagonal_of_mono_pullback_snd {V T Y : Scheme.{u}} (f : V ⟶ T) (i : Y ⟶ T)
    [Mono (pullback.snd f i)] {x : ↥(pullback f f)}
    (hx : (pullback.fst f f ≫ f) x ∈ Set.range i) : x ∈ Set.range (pullback.diagonal f) := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨w, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
  let q := pullback.fst (pullback.fst f f ≫ f) i
  have hq : q ≫ pullback.fst f f = q ≫ pullback.snd f f := by
    have h₁ : (q ≫ pullback.fst f f) ≫ f = pullback.snd (pullback.fst f f ≫ f) i ≫ i :=
      (Category.assoc _ _ _).trans pullback.condition
    have h₂ : (q ≫ pullback.snd f f) ≫ f = pullback.snd (pullback.fst f f ≫ f) i ≫ i :=
      (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) pullback.condition.symm).trans
        ((Category.assoc _ _ _).symm.trans h₁))
    have h := (cancel_mono (pullback.snd f i)).1
      ((pullback.lift_snd _ _ h₁).trans (pullback.lift_snd _ _ h₂).symm)
    simpa only [pullback.lift_fst] using congrArg (· ≫ pullback.fst f i) h
  have hd : (q ≫ pullback.fst f f) ≫ pullback.diagonal f = q := by
    ext1
    · simp
    · simpa using hq
  exact ⟨(q ≫ pullback.fst f f) w, by rw [← Scheme.Hom.comp_apply, hd]⟩

/-- **Gluing along an open and an étale neighbourhood of its complement.** Let `J` be a topology on
schemes finer than the étale topology, `P` a sheaf on the big site `J.over S`, `W` an open of an
`S`-scheme `T`, and `f : V ⟶ T` an étale morphism whose base change along a morphism `i : Y ⟶ T`
with image containing `T ∖ W` is an isomorphism. Sections of `P` over `W` and over `V` that agree on
every `S`-scheme mapping compatibly to both are the restrictions of a unique section over `T`. -/
theorem existsUnique_map_eq_of_etale {J : GrothendieckTopology Scheme.{u}}
    (hJ : etaleTopology ≤ J) {S : Scheme.{u}} {P : (Over S)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (J.over S) P) {T V : Over S} (W : T.left.Opens) (f : V ⟶ T)
    [Etale f.left] {Y : Scheme.{u}} (i : Y ⟶ T.left) (hi : (W : Set T.left)ᶜ ⊆ Set.range i)
    [IsIso (pullback.snd f.left i)] (s₁ : P.obj (op (overOpens T W))) (s₂ : P.obj (op V))
    (h : ∀ ⦃X : Over S⦄ (k₁ : X ⟶ overOpens T W) (k₂ : X ⟶ V),
      k₁ ≫ overOpensι T W = k₂ ≫ f → P.map k₁.op s₁ = P.map k₂.op s₂) :
    ∃! t : P.obj (op T), P.map (overOpensι T W).op t = s₁ ∧ P.map f.op t = s₂ := by
  have hmap {A B C : Over S} (a : A ⟶ B) (b : B ⟶ C) (x : P.obj (op C)) :
      P.map a.op (P.map b.op x) = P.map (a ≫ b).op x := by
    rw [op_comp, P.map_comp]
    -- composition in the category of types is composition of functions
    rfl
  -- two morphisms to `V` over `T` pull `s₂` back to the same section
  have hV ⦃X : Over S⦄ (k₁ k₂ : X ⟶ V) (hk : k₁ ≫ f = k₂ ≫ f) :
      P.map k₁.op s₂ = P.map k₂.op s₂ := by
    let d : X.left ⟶ pullback f.left f.left :=
      pullback.lift k₁.left k₂.left (by simpa using congrArg CommaMorphism.left hk)
    let W₁ : X.left.Opens := d ⁻¹ᵁ (pullback.diagonal f.left).opensRange
    let W₂ : X.left.Opens := (k₁ ≫ f).left ⁻¹ᵁ W
    have hW : W₁ ⊔ W₂ = ⊤ := by
      refine eq_top_iff.2 fun x _ ↦ TopologicalSpace.Opens.mem_sup.2 ?_
      by_cases hx : (k₁ ≫ f).left x ∈ W
      · exact .inr hx
      · refine .inl (mem_range_diagonal_of_mono_pullback_snd f.left i ?_)
        rw [← Scheme.Hom.comp_apply, pullback.lift_fst_assoc, ← Over.comp_left]
        exact hi hx
    have h₁ : overOpensι X W₁ ≫ k₂ = overOpensι X W₁ ≫ k₁ := by
      let l := IsOpenImmersion.lift (pullback.diagonal f.left) (W₁.ι ≫ d) (by
        rintro _ ⟨x, rfl⟩
        exact x.property)
      have hl : l ≫ pullback.diagonal f.left = W₁.ι ≫ d := IsOpenImmersion.lift_fac _ _ _
      have hl₁ := congrArg (· ≫ pullback.fst f.left f.left) hl
      have hl₂ := congrArg (· ≫ pullback.snd f.left f.left) hl
      simp only [d, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
        pullback.lift_fst, pullback.lift_snd] at hl₁ hl₂
      exact Over.OverMorphism.ext (hl₂.symm.trans hl₁)
    let l : overOpens X W₂ ⟶ overOpens T W := overOpensMap (k₁ ≫ f) le_rfl
    have hl : l ≫ overOpensι T W = overOpensι X W₂ ≫ k₁ ≫ f := overOpensMap_comp_overOpensι _ _
    have h₂ : P.map (overOpensι X W₂ ≫ k₁).op s₂ = P.map (overOpensι X W₂ ≫ k₂).op s₂ :=
      (h l _ (hl.trans (Category.assoc _ _ _).symm)).symm.trans
        (h l _ (by rw [hl, hk, Category.assoc]))
    refine (existsUnique_map_eq_of_sup_eq_top (zariskiTopology_le_etaleTopology.trans hJ) hP hW
      (P.map (overOpensι X W₁ ≫ k₁).op s₂) (P.map (overOpensι X W₂ ≫ k₁).op s₂)
      fun A a b hab ↦ ?_).unique ⟨hmap _ _ _, hmap _ _ _⟩ ⟨?_, ?_⟩
    · rw [hmap, hmap, reassoc_of% hab]
    · rw [hmap, h₁]
    · rw [hmap, h₂]
  let g : ∀ k, pairFunction (overOpens T W) V k ⟶ T :=
    fun k ↦ WalkingPair.casesOn k (overOpensι T W) f
  have hg : Sieve.ofArrows (fun k ↦ (pairFunction (overOpens T W) V k).left)
      (fun k ↦ (g k).left) ∈ J T.left := by
    refine hJ _ (Precoverage.generate_mem_toGrothendieck
      ((ofArrows_mem_precoverage_iff _).2 ⟨fun x ↦ ?_, ?_⟩))
    · by_cases hx : x ∈ W
      · exact ⟨.left, ⟨x, hx⟩, rfl⟩
      · obtain ⟨y, rfl⟩ := hi hx
        obtain ⟨z, rfl⟩ := (pullback.snd f.left i).surjective y
        refine ⟨.right, pullback.fst f.left i z, ?_⟩
        exact (Scheme.Hom.comp_apply _ _ z).symm.trans
          ((congrArg (fun φ : pullback f.left i ⟶ T.left ↦ φ z) pullback.condition).trans
            (Scheme.Hom.comp_apply _ _ z))
    · rintro (_ | _)
      · exact inferInstanceAs (Etale (overOpensι T W).left)
      · exact inferInstanceAs (Etale f.left)
  obtain ⟨t, ht, huniq⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    (hP.isSheafFor_ofArrows_over g hg) (fun k ↦ WalkingPair.casesOn k s₁ s₂) (by
      rintro (_ | _) (_ | _) X k₁ k₂ hk
      · exact congrArg (fun k ↦ P.map (Quiver.Hom.op k) s₁)
          ((cancel_mono (overOpensι T W)).1 hk)
      · exact h k₁ k₂ hk
      · exact (h k₂ k₁ hk.symm).symm
      · exact hV k₁ k₂ hk)
  exact ⟨t, ⟨ht .left, ht .right⟩,
    fun t' ht' ↦ huniq t' (by rintro (_ | _); exacts [ht'.1, ht'.2])⟩

end AlgebraicGeometry.Scheme
