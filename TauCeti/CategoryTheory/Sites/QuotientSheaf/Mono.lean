/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Map
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.RegularEpi
import Mathlib.CategoryTheory.Sites.Subcanonical
import TauCeti.CategoryTheory.Sites.Canonical
import TauCeti.CategoryTheory.Sites.EpiMono

/-!
# Monomorphisms of quotient sheaves

Let `J` be a subcanonical Grothendieck topology on a category `C`, let `s t : R ⟶ U` and
`s' t' : R' ⟶ V` be pre-relations, and let `a : U ⟶ V` and `r : R ⟶ R'` be compatible with them.
This file characterises when the induced morphism `U/R ⟶ V/R'` of quotient sheaves
(`TauCeti.CategoryTheory.quotientSheaf.map`) is a monomorphism: for equivalence relations, this
holds exactly when `R` is the inverse image of `R'` under `a × a`, that is, when two morphisms into
`U` are related by `R` as soon as their composites with `a` are related by `R'`.

In particular, for an equivalence relation `R` on `U` and an arbitrary morphism `g : U' ⟶ U`, not
necessarily a covering, the quotient of the restricted relation `R' = R ×_{U × U} (U' × U')` is a
subsheaf of `U/R`. If `g` is a monomorphism and `U'` is stable under `R`, then the inverse image of
this subsheaf in `U` is `U'`. This is how an `R`-stable open subspace of `U` gives an open
subsheaf of `U/R`.

## Main results

* `TauCeti.CategoryTheory.quotientSheaf.mono_map_of_factor`: the induced morphism is a monomorphism
  if `R` contains the inverse image of the equivalence relation `R'`.
* `TauCeti.CategoryTheory.quotientSheaf.exists_factor_of_mono_map`: the converse, for an
  equivalence relation `R`.
* `TauCeti.CategoryTheory.quotientSheaf.mono_map_iff`: the criterion for two equivalence relations.
* `TauCeti.CategoryTheory.quotientSheaf.mono_map_restrictRel`: the quotient of a restricted relation
  is a subsheaf of the quotient.
* `TauCeti.CategoryTheory.quotientSheaf.exists_isPullback_map_restrictRel`: the inverse image in `U`
  of the subsheaf given by any `g : U' ⟶ U` is the image of `U' ×_U R ⟶ U`, when this map is a
  covering of a subobject of `U`.
* `TauCeti.CategoryTheory.quotientSheaf.isPullback_map_restrictRel`: the inverse image in `U` of the
  subsheaf given by an `R`-stable subobject `U'` is `U'`.

## References

* [Stacks Project, Lemma 39.20.5](https://stacks.math.columbia.edu/tag/045Z): its first assertion is
  the injectivity of `U'/R' ⟶ U/R` for the restriction of a pre-equivalence relation, for schemes
  and the fppf topology. Here `mono_map_restrictRel` proves it for equivalence relations on a
  subcanonical site, and `mono_map_iff` is a criterion for general induced morphisms between
  quotients by equivalence relations.
* [Stacks Project, Lemma 39.20.4](https://stacks.math.columbia.edu/tag/045Y): when two sections
  agree in the quotient.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [J.Subcanonical]
  [HasSheafify J (Type (max v w))] {R U R' V : C} {s t : R ⟶ U} {s' t' : R' ⟶ V}

/-- Let `(t', s')` be an equivalence relation on `V`. If every pair `x y : T ⟶ U` for which
`(x ≫ a, y ≫ a)` factors through `(t', s')` factors through `(t, s)`, then the morphism
`U/R ⟶ V/R'` induced by `a` and `r` is a monomorphism. The pre-relation `(t, s)` is arbitrary. -/
theorem quotientSheaf.mono_map_of_factor (h' : IsEquivalenceRelation t' s') (a : U ⟶ V)
    (r : R ⟶ R') (hs : r ≫ s' = s ≫ a) (ht : r ≫ t' = t ≫ a)
    (hR : ∀ ⦃T : C⦄ (x y : T ⟶ U), (∃ e : T ⟶ R', e ≫ t' = x ≫ a ∧ e ≫ s' = y ≫ a) →
      ∃ e : T ⟶ R, e ≫ t = x ∧ e ≫ s = y) :
    Mono (quotientSheaf.map.{w} J a r hs ht) := by
  have hπ : Sheaf.IsLocallySurjective (quotientSheaf.π.{w} J s t) :=
    quotientSheaf.isLocallySurjective_π
  refine Sheaf.mono_of_injective _ fun X α β hαβ ↦ ?_
  -- It suffices to compare `α` and `β` on a covering sieve on which both lift to `U`.
  refine (((isSheaf_iff_isSheaf_of_type _ _).1 (quotientSheaf.{w} J s t).property _
    (J.intersection_covering (hπ.imageSieve_mem α) (hπ.imageSieve_mem β))).isSeparatedFor).ext
    fun Y g hg ↦ ?_
  have lift (γ : (quotientSheaf.{w} J s t).obj.obj X)
      (hγ : Presheaf.imageSieve (quotientSheaf.π.{w} J s t).hom γ g) :
      ∃ x : Y ⟶ U, (quotientSheaf.{w} J s t).obj.map g.op γ =
        J.uliftYonedaEquiv (J.uliftYoneda.{w}.map x ≫ quotientSheaf.π.{w} J s t) := by
    obtain ⟨z, hz⟩ := hγ
    obtain ⟨x, hx⟩ := J.uliftYoneda.{w}.map_surjective (J.uliftYonedaEquiv.symm z)
    exact ⟨x, by rw [J.uliftYonedaEquiv_comp, hx, Equiv.apply_symm_apply, hz]⟩
  obtain ⟨x, hx⟩ := lift α hg.1
  obtain ⟨y, hy⟩ := lift β hg.2
  -- The images of the two lifts in `V/R'` agree, because those of `α` and `β` do.
  have hxy : (J.uliftYoneda.{w}.map x ≫ quotientSheaf.π.{w} J s t) ≫
      quotientSheaf.map.{w} J a r hs ht =
        (J.uliftYoneda.{w}.map y ≫ quotientSheaf.π.{w} J s t) ≫
          quotientSheaf.map.{w} J a r hs ht := by
    apply J.uliftYonedaEquiv.injective
    simp only [J.uliftYonedaEquiv_comp _ (quotientSheaf.map.{w} J a r hs ht), ← hx, ← hy,
      NatTrans.naturality_apply, hαβ]
  simp only [Category.assoc, quotientSheaf.π_map, ← Functor.map_comp_assoc] at hxy
  -- Hence the lifts are related by `R'` in `V`, and by hypothesis by `R` in `U`.
  obtain ⟨e, hex, hey⟩ := hR x y ((quotientSheaf.uliftYoneda_map_π_eq_iff.{w} (J := J) h').1 hxy)
  rw [hx, hy, quotientSheaf.uliftYoneda_map_π_eq_of_factor.{w} (J := J) e hex hey]

/-- Let `(t, s)` be an equivalence relation on `U`. If the morphism `U/R ⟶ V/R'` induced by `a` and
`r` is a monomorphism, then every pair `x y : T ⟶ U` for which `(x ≫ a, y ≫ a)` factors through
`(t', s')` factors through `(t, s)`. The pre-relation `(t', s')` is arbitrary. -/
theorem quotientSheaf.exists_factor_of_mono_map (h : IsEquivalenceRelation t s) (a : U ⟶ V)
    (r : R ⟶ R') (hs : r ≫ s' = s ≫ a) (ht : r ≫ t' = t ≫ a)
    [Mono (quotientSheaf.map.{w} J a r hs ht)] {T : C} {x y : T ⟶ U} (e : T ⟶ R')
    (hex : e ≫ t' = x ≫ a) (hey : e ≫ s' = y ≫ a) : ∃ e : T ⟶ R, e ≫ t = x ∧ e ≫ s = y := by
  refine (quotientSheaf.uliftYoneda_map_π_eq_iff.{w} (J := J) h).1 ?_
  rw [← cancel_mono (quotientSheaf.map.{w} J a r hs ht)]
  simpa only [Category.assoc, quotientSheaf.π_map, Functor.map_comp] using
    quotientSheaf.uliftYoneda_map_π_eq_of_factor.{w} (J := J) e hex hey

/-- For equivalence relations `(t, s)` on `U` and `(t', s')` on `V`, the morphism `U/R ⟶ V/R'`
induced by `a` and `r` is a monomorphism if and only if every pair `x y : T ⟶ U` for which
`(x ≫ a, y ≫ a)` factors through `(t', s')` factors through `(t, s)`. -/
theorem quotientSheaf.mono_map_iff
    (h : IsEquivalenceRelation t s) (h' : IsEquivalenceRelation t' s') (a : U ⟶ V) (r : R ⟶ R')
    (hs : r ≫ s' = s ≫ a) (ht : r ≫ t' = t ≫ a) :
    Mono (quotientSheaf.map.{w} J a r hs ht) ↔
      ∀ ⦃T : C⦄ (x y : T ⟶ U), (∃ e : T ⟶ R', e ≫ t' = x ≫ a ∧ e ≫ s' = y ≫ a) →
        ∃ e : T ⟶ R, e ≫ t = x ∧ e ≫ s = y :=
  ⟨fun _ _ _ _ ⟨e, hex, hey⟩ ↦
    quotientSheaf.exists_factor_of_mono_map.{w} (J := J) h a r hs ht e hex hey,
    quotientSheaf.mono_map_of_factor h' a r hs ht⟩

section Restrict

variable [IsEquivalenceRelation t s] {U' : C} (g : U' ⟶ U) [HasPullback g t]
  [HasPullback (pullback.snd g t ≫ s) g]

/-- For an equivalence relation `(t, s)` on `U` and an arbitrary morphism `g : U' ⟶ U`, the quotient
sheaf of the restriction `R' = R ×_{U × U} (U' × U')` of the relation along `g` is a subsheaf of
`U/R` (for schemes and the fppf topology, Stacks, Lemma 39.20.5 (045Z)). -/
instance quotientSheaf.mono_map_restrictRel :
    Mono (quotientSheaf.map.{w} J g (restrictRel.proj g t s) (restrictRel.proj_p₂ g t s)
      (restrictRel.proj_p₁ g t s)) :=
  quotientSheaf.mono_map_of_factor ‹_› g _ _ _ fun _ x y ⟨e, hex, hey⟩ ↦
    ⟨restrictRel.lift x y e hex hey, restrictRel.lift_fst .., restrictRel.lift_snd ..⟩

/-- Let `(t, s)` be an equivalence relation on `U` and let `g : U' ⟶ U` be a morphism. Suppose that
the map `U' ×_U R ⟶ U`, `(u', r) ↦ s r` with `g u' = t r`, whose image is the set of points related
to a point of `U'`, factors as a `J`-covering `c : U' ×_U R ⟶ W` followed by a monomorphism
`i : W ⟶ U`. Then the inverse image in `U` of the subsheaf `U'/R'` of `U/R` is `W`, where `R'` is
the restriction of the relation along `g`. -/
theorem quotientSheaf.exists_isPullback_map_restrictRel {W : C} (i : W ⟶ U) [Mono i]
    (c : pullback g t ⟶ W) (hc : c ≫ i = pullback.snd g t ≫ s)
    (hcov : Sieve.generate (Presieve.singleton c) ∈ J W) :
    ∃ p, IsPullback (J.uliftYoneda.{w}.map i) p (quotientSheaf.π J s t)
      (quotientSheaf.map.{w} J g (restrictRel.proj g t s) (restrictRel.proj_p₂ g t s)
        (restrictRel.proj_p₁ g t s)) := by
  set m := quotientSheaf.map.{w} J g (restrictRel.proj g t s) (restrictRel.proj_p₂ g t s)
    (restrictRel.proj_p₁ g t s)
  set π' := quotientSheaf.π.{w} J (restrictRel.snd g t s) (restrictRel.fst g t s)
  have w : J.uliftYoneda.{w}.map g ≫ quotientSheaf.π J s t = π' ≫ m :=
    (quotientSheaf.π_map ..).symm
  have hP := IsPullback.of_hasPullback (quotientSheaf.π.{w} J s t) m
  -- The orbit `U' ×_U R` of `U'` maps onto the inverse image, by base change of `π'`.
  have hk : IsPullback (J.uliftYoneda.{w}.map (pullback.snd g t) ≫ J.uliftYoneda.{w}.map s)
      (J.uliftYoneda.{w}.map (pullback.fst g t)) (quotientSheaf.π.{w} J s t) (π' ≫ m) :=
    w ▸ (((IsPullback.of_hasPullback g t).map J.uliftYoneda.{w}).paste_vert
      (quotientSheaf.kernelPair.{w} (J := J) ‹IsEquivalenceRelation t s›)).flip
  let q := hP.lift _ _ (hk.w.trans (Category.assoc _ _ _).symm)
  have hq : IsPullback q (J.uliftYoneda.{w}.map (pullback.fst g t)) (pullback.snd _ _) π' :=
    IsPullback.of_right (by rwa [hP.lift_fst]) (hP.lift_snd _ _ _) hP
  have : Epi q := (MorphismProperty.epimorphisms _).of_isPullback hq.flip
    (MorphismProperty.epimorphisms.infer_property π')
  -- So does `h_W`, by the lifting property of the epimorphism `h_c` of sheaves, which is strong.
  have : Epi (J.uliftYoneda.{w}.map c) := (Sheaf.isLocallySurjective_iff_epi _).1
    (Sheaf.isLocallySurjective_uliftYoneda_map_of_mem hcov)
  have : StrongEpi (J.uliftYoneda.{w}.map c) := strongEpi_of_epi _
  have sq : CommSq q (J.uliftYoneda.{w}.map c) (pullback.fst (quotientSheaf.π.{w} J s t) m)
      (J.uliftYoneda.{w}.map i) :=
    ⟨by simp only [q, hP.lift_fst, ← Functor.map_comp, hc]⟩
  -- This map is a monomorphism, since `i` is one.
  have : Mono (sq.lift ≫ pullback.fst (quotientSheaf.π.{w} J s t) m) := by
    rw [sq.fac_right]
    infer_instance
  have : Mono sq.lift := mono_of_mono _ (pullback.fst _ _)
  have : Epi sq.lift := epi_of_epi_fac sq.fac_left
  have : IsIso sq.lift := isIso_of_mono_of_epi _
  exact ⟨sq.lift ≫ pullback.snd _ _, .of_iso_pullback
    ⟨by rw [Category.assoc, ← hP.w, sq.fac_right_assoc]⟩ (asIso sq.lift) sq.fac_right rfl⟩

/-- Let `(t, s)` be an equivalence relation on `U` and let `g : U' ⟶ U` be a monomorphism such that
`U'` is stable under the relation: a morphism into `U` that is related to one that factors through
`g` factors through `g`. Then the inverse image in `U` of the subsheaf `U'/R'` of `U/R` is `U'`,
where `R'` is the restriction of the relation along `g`. -/
theorem quotientSheaf.isPullback_map_restrictRel [Mono g]
    (hg : ∀ ⦃T : C⦄ (e : T ⟶ R) (x : T ⟶ U'), e ≫ t = x ≫ g → ∃ y : T ⟶ U', y ≫ g = e ≫ s) :
    IsPullback (J.uliftYoneda.{w}.map g)
      (quotientSheaf.π J (restrictRel.snd g t s) (restrictRel.fst g t s)) (quotientSheaf.π J s t)
      (quotientSheaf.map.{w} J g (restrictRel.proj g t s) (restrictRel.proj_p₂ g t s)
        (restrictRel.proj_p₁ g t s)) := by
  -- By stability the orbit map factors through `g`, and by reflexivity it is a split epimorphism
  -- onto `U'`, hence a covering.
  obtain ⟨c, hc⟩ := hg (pullback.snd g t) (pullback.fst g t) pullback.condition.symm
  obtain ⟨e, het, hes⟩ := Rel.ofPairHom_iff.1
    ((‹IsEquivalenceRelation t s›.equivalence_ofPairHom U').refl g)
  have hec : pullback.lift (𝟙 U') e (by simp [het]) ≫ c = 𝟙 U' := by
    simp [← cancel_mono g, hc, hes]
  have hcov : Sieve.generate (Presieve.singleton c) ∈ J U' := by
    convert J.top_mem U'
    rw [← Sieve.id_mem_iff_eq_top]
    exact ⟨_, _, c, ⟨⟩, hec⟩
  obtain ⟨p, hp⟩ := quotientSheaf.exists_isPullback_map_restrictRel.{w} g g c hc hcov
  have : p = quotientSheaf.π J (restrictRel.snd g t s) (restrictRel.fst g t s) := by
    rw [← cancel_mono (quotientSheaf.map.{w} J g (restrictRel.proj g t s)
      (restrictRel.proj_p₂ g t s) (restrictRel.proj_p₁ g t s)), ← hp.w, quotientSheaf.π_map]
  rwa [← this]

end Restrict

end TauCeti.CategoryTheory
