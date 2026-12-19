/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Sites.EpiMono
public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Represented

/-!
# Base change of a quotient sheaf

Let `J` be a subcanonical Grothendieck topology on a category `C`, let `s t : R ⟶ U` be an
equivalence relation on `U` (Mathlib's `IsEquivalenceRelation t s`), let `q : U ⟶ B` be invariant,
`t ≫ q = s ≫ q`, and let `f : T ⟶ B` be any morphism. Write `U' = U ×_B T` and `R' = R ×_B T`,
given by pullback squares, with the induced pair `t' s' : R' ⟶ U'`. This file shows that the
quotient sheaf of `R'` on `U'` is the base change of the quotient sheaf of `R` on `U`:
`U'/R' ≅ (U/R) ×_{h_B} h_T`, compatibly with the projections from `h_{U'}`.

The statement is used to compute charts of a quotient `U/R` over a representable base `T`: the
chart `U' → T` of the base change is presented by `R'`.

## Main definitions

* `TauCeti.CategoryTheory.quotientSheaf.toBaseChange`: the map `h_{U'} ⟶ (U/R) ×_{h_B} h_T`.
* `TauCeti.CategoryTheory.quotientSheaf.baseChangeIso`: the isomorphism
  `U'/R' ≅ (U/R) ×_{h_B} h_T`.

## Main results

* `TauCeti.CategoryTheory.quotientSheaf.isPullback_toBaseChange`: `h_{U'} ⟶ (U/R) ×_{h_B} h_T`
  is the base change of `π : h_U ⟶ U/R`.
* `TauCeti.CategoryTheory.quotientSheaf.epi_toBaseChange`: the map `toBaseChange` is an
  epimorphism.
* `TauCeti.CategoryTheory.quotientSheaf.isKernelPair_toBaseChange`: `h_{R'} ⇉ h_{U'}` is the
  kernel pair of `toBaseChange`.
* `TauCeti.CategoryTheory.quotientSheaf.π_baseChangeIso_hom`: the isomorphism `baseChangeIso`
  is compatible with the projection `h_{U'} ⟶ U'/R'`.

## Implementation notes

The proof is categorical. Epimorphisms of sheaves are stable under pullback, so `toBaseChange`,
the base change of the projection `π`, is an epimorphism; its kernel pair is the base change of
the kernel pair `h_R ⇉ h_U` of `π`, which is `h_{R'} ⇉ h_{U'}`. An epimorphism of sheaves with
kernel pair `h_{R'} ⇉ h_{U'}` identifies its target with the quotient sheaf
(`TauCeti.CategoryTheory.quotientSheaf.isIso_desc_of_isKernelPair`).

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343 (2017), Proposition 11.4 (fibre
  products of diamonds are obtained from compatible presentations).
-/

public section

open CategoryTheory Limits

namespace TauCeti.CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [J.Subcanonical]
  [HasSheafify J (Type (max v w))] {R R' U U' B T : C} {s t : R ⟶ U} {s' t' : R' ⟶ U'}
  {q : U ⟶ B} {f : T ⟶ B} {u : U' ⟶ U} {g : U' ⟶ T} {ρ : R' ⟶ R} {r : R' ⟶ T}

/-- The map `h_{U'} ⟶ (U/R) ×_{h_B} h_T` with components `h u ≫ π` and `h g`, where `U'` is the
pullback of `q : U ⟶ B` and `f : T ⟶ B` with projections `u` and `g`. -/
noncomputable def quotientSheaf.toBaseChange (hq : t ≫ q = s ≫ q) (w : u ≫ q = g ≫ f) :
    J.uliftYoneda.{w}.obj U' ⟶ pullback (quotientSheaf.desc (J.uliftYoneda.{w}.map q)
      (quotientSheaf.uliftYoneda_map_condition hq)) (J.uliftYoneda.{w}.map f) :=
  pullback.lift (J.uliftYoneda.{w}.map u ≫ quotientSheaf.π J s t) (J.uliftYoneda.{w}.map g)
    (by rw [Category.assoc, quotientSheaf.π_desc, ← Functor.map_comp, ← Functor.map_comp, w])

/-- The first component of `quotientSheaf.toBaseChange` is `h u ≫ π`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.toBaseChange_fst (hq : t ≫ q = s ≫ q) (w : u ≫ q = g ≫ f) :
    quotientSheaf.toBaseChange J hq w ≫ pullback.fst _ _ =
      J.uliftYoneda.{w}.map u ≫ quotientSheaf.π J s t :=
  pullback.lift_fst _ _ _

/-- The second component of `quotientSheaf.toBaseChange` is `h g`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.toBaseChange_snd (hq : t ≫ q = s ≫ q) (w : u ≫ q = g ≫ f) :
    quotientSheaf.toBaseChange J hq w ≫ pullback.snd _ _ = J.uliftYoneda.{w}.map g :=
  pullback.lift_snd _ _ _

/-- If `U' = U ×_B T`, then `h_{U'} = h_U ×_{U/R} ((U/R) ×_{h_B} h_T)`: the map
`quotientSheaf.toBaseChange` is the base change of the projection `π : h_U ⟶ U/R`. -/
theorem quotientSheaf.isPullback_toBaseChange (hq : t ≫ q = s ≫ q) (hU' : IsPullback u g q f) :
    IsPullback (quotientSheaf.toBaseChange J hq hU'.w) (J.uliftYoneda.{w}.map u)
      (pullback.fst _ _) (quotientSheaf.π J s t) := by
  have big : IsPullback (quotientSheaf.toBaseChange J hq hU'.w ≫ pullback.snd _ _)
      (J.uliftYoneda.{w}.map u) (J.uliftYoneda.{w}.map f)
      (quotientSheaf.π J s t ≫ quotientSheaf.desc (J.uliftYoneda.{w}.map q)
        (quotientSheaf.uliftYoneda_map_condition hq)) := by
    rw [quotientSheaf.toBaseChange_snd, quotientSheaf.π_desc]
    exact (hU'.map J.uliftYoneda.{w}).flip
  exact IsPullback.of_right big (quotientSheaf.toBaseChange_fst J hq hU'.w)
    (IsPullback.flip (IsPullback.of_hasPullback _ _))

/-- If `U' = U ×_B T`, the map `h_{U'} ⟶ (U/R) ×_{h_B} h_T` is an epimorphism, being a base change
of the epimorphism `π : h_U ⟶ U/R`. -/
theorem quotientSheaf.epi_toBaseChange (hq : t ≫ q = s ≫ q) (hU' : IsPullback u g q f) :
    Epi (quotientSheaf.toBaseChange J hq hU'.w) := by
  have : Sheaf.IsLocallySurjective (quotientSheaf.π.{w} J s t) :=
    quotientSheaf.isLocallySurjective_π
  have := Sheaf.isLocallySurjective_of_isPullback
    (quotientSheaf.isPullback_toBaseChange J hq hU').flip
  exact (Sheaf.isLocallySurjective_iff_epi _).1 this

/-- **Kernel pair of the base change.** For an equivalence relation `(t, s)` on `U`, an invariant
map `q : U ⟶ B` and `f : T ⟶ B`, let `U' = U ×_B T` and `R' = R ×_B T` be given by pullback
squares, with `t' s' : R' ⟶ U'` over `t` and `s` and over `T`. Then `h_{R'} ⇉ h_{U'}` is the
kernel pair of `quotientSheaf.toBaseChange`. -/
theorem quotientSheaf.isKernelPair_toBaseChange [IsEquivalenceRelation t s]
    (hq : t ≫ q = s ≫ q) (hU' : IsPullback u g q f) (hR' : IsPullback ρ r (t ≫ q) f)
    (ht'u : t' ≫ u = ρ ≫ t) (ht'g : t' ≫ g = r) (hs'u : s' ≫ u = ρ ≫ s) (hs'g : s' ≫ g = r) :
    IsKernelPair (quotientSheaf.toBaseChange J hq hU'.w) (J.uliftYoneda.{w}.map t')
      (J.uliftYoneda.{w}.map s') := by
  have hk := quotientSheaf.kernelPair.{w} (J := J) ‹IsEquivalenceRelation t s›
  have hUpb := hU'.map J.uliftYoneda.{w}
  have hRpb := hR'.map J.uliftYoneda.{w}
  have e1 : J.uliftYoneda.{w}.map t' ≫ J.uliftYoneda.{w}.map u =
      J.uliftYoneda.{w}.map ρ ≫ J.uliftYoneda.{w}.map t := by
    rw [← Functor.map_comp, ← Functor.map_comp, ht'u]
  have e2 : J.uliftYoneda.{w}.map t' ≫ J.uliftYoneda.{w}.map g = J.uliftYoneda.{w}.map r := by
    rw [← Functor.map_comp, ht'g]
  have e3 : J.uliftYoneda.{w}.map s' ≫ J.uliftYoneda.{w}.map u =
      J.uliftYoneda.{w}.map ρ ≫ J.uliftYoneda.{w}.map s := by
    rw [← Functor.map_comp, ← Functor.map_comp, hs'u]
  have e4 : J.uliftYoneda.{w}.map s' ≫ J.uliftYoneda.{w}.map g = J.uliftYoneda.{w}.map r := by
    rw [← Functor.map_comp, hs'g]
  have hp1 := quotientSheaf.toBaseChange_fst J hq hU'.w
  have hp2 := quotientSheaf.toBaseChange_snd J hq hU'.w
  have hw : J.uliftYoneda.{w}.map u ≫ J.uliftYoneda.{w}.map q =
      J.uliftYoneda.{w}.map g ≫ J.uliftYoneda.{w}.map f := hUpb.w
  refine IsPullback.mk' ?_ ?_ ?_
  · apply pullback.hom_ext
    · simp only [Category.assoc, hp1]
      rw [reassoc_of% e1, reassoc_of% e3, quotientSheaf.condition J s t]
    · simp only [Category.assoc, hp2]
      rw [e2, e4]
  · intro W φ φ' h₁ h₂
    refine hRpb.hom_ext (hk.hom_ext ?_ ?_) ?_
    · simp only [Category.assoc, ← e1]
      simpa only [Category.assoc] using congrArg (· ≫ J.uliftYoneda.{w}.map u) h₁
    · simp only [Category.assoc, ← e3]
      simpa only [Category.assoc] using congrArg (· ≫ J.uliftYoneda.{w}.map u) h₂
    · rw [← e2, ← Category.assoc, ← Category.assoc, h₁]
  · intro W a b hab
    have h1 : (a ≫ J.uliftYoneda.{w}.map u) ≫ quotientSheaf.π J s t =
        (b ≫ J.uliftYoneda.{w}.map u) ≫ quotientSheaf.π J s t := by
      rw [Category.assoc, Category.assoc, ← hp1, ← Category.assoc, ← Category.assoc, hab]
    have h2 : a ≫ J.uliftYoneda.{w}.map g = b ≫ J.uliftYoneda.{w}.map g := by
      rw [← hp2, ← Category.assoc, ← Category.assoc, hab]
    obtain ⟨c, hc1, hc2⟩ : ∃ c, c ≫ J.uliftYoneda.{w}.map t = a ≫ J.uliftYoneda.{w}.map u ∧
        c ≫ J.uliftYoneda.{w}.map s = b ≫ J.uliftYoneda.{w}.map u :=
      ⟨hk.lift _ _ h1, hk.lift_fst _ _ h1, hk.lift_snd _ _ h1⟩
    have hcw : c ≫ J.uliftYoneda.{w}.map (t ≫ q) =
        (a ≫ J.uliftYoneda.{w}.map g) ≫ J.uliftYoneda.{w}.map f := by
      rw [Functor.map_comp, ← Category.assoc, hc1]
      simp only [Category.assoc, hw]
    obtain ⟨d, hd1, hd2⟩ : ∃ d, d ≫ J.uliftYoneda.{w}.map ρ = c ∧
        d ≫ J.uliftYoneda.{w}.map r = a ≫ J.uliftYoneda.{w}.map g :=
      ⟨hRpb.lift _ _ hcw, hRpb.lift_fst _ _ hcw, hRpb.lift_snd _ _ hcw⟩
    refine ⟨d, hUpb.hom_ext ?_ ?_, hUpb.hom_ext ?_ ?_⟩
    · rw [Category.assoc, e1, ← Category.assoc, hd1, hc1]
    · rw [Category.assoc, e2, hd2]
    · rw [Category.assoc, e3, ← Category.assoc, hd1, hc2]
    · rw [Category.assoc, e4, hd2, h2]

/-- **Base change of a quotient sheaf.** For an equivalence relation `(t, s)` on `U`, an invariant
map `q : U ⟶ B` and `f : T ⟶ B`, let `U' = U ×_B T` and `R' = R ×_B T` be given by pullback
squares, with `t' s' : R' ⟶ U'` over `t` and `s` and over `T`. Then the quotient sheaf `U'/R'`
is `(U/R) ×_{h_B} h_T`, where `U/R ⟶ h_B` is induced by `q`. -/
noncomputable def quotientSheaf.baseChangeIso [IsEquivalenceRelation t s]
    (hq : t ≫ q = s ≫ q) (hU' : IsPullback u g q f) (hR' : IsPullback ρ r (t ≫ q) f)
    (ht'u : t' ≫ u = ρ ≫ t) (ht'g : t' ≫ g = r) (hs'u : s' ≫ u = ρ ≫ s) (hs'g : s' ≫ g = r) :
    quotientSheaf.{w} J s' t' ≅ pullback (quotientSheaf.desc (J.uliftYoneda.{w}.map q)
      (quotientSheaf.uliftYoneda_map_condition hq)) (J.uliftYoneda.{w}.map f) :=
  have := quotientSheaf.epi_toBaseChange J hq hU'
  have hk := quotientSheaf.isKernelPair_toBaseChange J hq hU' hR' ht'u ht'g hs'u hs'g
  have := quotientSheaf.isIso_desc_of_isKernelPair
    (quotientSheaf.toBaseChange J hq hU'.w) hk
  asIso (quotientSheaf.desc (quotientSheaf.toBaseChange J hq hU'.w) hk.w)

/-- The projection `h_{U'} ⟶ U'/R'`, followed by `U'/R' ≅ (U/R) ×_{h_B} h_T`, is
`quotientSheaf.toBaseChange`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.π_baseChangeIso_hom [IsEquivalenceRelation t s]
    (hq : t ≫ q = s ≫ q) (hU' : IsPullback u g q f) (hR' : IsPullback ρ r (t ≫ q) f)
    (ht'u : t' ≫ u = ρ ≫ t) (ht'g : t' ≫ g = r) (hs'u : s' ≫ u = ρ ≫ s) (hs'g : s' ≫ g = r) :
    quotientSheaf.π J s' t' ≫
        (quotientSheaf.baseChangeIso J hq hU' hR' ht'u ht'g hs'u hs'g).hom =
      quotientSheaf.toBaseChange J hq hU'.w :=
  quotientSheaf.π_desc _ _

/-- The map `quotientSheaf.toBaseChange`, followed by the inverse of
`U'/R' ≅ (U/R) ×_{h_B} h_T`, is the projection onto `U'/R'`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.toBaseChange_baseChangeIso_inv [IsEquivalenceRelation t s]
    (hq : t ≫ q = s ≫ q) (hU' : IsPullback u g q f) (hR' : IsPullback ρ r (t ≫ q) f)
    (ht'u : t' ≫ u = ρ ≫ t) (ht'g : t' ≫ g = r) (hs'u : s' ≫ u = ρ ≫ s) (hs'g : s' ≫ g = r) :
    quotientSheaf.toBaseChange J hq hU'.w ≫
        (quotientSheaf.baseChangeIso J hq hU' hR' ht'u ht'g hs'u hs'g).inv =
      quotientSheaf.π J s' t' :=
  (Iso.comp_inv_eq _).2
    (quotientSheaf.π_baseChangeIso_hom J hq hU' hR' ht'u ht'g hs'u hs'g).symm

end TauCeti.CategoryTheory
