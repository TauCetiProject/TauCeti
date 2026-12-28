/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import TauCeti.CategoryTheory.Sites.EpiMono
public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Map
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

More generally, the base may be any sheaf: for `φ : U/R ⟶ Z` and `ψ : F ⟶ Z`, a representable
chart `h_{U'}` of `h_U ×_Z F` presents `(U/R) ×_Z F`, by the relation `R' = R ×_U U'` along `t`,
with `t'` the projection to `U'` and `s' : R' ⟶ U'` lying over `s` with the same image in `F`
as `t'`. In particular, let `S ⇉ V` be an equivalence relation. This applies to the projection
`h_V ⟶ V/S` and the morphism `U/R ⟶ V/S` induced by compatible morphisms `a : U ⟶ V` and
`r : R ⟶ S`; then the chart is `U ×_V S`.

## Main definitions

* `TauCeti.CategoryTheory.quotientSheaf.toBaseChange`: the map `h_{U'} ⟶ (U/R) ×_{h_B} h_T`.
* `TauCeti.CategoryTheory.quotientSheaf.baseChangeIso`: the isomorphism
  `U'/R' ≅ (U/R) ×_{h_B} h_T`.
* `TauCeti.CategoryTheory.quotientSheaf.isoPullbackOfIsPullback`: the isomorphism
  `U'/R' ≅ (U/R) ×_Z F` for an arbitrary sheaf base `Z`.

## Main results

* `TauCeti.CategoryTheory.quotientSheaf.epi_lift_of_isPullback`: the fibre product `h_U ×_Z F`
  covers `(U/R) ×_Z F`.
* `TauCeti.CategoryTheory.quotientSheaf.isKernelPair_lift_of_isPullback`: if `h_{U'}` represents
  `h_U ×_Z F`, then `h_{R'} ⇉ h_{U'}` is the kernel pair of `h_{U'} ⟶ (U/R) ×_Z F`.
* `TauCeti.CategoryTheory.quotientSheaf.isPullback_uliftYoneda_map_comp_π`: for an equivalence
  relation `S ⇉ V` and any map `a : U ⟶ V`, the fibre product `U ×_V S` represents
  `h_U ×_{V/S} h_V`.
* `TauCeti.CategoryTheory.quotientSheaf.isPullback_uliftYoneda_map_π_map`: for the morphism
  `U/R ⟶ V/S` induced by compatible `a : U ⟶ V` and `r : R ⟶ S`, with `S ⇉ V` an equivalence
  relation, `U ×_V S` is a chart of `h_U ×_{V/S} h_V`.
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
the kernel pair `h_R ⇉ h_U` of `π` (`CategoryTheory.IsKernelPair.of_isPullback`), which is
`h_{R'} ⇉ h_{U'}`. An epimorphism of sheaves with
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

section SheafBase

variable {F Z : Sheaf J (Type (max v w))} {φ : quotientSheaf.{w} J s t ⟶ Z} {ψ : F ⟶ Z}
  {g : J.uliftYoneda.{w}.obj U' ⟶ F}

/-- If `P = h_U ×_Z F`, then the map `P ⟶ (U/R) ×_Z F` is an epimorphism, being a base change of
the epimorphism `π : h_U ⟶ U/R`. -/
theorem quotientSheaf.epi_lift_of_isPullback {P : Sheaf J (Type (max v w))}
    {u : P ⟶ J.uliftYoneda.{w}.obj U} {g : P ⟶ F}
    (hP : IsPullback u g (quotientSheaf.π J s t ≫ φ) ψ) :
    Epi (pullback.lift (u ≫ quotientSheaf.π J s t) g ((Category.assoc _ _ _).trans hP.w)) :=
  (MorphismProperty.epimorphisms _).of_isPullback hP.pullback_lift.flip (.infer_property _)

/-- **Kernel pair of a chart.** For an equivalence relation `(t, s)` on `U`, let
`h_{U'} = h_U ×_Z F` and `R' = R ×_U U'` along `t`, with `s' : R' ⟶ U'` over `s` and with the same
image in `F` as `t'`. Then `h_{R'} ⇉ h_{U'}` is the kernel pair of `h_{U'} ⟶ (U/R) ×_Z F`. -/
theorem quotientSheaf.isKernelPair_lift_of_isPullback [IsEquivalenceRelation t s]
    (hU' : IsPullback (J.uliftYoneda.{w}.map u) g (quotientSheaf.π J s t ≫ φ) ψ)
    (hR' : IsPullback ρ t' t u) (hs'u : s' ≫ u = ρ ≫ s)
    (hg : J.uliftYoneda.{w}.map t' ≫ g = J.uliftYoneda.{w}.map s' ≫ g) :
    IsKernelPair (pullback.lift (J.uliftYoneda.{w}.map u ≫ quotientSheaf.π J s t) g
        ((Category.assoc _ _ _).trans hU'.w))
      (J.uliftYoneda.{w}.map t') (J.uliftYoneda.{w}.map s') := by
  refine (quotientSheaf.kernelPair.{w} (J := J) ‹IsEquivalenceRelation t s›).of_isPullback
    hU'.pullback_lift.flip (hR'.map J.uliftYoneda.{w})
    (by rw [← Functor.map_comp, ← Functor.map_comp, hs'u]) ?_
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, ← Functor.map_comp_assoc]
    exact quotientSheaf.uliftYoneda_map_π_eq_of_factor ρ hR'.w hs'u.symm
  · simp only [Category.assoc, pullback.lift_snd, hg]

/-- **Base change of a quotient sheaf over a sheaf.** For an equivalence relation `(t, s)` on `U`,
let `h_{U'} = h_U ×_Z F` and `R' = R ×_U U'` along `t`, with projection `t' : R' ⟶ U'`, and let
`s' : R' ⟶ U'` lie over `s` and have the same image in `F` as `t'`. Then the quotient sheaf
`U'/R'` is `(U/R) ×_Z F`. -/
noncomputable def quotientSheaf.isoPullbackOfIsPullback [IsEquivalenceRelation t s]
    (hU' : IsPullback (J.uliftYoneda.{w}.map u) g (quotientSheaf.π J s t ≫ φ) ψ)
    (hR' : IsPullback ρ t' t u) (hs'u : s' ≫ u = ρ ≫ s)
    (hg : J.uliftYoneda.{w}.map t' ≫ g = J.uliftYoneda.{w}.map s' ≫ g) :
    quotientSheaf.{w} J s' t' ≅ pullback φ ψ :=
  have := quotientSheaf.epi_lift_of_isPullback J hU'
  have hk := quotientSheaf.isKernelPair_lift_of_isPullback J hU' hR' hs'u hg
  have := quotientSheaf.isIso_desc_of_isKernelPair _ hk
  asIso (quotientSheaf.desc _ hk.w)

/-- The projection `h_{U'} ⟶ U'/R'`, followed by `U'/R' ≅ (U/R) ×_Z F`, is the map with
components `h u ≫ π` and `g`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.π_isoPullbackOfIsPullback_hom [IsEquivalenceRelation t s]
    (hU' : IsPullback (J.uliftYoneda.{w}.map u) g (quotientSheaf.π J s t ≫ φ) ψ)
    (hR' : IsPullback ρ t' t u) (hs'u : s' ≫ u = ρ ≫ s)
    (hg : J.uliftYoneda.{w}.map t' ≫ g = J.uliftYoneda.{w}.map s' ≫ g) :
    quotientSheaf.π J s' t' ≫ (quotientSheaf.isoPullbackOfIsPullback J hU' hR' hs'u hg).hom =
      pullback.lift (J.uliftYoneda.{w}.map u ≫ quotientSheaf.π J s t) g
        ((Category.assoc _ _ _).trans hU'.w) :=
  quotientSheaf.π_desc _ _

/-- The map `h_{U'} ⟶ (U/R) ×_Z F` with components `h u ≫ π` and `g`, followed by the inverse of
`U'/R' ≅ (U/R) ×_Z F`, is the projection onto `U'/R'`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.lift_isoPullbackOfIsPullback_inv [IsEquivalenceRelation t s]
    (hU' : IsPullback (J.uliftYoneda.{w}.map u) g (quotientSheaf.π J s t ≫ φ) ψ)
    (hR' : IsPullback ρ t' t u) (hs'u : s' ≫ u = ρ ≫ s)
    (hg : J.uliftYoneda.{w}.map t' ≫ g = J.uliftYoneda.{w}.map s' ≫ g) :
    pullback.lift (J.uliftYoneda.{w}.map u ≫ quotientSheaf.π J s t) g
        ((Category.assoc _ _ _).trans hU'.w) ≫
      (quotientSheaf.isoPullbackOfIsPullback J hU' hR' hs'u hg).inv =
      quotientSheaf.π J s' t' :=
  (Iso.comp_inv_eq _).2 (quotientSheaf.π_isoPullbackOfIsPullback_hom J hU' hR' hs'u hg).symm

end SheafBase

section QuotientBase

variable {S V : C} {sV tV : S ⟶ V} {a : U ⟶ V} {r : R ⟶ S} {u : U' ⟶ U} {e : U' ⟶ S}

/-- **The chart over a quotient base.** Let `(tV, sV)` be an equivalence relation on `V` and
`a : U ⟶ V` a map. The fibre product `U' = U ×_V S` along `a` and `sV` represents
`h_U ×_{V/S} h_V`, with projections `u : U' ⟶ U` and `e ≫ tV : U' ⟶ V`. -/
theorem quotientSheaf.isPullback_uliftYoneda_map_comp_π [IsEquivalenceRelation tV sV]
    (hU' : IsPullback u e a sV) :
    IsPullback (J.uliftYoneda.{w}.map u) (J.uliftYoneda.{w}.map (e ≫ tV))
      (J.uliftYoneda.{w}.map a ≫ quotientSheaf.π J sV tV) (quotientSheaf.π J sV tV) := by
  rw [Functor.map_comp]
  exact (hU'.map J.uliftYoneda.{w}).paste_vert
    (quotientSheaf.kernelPair.{w} (J := J) ‹IsEquivalenceRelation tV sV›).flip

/-- Let `(tV, sV)` be an equivalence relation on `V`, and let `a : U ⟶ V` and `r : R ⟶ S` be
compatible morphisms. The fibre product `U' = U ×_V S` along `a` and `sV` represents
`h_U ×_{V/S} h_V` for the induced morphism `U/R ⟶ V/S`, with projections `u` and `e ≫ tV`. -/
theorem quotientSheaf.isPullback_uliftYoneda_map_π_map [IsEquivalenceRelation tV sV]
    (hs : r ≫ sV = s ≫ a) (ht : r ≫ tV = t ≫ a) (hU' : IsPullback u e a sV) :
    IsPullback (J.uliftYoneda.{w}.map u) (J.uliftYoneda.{w}.map (e ≫ tV))
      (quotientSheaf.π J s t ≫ quotientSheaf.map J a r hs ht) (quotientSheaf.π J sV tV) := by
  rw [quotientSheaf.π_map]
  exact quotientSheaf.isPullback_uliftYoneda_map_comp_π J hU'

end QuotientBase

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

/-- If `U' = U ×_B T`, then `h_{U'} = h_U ×_{h_B} h_T`, where `h_U ⟶ h_B` is written as the
projection `π : h_U ⟶ U/R` followed by the map `U/R ⟶ h_B` induced by `q`. -/
theorem quotientSheaf.isPullback_uliftYoneda_map_π_desc (hq : t ≫ q = s ≫ q)
    (hU' : IsPullback u g q f) :
    IsPullback (J.uliftYoneda.{w}.map u) (J.uliftYoneda.{w}.map g)
      (quotientSheaf.π J s t ≫ quotientSheaf.desc (J.uliftYoneda.{w}.map q)
        (quotientSheaf.uliftYoneda_map_condition hq)) (J.uliftYoneda.{w}.map f) := by
  rw [quotientSheaf.π_desc]
  exact hU'.map J.uliftYoneda.{w}

/-- If `U' = U ×_B T`, then `h_{U'} = h_U ×_{U/R} ((U/R) ×_{h_B} h_T)`: the map
`quotientSheaf.toBaseChange` is the base change of the projection `π : h_U ⟶ U/R`. -/
theorem quotientSheaf.isPullback_toBaseChange (hq : t ≫ q = s ≫ q) (hU' : IsPullback u g q f) :
    IsPullback (quotientSheaf.toBaseChange J hq hU'.w) (J.uliftYoneda.{w}.map u)
      (pullback.fst _ _) (quotientSheaf.π J s t) :=
  (quotientSheaf.isPullback_uliftYoneda_map_π_desc J hq hU').pullback_lift

/-- If `U' = U ×_B T`, the map `h_{U'} ⟶ (U/R) ×_{h_B} h_T` is an epimorphism, being a base change
of the epimorphism `π : h_U ⟶ U/R`. -/
theorem quotientSheaf.epi_toBaseChange (hq : t ≫ q = s ≫ q) (hU' : IsPullback u g q f) :
    Epi (quotientSheaf.toBaseChange J hq hU'.w) :=
  quotientSheaf.epi_lift_of_isPullback J (quotientSheaf.isPullback_uliftYoneda_map_π_desc J hq hU')

/-- **Kernel pair of the base change.** For an equivalence relation `(t, s)` on `U`, an invariant
map `q : U ⟶ B` and `f : T ⟶ B`, let `U' = U ×_B T` and `R' = R ×_B T` be given by pullback
squares, with `t' s' : R' ⟶ U'` over `t` and `s` and over `T`. Then `h_{R'} ⇉ h_{U'}` is the
kernel pair of `quotientSheaf.toBaseChange`. -/
theorem quotientSheaf.isKernelPair_toBaseChange [IsEquivalenceRelation t s]
    (hq : t ≫ q = s ≫ q) (hU' : IsPullback u g q f) (hR' : IsPullback ρ r (t ≫ q) f)
    (ht'u : t' ≫ u = ρ ≫ t) (ht'g : t' ≫ g = r) (hs'u : s' ≫ u = ρ ≫ s) (hs'g : s' ≫ g = r) :
    IsKernelPair (quotientSheaf.toBaseChange J hq hU'.w) (J.uliftYoneda.{w}.map t')
      (J.uliftYoneda.{w}.map s') :=
  -- `R'` is the pullback of `t : R ⟶ U` and `u : U' ⟶ U`, by pasting over `U' = U ×_B T`.
  quotientSheaf.isKernelPair_lift_of_isPullback J
    (quotientSheaf.isPullback_uliftYoneda_map_π_desc J hq hU')
    (hR'.of_bot_of_comp_eq hU' rfl ht'u ht'g) hs'u
    (quotientSheaf.uliftYoneda_map_condition (ht'g.trans hs'g.symm))

/-- **Base change of a quotient sheaf.** For an equivalence relation `(t, s)` on `U`, an invariant
map `q : U ⟶ B` and `f : T ⟶ B`, let `U' = U ×_B T` and `R' = R ×_B T` be given by pullback
squares, with `t' s' : R' ⟶ U'` over `t` and `s` and over `T`. Then the quotient sheaf `U'/R'`
is `(U/R) ×_{h_B} h_T`, where `U/R ⟶ h_B` is induced by `q`. -/
noncomputable def quotientSheaf.baseChangeIso [IsEquivalenceRelation t s]
    (hq : t ≫ q = s ≫ q) (hU' : IsPullback u g q f) (hR' : IsPullback ρ r (t ≫ q) f)
    (ht'u : t' ≫ u = ρ ≫ t) (ht'g : t' ≫ g = r) (hs'u : s' ≫ u = ρ ≫ s) (hs'g : s' ≫ g = r) :
    quotientSheaf.{w} J s' t' ≅ pullback (quotientSheaf.desc (J.uliftYoneda.{w}.map q)
      (quotientSheaf.uliftYoneda_map_condition hq)) (J.uliftYoneda.{w}.map f) :=
  quotientSheaf.isoPullbackOfIsPullback J (quotientSheaf.isPullback_uliftYoneda_map_π_desc J hq hU')
    (hR'.of_bot_of_comp_eq hU' rfl ht'u ht'g) hs'u
    (quotientSheaf.uliftYoneda_map_condition (ht'g.trans hs'g.symm))

/-- The projection `h_{U'} ⟶ U'/R'`, followed by `U'/R' ≅ (U/R) ×_{h_B} h_T`, is
`quotientSheaf.toBaseChange`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.π_baseChangeIso_hom [IsEquivalenceRelation t s]
    (hq : t ≫ q = s ≫ q) (hU' : IsPullback u g q f) (hR' : IsPullback ρ r (t ≫ q) f)
    (ht'u : t' ≫ u = ρ ≫ t) (ht'g : t' ≫ g = r) (hs'u : s' ≫ u = ρ ≫ s) (hs'g : s' ≫ g = r) :
    quotientSheaf.π J s' t' ≫
        (quotientSheaf.baseChangeIso J hq hU' hR' ht'u ht'g hs'u hs'g).hom =
      quotientSheaf.toBaseChange J hq hU'.w :=
  -- `toBaseChange` is by definition the map into the pullback with these two components
  quotientSheaf.π_isoPullbackOfIsPullback_hom J _ _ _ _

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
