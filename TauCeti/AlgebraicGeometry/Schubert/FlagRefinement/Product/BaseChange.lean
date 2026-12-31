/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.BundleGaps.BaseChange
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Pi

/-!
# Base change of the refinement formula

Let `E` be a finite locally free sheaf on a scheme `X` and let `F` be a family of flags in `E` over
a scheme `T`, with `E` of constant rank along `T`. The flags refining `F` form the product over `T`
of the flag bundles of the successive quotients of `F`, by
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackFlagBundleForgetIsoPi`. We prove that
this isomorphism commutes with base change along any morphism `h : T' ⟶ T`.

For `F' = h ≫ F`, the pullback along `h` of a successive quotient of `F` is the successive quotient
of `F'` in the same gap, by
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.flagFamilyGapPullbackIso`. This gives maps over
`h` between the flag bundles of the successive quotients, and between their products. The morphism
`h` need not be flat, since the successive quotients are locally free.

Every family `F` is the base change along `F` of the universal family `𝟙 (E.flagBundle _)`. If `E`
has constant rank along its whole flag bundle, then `h = F` and `Category.comp_id F` compare the
refinements of `F` with the refinements of the universal family.

## Main definition

In the namespace `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf`:

* `flagFamilyGapPiPullbackHom`: for `F' = h ≫ F`, the map over `h` from the product over all gaps of
  the flag bundles of the successive quotients of `F'` to that for `F`, for any list of quotient
  ranks in each gap.

## Main results

* `flagFamilyGapIso_hom_left_flagFamilyGapPullbackFlagBundleHom`: the isomorphism for one gap
  commutes with base change.
* `pullbackFlagBundleForgetIsoPi_hom_left_flagFamilyGapPiPullbackHom_left`: the refinement formula
  commutes with base change.
* `isPullback_flagFamilyGapPiPullbackHom_left`: the product for `F'` is the base change along `h` of
  the product for `F`, for any list of quotient ranks in each gap.

## Source

For a flag of any type and its refinement to a complete flag, the product formula is (5.1) in
J.-P. Jouanolou, SGA 5, Exposé VII, §5, p. 307. Base change of the formula is not discussed there.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  Module.Grassmannian TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X T T' : Scheme.{u}} {N n m : ℕ} (E : FiniteLocallyFreeSheaf X) (h : T' ⟶ T)

local notation "rankAlong " w:arg " from " hr:arg => fun x ↦ Eq.trans
  (congrArg (fun G ↦ E.rank ((G ≫ E.obj.flagBundleToBase _) x)) (Eq.symm w)) (hr (h x))

section Factor

variable {p : Fin m → ℕ} {F : T ⟶ E.obj.flagBundle p} {F' : T' ⟶ E.obj.flagBundle p}
  (hF : h ≫ F = F') (hE : ∀ x : T, E.rank ((F ≫ E.obj.flagBundleToBase p) x) = N)
  (hp : Antitone p) (hb : ∀ i, p i ≤ N)

local notation "hE'" => rankAlong hF from hE

variable {k : Fin (m + 1) → ℕ} (r : ∀ t, Fin (k t) → ℕ)

/-- **Base change of the product of flag bundles.** For `F' = h ≫ F`, with `E` of constant rank
along `F`, and for any list of quotient ranks `r t` in each gap `t`, the morphism over `h`
from the product over `T'` of the flag bundles of the successive quotients of `F'` to the product
over `T` of those of `F`, given on each factor by `flagFamilyGapPullbackFlagBundleHom`. -/
def flagFamilyGapPiPullbackHom :
    (Over.map h).obj (∏ᶜ fun t ↦
        Over.mk ((E.flagFamilyGapBundle F' hE' hp hb t).obj.flagBundleToBase (r t))) ⟶
      ∏ᶜ fun t ↦ Over.mk ((E.flagFamilyGapBundle F hE hp hb t).obj.flagBundleToBase (r t)) :=
  Pi.lift fun t ↦ (Over.map h).map (Pi.π _ t) ≫
    Over.homMk (E.flagFamilyGapPullbackFlagBundleHom h hF hE hp hb t (r t))
      (E.flagFamilyGapPullbackFlagBundleHom_toBase ..)

/-- Projecting the product map over `T` gives the base change map of the chosen factor. -/
@[reassoc (attr := simp)]
theorem flagFamilyGapPiPullbackHom_π (t : Fin (m + 1)) :
    E.flagFamilyGapPiPullbackHom h hF hE hp hb r ≫ Pi.π _ t =
      (Over.map h).map (Pi.π (fun i ↦ Over.mk
        ((E.flagFamilyGapBundle F' hE' hp hb i).obj.flagBundleToBase (r i))) t) ≫
        Over.homMk (V := Over.mk ((E.flagFamilyGapBundle F hE hp hb t).obj.flagBundleToBase (r t)))
          (E.flagFamilyGapPullbackFlagBundleHom h hF hE hp hb t (r t))
          (E.flagFamilyGapPullbackFlagBundleHom_toBase ..) := by
  rw [flagFamilyGapPiPullbackHom, Pi.lift_comp_π]

/-- The base change map of the product is on each factor the base change map of the flag bundle of
that successive quotient. -/
@[reassoc (attr := simp)]
theorem flagFamilyGapPiPullbackHom_left_π_left (t : Fin (m + 1)) :
    (E.flagFamilyGapPiPullbackHom h hF hE hp hb r).left ≫ (Pi.π (C := Over T) _ t).left =
      (Pi.π (C := Over T') _ t).left ≫
        E.flagFamilyGapPullbackFlagBundleHom h hF hE hp hb t (r t) := by
  rw [← Over.comp_left, flagFamilyGapPiPullbackHom_π]
  simp only [Over.comp_left, Over.map_map_left, Over.homMk_left]

/-- For `F' = h ≫ F`, with `E` of constant rank along `F`, and for any list of quotient
ranks in each gap, the product over `T'` of the flag bundles of the successive quotients of `F'` is
the base change along `h` of the product over `T` of those of `F`. -/
theorem isPullback_flagFamilyGapPiPullbackHom_left :
    IsPullback (∏ᶜ fun t ↦
        Over.mk ((E.flagFamilyGapBundle F' hE' hp hb t).obj.flagBundleToBase (r t))).hom
      (E.flagFamilyGapPiPullbackHom h hF hE hp hb r).left h
      (∏ᶜ fun t ↦
        Over.mk ((E.flagFamilyGapBundle F hE hp hb t).obj.flagBundleToBase (r t))).hom :=
  .of_isLimit_fan_over (productIsProduct _) (productIsProduct _)
    (fun t ↦ E.isPullback_flagFamilyGapPullbackFlagBundleHom h hF hE hp hb t (r t))
    (by simp)
    (E.flagFamilyGapPiPullbackHom_left_π_left h hF hE hp hb r)

end Factor

variable {e : Fin m → Fin n} {q : Fin n → ℕ} {F : T ⟶ E.obj.flagBundle (q ∘ e)}
  {F' : T' ⟶ E.obj.flagBundle (q ∘ e)} (hF : h ≫ F = F')
  (hE : ∀ x : T, E.rank ((F ≫ E.obj.flagBundleToBase (q ∘ e)) x) = N)
  (he : StrictMono e) (hq : Antitone q) (hb : ∀ i, q (e i) ≤ N)

local notation "hp" => hq.comp_monotone he.monotone

local notation "hE'" => rankAlong hF from hE

/-- **One gap.** Inserting a flag of a successive quotient into a family commutes with base change:
the flag of `E` inserted over `T'` is the one inserted over `T` after base change. -/
@[reassoc]
theorem flagFamilyGapPullbackFlagBundleHom_flagFamilyGapIso_inv_left_fst
    (s : Finset (Fin n)) (t : Fin (m + 1)) :
    E.flagFamilyGapPullbackFlagBundleHom h hF hE hp hb t (he.gapRanks s t q) ≫
      (E.flagFamilyGapIso F hE he hq hb s t).inv.left ≫
        pullback.fst (E.obj.intermediateFlagBundle q (he.gapSteps s t)).hom F =
    (E.flagFamilyGapIso F' hE' he hq hb s t).inv.left ≫
      pullback.fst (E.obj.intermediateFlagBundle q (he.gapSteps s t)).hom F' := by
  have hg := (reassoc_of% hF) (E.obj.flagBundleToBase (q ∘ e))
  simp only [flagFamilyGapIso_inv_left_fst, flagFamilyGapPullbackFlagBundleHom_def,
    ← flagFamilyGapShortComplexPullbackIso_hom_τ₃, flagFamilyGapShortComplexPullbackIso_def]
  -- The module underlying `pullbackFixedRank g E hE` is `g^* E`, by definition.
  exact (Category.assoc _ _ _).trans <| (flagBundleComap_pullbackFlagBundleHom_flagGapLift_assoc
    (E := (pullbackFixedRank _ E hE).obj) (E' := (pullbackFixedRank _ E hE').obj)
    (φ := (Scheme.Modules.pullbackComp h _ ≪≫ pullbackCongr hg).app E.obj)
    (FixedRank.rank_apply _)
    (Scheme.Hom.isPullbackAlong_flagKernelData h hg rfl rfl hF) he hq hb s t _).trans <|
      congrArg (_ ≫ ·) <|
        Scheme.Hom.flagBundleComap_pullbackComp_pullbackCongr_pullbackFlagBundleHom _ E.obj _ h hg

/-- The isomorphism of one gap commutes with base change along `h`. -/
@[reassoc]
theorem flagFamilyGapIso_hom_left_flagFamilyGapPullbackFlagBundleHom
    (s : Finset (Fin n)) (t : Fin (m + 1)) :
    (E.flagFamilyGapIso F' hE' he hq hb s t).hom.left ≫
        E.flagFamilyGapPullbackFlagBundleHom h hF hE hp hb t (he.gapRanks s t q) =
      pullback.mapSnd (E.obj.intermediateFlagBundle q (he.gapSteps s t)).hom F F' h hF ≫
        (E.flagFamilyGapIso F hE he hq hb s t).hom.left := by
  have hw {S : Scheme.{u}} {G : S ⟶ E.obj.flagBundle (q ∘ e)}
      (hG : ∀ x : S, E.rank ((G ≫ E.obj.flagBundleToBase (q ∘ e)) x) = N) :
      (E.flagFamilyGapIso G hG he hq hb s t).inv.left ≫
        pullback.snd (E.obj.intermediateFlagBundle q (he.gapSteps s t)).hom G =
          (E.flagFamilyGapBundle G hG hp hb t).obj.flagBundleToBase _ :=
    Over.w (E.flagFamilyGapIso G hG he hq hb s t).inv
  rw [← cancel_mono (E.flagFamilyGapIso F hE he hq hb s t).inv.left,
    ← cancel_epi (E.flagFamilyGapIso F' hE' he hq hb s t).inv.left]
  apply pullback.hom_ext
  · simp only [Category.assoc, Over.inv_left_hom_left_assoc, Over.hom_left_inv_left,
      Over.pullback_obj_left, Category.id_comp, pullback.mapSnd_fst,
      E.flagFamilyGapPullbackFlagBundleHom_flagFamilyGapIso_inv_left_fst h hF hE he hq hb]
  · simp only [Category.assoc, Over.inv_left_hom_left_assoc, Over.hom_left_inv_left,
      Over.pullback_obj_left, Category.id_comp, pullback.mapSnd_snd, hw, reassoc_of% hw]
    exact E.flagFamilyGapPullbackFlagBundleHom_toBase ..

/-- Each component of the refinement isomorphism commutes with base change along `h`. -/
private theorem pullbackFlagBundleForgetIsoPi_hom_π_left_flagFamilyGapPullbackFlagBundleHom
    (t : Fin (m + 1)) :
    ((E.pullbackFlagBundleForgetIsoPi F' hE' he hq hb).hom ≫ Pi.π _ t).left ≫
        E.flagFamilyGapPullbackFlagBundleHom h hF hE hp hb t (he.gapRanks Finset.univ t q) =
      pullback.mapSnd (E.obj.flagBundleForget q he.monotone) F F' h hF ≫
        ((E.pullbackFlagBundleForgetIsoPi F hE he hq hb).hom ≫ Pi.π _ t).left := by
  rw [pullbackFlagBundleForgetIsoPi_hom_π, pullbackFlagBundleForgetIsoPi_hom_π, Over.comp_left,
    Over.comp_left, Category.assoc, flagFamilyGapIso_hom_left_flagFamilyGapPullbackFlagBundleHom]
  exact (isPullback_pullbackMap_left_mapSnd h F hF
    (E.obj.intermediateFlagBundleProjection q (he.gapSteps Finset.univ t))).w_assoc _

/-- **The refinement formula commutes with base change.** For `F' = h ≫ F`, with `E` of constant
rank along `F`, the isomorphisms of the refinements of `F'` and of `F` with the products
of the flag bundles of their successive quotients intertwine the base change map of the pullbacks of
`E.flagBundle q` with that of the products. -/
@[reassoc]
theorem pullbackFlagBundleForgetIsoPi_hom_left_flagFamilyGapPiPullbackHom_left :
    (E.pullbackFlagBundleForgetIsoPi F' hE' he hq hb).hom.left ≫
        (E.flagFamilyGapPiPullbackHom h hF hE hp hb fun t ↦ he.gapRanks Finset.univ t q).left =
      pullback.mapSnd (E.obj.flagBundleForget q he.monotone) F F' h hF ≫
        (E.pullbackFlagBundleForgetIsoPi F hE he hq hb).hom.left := by
  -- Compare the two sides as morphisms over `T`, on each factor.
  let P := Over.mk (E.obj.flagBundleForget q he.monotone)
  let c : (Over.map h).obj ((Over.pullback F').obj P) ⟶ (Over.pullback F).obj P :=
    Over.homMk (pullback.mapSnd P.hom F F' h hF) (by simp)
  suffices H : (Over.map h).map (E.pullbackFlagBundleForgetIsoPi F' hE' he hq hb).hom ≫
      (E.flagFamilyGapPiPullbackHom h hF hE hp hb fun t ↦ he.gapRanks Finset.univ t q) =
      c ≫ (E.pullbackFlagBundleForgetIsoPi F hE he hq hb).hom from congrArg Over.Hom.left H
  refine Pi.hom_ext _ _ fun t ↦ Over.OverMorphism.ext ?_
  have K := E.pullbackFlagBundleForgetIsoPi_hom_π_left_flagFamilyGapPullbackFlagBundleHom
    h hF hE he hq hb t
  simp only [Over.comp_left, Category.assoc] at K
  simp only [c, P, Over.comp_left, Category.assoc, Over.map_map_left, Over.homMk_left,
    flagFamilyGapPiPullbackHom_left_π_left]
  -- What is left is `K` with `((Over.map h).obj _).left` as domain, which is the same scheme.
  exact K

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

end
