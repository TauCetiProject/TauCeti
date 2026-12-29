/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Comp
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Zero

/-!
# Higher direct images whose formation commutes with every base change

Let `f : X ⟶ Y` be a morphism of schemes and `M` a module on `X`. The formation of `R^q f_* M`
*commutes with every base change* if for every cartesian square over `f` the base change map
`g^* R^q f_* M ⟶ R^q f'_* g'^* M` is an isomorphism
(`AlgebraicGeometry.Scheme.Hom.HigherDirectImageCommutesWithBaseChange`).

If `f` is quasi-compact and quasi-separated and `M` is quasi-coherent, then the property can be
checked on a flat cover of the base
(`TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Fpqc`). If the property holds
and `R^q f_* M` is finite locally free, then the rank of `R^q f_* M` at a point is the dimension of
the cohomology of the fibre in degree `q`
(`AlgebraicGeometry.Scheme.Hom.rank_higherDirectImage_eq_fiberCohomologyFinrank`).

The property is preserved by isomorphisms of `M` and is stable under base change of `f`. When it
holds, the vanishing of `R^q f_* M` and its being a vector bundle of rank `r` pass to every base
change of `f` (in the namespace
`AlgebraicGeometry.Scheme.Hom.HigherDirectImageCommutesWithBaseChange`,
`isZero_higherDirectImage_of_isPullback` and
`isVectorBundleOfRank_higherDirectImage_of_isPullback`).
If it holds
after one base change `Y₁ ⟶ Y` whose own base change map is an isomorphism, then the base change map
is an isomorphism for every `Y' ⟶ Y` that factors through `Y₁`
(`AlgebraicGeometry.Scheme.Hom.HigherDirectImageCommutesWithBaseChange.isIso_of_comp_eq`). For
`q = 0` the property is the same property of the direct image `f_* M`
(`AlgebraicGeometry.Scheme.Hom.higherDirectImageCommutesWithBaseChange_zero_iff`).
-/

public section

noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules) (q : ℕ)

/-- The formation of `R^q f_* M` commutes with every base change `g : Y' ⟶ Y`: for every cartesian
square over `f` the base change map `g^* R^q f_* M ⟶ R^q f'_* g'^* M` is an isomorphism. -/
def HigherDirectImageCommutesWithBaseChange : Prop :=
  ∀ ⦃X' Y' : Scheme.{u}⦄ ⦃g' : X' ⟶ X⦄ ⦃f' : X' ⟶ Y'⦄ ⦃g : Y' ⟶ Y⦄ (H : IsPullback g' f' f g),
    IsIso ((higherDirectImageBaseChange H.w q).app M)

/-- The formation of `R^q f_* M` commutes with every base change if and only if the base change map
of every cartesian square over `f` is an isomorphism. -/
theorem higherDirectImageCommutesWithBaseChange_iff :
    f.HigherDirectImageCommutesWithBaseChange M q ↔
      ∀ ⦃X' Y' : Scheme.{u}⦄ ⦃g' : X' ⟶ X⦄ ⦃f' : X' ⟶ Y'⦄ ⦃g : Y' ⟶ Y⦄ (H : IsPullback g' f' f g),
        IsIso ((higherDirectImageBaseChange H.w q).app M) :=
  Iff.rfl

/-- The formation of `R⁰ f_* M` commutes with every base change if and only if that of `f_* M`
does. -/
theorem higherDirectImageCommutesWithBaseChange_zero_iff :
    f.HigherDirectImageCommutesWithBaseChange M 0 ↔
      ∀ ⦃X' Y' : Scheme.{u}⦄ ⦃g' : X' ⟶ X⦄ ⦃f' : X' ⟶ Y'⦄ ⦃g : Y' ⟶ Y⦄ (H : IsPullback g' f' f g),
        IsIso ((Modules.pushforwardBaseChange H.toCommSq).app M) :=
  (f.higherDirectImageCommutesWithBaseChange_iff M 0).trans
    ⟨fun h _ _ _ _ _ H ↦ (H.toCommSq.isIso_higherDirectImageBaseChange_zero_app_iff M).1 (h H),
      fun h _ _ _ _ _ H ↦ (H.toCommSq.isIso_higherDirectImageBaseChange_zero_app_iff M).2 (h H)⟩

variable {f M q}

namespace HigherDirectImageCommutesWithBaseChange

/-- If the formation of `R^q f_* M` commutes with every base change, then the base change map of
each cartesian square over `f` is an isomorphism. -/
theorem isIso (h : f.HigherDirectImageCommutesWithBaseChange M q) {X' Y' : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} (H : IsPullback g' f' f g) :
    IsIso ((higherDirectImageBaseChange H.w q).app M) :=
  (f.higherDirectImageCommutesWithBaseChange_iff M q).1 h H

/-- If the formation of `R^q f_* M` commutes with every base change, then so does that of
`R^q f_* M'` for every module `M'` isomorphic to `M`. -/
theorem of_iso (h : f.HigherDirectImageCommutesWithBaseChange M q) {M' : X.Modules} (e : M ≅ M') :
    f.HigherDirectImageCommutesWithBaseChange M' q :=
  (f.higherDirectImageCommutesWithBaseChange_iff M' q).2 fun _ _ _ _ _ H ↦
    (NatTrans.isIso_app_iff_of_iso _ e).1 (h.isIso H)

variable {X₁ Y₁ : Scheme.{u}} {g' : X₁ ⟶ X} {f₁ : X₁ ⟶ Y₁} {g : Y₁ ⟶ Y}

/-- If the formation of `R^q f_* M` commutes with every base change, then so does that of
`R^q f₁_* g'^* M` for every base change `f₁ : X₁ ⟶ Y₁` of `f`, with projection `g' : X₁ ⟶ X`. -/
theorem of_isPullback (h : f.HigherDirectImageCommutesWithBaseChange M q)
    (H : IsPullback g' f₁ f g) :
    f₁.HigherDirectImageCommutesWithBaseChange ((Modules.pullback g').obj M) q := by
  refine (f₁.higherDirectImageCommutesWithBaseChange_iff _ q).2 fun X' Y' k' f' k K ↦ ?_
  have h₁ := h.isIso H
  have h₂ := h.isIso (K.paste_horiz H)
  rw [H.toCommSq.higherDirectImageBaseChange_horiz_comp K.toCommSq] at h₂
  simpa only [isIso_comp_left_iff, isIso_comp_right_iff] using h₂

/-- If the formation of `R^q f_* M` commutes with every base change and `R^q f_* M = 0`, then
`R^q f₁_* g'^* M = 0` for every base change `f₁ : X₁ ⟶ Y₁` of `f`, with projection `g' : X₁ ⟶ X`. -/
theorem isZero_higherDirectImage_of_isPullback (h : f.HigherDirectImageCommutesWithBaseChange M q)
    (H : IsPullback g' f₁ f g) (hM : Limits.IsZero ((f.higherDirectImage q).obj M)) :
    Limits.IsZero ((f₁.higherDirectImage q).obj ((Modules.pullback g').obj M)) :=
  have := h.isIso H
  ((Modules.pullback g).map_isZero hM).of_iso
    (asIso ((higherDirectImageBaseChange H.w q).app M)).symm

/-- If the formation of `R^q f_* M` commutes with every base change and `R^q f_* M` is a vector
bundle of rank `r`, then so is `R^q f₁_* g'^* M` for every base change `f₁ : X₁ ⟶ Y₁` of `f`, with
projection `g' : X₁ ⟶ X`. -/
theorem isVectorBundleOfRank_higherDirectImage_of_isPullback
    (h : f.HigherDirectImageCommutesWithBaseChange M q) (H : IsPullback g' f₁ f g) {r : ℕ}
    (hM : Modules.isVectorBundleOfRank Y r ((f.higherDirectImage q).obj M)) :
    Modules.isVectorBundleOfRank Y₁ r
      ((f₁.higherDirectImage q).obj ((Modules.pullback g').obj M)) :=
  have := h.isIso H
  (Modules.isVectorBundleOfRank Y₁ r).prop_of_iso
    (asIso ((higherDirectImageBaseChange H.w q).app M)) (Modules.isVectorBundleOfRank_pullback g hM)

/-- Let `f₁` be the base change of `f` along `g : Y₁ ⟶ Y`, and suppose that the base change map of
`R^q f_* M` along `g` is an isomorphism. If the formation of `R^q f₁_* g'^* M` commutes with every
base change, then the base change map of `R^q f_* M` along every morphism that factors through `g`
is an isomorphism. -/
theorem isIso_of_comp_eq
    (h : f₁.HigherDirectImageCommutesWithBaseChange ((Modules.pullback g').obj M) q)
    (H : IsPullback g' f₁ f g) [IsIso ((higherDirectImageBaseChange H.w q).app M)]
    {X' Y' : Scheme.{u}} {k' : X' ⟶ X} {f' : X' ⟶ Y'} {k : Y' ⟶ Y} (K : IsPullback k' f' f k)
    (a : Y' ⟶ Y₁) (ha : a ≫ g = k) :
    IsIso ((higherDirectImageBaseChange K.w q).app M) := by
  subst ha
  -- The top morphism `k'` factors through `g'`, by the universal property of the square of `g`.
  obtain ⟨a', rfl, ha'⟩ := H.exists_lift k' (f' ≫ a) (by rw [K.w, Category.assoc])
  have := h.isIso (IsPullback.of_right K ha' H)
  rw [H.toCommSq.isIso_higherDirectImageBaseChange_app_horiz_comp_iff ⟨ha'⟩]
  infer_instance

end HigherDirectImageCommutesWithBaseChange

end AlgebraicGeometry.Scheme.Hom
