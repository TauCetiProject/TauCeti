/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum

/-!
# The action space of an effective descent datum as a kernel pair

Let `p : S' ⟶ S` be a morphism in a category with pullbacks and `D` a descent datum relative to
`p` on `π : X ⟶ S'`, with action `D.act : S' ×_S X ⟶ X`, `(s, x) ↦ s · x`, and second projection
`pr₂ : S' ×_S X ⟶ X`. If `D` is effective, with `g : Y ×_S S' ≅ X` for some `Y` over `S`, then the
quotient map `q : X ≅ Y ×_S S' ⟶ Y` identifies the action space with the kernel pair `X ×_Y X`:
the point `(s, x)` is the pair `(s · x, x)` (`TauCeti.DescentDatum.Hom.isPullback_act_snd`). The
twice-iterated action space `S' ×_S (S' ×_S X)` is then the triple fibre product `X ×_Y X ×_Y X`,
its point `(s₁, (s₂, x))` being the triple `(s₁ · x, s₂ · x, x)`; this holds for every descent
datum, effective or not, in the form `TauCeti.DescentDatum.isPullback_faceMap`. These two squares
are what `CategoryTheory.Pseudofunctor.DescentData.ofIsKernelPair` needs to translate descent data
relative to `p` on objects over `X` into descent data along the single morphism `q`.

The action space also lies over a kernel pair `K` of `p` itself, a fibre product `S' ×_S S'`
with projections `r₁, r₂`, through `(s, x) ↦ (s, π x)`
(`TauCeti.DescentDatum.actionSpaceToKernelPair`). Over the first projection it is the base change
of `π` along `r₁` through the action, and over the second the base change along `r₂` through
`pr₂`: the point `(s, x)` lies over `(s, π x)` and is determined by `s · x` and by `x`. These two
squares compare a structure on `X` that is transported along the action with its base changes
along the two projections of the kernel pair.

## Main statements

* `TauCeti.DescentDatum.isPullback_faceMap`: `S' ×_S (S' ×_S X)` is the fibre product of `pr₂` and
  `D.act`, along `(s₁, (s₂, x)) ↦ (s₁, s₂ · x)` and `(s₁, (s₂, x)) ↦ (s₂, x)`.
* `TauCeti.DescentDatum.isPullback_act_actionSpaceToKernelPair` and
  `TauCeti.DescentDatum.isPullback_snd_actionSpaceToKernelPair`: the action space is the base
  change of `π : X ⟶ S'` along either projection of a kernel pair of `p`, through the action and
  through the second projection.
* `TauCeti.DescentDatum.Hom.isPullback_act_snd`: for an isomorphism of descent data
  `g : Y ×_S S' ≅ X`, the action space of `D` is the kernel pair of `X ≅ Y ×_S S' ⟶ Y`.
* `TauCeti.DescentDatum.Hom.isPullback_hom`: for an isomorphism of descent data
  `g : Y ×_S S' ≅ X`, the object `X` is the base change of `Y` along `p`, through the quotient map.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1.
-/

public section

open CategoryTheory Limits

namespace TauCeti.DescentDatum

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {S S' T : C} {p : S' ⟶ S} {X : Over S'}

/-- The first projection `S' ×_S X ⟶ S'`. -/
local notation "pr₁" => pullback.fst p (X.hom ≫ p)
/-- The second projection `S' ×_S X ⟶ X`. -/
local notation "pr₂" => pullback.snd p (X.hom ≫ p)
/-- The first projection `S' ×_S (S' ×_S X) ⟶ S'`. -/
local notation "q₁" => pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p)
/-- The second projection `S' ×_S (S' ×_S X) ⟶ S' ×_S X`. -/
local notation "q₂" => pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p)
/-- The face map `(s₁, (s₂, x)) ↦ (s₁, s₂ · x)`. -/
local notation "μ[" D "]" => pullback.lift q₁ (q₂ ≫ DescentDatum.act D)
  (DescentDatum.fst_comp_eq_snd_act_comp D)

/-- **The twice-iterated action space is a fibre product.** The square with sides the face map
`(s₁, (s₂, x)) ↦ (s₁, s₂ · x)`, the projection `(s₁, (s₂, x)) ↦ (s₂, x)`, the second projection
and the action of `D` is a pullback square: a pair `(s₁, y)`, `(s₂, x)` of points of the action
space with `y = s₂ · x` is the point `(s₁, (s₂, x))`. -/
theorem isPullback_faceMap (D : DescentDatum p X) : IsPullback μ[D] q₂ pr₂ D.act := by
  refine IsPullback.of_isLimit' ⟨pullback.lift_snd _ _ _⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ pullback.lift (s.fst ≫ pr₁) s.snd ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_))
  · rw [Category.assoc, pullback.condition, ← Category.assoc, s.condition, Category.assoc,
      D.act_hom_assoc, pullback.condition]
  · apply pullback.hom_ext
    · simp
    · simp [s.condition]
  · simp
  · apply pullback.hom_ext
    · simpa using h₁ =≫ pr₁
    · simpa using h₂

section KernelPair

variable {K : C} {r₁ r₂ : K ⟶ S'}

variable (X) in
/-- The morphism `S' ×_S X ⟶ K` from the action space to a kernel pair `K = S' ×_S S'` of `p`,
`(s, x) ↦ (s, π x)`. -/
noncomputable def actionSpaceToKernelPair (hK : IsPullback r₁ r₂ p p) :
    pullback p (X.hom ≫ p) ⟶ K :=
  hK.lift pr₁ (pr₂ ≫ X.hom) (by rw [pullback.condition, Category.assoc])

/-- The point `(s, π x)` of the kernel pair has first coordinate `s`. -/
@[reassoc (attr := simp)]
lemma actionSpaceToKernelPair_fst (hK : IsPullback r₁ r₂ p p) :
    actionSpaceToKernelPair X hK ≫ r₁ = pr₁ :=
  hK.lift_fst _ _ _

/-- The point `(s, π x)` of the kernel pair has second coordinate `π x`. -/
@[reassoc (attr := simp)]
lemma actionSpaceToKernelPair_snd (hK : IsPullback r₁ r₂ p p) :
    actionSpaceToKernelPair X hK ≫ r₂ = pr₂ ≫ X.hom :=
  hK.lift_snd _ _ _

/-- **The action space is the base change of `π` along the second projection of the kernel
pair.** The square with sides `pr₂ : S' ×_S X ⟶ X`, `(s, x) ↦ (s, π x)`, `π : X ⟶ S'` and the
second projection `r₂` of a kernel pair of `p` is a pullback square. -/
theorem isPullback_snd_actionSpaceToKernelPair (hK : IsPullback r₁ r₂ p p) :
    IsPullback pr₂ (actionSpaceToKernelPair X hK) X.hom r₂ :=
  IsPullback.of_bot (by simpa using (IsPullback.of_hasPullback p (X.hom ≫ p)).flip)
    (by simp) hK.flip

/-- **The action space is the base change of `π` along the first projection of the kernel
pair.** The square with sides the action `D.act : S' ×_S X ⟶ X`, `(s, x) ↦ (s, π x)`,
`π : X ⟶ S'` and the first projection `r₁` of a kernel pair of `p` is a pullback square: a point
`y` of `X` and a point `(s₁, s₂)` of the kernel pair with `π y = s₁` come from the point
`(s₁, s₂ · y)` of the action space. -/
theorem isPullback_act_actionSpaceToKernelPair (D : DescentDatum p X)
    (hK : IsPullback r₁ r₂ p p) :
    IsPullback D.act (actionSpaceToKernelPair X hK) X.hom r₁ := by
  refine IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ pullback.lift (s.snd ≫ r₁) (pullback.lift (s.snd ≫ r₂) s.fst ?_ ≫ D.act) ?_)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_))
  · rw [Category.assoc, ← hK.w, ← Category.assoc, ← s.condition, Category.assoc]
  · simp only [Category.assoc, D.act_hom_assoc, pullback.lift_fst_assoc, hK.w]
  · -- `s₁ · (s₂ · y) = s₁ · y = π y · y = y`.
    rw [D.lift_lift_act_comp_act]
    convert D.lift_comp_hom_act s.fst using 2
    exact pullback.hom_ext (by simp [s.condition]) (by simp)
  · exact hK.hom_ext (by simp) (by simp)
  · -- `m = (s₁, x)` with `x = π x · (s₁ · x) = s₂ · y`.
    apply pullback.hom_ext
    · simpa using h₂ =≫ r₁
    · rw [pullback.lift_snd, ← D.lift_act_comp_act, ← Category.assoc]
      congr 1
      exact pullback.hom_ext (by simpa using h₂ =≫ r₂) (by simpa using h₁)

end KernelPair

variable {Y : Over S}

/-- The canonical descent datum on `Y ×_S S'` has kernel pair quotient map the first projection
`Y ×_S S' ⟶ Y`: its action space is the fibre product of `Y ×_S S'` with itself over `Y`, along
the action and the second projection. -/
theorem isPullback_baseChange_act_snd :
    IsPullback (baseChange p Y).act (pullback.snd p (pullback.snd Y.hom p ≫ p))
      (pullback.fst Y.hom p) (pullback.fst Y.hom p) := by
  refine IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ pullback.lift (s.fst ≫ pullback.snd Y.hom p) s.snd ?_) (fun s ↦ ?_) (fun s ↦ ?_)
      (fun s m h₁ h₂ ↦ ?_))
  · simp only [Over.pullback_obj_hom, Category.assoc, ← pullback.condition, ← s.condition_assoc]
  · apply pullback.hom_ext
    · simp [s.condition]
    · simp
  · simp
  · apply pullback.hom_ext
    · simpa using h₁ =≫ pullback.snd Y.hom p
    · simpa using h₂

/-- **The action space of an effective descent datum is a kernel pair.** If `g : Y ×_S S' ≅ X` is
an isomorphism of descent data, then the action space of `D` is the fibre product of `X` with
itself over `Y`, along the action and the second projection, for the quotient map
`X ≅ Y ×_S S' ⟶ Y`. -/
theorem Hom.isPullback_act_snd {D : DescentDatum p X} (g : Hom (baseChange p Y) D)
    [IsIso g.hom] :
    IsPullback D.act pr₂ (CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)
      (CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p) :=
  isPullback_baseChange_act_snd.of_iso
    (asIso (pullback.map p (((Over.pullback p).obj Y).hom ≫ p) p (X.hom ≫ p) (𝟙 S') g.hom.left
      (𝟙 S) (by simp) (by simp))) (asIso g.hom.left) (asIso g.hom.left) (Iso.refl _)
    g.map_act.symm (by simp) (by simp) (by simp)

/-- **An effective descent datum is a base change of its descended object.** If
`g : Y ×_S S' ≅ X` is an isomorphism of descent data, then `X` is the fibre product of `Y` and
`S'` over `S`, along the quotient map `X ≅ Y ×_S S' ⟶ Y` and the structure morphism `X ⟶ S'`. -/
theorem Hom.isPullback_hom {D : DescentDatum p X} (g : Hom (baseChange p Y) D) [IsIso g.hom] :
    IsPullback (CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p) X.hom Y.hom p :=
  (IsPullback.of_hasPullback Y.hom p).of_iso (asIso g.hom.left) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp) (by simp [Over.w g.hom]) (by simp) (by simp)

end TauCeti.DescentDatum
