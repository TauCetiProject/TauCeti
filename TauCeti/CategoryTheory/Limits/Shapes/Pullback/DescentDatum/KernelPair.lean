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

## Main statements

* `TauCeti.DescentDatum.isPullback_faceMap`: `S' ×_S (S' ×_S X)` is the fibre product of `pr₂` and
  `D.act`, along `(s₁, (s₂, x)) ↦ (s₁, s₂ · x)` and `(s₁, (s₂, x)) ↦ (s₂, x)`.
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
