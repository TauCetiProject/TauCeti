/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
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
datum, effective or not, in the form `TauCeti.DescentDatum.isPullback_faceMap`. The two are
packaged as chosen pullbacks (`TauCeti.DescentDatum.chosenPullback₃`), which is the form in which
Mathlib's descent data for a pseudofunctor along `q`
(`CategoryTheory.Pseudofunctor.DescentData'`) are stated. This translates descent data relative
to `p` on objects over `X` into descent data along the single morphism `q`.

## Main statements

* `TauCeti.DescentDatum.isPullback_faceMap`: `S' ×_S (S' ×_S X)` is the fibre product of `pr₂` and
  `D.act`, along `(s₁, (s₂, x)) ↦ (s₁, s₂ · x)` and `(s₁, (s₂, x)) ↦ (s₂, x)`.
* `TauCeti.DescentDatum.Hom.isPullback_act_snd`: for an isomorphism of descent data
  `g : Y ×_S S' ≅ X`, the action space of `D` is the kernel pair of `X ≅ Y ×_S S' ⟶ Y`.
* `TauCeti.DescentDatum.Hom.isPullback_hom`: for an isomorphism of descent data
  `g : Y ×_S S' ≅ X`, the object `X` is the base change of `Y` along `p`, through the quotient map.
* `TauCeti.DescentDatum.chosenPullback₃`: the triple fibre product of a quotient map with itself,
  as a chosen triple pullback, with its projections described by
  `TauCeti.DescentDatum.chosenPullback₃_p₁` and its companions.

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
/-- The face map `(s₁, (s₂, x)) ↦ (s₁, x)`. -/
local notation "ρ" => pullback.lift q₁ (q₂ ≫ pr₂) (DescentDatum.fst_comp_eq_snd_snd_comp p X)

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

/-- The chosen triple fibre product of a kernel-pair quotient map `q` of `D` with itself: the
twice-iterated action space `S' ×_S (S' ×_S X)`, whose point `(s₁, (s₂, x))` is the triple
`(s₁ · x, s₂ · x, x)` of points of `X` with the same image in `T`. Its projections to the action
space, viewed as `X ×_T X`, are `(s₁, (s₂, x)) ↦ (s₁, s₂ · x)`, `(s₁, (s₂, x)) ↦ (s₂, x)` and
`(s₁, (s₂, x)) ↦ (s₁, x)`. -/
@[expose] noncomputable def chosenPullback₃ (D : DescentDatum p X) {q : X.left ⟶ T}
    (hq : IsPullback D.act pr₂ q q) :
    ChosenPullback₃ hq.chosenPullback hq.chosenPullback hq.chosenPullback :=
  .ofProjections (isPullback_faceMap D).chosenPullback (μ[D] ≫ D.act) (q₂ ≫ pr₂) rfl rfl ρ
    D.act_assoc.symm (pullback.lift_snd _ _ _)

/-- The chosen pullback underlying `chosenPullback₃ D hq` is the fibre product of
`TauCeti.DescentDatum.isPullback_faceMap`. -/
@[simp]
lemma chosenPullback₃_chosenPullback (D : DescentDatum p X) {q : X.left ⟶ T}
    (hq : IsPullback D.act pr₂ q q) :
    (chosenPullback₃ D hq).chosenPullback = (isPullback_faceMap D).chosenPullback :=
  rfl

/-- The first projection of `chosenPullback₃ D hq` is `(s₁, (s₂, x)) ↦ s₁ · x`. -/
@[simp]
lemma chosenPullback₃_p₁ (D : DescentDatum p X) {q : X.left ⟶ T}
    (hq : IsPullback D.act pr₂ q q) : (chosenPullback₃ D hq).p₁ = μ[D] ≫ D.act :=
  rfl

/-- The second projection of `chosenPullback₃ D hq` is `(s₁, (s₂, x)) ↦ s₂ · x`. -/
@[simp]
lemma chosenPullback₃_p₂ (D : DescentDatum p X) {q : X.left ⟶ T}
    (hq : IsPullback D.act pr₂ q q) : (chosenPullback₃ D hq).p₂ = μ[D] ≫ pr₂ :=
  rfl

/-- The third projection of `chosenPullback₃ D hq` is `(s₁, (s₂, x)) ↦ x`. -/
@[simp]
lemma chosenPullback₃_p₃ (D : DescentDatum p X) {q : X.left ⟶ T}
    (hq : IsPullback D.act pr₂ q q) : (chosenPullback₃ D hq).p₃ = q₂ ≫ pr₂ :=
  rfl

/-- The projection of `chosenPullback₃ D hq` to the action space for its first and third factors,
viewed as `X ×_T X`, is `(s₁, (s₂, x)) ↦ (s₁, x)`. -/
@[simp]
lemma chosenPullback₃_p₁₃ (D : DescentDatum p X) {q : X.left ⟶ T}
    (hq : IsPullback D.act pr₂ q q) : (chosenPullback₃ D hq).p₁₃ = ρ :=
  rfl

/-- The projection of `chosenPullback₃ D hq` to `T` is the image of `s₁ · x` in `T`. -/
@[simp]
lemma chosenPullback₃_p (D : DescentDatum p X) {q : X.left ⟶ T}
    (hq : IsPullback D.act pr₂ q q) : (chosenPullback₃ D hq).p = μ[D] ≫ D.act ≫ q :=
  rfl

end TauCeti.DescentDatum
