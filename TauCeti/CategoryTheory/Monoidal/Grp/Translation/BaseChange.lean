/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Sections
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-!
# Base change of translations

Let `C` be a category with pullbacks, `f : S' ⟶ S` a morphism of `C`, `G` and `G'` monoid objects
of `Over S` and `Over S'`, for instance group schemes, and `g : G' ⟶ G` a multiplicative morphism
over `f`. Then `g` intertwines the multiplication by a section `z'` of `G'` with the multiplication
by a section `z` of `G` when `z'` lies over `z`. The projection from the base change of `G` along
`t : S' ⟶ S` to `G` is such a morphism (`CategoryTheory.Over.mul_left_pullback_fst`), and so is the
comparison map between base changes along `x` and along `b ≫ x`.

## Main results

* `TauCeti.MonObj.mulLeft_left_comp_of_mul_left_comp`: a multiplicative morphism over `f`
  intertwines left multiplication by sections lying over each other.
* `TauCeti.MonObj.mulLeft_left_comp_pullback_fst`: compatibility of left multiplication by
  sections with base change.
* `TauCeti.MonObj.mulLeft_left_comp_pullbackLeftPullbackSndIso_inv_fst`: the same for base change
  along a composite `b ≫ x`, through the comparison map `G ×_S T' ⟶ G ×_S T`.
* `TauCeti.leftTranslation_hom_left_comp_pullback_fst`: the same for left translations of a group
  object.

## References

* Extracted from the proof of
  `New.ThetaObject.IsPullbackAlong.translationLift_comm_coordSection` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

open scoped CategoryTheory.MonObj CategoryTheory.Obj

attribute [local instance] Over.cartesianMonoidalCategory

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {S S' : C} (t : S' ⟶ S) {G : Over S}

/-- Let `g : G' ⟶ G` be a morphism over `f : S' ⟶ S` from a monoid object over `S'` to a monoid
object over `S` that is compatible with the multiplications, and `z`, `z'` sections of `G` and `G'`
with `z'` lying over `z`. Then `g` intertwines left multiplication by `z'` with left multiplication
by `z`. -/
@[reassoc]
theorem MonObj.mulLeft_left_comp_of_mul_left_comp {f : S' ⟶ S} {G' : Over S'} [MonObj G]
    [MonObj G'] (g : G'.left ⟶ G.left) (w : g ≫ G.hom = G'.hom ≫ f)
    (hμ : μ[G'].left ≫ g = pullback.map _ _ _ _ g g f w.symm w.symm ≫ μ[G].left)
    {z : 𝟙_ (Over S) ⟶ G} {z' : 𝟙_ (Over S') ⟶ G'} (hz : z'.left ≫ g = f ≫ z.left) :
    (MonObj.mulLeft z').left ≫ g = g ≫ (MonObj.mulLeft z).left := by
  rw [MonObj.mulLeft_def, MonObj.mulLeft_def, Hom.mul_def, Hom.mul_def, Over.comp_left,
    Over.comp_left, Category.assoc, hμ, Over.lift_left, Over.lift_left, ← Category.assoc,
    ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp [reassoc_of% w, hz]
  · simp

/-- Let `G` be a monoid object over `S` and `z`, `z'` sections of `G` and of its base change `G'`
along `t : S' ⟶ S` with the same image in `G`. The projection `G' ⟶ G` intertwines left
multiplication by `z'` with left multiplication by `z`. -/
@[reassoc]
theorem MonObj.mulLeft_left_comp_pullback_fst [MonObj G] {z : 𝟙_ (Over S) ⟶ G}
    {z' : 𝟙_ (Over S') ⟶ (Over.pullback t).obj G}
    (hz : z'.left ≫ pullback.fst G.hom t = t ≫ z.left) :
    (MonObj.mulLeft z').left ≫ pullback.fst G.hom t =
      pullback.fst G.hom t ≫ (MonObj.mulLeft z).left :=
  MonObj.mulLeft_left_comp_of_mul_left_comp _ pullback.condition
    (Over.mul_left_pullback_fst t G) hz

/-- Let `G` be a monoid object over `S`, `x : T ⟶ S` and `b : T' ⟶ T`, and let `z` and `z'` be
sections of the base changes of `G` along `x` and along `b ≫ x` such that `z'` lies over `b`
followed by `z`. The comparison map `G ×_S T' ⟶ G ×_S T` intertwines left multiplication by `z'`
with left multiplication by `z`. -/
theorem MonObj.mulLeft_left_comp_pullbackLeftPullbackSndIso_inv_fst {T T' : C} (x : T ⟶ S)
    (b : T' ⟶ T) [MonObj G] {z : 𝟙_ (Over T) ⟶ (Over.pullback x).obj G}
    {z' : 𝟙_ (Over T') ⟶ (Over.pullback (b ≫ x)).obj G}
    (hz : z'.left ≫ pullback.fst G.hom (b ≫ x) = b ≫ z.left ≫ pullback.fst G.hom x) :
    (MonObj.mulLeft z').left ≫ (pullbackLeftPullbackSndIso G.hom x b).inv ≫ pullback.fst _ _ =
      ((pullbackLeftPullbackSndIso G.hom x b).inv ≫ pullback.fst _ _) ≫
        (MonObj.mulLeft z).left := by
  set f := (pullbackLeftPullbackSndIso G.hom x b).inv ≫ pullback.fst _ _
  have hf₁ : f ≫ pullback.fst G.hom x = pullback.fst G.hom (b ≫ x) := by simp [f]
  have hf₂ : f ≫ pullback.snd G.hom x = pullback.snd G.hom (b ≫ x) ≫ b := by simp [f]
  clear_value f
  -- `z'` lies over `z`: compare both projections to `G` and to `T`
  have hz' : z'.left ≫ f = b ≫ z.left := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hf₁, hz]
    · have h' : z'.left ≫ pullback.snd G.hom (b ≫ x) = 𝟙 _ := Over.w z'
      have h : z.left ≫ pullback.snd G.hom x = 𝟙 _ := Over.w z
      simp only [Category.assoc, hf₂, reassoc_of% h', h]
      exact (Category.comp_id b).symm
  -- `f` is multiplicative: compare the projections to `G` (by `Over.mul_left_pullback_fst`)
  -- and to `T`
  have hμ : μ[(Over.pullback (b ≫ x)).obj G].left ≫ f =
      pullback.map _ _ _ _ f f b hf₂.symm hf₂.symm ≫ μ[(Over.pullback x).obj G].left := by
    apply pullback.hom_ext
    · have hm : pullback.map _ _ _ _ f f b hf₂.symm hf₂.symm ≫
          pullback.map _ _ _ _ (pullback.fst G.hom x) (pullback.fst G.hom x) x
            pullback.condition.symm pullback.condition.symm =
          pullback.map _ _ _ _ (pullback.fst G.hom (b ≫ x)) (pullback.fst G.hom (b ≫ x)) (b ≫ x)
            pullback.condition.symm pullback.condition.symm := by
        apply pullback.hom_ext <;> simp [hf₁]
      simp only [Category.assoc, hf₁, Over.mul_left_pullback_fst, reassoc_of% hm]
    · have h' : μ[(Over.pullback (b ≫ x)).obj G].left ≫ pullback.snd G.hom (b ≫ x) =
          pullback.fst (pullback.snd G.hom (b ≫ x)) (pullback.snd G.hom (b ≫ x)) ≫
            pullback.snd G.hom (b ≫ x) := Over.w μ[(Over.pullback (b ≫ x)).obj G]
      have h : μ[(Over.pullback x).obj G].left ≫ pullback.snd G.hom x =
          pullback.fst (pullback.snd G.hom x) (pullback.snd G.hom x) ≫ pullback.snd G.hom x :=
        Over.w μ[(Over.pullback x).obj G]
      calc _ = μ[(Over.pullback (b ≫ x)).obj G].left ≫ pullback.snd G.hom (b ≫ x) ≫ b := by
            rw [Category.assoc, hf₂]
        _ = pullback.fst (pullback.snd G.hom (b ≫ x)) (pullback.snd G.hom (b ≫ x)) ≫
            pullback.snd G.hom (b ≫ x) ≫ b := by rw [reassoc_of% h']
        _ = pullback.fst (pullback.snd G.hom (b ≫ x)) (pullback.snd G.hom (b ≫ x)) ≫ f ≫
            pullback.snd G.hom x := by rw [hf₂]
        _ = _ := by
          rw [Category.assoc, h]
          simp
  exact MonObj.mulLeft_left_comp_of_mul_left_comp (G := (Over.pullback x).obj G)
    (G' := (Over.pullback (b ≫ x)).obj G) f hf₂ hμ hz'

/-- Let `G` be a group object over `S`, for instance a group scheme, and `z`, `z'` sections of `G`
and of its base change `G'` along `t : S' ⟶ S` with the same image in `G`. The projection `G' ⟶ G`
intertwines the translation by `z'` with the translation by `z`. -/
@[reassoc]
theorem leftTranslation_hom_left_comp_pullback_fst [GrpObj G] {z : 𝟙_ (Over S) ⟶ G}
    {z' : 𝟙_ (Over S') ⟶ (Over.pullback t).obj G}
    (hz : z'.left ≫ pullback.fst G.hom t = t ≫ z.left) :
    (leftTranslation z').hom.left ≫ pullback.fst G.hom t =
      pullback.fst G.hom t ≫ (leftTranslation z).hom.left := by
  simpa only [leftTranslation_hom] using MonObj.mulLeft_left_comp_pullback_fst t hz

end TauCeti
