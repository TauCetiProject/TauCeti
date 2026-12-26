/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Sections
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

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
* `CategoryTheory.Over.exists_isPullback_and_one_left_comp_eq`: if a pullback carries a group
  structure over the new base, a projection can be chosen to send its identity to any lift
  of the base map.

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
  rw [MonObj.mulLeft_def, MonObj.mulLeft_def, Over.mul_left_comp_of_mul_left_comp w hμ]
  conv_rhs => rw [Hom.mul_def, Over.comp_left, Over.lift_left, ← Category.assoc]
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
  -- the comparison `Over.pullbackComp b x` is monoidal, so its component at `G` is a
  -- homomorphism of monoid objects
  let m := ((Functor.mapMonNatTrans (Over.pullbackComp b x).hom ≫
    (Functor.mapMonCompIso (F := Over.pullback x) (G := Over.pullback b)).hom).app (Mon.mk G))
  let e : (Over.pullback (b ≫ x)).obj G ⟶ (Over.pullback b).obj ((Over.pullback x).obj G) :=
    m.hom
  have : IsMonHom e := m.isMonHom_hom
  -- `e` is the component of `Over.pullbackComp b x` at `G`, followed by an identity
  have he₀ : e.left = ((Over.pullbackComp b x).hom.app G).left := by
    change ((Over.pullbackComp b x).hom.app G ≫
      𝟙 ((Over.pullback x ⋙ Over.pullback b).obj G)).left = _
    rw [Category.comp_id]
  -- followed by the projection, `e` is the comparison map `f`
  have he : e.left ≫ pullback.fst (pullback.snd G.hom x) b = f := by
    have h₁ := Over.pullbackCompIsoOfEq_inv_app_left_fst_fst (a := b) (b := x) rfl G
    have h₂ := Over.pullbackCompIsoOfEq_inv_app_left_snd (a := b) (b := x) rfl G
    simp only [Over.pullbackCompIsoOfEq_rfl, Iso.symm_inv] at h₁ h₂
    apply pullback.hom_ext
    · rw [he₀, Category.assoc, h₁, hf₁]
    · rw [he₀, Category.assoc, pullback.condition, reassoc_of% h₂, hf₂]
  have hz'' : (z' ≫ e).left ≫ pullback.fst (pullback.snd G.hom x) b = b ≫ z.left := by
    rw [Over.comp_left, Category.assoc, he, hz']
  have h := congrArg (fun φ ↦ φ.left ≫ pullback.fst (pullback.snd G.hom x) b)
    (MonObj.mulLeft_comp e z')
  simp only [Over.comp_left, Category.assoc] at h
  have h' : (MonObj.mulLeft (z' ≫ e)).left ≫ pullback.fst (pullback.snd G.hom x) b =
      pullback.fst (pullback.snd G.hom x) b ≫ (MonObj.mulLeft z).left :=
    MonObj.mulLeft_left_comp_pullback_fst b hz''
  rw [← he, Category.assoc, h, h']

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

/-- If `G` is a group object over `S'` whose underlying object is the pullback of `π` along `p`,
the pullback projection can be chosen to send the identity section to any lift `x` of `p`
through `π`. -/
theorem _root_.CategoryTheory.Over.exists_isPullback_and_one_left_comp_eq
    {X : C} {π : X ⟶ S} {p : S' ⟶ S}
    (G : Over S') [GrpObj G] {g : G.left ⟶ X} {x : S' ⟶ X} (H : IsPullback g G.hom π p)
    (hx : x ≫ π = p) :
    ∃ g' : G.left ⟶ X, IsPullback g' G.hom π p ∧ η[G].left ≫ g' = x := by
  let P : 𝟙_ (Over S') ⟶ G :=
    Over.homMk (H.lift x (𝟙 S') (by simp [hx])) (H.lift_snd _ _ _)
  let e := leftTranslation P
  refine ⟨e.hom.left ≫ g, ?_, ?_⟩
  · have he : IsPullback e.hom.left G.hom G.hom (𝟙 S') :=
      .of_horiz_isIso ⟨(Over.w e.hom).trans (Category.comp_id _).symm⟩
    simpa only [Category.id_comp] using he.paste_horiz H
  · have hP : η[G].left ≫ e.hom.left = P.left := by
      simpa only [Hom.one_def, toUnit_unit, Category.id_comp, Over.comp_left] using
        congrArg Over.Hom.left (one_comp_leftTranslation_hom P)
    rw [← Category.assoc, hP]
    exact H.lift_fst _ _ _

end TauCeti
