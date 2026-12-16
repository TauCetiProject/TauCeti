/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle
public import TauCeti.AlgebraicGeometry.BaseChangeSection

/-!
# Descent of unit cocycles along base change

When a morphism preserves global functions after every base change through the test scheme, a
unit cocycle on the base change of a family is induced by a unique cocycle on the original family.

`UnitCocycle.pullBaseChange` pulls a cocycle back along the projections from the base changed
family. `UnitCocycle.ofBaseChange` recovers its values on the original family by inverting the
pullback on global functions. The two operations form `UnitCocycle.baseChangeEquiv`.

This construction adapts two declarations from the Jacobian formalization:
`AlgebraicGeometry.DescentCocycle.ofBaseChange` and
`AlgebraicGeometry.DescentCocycle.pull_ofBaseChange`.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.UnitCocycle

variable {S X : Scheme.{u}} (f : X ⟶ S) {T : Over S} {ι : Type*} {U : ι → Over S}
  (g : ∀ i, U i ⟶ T)

private abbrev baseChange := Over.pullback f ⋙ Over.forget X

private abbrev overTest {Y : Scheme.{u}} (p : Y ⟶ T.left) : Over S := Over.mk (p ≫ T.hom)

private def testLeg {Y : Scheme.{u}} (p : Y ⟶ T.left) {i : ι} (a : Y ⟶ (U i).left)
    (h : a ≫ (g i).left = p) : overTest p ⟶ U i :=
  Over.homMk a (by
    -- Unfold the source structure map to use the triangle for the family arrow.
    change a ≫ (U i).hom = p ≫ T.hom
    rw [← Over.w (g i), ← Category.assoc, h])

private def testMap {Y Z : Scheme.{u}} (p : Y ⟶ T.left) (k : Z ⟶ Y) :
    overTest (k ≫ p) ⟶ overTest p := Over.homMk k (by simp)

private lemma baseChange_testLeg_comp {Y : Scheme.{u}} (p : Y ⟶ T.left) {i j : ι}
    (a : Y ⟶ (U i).left) (b : Y ⟶ (U j).left)
    (ha : a ≫ (g i).left = p) (hb : b ≫ (g j).left = p) :
    (baseChange f).map (testLeg g p a ha) ≫ (baseChange f).map (g i) =
      (baseChange f).map (testLeg g p b hb) ≫ (baseChange f).map (g j) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext
  exact ha.trans hb.symm

private def baseChangeValue (c : UnitCocycle (S := (baseChange f).obj T)
    (X := fun i ↦ (baseChange f).obj (U i)) (fun i ↦ (baseChange f).map (g i)))
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (pullback.fst (p ≫ T.hom) f).appTop)
    {Y : Scheme.{u}} (p : Y ⟶ T.left) {i j : ι}
    (a : Y ⟶ (U i).left) (b : Y ⟶ (U j).left)
    (ha : a ≫ (g i).left = p) (hb : b ≫ (g j).left = p) : Γ(Y, ⊤) :=
  (Equiv.ofBijective _ (hf p)).symm
    (c.val (Y := (baseChange f).obj (overTest p)) (i₁ := i) (i₂ := j)
      ((baseChange f).map (testLeg g p a ha))
      ((baseChange f).map (testLeg g p b hb)) (baseChange_testLeg_comp f g p a b ha hb))

private lemma appTop_baseChangeValue (c : UnitCocycle (S := (baseChange f).obj T)
    (X := fun i ↦ (baseChange f).obj (U i)) (fun i ↦ (baseChange f).map (g i)))
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (pullback.fst (p ≫ T.hom) f).appTop)
    {Y : Scheme.{u}} (p : Y ⟶ T.left) {i j : ι}
    (a : Y ⟶ (U i).left) (b : Y ⟶ (U j).left)
    (ha : a ≫ (g i).left = p) (hb : b ≫ (g j).left = p) :
    (pullback.fst (p ≫ T.hom) f).appTop (baseChangeValue f g c hf p a b ha hb) =
      c.val (Y := (baseChange f).obj (overTest p)) (i₁ := i) (i₂ := j)
        ((baseChange f).map (testLeg g p a ha))
        ((baseChange f).map (testLeg g p b hb)) (baseChange_testLeg_comp f g p a b ha hb) :=
  (Equiv.ofBijective _ (hf p)).apply_symm_apply _

private lemma baseChangeValue_eq (c : UnitCocycle (S := (baseChange f).obj T)
    (X := fun i ↦ (baseChange f).obj (U i)) (fun i ↦ (baseChange f).map (g i)))
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (pullback.fst (p ≫ T.hom) f).appTop)
    {Y : Scheme.{u}} (p : Y ⟶ T.left) {i j : ι}
    (a : Y ⟶ (U i).left) (b : Y ⟶ (U j).left)
    (ha : a ≫ (g i).left = p) (hb : b ≫ (g j).left = p) :
    baseChangeValue f g c hf p a b ha hb =
      baseChangeValue f g c hf _ a b rfl (hb.trans ha.symm) := by
  subst p
  rfl

private lemma baseChangeValue_naturality (c : UnitCocycle (S := (baseChange f).obj T)
    (X := fun i ↦ (baseChange f).obj (U i)) (fun i ↦ (baseChange f).map (g i)))
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (pullback.fst (p ≫ T.hom) f).appTop)
    {Y Z : Scheme.{u}} (k : Z ⟶ Y)
    (p : Y ⟶ T.left) {i j : ι} (a : Y ⟶ (U i).left) (b : Y ⟶ (U j).left)
    (ha : a ≫ (g i).left = p) (hb : b ≫ (g j).left = p) :
    k.appTop (baseChangeValue f g c hf p a b ha hb) =
      baseChangeValue f g c hf (k ≫ p) (k ≫ a) (k ≫ b) (by simp [ha]) (by simp [hb]) := by
  apply (hf (k ≫ p)).injective
  have hfst : (baseChange f).map (testMap p k) ≫ pullback.fst (p ≫ T.hom) f =
      pullback.fst ((k ≫ p) ≫ T.hom) f ≫ k :=
    (Over.isPullback_pullback_map_left f (testMap p k)).w
  rw [appTop_baseChangeValue, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← hfst, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    appTop_baseChangeValue, UnitCocycle.appTop_val]
  apply UnitCocycle.val_congr
  · simp only [← Functor.map_comp, testMap, testLeg, ← Over.homMk_comp]
  · simp only [← Functor.map_comp, testMap, testLeg, ← Over.homMk_comp]

/-- A unit cocycle descends along a morphism that induces a bijection on global functions
after every base change through the test scheme. -/
def ofBaseChange
    (c : UnitCocycle (S := ((Over.pullback f).obj T).left)
      (X := fun i ↦ ((Over.pullback f).obj (U i)).left)
      (fun i ↦ ((Over.pullback f).map (g i)).left))
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (pullback.fst (p ≫ T.hom) f).appTop) :
    UnitCocycle (fun i ↦ (g i).left) where
  val _ _ _ a b h := baseChangeValue f g c hf _ a b rfl h.symm
  appTop_val Z Y k i j a b h := by
    rw [baseChangeValue_naturality, baseChangeValue_eq]
  val_self Y i a := by
    -- The diagonal value is defined by the inverse global-sections map.
    change baseChangeValue f g c hf _ a a rfl rfl = 1
    apply (hf (a ≫ (g i).left)).injective
    rw [appTop_baseChangeValue, map_one, UnitCocycle.val_self]
  val_mul Y i j k a b d hab hbd := by
    let p := a ≫ (g i).left
    have h₁ : b ≫ (g j).left = p := hab.symm
    have h₂ : d ≫ (g k).left = p := (hab.trans hbd).symm
    -- Expose the three values so their test maps can be identified over the same base.
    change baseChangeValue f g c hf p a b rfl h₁ * baseChangeValue f g c hf _ b d rfl _ =
      baseChangeValue f g c hf p a d rfl h₂
    rw [← baseChangeValue_eq f g c hf p b d h₁ h₂]
    apply (hf p).injective
    rw [map_mul, appTop_baseChangeValue, appTop_baseChangeValue, appTop_baseChangeValue,
      UnitCocycle.val_mul]

private lemma baseChange_map_fst {V W : Over S} (a : V ⟶ W) :
    (baseChange f).map a ≫ pullback.fst W.hom f = pullback.fst V.hom f ≫ a.left :=
  (Over.isPullback_pullback_map_left f a).w

/-- Pulling a descended value back to the base changed test scheme recovers the original
transition function evaluated on the induced test maps. -/
lemma appTop_ofBaseChange_val
    (c : UnitCocycle (fun i ↦ ((Over.pullback f).map (g i)).left))
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (pullback.fst (p ≫ T.hom) f).appTop)
    {Y : Scheme.{u}} (p : Y ⟶ T.left) {i j : ι}
    (a : Y ⟶ (U i).left) (b : Y ⟶ (U j).left)
    (ha : a ≫ (g i).left = p) (hb : b ≫ (g j).left = p) :
    (pullback.fst (p ≫ T.hom) f).appTop ((ofBaseChange f g c hf).val a b (ha.trans hb.symm)) =
      c.val
        (((Over.pullback f).map (Over.homMk (U := Over.mk (p ≫ T.hom)) a
          (by
            -- Apply the family triangle to the first test map.
            change a ≫ (U i).hom = p ≫ T.hom
            rw [← Over.w (g i), ← Category.assoc, ha]))).left)
        (((Over.pullback f).map (Over.homMk (U := Over.mk (p ≫ T.hom)) b
          (by
            -- Apply the family triangle to the second test map.
            change b ≫ (U j).hom = p ≫ T.hom
            rw [← Over.w (g j), ← Category.assoc, hb]))).left)
        (by
          -- Compose before pulling back, so the equality is the original family relation.
          change (Over.pullback f ⋙ Over.forget X).map _ ≫
            (Over.pullback f ⋙ Over.forget X).map (g i) =
            (Over.pullback f ⋙ Over.forget X).map _ ≫
              (Over.pullback f ⋙ Over.forget X).map (g j)
          rw [← Functor.map_comp, ← Functor.map_comp]
          congr 1
          ext
          exact ha.trans hb.symm) := by
  subst p
  exact appTop_baseChangeValue f g c hf _ a b rfl hb

private lemma baseChange_map_snd {V W : Over S} (a : V ⟶ W) :
    (baseChange f).map a ≫ pullback.snd W.hom f = pullback.snd V.hom f :=
  Over.w ((Over.pullback f).map a)

/-- Pull back a unit cocycle to the base change of its family. -/
def pullBaseChange (c : UnitCocycle (S := T.left) (X := fun i ↦ (U i).left)
    (fun i ↦ (g i).left)) :
    UnitCocycle (S := ((Over.pullback f).obj T).left)
      (X := fun i ↦ ((Over.pullback f).obj (U i)).left)
      (fun i ↦ ((Over.pullback f).map (g i)).left) :=
  c.pull (α := id) (p' := fun i ↦ pullback.fst (U i).hom f)
    (p := pullback.fst T.hom f) (fun i ↦ (baseChange_map_fst f (g i)).symm)

/-- A pulled-back transition function is the original function evaluated after projecting
both test maps to the original family. -/
@[simp]
lemma pullBaseChange_val (c : UnitCocycle (fun i ↦ (g i).left))
    {Y : Scheme.{u}} {i j : ι} (a : Y ⟶ pullback (U i).hom f) (b : Y ⟶ pullback (U j).hom f)
    (h : a ≫ ((Over.pullback f).map (g i)).left = b ≫ ((Over.pullback f).map (g j)).left) :
    (pullBaseChange f g c).val a b h =
      c.val (a ≫ pullback.fst (U i).hom f) (b ≫ pullback.fst (U j).hom f)
        (by
          simpa only [Category.assoc, (Over.isPullback_pullback_map_left f (g i)).w,
            (Over.isPullback_pullback_map_left f (g j)).w] using
            congrArg (fun m ↦ m ≫ pullback.fst T.hom f) h) := by
  rw [pullBaseChange, UnitCocycle.pull_val]

/-- The projection formula for pulling back a unit cocycle to the base changed family. -/
lemma pullBaseChange_eq_pull (c : UnitCocycle (S := T.left) (X := fun i ↦ (U i).left)
    (fun i ↦ (g i).left)) :
    pullBaseChange f g c = c.pull (α := id) (p' := fun i ↦ pullback.fst (U i).hom f)
      (p := pullback.fst T.hom f)
      (f' := fun i ↦ ((Over.pullback f).map (g i)).left)
      (fun i ↦ (Over.isPullback_pullback_map_left f (g i)).w.symm) := by
  rw [pullBaseChange]

@[simp]
lemma ofBaseChange_pullBaseChange (c : UnitCocycle (S := T.left) (X := fun i ↦ (U i).left)
    (fun i ↦ (g i).left))
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (pullback.fst (p ≫ T.hom) f).appTop) :
    ofBaseChange f g (pullBaseChange f g c) hf = c := by
  apply UnitCocycle.ext
  intro Y i j a b h
  let p := a ≫ (g i).left
  apply (hf p).injective
  -- Reduce the descended value to the inverse map whose image is known.
  change (pullback.fst (p ≫ T.hom) f).appTop
    (baseChangeValue f g (pullBaseChange f g c) hf p a b rfl h.symm) = _
  rw [appTop_baseChangeValue, UnitCocycle.appTop_val, pullBaseChange, UnitCocycle.pull_val]
  apply c.val_congr
  · exact baseChange_map_fst f (testLeg g p a rfl)
  · exact baseChange_map_fst f (testLeg g p b h.symm)

private lemma lift_comp_baseChange_testLeg {Y : Scheme.{u}} {i : ι} {p : Y ⟶ T.left}
    (a : Y ⟶ (baseChange f).obj (U i))
    (ha : (a ≫ pullback.fst (U i).hom f) ≫ (g i).left = p)
    (r : Y ⟶ X) (hr : a ≫ pullback.snd (U i).hom f = r)
    (hpr : (𝟙 Y) ≫ (overTest p).hom = r ≫ f) :
    pullback.lift (𝟙 Y) r hpr ≫
        (baseChange f).map (testLeg g p (a ≫ pullback.fst (U i).hom f) ha) = a := by
  apply pullback.hom_ext
  · rw [Category.assoc, baseChange_map_fst, ← Category.assoc,
      pullback.lift_fst, Category.id_comp]
    rfl
  · rw [Category.assoc, baseChange_map_snd, pullback.lift_snd, hr]

@[simp]
lemma pullBaseChange_ofBaseChange
    (c : UnitCocycle (S := ((Over.pullback f).obj T).left)
      (X := fun i ↦ ((Over.pullback f).obj (U i)).left)
      (fun i ↦ ((Over.pullback f).map (g i)).left))
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (pullback.fst (p ≫ T.hom) f).appTop) :
    pullBaseChange f g (ofBaseChange f g c hf) = c := by
  apply UnitCocycle.ext
  intro Y i j a b h
  -- Use the forgotten pullback functor so both projection rewrites apply to the same equality.
  change a ≫ (baseChange f).map (g i) = b ≫ (baseChange f).map (g j) at h
  let p := (a ≫ pullback.fst (U i).hom f) ≫ (g i).left
  let r := a ≫ pullback.snd (U i).hom f
  have hp : (b ≫ pullback.fst (U j).hom f) ≫ (g j).left = p := by
    simpa only [p, Category.assoc, baseChange_map_fst] using
      congrArg (fun m ↦ m ≫ pullback.fst T.hom f) h.symm
  have hr : b ≫ pullback.snd (U j).hom f = r := by
    simpa only [r, Category.assoc, baseChange_map_snd] using
      congrArg (fun m ↦ m ≫ pullback.snd T.hom f) h.symm
  have hpr : (𝟙 Y) ≫ (overTest p).hom = r ≫ f := by
    rw [Category.id_comp]
    -- The test scheme's structure map is the composite through T.
    change p ≫ T.hom = r ≫ f
    simp only [p, r, Category.assoc, Over.w, pullback.condition]
  let z := pullback.lift (𝟙 Y) r hpr
  rw [pullBaseChange, UnitCocycle.pull_val]
  let v := baseChangeValue f g c hf p (a ≫ pullback.fst (U i).hom f)
    (b ≫ pullback.fst (U j).hom f) rfl hp
  -- Identify the rewritten pullback value with the chosen descended section.
  change v = c.val a b h
  have hv : z.appTop ((pullback.fst (p ≫ T.hom) f).appTop v) = v := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    simp [z]
  rw [← hv, appTop_baseChangeValue, UnitCocycle.appTop_val]
  apply c.val_congr
  · exact lift_comp_baseChange_testLeg f g a rfl r rfl hpr
  · exact lift_comp_baseChange_testLeg f g b hp r hr hpr

/-- Unit cocycles on a family agree with those on its base change when the base change
preserves global functions on all schemes over the test scheme. -/
def baseChangeEquiv
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (pullback.fst (p ≫ T.hom) f).appTop) :
    UnitCocycle (S := T.left) (X := fun i ↦ (U i).left) (fun i ↦ (g i).left) ≃
      UnitCocycle (S := ((Over.pullback f).obj T).left)
        (X := fun i ↦ ((Over.pullback f).obj (U i)).left)
        (fun i ↦ ((Over.pullback f).map (g i)).left) where
  toFun := pullBaseChange f g
  invFun c := ofBaseChange f g c hf
  left_inv c := ofBaseChange_pullBaseChange f g c hf
  right_inv c := pullBaseChange_ofBaseChange f g c hf

/-- The cocycle base-change equivalence acts by pulling back the cocycle. -/
@[simp]
lemma baseChangeEquiv_apply
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (pullback.fst (p ≫ T.hom) f).appTop)
    (c : UnitCocycle (fun i ↦ (g i).left)) :
    baseChangeEquiv f g hf c = pullBaseChange f g c := by
  unfold baseChangeEquiv
  rfl

/-- The inverse cocycle base-change equivalence recovers the original family cocycle. -/
@[simp]
lemma baseChangeEquiv_symm_apply
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (pullback.fst (p ≫ T.hom) f).appTop)
    (c : UnitCocycle (fun i ↦ ((Over.pullback f).map (g i)).left)) :
    (baseChangeEquiv f g hf).symm c = ofBaseChange f g c hf := by
  unfold baseChangeEquiv
  rfl

end TauCeti.AlgebraicGeometry.UnitCocycle
