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
  Over.homMk a ((g i).comp_hom_eq_of_comp_left_eq h)

private def testMap {Y Z : Scheme.{u}} (p : Y ⟶ T.left) (k : Z ⟶ Y) :
    overTest (k ≫ p) ⟶ overTest p := Over.homMk k (by simp)

private lemma baseChange_testLeg_comp {Y : Scheme.{u}} (p : Y ⟶ T.left) {i j : ι}
    (a : Y ⟶ (U i).left) (b : Y ⟶ (U j).left)
    (ha : a ≫ (g i).left = p) (hb : b ≫ (g j).left = p) :
    (baseChange f).map (testLeg g p a ha) ≫ (baseChange f).map (g i) =
      (baseChange f).map (testLeg g p b hb) ≫ (baseChange f).map (g j) :=
  ((baseChange f).map_commSq ⟨Over.OverMorphism.ext (ha.trans hb.symm)⟩).w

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
          ((g i).comp_hom_eq_of_comp_left_eq ha))).left)
        (((Over.pullback f).map (Over.homMk (U := Over.mk (p ≫ T.hom)) b
          ((g j).comp_hom_eq_of_comp_left_eq hb))).left)
        (by exact baseChange_testLeg_comp f g p a b ha hb) := by
  subst p
  exact appTop_baseChangeValue f g c hf _ a b rfl hb

/-- Pull back a unit cocycle to the base change of its family. -/
def pullBaseChange (c : UnitCocycle (S := T.left) (X := fun i ↦ (U i).left)
    (fun i ↦ (g i).left)) :
    UnitCocycle (S := ((Over.pullback f).obj T).left)
      (X := fun i ↦ ((Over.pullback f).obj (U i)).left)
      (fun i ↦ ((Over.pullback f).map (g i)).left) :=
  c.pull (α := id) (p' := fun i ↦ pullback.fst (U i).hom f)
    (p := pullback.fst T.hom f) (fun i ↦ (Over.isPullback_pullback_map_left f (g i)).w.symm)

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
  rw [appTop_ofBaseChange_val f g _ hf p a b rfl h.symm, pullBaseChange_val,
    UnitCocycle.appTop_val]
  apply c.val_congr
  · exact (Over.isPullback_pullback_map_left f (testLeg g p a rfl)).w
  · exact (Over.isPullback_pullback_map_left f (testLeg g p b h.symm)).w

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
  let p := (a ≫ pullback.fst (U i).hom f) ≫ (g i).left
  let r := a ≫ pullback.snd (U i).hom f
  have hp : (b ≫ pullback.fst (U j).hom f) ≫ (g j).left = p := by
    simpa only [p, Category.assoc, Over.pullback_map_left, pullback.lift_fst] using
      congrArg (fun m ↦ m ≫ pullback.fst T.hom f) h.symm
  have hr : b ≫ pullback.snd (U j).hom f = r := by
    simpa only [r, Category.assoc, Over.pullback_map_left, pullback.lift_snd] using
      congrArg (fun m ↦ m ≫ pullback.snd T.hom f) h.symm
  let point : overTest p ⟶ Over.mk f := Over.homMk r (by
    -- The test scheme's structure map is the composite through T.
    change r ≫ f = p ≫ T.hom
    simp only [p, r, Category.assoc, Over.w, pullback.condition])
  let z := graphSection point
  rw [pullBaseChange_val]
  let v := (ofBaseChange f g c hf).val (a ≫ pullback.fst (U i).hom f)
    (b ≫ pullback.fst (U j).hom f) hp.symm
  -- The projection formula gives `v`; the compatibility proofs agree by proof irrelevance.
  change v = c.val a b h
  have hv : z.appTop ((pullback.fst (p ≫ T.hom) f).appTop v) = v := by
    have hz : z ≫ pullback.fst (p ≫ T.hom) f = 𝟙 Y := graphSection_fst point
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hz,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]
  rw [← hv, appTop_ofBaseChange_val f g c hf p _ _ rfl hp, UnitCocycle.appTop_val]
  apply c.val_congr
  · exact graphSection_comp_baseChangeMap_eq_of_fst_snd point (testLeg g p _ rfl) a rfl rfl
  · exact graphSection_comp_baseChangeMap_eq_of_fst_snd point (testLeg g p _ hp) b rfl hr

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
