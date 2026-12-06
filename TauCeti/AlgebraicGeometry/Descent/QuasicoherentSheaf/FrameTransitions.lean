/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom

/-!
# Module descent from transition units

Scalar multiplication, read through the pullback identifications of the structure sheaf,
gives the frame-change morphism. Transition units satisfying the descent identities then
give module descent data on the opens of a scheme.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Scheme.Modules
  Pseudofunctor.LocallyDiscreteOpToCat

universe u

namespace TauCeti.AlgebraicGeometry.Descent

variable {X X' Y Y' : Scheme.{u}}

/-- Multiplication by a transition scalar between two pulled-back structure sheaves. -/
def frameChange (f : Y ⟶ X) (f' : Y ⟶ X') (r : Γ(Y, ⊤)) :
    (pullback f).obj (𝟙_ X.Modules) ⟶ (pullback f').obj (𝟙_ X'.Modules) :=
  globalSectionsSmul ((pullback f).obj (𝟙_ X.Modules)) r ≫
    (pullbackObjUnitIso f).hom ≫ (pullbackObjUnitIso f').inv

/-- A change of frame is scalar multiplication followed by the canonical unit comparisons. -/
theorem frameChange_def (f : Y ⟶ X) (f' : Y ⟶ X') (r : Γ(Y, ⊤)) :
    frameChange f f' r =
      globalSectionsSmul ((pullback f).obj (𝟙_ X.Modules)) r ≫
        (pullbackObjUnitIso f).hom ≫ (pullbackObjUnitIso f').inv := by
  unfold frameChange
  rfl

/-- Pullback of a change of frame multiplies by the pullback of its transition scalar. -/
lemma pullHom_frameChange (f : Y ⟶ X) (f' : Y ⟶ X') (r : Γ(Y, ⊤))
    (g : Y' ⟶ Y) (gf : Y' ⟶ X) (gf' : Y' ⟶ X')
    (hf : g ≫ f = gf) (hf' : g ≫ f' = gf') :
    pullHom (F := modulesPseudofunctor) (frameChange f f' r) g gf gf' hf hf' =
      frameChange gf gf' (g.appTop r) := by
  subst gf gf'
  let a := (pullbackObjUnitIso f).hom ≫ (pullbackObjUnitIso f').inv
  have ha := pullHom_globalSectionsSmul_comp
    (M := 𝟙_ X.Modules) (N := 𝟙_ X'.Modules) (f := f) (f' := f') r a g
      (g ≫ f) (g ≫ f') rfl rfl
  refine ha.trans (congrArg (_ ≫ ·) ?_)
  rw [modulesPseudofunctor_pullHom (M₁ := 𝟙_ X.Modules) (M₂ := 𝟙_ X'.Modules)
    (f₁ := f) (f₂ := f') a]
  rw [← pullbackObjUnitIso_comp, ← pullbackObjUnitIso_inv_comp]
  simp only [a, pullbackCongr, eqToIso_refl, Iso.refl_inv, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  -- After the coherence rewrites, the remaining pullback functor components are definitionally
  -- the same components of the structure sheaf pullback isomorphism.
  rfl

/-- A change of frame by the identity scalar along the same morphism is the identity. -/
@[simp]
lemma frameChange_one (f : Y ⟶ X) :
    frameChange f f 1 = 𝟙 ((pullback f).obj (𝟙_ X.Modules)) := by
  rw [frameChange, globalSectionsSmul_one, Category.id_comp, Iso.hom_inv_id]

/-- Composing two changes of frame multiplies their transition scalars. -/
lemma frameChange_comp {X'' : Scheme.{u}} (f : Y ⟶ X) (f' : Y ⟶ X')
    (f'' : Y ⟶ X'') (r s : Γ(Y, ⊤)) :
    frameChange f f' r ≫ frameChange f' f'' s = frameChange f f'' (s * r) := by
  simp only [frameChange, Category.assoc, globalSectionsSmul_mul]
  rw [← globalSectionsSmul_naturality_assoc (pullbackObjUnitIso f').inv,
    Iso.inv_hom_id_assoc, ← globalSectionsSmul_naturality_assoc (pullbackObjUnitIso f).hom]

/-- Multiplication by an inverse unit cancels the transition on the pulled-back unit. -/
lemma frameChange_cancel_unit {S : Scheme.{u}} (a : Y ⟶ S)
    (f : Y ⟶ X) (g : Y ⟶ X') (r : Γ(Y, ⊤)ˣ) :
    globalSectionsSmul ((pullback a).obj (𝟙_ S.Modules)) ↑r⁻¹ ≫
        (pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso f).inv ≫ frameChange f g ↑r =
      (pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso g).inv := by
  simp only [frameChange]
  rw [globalSectionsSmul_naturality_assoc (pullbackObjUnitIso a).hom,
    globalSectionsSmul_naturality_assoc (pullbackObjUnitIso f).inv]
  let N := (pullback f).obj (𝟙_ X.Modules)
  have h : globalSectionsSmul N ↑r⁻¹ ≫ globalSectionsSmul N ↑r = 𝟙 N := by
    rw [← globalSectionsSmul_mul, Units.mul_inv, globalSectionsSmul_one]
  have h' := h =≫ ((pullbackObjUnitIso f).hom ≫ (pullbackObjUnitIso g).inv)
  rw [Category.assoc, Category.id_comp] at h'
  rw [h', Iso.inv_hom_id_assoc]

/-- A family of transition units between opens on their common test schemes. -/
abbrev FrameTransitions {S : Scheme.{u}} (P : LowerSet S.Opens) :=
  ∀ {Y : Scheme.{u}} (a : Y ⟶ S) {U V : ↥P}
    (f : Y ⟶ U.val.toScheme) (g : Y ⟶ V.val.toScheme),
      f ≫ U.val.ι = a → g ≫ V.val.ι = a → Γ(Y, ⊤)ˣ

/-- Transition units satisfying the descent identities give a descent datum on structure sheaves. -/
def descentDataOfTransitions {S : Scheme.{u}} {P : LowerSet S.Opens}
    (t : FrameTransitions P)
    (hmap : ∀ {Y Z : Scheme.{u}} (a : Y ⟶ S) (k : Z ⟶ Y) {U V : ↥P}
      (f : Y ⟶ U.val.toScheme) (g : Y ⟶ V.val.toScheme) (hf : f ≫ U.val.ι = a)
      (hg : g ≫ V.val.ι = a), Units.map k.appTop.hom (t a f g hf hg) =
        t (k ≫ a) (k ≫ f) (k ≫ g) (by rw [Category.assoc, hf]) (by rw [Category.assoc, hg]))
    (hone : ∀ {Y : Scheme.{u}} (a : Y ⟶ S) {U : ↥P} (f : Y ⟶ U.val.toScheme)
      (hf : f ≫ U.val.ι = a), t a f f hf hf = 1)
    (hmul : ∀ {Y : Scheme.{u}} (a : Y ⟶ S) {U V W : ↥P} (f : Y ⟶ U.val.toScheme)
      (g : Y ⟶ V.val.toScheme) (k : Y ⟶ W.val.toScheme) (hf : f ≫ U.val.ι = a)
      (hg : g ≫ V.val.ι = a) (hk : k ≫ W.val.ι = a),
        t a g k hg hk * t a f g hf hg = t a f k hf hk) :
    modulesPseudofunctor.DescentData (fun U : ↥P ↦ U.val.ι) where
  obj U := 𝟙_ U.val.toScheme.Modules
  hom _ a _ _ f g hf hg := frameChange f g (t a f g hf hg).val
  pullHom_hom Z Y k a a' ha U V f g hf hg kf kg hkf hkg := by
    subst a' kf kg
    refine (pullHom_frameChange f g _ k _ _ rfl rfl).trans ?_
    exact congrArg (fun r : Γ(Z, ⊤)ˣ ↦ frameChange (k ≫ f) (k ≫ g) r.val)
      (hmap a k f g hf hg)
  hom_self _ a _ f hf := by
    rw [hone a f hf]
    exact frameChange_one f
  hom_comp Y a _ _ _ f g k hf hg hk :=
    (frameChange_comp f g k _ _).trans
      (congrArg (fun r : Γ(Y, ⊤)ˣ ↦ frameChange f k r.val) (hmul a f g k hf hg hk))

section

variable {S : Scheme.{u}} {P : LowerSet S.Opens}
    (t : FrameTransitions P)
    (hmap : ∀ {Y Z : Scheme.{u}} (a : Y ⟶ S) (k : Z ⟶ Y) {U V : ↥P}
      (f : Y ⟶ U.val.toScheme) (g : Y ⟶ V.val.toScheme) (hf : f ≫ U.val.ι = a)
      (hg : g ≫ V.val.ι = a), Units.map k.appTop.hom (t a f g hf hg) =
        t (k ≫ a) (k ≫ f) (k ≫ g) (by rw [Category.assoc, hf]) (by rw [Category.assoc, hg]))
    (hone : ∀ {Y : Scheme.{u}} (a : Y ⟶ S) {U : ↥P} (f : Y ⟶ U.val.toScheme)
      (hf : f ≫ U.val.ι = a), t a f f hf hf = 1)
    (hmul : ∀ {Y : Scheme.{u}} (a : Y ⟶ S) {U V W : ↥P} (f : Y ⟶ U.val.toScheme)
      (g : Y ⟶ V.val.toScheme) (k : Y ⟶ W.val.toScheme) (hf : f ≫ U.val.ι = a)
      (hg : g ≫ V.val.ι = a) (hk : k ≫ W.val.ι = a),
        t a g k hg hk * t a f g hf hg = t a f k hf hk)

/-- The local object of the transition datum is the structure sheaf of the open. -/
@[simp]
theorem descentDataOfTransitions_obj (U : ↥P) :
    (descentDataOfTransitions t hmap hone hmul).obj U = 𝟙_ U.val.toScheme.Modules := (rfl)

/-- The canonical trivialization of the local object of the transition datum. -/
def descentDataOfTransitionsObjIso (U : ↥P) :
    𝟙_ U.val.toScheme.Modules ≅ (descentDataOfTransitions t hmap hone hmul).obj U :=
  eqToIso (descentDataOfTransitions_obj t hmap hone hmul U).symm

/-- In the canonical trivializations, the transition morphism is the change of frame by the
prescribed unit. -/
@[simp]
theorem descentDataOfTransitions_hom {Y : Scheme.{u}} (a : Y ⟶ S) {U V : ↥P}
    (f : Y ⟶ U.val.toScheme) (g : Y ⟶ V.val.toScheme)
    (hf : f ≫ U.val.ι = a) (hg : g ≫ V.val.ι = a) :
    (pullback f).map (descentDataOfTransitionsObjIso t hmap hone hmul U).hom ≫
        (descentDataOfTransitions t hmap hone hmul).hom a f g hf hg =
      frameChange f g (t a f g hf hg).val ≫
        (pullback g).map (descentDataOfTransitionsObjIso t hmap hone hmul V).hom := by
  -- For the constructed datum, the local trivializations reduce to identities and its
  -- transition morphism has the ordinary module pullback type.
  change (pullback f).map (𝟙 (𝟙_ U.val.toScheme.Modules)) ≫
      frameChange f g (t a f g hf hg).val =
    frameChange f g (t a f g hf hg).val ≫ (pullback g).map (𝟙 (𝟙_ V.val.toScheme.Modules))
  rw [(pullback f).map_id, Category.id_comp, (pullback g).map_id, Category.comp_id]

end

end TauCeti.AlgebraicGeometry.Descent
