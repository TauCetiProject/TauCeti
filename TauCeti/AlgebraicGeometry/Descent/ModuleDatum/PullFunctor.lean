/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.ModuleDatum.BaseChange
public import TauCeti.AlgebraicGeometry.Descent.ModuleDatum.Effective
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum.PullbackAlong

/-!
# Pulled-back module data along quotient maps

Let `D` be a descent datum relative to `p : S' ⟶ S` on `X ⟶ S'`, and let `q : X ⟶ T` identify the
action space `S' ×_S X` with the kernel pair `X ×_T X`. A compatible descent datum `φ` on a
quasi-coherent sheaf `M` on `X` is then a descent datum `φ.descentData hq` on `M` along `q`
(`TauCeti.DescentDatum.ModuleDatum.descentData`). Given a morphism of descent data
`g : X₁ ⟶ X` from a descent datum `D₁` relative to `p₁ : S'₁ ⟶ S₁`, the module datum `φ` pulls
back to a datum `φ.comap … ` on `g^* M` compatible with `D₁`
(`TauCeti.DescentDatum.ModuleDatum.comap`). If `q₁ : X₁ ⟶ T₁` identifies the action space of `D₁`
with the kernel pair of `q₁`, and `b : T₁ ⟶ T` satisfies `g ≫ q = q₁ ≫ b`, there are two descent
data along `q₁` on `g^* M`:

* the descent datum of the pulled-back module datum, `(φ.comap …).descentData hq₁`;
* the pullback of the descent datum `φ.descentData hq` along the square `g ≫ q = q₁ ≫ b`, by
  Mathlib's `CategoryTheory.Pseudofunctor.DescentData.pullFunctor`.

This file shows that they agree
(`TauCeti.DescentDatum.ModuleDatum.pullFunctorObjDescentDataIso`). Both have gluing morphisms
determined by their values on the action space of `D₁`, viewed as `X₁ ×_{T₁} X₁`, and there both are
the restriction of `φ` along the map of action spaces `(s, x) ↦ (σ s, g x)`.

The main instance is base change (`TauCeti.DescentDatum.ModuleDatum.baseChangeDescentDataIso`).
Let `g : Y ×_S S' ≅ X` make `D` effective, and let `E` be a quasi-coherent sheaf on `Y` descended
from `φ`: its canonical descent datum along the quotient map `X ≅ Y ×_S S' ⟶ Y` is isomorphic to
`φ.descentData`. For `t : T ⟶ S`, the descent datum `D.pullbackAlong t` is effective with descended
scheme `Y ×_S T` (`TauCeti.DescentDatum.Hom.baseChangePullbackAlong`), and the pullback of `E` to
`Y ×_S T` is the sheaf descended from the base-changed module datum `φ.pullbackAlong t`. Mathlib's
`CategoryTheory.Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso` identifies the canonical
descent datum of the pullback of `E` with the pullback of that of `E`, and the comparison above
identifies the pullback of `φ.descentData` with `(φ.pullbackAlong t).descentData`. This is the
base-change coherence of descended polarisations
(`TauCeti.DescentDatum.isRelativelyAmple_pullback_and_nonempty_iso_descentData_pullbackAlong`).

## Main declarations

* `TauCeti.DescentDatum.ModuleDatum.pullFunctorObjDescentDataIso`: the descent datum along `q₁`
  of the pulled-back module datum is the pullback of the descent datum along `q`.
* `TauCeti.DescentDatum.ModuleDatum.baseChangeDescentDataIso`: **base change of a descended
  quasi-coherent sheaf**, as the sheaf descended from the base-changed module datum; its components
  are computed by `TauCeti.DescentDatum.ModuleDatum.baseChangeDescentDataIso_hom_hom_hom` and
  `TauCeti.DescentDatum.ModuleDatum.baseChangeDescentDataIso_inv_hom_hom`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1.
* The Stacks Project, Chapter *Descent*, Section *Descent of quasi-coherent sheaves*.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
  Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.DescentDatum.ModuleDatum

variable {S S' S₁ S'₁ T T₁ : Scheme.{u}} {p : S' ⟶ S} {p₁ : S'₁ ⟶ S₁} {X : Over S'}
  {X₁ : Over S'₁} {D : DescentDatum p X} {D₁ : DescentDatum p₁ X₁} {M : X.left.Modules}
  [M.IsQuasicoherent] {q : X.left ⟶ T} {q₁ : X₁.left ⟶ T₁}

/-- The second projection `S' ×_S X ⟶ X`. -/
local notation "pr₂" => pullback.snd p (X.hom ≫ p)
/-- The second projection `S'₁ ×_{S₁} X₁ ⟶ X₁`. -/
local notation "pr₂'" => pullback.snd p₁ (X₁.hom ≫ p₁)

section Comparison

variable (σ : S'₁ ⟶ S') (τ : S₁ ⟶ S) (hστ : σ ≫ p = p₁ ≫ τ) (g : X₁.left ⟶ X.left)
  (hg : g ≫ X.hom = X₁.hom ≫ σ) (c : pullback p₁ (X₁.hom ≫ p₁) ⟶ pullback p (X.hom ≫ p))
  (hc₁ : c ≫ pullback.fst p (X.hom ≫ p) = pullback.fst p₁ (X₁.hom ≫ p₁) ≫ σ)
  (hc₂ : c ≫ pullback.snd p (X.hom ≫ p) = pullback.snd p₁ (X₁.hom ≫ p₁) ≫ g)
  (hact : D₁.act ≫ g = c ≫ D.act) (b : T₁ ⟶ T) (w : g ≫ q = q₁ ≫ b)

/-- On the action space of `D₁`, the gluing morphism of the pullback of `φ.descentData hq` along
the square `g ≫ q = q₁ ≫ b` is the isomorphism of the pulled-back module datum
`φ.comap σ τ hστ g hg c hc₁ hc₂ hact`, on underlying sheaves of modules. -/
private lemma pullFunctorObjHom_act_snd_hom (φ : D.ModuleDatum M) (hq : IsPullback D.act pr₂ q q)
    (hq₁ : IsPullback D₁.act pr₂' q₁ q₁) :
    (Pseudofunctor.DescentData.pullFunctorObjHom (F := qcohPseudofunctor) (α := id)
      (p' := fun _ : Unit ↦ g) (fun _ ↦ w) (φ.descentData hq) (D₁.act ≫ q₁) (j₁ := ())
      (j₂ := ()) D₁.act pr₂' rfl hq₁.w.symm).hom =
      (comap σ τ hστ g hg c hc₁ hc₂ hact φ).iso.hom := by
  have h₀ : ((φ.descentData hq).hom (D.act ≫ q) (i₁ := id ()) (i₂ := id ()) D.act pr₂ rfl
      hq.w.symm).hom = φ.iso.hom :=
    (congrArg InducedCategory.Hom.hom (φ.descentData_hom_act_snd hq)).trans (qcohHom_hom φ)
  refine (qcohPseudofunctor_pullFunctorObjHom_hom_eq (fun _ : Unit ↦ q) (fun _ : Unit ↦ q₁) b
    (fun _ ↦ g) (fun _ ↦ w) (φ.descentData hq) c (D.act ≫ q) (D₁.act ≫ q₁) D.act pr₂ rfl
    hq.w.symm D₁.act pr₂' rfl hq₁.w.symm hact.symm hc₂).trans ?_
  rw [h₀]
  have h₁ := Pseudofunctor.pullHomMapObj_def (F := modulesPseudofunctor) g φ.iso.hom c D₁.act pr₂'
    hact.symm hc₂
  rw [modulesPseudofunctor_mapComp'_inv_toNatTrans_app g D₁.act _ rfl,
    modulesPseudofunctor_mapComp'_hom_toNatTrans_app g pr₂' _ rfl,
    modulesPseudofunctor_pullHom] at h₁
  refine Eq.trans ?_ ((comap_iso_hom σ τ hστ g hg c hc₁ hc₂ hact φ).trans h₁).symm
  simp only [Scheme.Modules.pullbackCongr_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  -- The square comparisons are applied to `((φ.descentData hq).obj ()).obj`, which is `M` only up
  -- to unfolding `descentData`, so `rw` cannot find them; after unfolding them, both sides are the
  -- same composite.
  erw [Scheme.Modules.pullbackCompIsoOfCommSq_inv_app,
    Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
  simp only [Category.assoc]
  rfl

/-- **The descent datum of a pulled-back module datum.** Let `q : X ⟶ T` and `q₁ : X₁ ⟶ T₁`
identify the action spaces of `D` and `D₁` with their kernel pairs, and let `b : T₁ ⟶ T` satisfy
`g ≫ q = q₁ ≫ b`. Then the descent datum along `q₁` of the pulled-back module datum
`φ.comap σ τ hστ g hg c hc₁ hc₂ hact` on `g^* M` is the pullback, along this square, of the descent
datum `φ.descentData hq` along `q`; the isomorphism is the identity of `g^* M`. -/
def pullFunctorObjDescentDataIso (φ : D.ModuleDatum M) (hq : IsPullback D.act pr₂ q q)
    (hq₁ : IsPullback D₁.act pr₂' q₁ q₁) :
    (Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor (α := id)
      (p' := fun _ : Unit ↦ g) (fun _ ↦ w)).obj (φ.descentData hq) ≅
      (comap σ τ hστ g hg c hc₁ hc₂ hact φ).descentData hq₁ :=
  qcohDescentDataIsoOfHEq (fun _ ↦ qcohPseudofunctor_map_toFunctor_obj_obj _ _)
    fun Y r i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
    obtain ⟨⟩ := i₁
    obtain ⟨⟩ := i₂
    -- Both gluing morphisms at `(f₁, f₂)` are restrictions, along a lift `k` of `(f₁, f₂)` to the
    -- action space of `D₁`, of their values there (`h₁`, `h₂`), and these values agree (`h₃`).
    obtain ⟨k, hk₁, hk₂⟩ := hq₁.exists_lift f₁ f₂ (hf₁.trans hf₂.symm)
    have h₁ := congrArg InducedCategory.Hom.hom (descentData_hom_eq_pullHom
      (comap σ τ hστ g hg c hc₁ hc₂ hact φ) hq₁ r f₁ f₂ hf₁ hf₂ k hk₁ hk₂)
    have h₂ := congrArg InducedCategory.Hom.hom (((Pseudofunctor.DescentData.pullFunctor
      qcohPseudofunctor (α := id) (p' := fun _ : Unit ↦ g) (fun _ ↦ w)).obj
        (φ.descentData hq)).pullHom_hom k (D₁.act ≫ q₁) r (by rw [reassoc_of% hk₁, hf₁]) (i₁ := ())
          (i₂ := ()) D₁.act pr₂' rfl hq₁.w.symm f₁ f₂ hk₁ hk₂)
    replace h₁ := h₁.trans (qcohPseudofunctor_pullHom_hom_eq _ k f₁ f₂ hk₁ hk₂)
    replace h₂ := (qcohPseudofunctor_pullHom_hom_eq _ k f₁ f₂ hk₁ hk₂).symm.trans h₂
    have h₃ : (((Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor (α := id)
        (p' := fun _ : Unit ↦ g) (fun _ ↦ w)).obj (φ.descentData hq)).hom (D₁.act ≫ q₁)
          (i₁ := ()) (i₂ := ()) D₁.act pr₂' rfl hq₁.w.symm).hom =
        (comap σ τ hστ g hg c hc₁ hc₂ hact φ).iso.hom :=
      pullFunctorObjHom_act_snd_hom σ τ hστ g hg c hc₁ hc₂ hact b w φ hq hq₁
    rw [qcohHom_hom, ← h₃] at h₁
    exact heq_of_eq (h₁.trans h₂).symm

/-- The component of `pullFunctorObjDescentDataIso` is, on underlying sheaves of modules, the
identity of `g^* M`, written as the identification `eqToHom` of the two underlying modules. -/
@[simp]
lemma pullFunctorObjDescentDataIso_hom_hom_hom (φ : D.ModuleDatum M)
    (hq : IsPullback D.act pr₂ q q) (hq₁ : IsPullback D₁.act pr₂' q₁ q₁) :
    ((pullFunctorObjDescentDataIso σ τ hστ g hg c hc₁ hc₂ hact b w φ hq hq₁).hom.hom ()).hom =
      eqToHom (qcohPseudofunctor_map_toFunctor_obj_obj _ _) :=
  qcohDescentDataIsoOfHEq_hom_hom_hom _ _ ()

/-- The component of the inverse of `pullFunctorObjDescentDataIso` is, on underlying sheaves of
modules, the identity of `g^* M`, written as the identification `eqToHom` of the two underlying
modules. -/
@[simp]
lemma pullFunctorObjDescentDataIso_inv_hom_hom (φ : D.ModuleDatum M)
    (hq : IsPullback D.act pr₂ q q) (hq₁ : IsPullback D₁.act pr₂' q₁ q₁) :
    ((pullFunctorObjDescentDataIso σ τ hστ g hg c hc₁ hc₂ hact b w φ hq hq₁).inv.hom ()).hom =
      eqToHom (qcohPseudofunctor_map_toFunctor_obj_obj g.op.toLoc
        ((φ.descentData hq).obj ())).symm :=
  qcohDescentDataIsoOfHEq_inv_hom_hom _ _ ()

end Comparison

section BaseChange

variable {Y : Over S} (g : Hom (baseChange p Y) D) [IsIso g.hom] (t : T ⟶ S)

/-- The pullback of `φ.descentData` along the square formed by the quotient maps before and after
base change is the descent datum of `φ.pullbackAlong t`: this is `pullFunctorObjDescentDataIso`,
followed by the identification `pullbackAlong_eq_comap` of the pulled-back module datum. -/
private def pullFunctorObjDescentDataIsoPullbackAlong (φ : D.ModuleDatum M) :
    (Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
      (f := fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)
      (f' := fun _ : Unit ↦ CategoryTheory.inv (g.baseChangePullbackAlong t).hom.left ≫
        pullback.fst ((Over.pullback t).obj Y).hom (pullback.fst t p))
      (p := pullback.fst Y.hom t) (α := id)
      (p' := fun _ : Unit ↦ pullback.fst X.hom (pullback.snd t p))
      (fun _ ↦ g.pullback_fst_comp_inv_hom_left_comp_fst t)).obj
        (φ.descentData g.isPullback_act_snd) ≅
      (φ.pullbackAlong t).descentData (g.baseChangePullbackAlong t).isPullback_act_snd :=
  pullFunctorObjDescentDataIso (D₁ := D.pullbackAlong t) (pullback.snd t p) t
      pullback.condition.symm (pullback.fst X.hom (pullback.snd t p)) pullback.condition
      (pullbackAlongActionComparison t X) (pullbackAlongActionComparison_fst t X)
      (pullbackAlongActionComparison_snd t X) (D.pullbackAlong_act_fst t) (pullback.fst Y.hom t)
      (g.pullback_fst_comp_inv_hom_left_comp_fst t) φ g.isPullback_act_snd
      (g.baseChangePullbackAlong t).isPullback_act_snd ≪≫
    -- The pulled-back module datum above is `φ.pullbackAlong t` (`pullbackAlong_eq_comap`).
    qcohDescentDataIsoOfHEq (fun _ ↦ rfl) fun _ _ _ _ _ _ _ _ ↦ by rw [pullbackAlong_eq_comap]

/-- The component of `pullFunctorObjDescentDataIsoPullbackAlong` is, on underlying sheaves of
modules, the identity. -/
private lemma pullFunctorObjDescentDataIsoPullbackAlong_hom_hom_hom (φ : D.ModuleDatum M) :
    ((pullFunctorObjDescentDataIsoPullbackAlong g t φ).hom.hom ()).hom = 𝟙 _ := by
  rw [pullFunctorObjDescentDataIsoPullbackAlong, Iso.trans_hom, Pseudofunctor.DescentData.comp_hom]
  refine (ObjectProperty.FullSubcategory.comp_hom _ _ _).trans ?_
  -- Both components are `eqToHom`s between definitionally equal modules, so their composite is
  -- the identity. The source of `qcohDescentDataIsoOfHEq` is given explicitly, because `rfl` for
  -- its equality of modules does not determine it.
  have h := qcohDescentDataIsoOfHEq_hom_hom_hom
    (D₁ := (comap (D₁ := D.pullbackAlong t) (pullback.snd t p) t pullback.condition.symm
      (pullback.fst X.hom (pullback.snd t p)) pullback.condition (pullbackAlongActionComparison t X)
      (pullbackAlongActionComparison_fst t X) (pullbackAlongActionComparison_snd t X)
      (D.pullbackAlong_act_fst t) φ).descentData (g.baseChangePullbackAlong t).isPullback_act_snd)
    (D₂ := (φ.pullbackAlong t).descentData (g.baseChangePullbackAlong t).isPullback_act_snd)
    (fun _ ↦ rfl) (fun _ _ _ _ _ _ _ _ ↦ by rw [pullbackAlong_eq_comap]) ()
  rw [pullFunctorObjDescentDataIso_hom_hom_hom, h]
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

/-- The component of the inverse of `pullFunctorObjDescentDataIsoPullbackAlong` is, on underlying
sheaves of modules, the identity. -/
private lemma pullFunctorObjDescentDataIsoPullbackAlong_inv_hom_hom (φ : D.ModuleDatum M) :
    ((pullFunctorObjDescentDataIsoPullbackAlong g t φ).inv.hom ()).hom = 𝟙 _ := by
  have h := qcohDescentData_isoApp_hom_inv_id (pullFunctorObjDescentDataIsoPullbackAlong g t φ) ()
  rw [pullFunctorObjDescentDataIsoPullbackAlong_hom_hom_hom] at h
  exact (Category.id_comp _).symm.trans h

/-- **Base change of a descended quasi-coherent sheaf.** Let `g : Y ×_S S' ≅ X` make the descent
datum `D` effective, with quotient map `X ≅ Y ×_S S' ⟶ Y`, and let `E` be a quasi-coherent sheaf on
`Y` whose canonical descent datum along the quotient map is isomorphic, by `e`, to the descent
datum `φ.descentData` of a compatible module datum `φ` on `X`: `E` is the sheaf descended from
`φ`. Then for every `t : T ⟶ S`, the pullback of `E` to `Y ×_S T` is the sheaf descended from the
base-changed module datum `φ.pullbackAlong t`, along the quotient map of the base-changed effective
descent datum `g.baseChangePullbackAlong t`. Its components are computed by
`baseChangeDescentDataIso_hom_hom_hom` and `baseChangeDescentDataIso_inv_hom_hom`. -/
def baseChangeDescentDataIso (φ : D.ModuleDatum M) {E : QuasicoherentSheaf Y.left}
    (e : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj E ≅
        φ.descentData g.isPullback_act_snd) :
    (qcohPseudofunctor.toDescentData (fun _ : Unit ↦
      CategoryTheory.inv (g.baseChangePullbackAlong t).hom.left ≫
        pullback.fst ((Over.pullback t).obj Y).hom (pullback.fst t p))).obj
          ((qcohPseudofunctor.map (pullback.fst Y.hom t).op.toLoc).toFunctor.obj E) ≅
      (φ.pullbackAlong t).descentData (g.baseChangePullbackAlong t).isPullback_act_snd :=
  ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor
      (f := fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)
      (f' := fun _ : Unit ↦ CategoryTheory.inv (g.baseChangePullbackAlong t).hom.left ≫
        pullback.fst ((Over.pullback t).obj Y).hom (pullback.fst t p))
      (p := pullback.fst Y.hom t) (α := id)
      (p' := fun _ : Unit ↦ pullback.fst X.hom (pullback.snd t p))
      (fun _ ↦ g.pullback_fst_comp_inv_hom_left_comp_fst t)).app E).symm ≪≫
    (Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
      (f := fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)
      (f' := fun _ : Unit ↦ CategoryTheory.inv (g.baseChangePullbackAlong t).hom.left ≫
        pullback.fst ((Over.pullback t).obj Y).hom (pullback.fst t p))
      (p := pullback.fst Y.hom t) (α := id)
      (p' := fun _ : Unit ↦ pullback.fst X.hom (pullback.snd t p))
      (fun _ ↦ g.pullback_fst_comp_inv_hom_left_comp_fst t)).mapIso e ≪≫
    pullFunctorObjDescentDataIsoPullbackAlong g t φ

/-- The component of `baseChangeDescentDataIso` is, on underlying sheaves of modules, the inverse
of the comparison `Scheme.Modules.pullbackCompIsoOfCommSq` of pullbacks along the commutative square
formed by the quotient maps before and after base change, followed by the pullback of the component
of `e`. -/
@[simp]
lemma baseChangeDescentDataIso_hom_hom_hom (φ : D.ModuleDatum M) {E : QuasicoherentSheaf Y.left}
    (e : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj E ≅
        φ.descentData g.isPullback_act_snd) :
    ((baseChangeDescentDataIso g t φ e).hom.hom ()).hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq
          (CommSq.mk (g.pullback_fst_comp_inv_hom_left_comp_fst t))).inv.app E.obj ≫
        (Scheme.Modules.pullback (pullback.fst X.hom (pullback.snd t p))).map
          (e.hom.hom ()).hom := by
  rw [baseChangeDescentDataIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Pseudofunctor.DescentData.comp_hom, Pseudofunctor.DescentData.comp_hom,
    Pseudofunctor.DescentData.pullFunctor_map_hom]
  -- The descent data take values in quasi-coherent sheaves, a full subcategory of sheaves of
  -- modules, so composites are computed by `ObjectProperty.FullSubcategory.comp_hom`; the
  -- component `(c.app E).inv` of the first factor `c` is `c.inv.app E` by definition.
  refine (ObjectProperty.FullSubcategory.comp_hom _ _ _).trans (congrArg₂ (· ≫ ·)
    (qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_inv_hom_hom _ _ _ _
      (fun _ ↦ g.pullback_fst_comp_inv_hom_left_comp_fst t) E ()) ?_)
  exact ((ObjectProperty.FullSubcategory.comp_hom _ _ _).trans (congrArg₂ (· ≫ ·)
    (qcohPseudofunctor_map_toFunctor_map_hom _ (e.hom.hom ()))
    (pullFunctorObjDescentDataIsoPullbackAlong_hom_hom_hom g t φ))).trans (Category.comp_id _)

/-- The component of the inverse of `baseChangeDescentDataIso` is, on underlying sheaves of
modules, the pullback of the component of `e.inv`, followed by the comparison
`Scheme.Modules.pullbackCompIsoOfCommSq` of pullbacks along the commutative square formed by the
quotient maps before and after base change. -/
@[simp]
lemma baseChangeDescentDataIso_inv_hom_hom (φ : D.ModuleDatum M) {E : QuasicoherentSheaf Y.left}
    (e : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj E ≅
        φ.descentData g.isPullback_act_snd) :
    ((baseChangeDescentDataIso g t φ e).inv.hom ()).hom =
      (Scheme.Modules.pullback (pullback.fst X.hom (pullback.snd t p))).map (e.inv.hom ()).hom ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq
          (CommSq.mk (g.pullback_fst_comp_inv_hom_left_comp_fst t))).hom.app E.obj := by
  rw [baseChangeDescentDataIso, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    Pseudofunctor.DescentData.comp_hom, Pseudofunctor.DescentData.comp_hom,
    Pseudofunctor.DescentData.pullFunctor_map_hom]
  -- As in `baseChangeDescentDataIso_hom_hom_hom`, composites are computed by
  -- `ObjectProperty.FullSubcategory.comp_hom`, and `(c.app E).hom` is `c.hom.app E` by definition.
  refine (ObjectProperty.FullSubcategory.comp_hom _ _ _).trans (congrArg₂ (· ≫ ·) ?_
    (qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_hom_hom_hom _ _ _ _
      (fun _ ↦ g.pullback_fst_comp_inv_hom_left_comp_fst t) E ()))
  exact ((ObjectProperty.FullSubcategory.comp_hom _ _ _).trans (congrArg₂ (· ≫ ·)
    (pullFunctorObjDescentDataIsoPullbackAlong_inv_hom_hom g t φ)
    (qcohPseudofunctor_map_toFunctor_map_hom _ (e.inv.hom ())))).trans (Category.id_comp _)

end BaseChange

end TauCeti.DescentDatum.ModuleDatum
