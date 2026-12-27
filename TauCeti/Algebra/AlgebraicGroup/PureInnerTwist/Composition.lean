/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Automorphism

/-!
# Composition of pure inner twists

Let `P = (G', ψ, z)` be a pure inner twist of `G` split by `L`, and let `Q = (G'', χ, w)` be a pure
inner twist of `G'`. Their **composite** is the pure inner twist `(G'', χ ∘ ψ, σ ↦ ψ⁻¹(w σ) z σ)`
of `G`. The cocycle is the image of `w` under `Z¹(G'(L)) ≃ Z¹(₍z₎G(L)) ≃ Z¹(G(L))`, the second
map being `TauCeti.NonabelianH1.Cocycle.ofTwistEquiv`. The **inverse** of `P` is the pure inner
twist `(G, ψ⁻¹, σ ↦ ψ(z σ)⁻¹)` of `G'`.

Composition with `P` is an equivalence from the groupoid of pure inner twists of `G'` to the
groupoid of pure inner twists of `G`: an isomorphism `(f, g)` is sent to `(f, ψ⁻¹ g)`. So the
pure inner twists of `G` and of any of its pure inner forms are the same. No Galois hypothesis on
`L/k` is needed.

## Main definitions

* `TauCeti.PureInnerTwist.trans`: the composite of two pure inner twists.
* `TauCeti.PureInnerTwist.symm`: the inverse of a pure inner twist.
* `TauCeti.PureInnerTwist.transEquivalence`: composition with `P` as an equivalence of groupoids.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016).
-/

public section

open CategoryTheory

namespace TauCeti.PureInnerTwist

universe u

open TauCeti.CommHopfAlgCat GaloisPoints

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {L : Type u} [Field L]
  [Algebra k L] (P : PureInnerTwist H L)

/-- The composite of a pure inner twist `(G', ψ, z)` of `G` and a pure inner twist `(G'', χ, w)`
of `G'`: the pure inner twist `(G'', χ ∘ ψ, σ ↦ ψ⁻¹(w σ) z σ)` of `G`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose]
noncomputable def trans (Q : PureInnerTwist P.form L) : PureInnerTwist H L where
  form := Q.form
  iso := Q.iso ≪≫ P.iso
  cocycle := P.cocycle.ofTwistEquiv <| Q.cocycle.map (.id _)
    ⟨P.pointsEquiv.symm.toMonoidHom, continuous_of_discreteTopology⟩ fun σ g ↦
      P.pointsEquiv.injective <| by simp
  scalarConj_iso σ := by
    have hcomm : (conjIso (Q.cocycle σ)).hom ≫ P.iso.hom =
        P.iso.hom ≫ (conjIso (mapOver P.iso.inv (Q.cocycle σ))).hom := by
      rw [← conjIso_mapOver_hom_comp, mapOver_hom_mapOver_inv]
    rw [NonabelianH1.Cocycle.ofTwistEquiv_apply, NonabelianH1.Cocycle.map_apply]
    simp only [ContinuousMonoidHom.coe_mk, ContinuousMonoidHom.coe_id, id_eq,
      MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, toOriginal_pointsEquiv_symm]
    rw [Iso.trans_hom, _root_.CommHopfAlgCat.hom_comp, BialgHom.scalarConj_comp,
      P.scalarConj_iso, Q.scalarConj_iso, ← _root_.CommHopfAlgCat.hom_comp, Category.assoc,
      reassoc_of% hcomm, conjIso_mul, Iso.trans_hom, Category.assoc]

/-- The form of a composite is the form of the second twist. -/
@[simp]
theorem trans_form (Q : PureInnerTwist P.form L) : (P.trans Q).form = Q.form :=
  (rfl)

/-- The isomorphism over `L` of a composite, in coordinates. -/
@[simp]
theorem trans_iso (Q : PureInnerTwist P.form L) : (P.trans Q).iso = Q.iso ≪≫ P.iso :=
  (rfl)

/-- The cocycle of the composite is `σ ↦ ψ⁻¹(w σ) z σ`. -/
@[simp]
theorem trans_cocycle_apply (Q : PureInnerTwist P.form L) (σ : L ≃ₐ[k] L) :
    (P.trans Q).cocycle σ = mapOver P.iso.inv (Q.cocycle σ) * P.cocycle σ := by
  rw [trans, NonabelianH1.Cocycle.ofTwistEquiv_apply, NonabelianH1.Cocycle.map_apply]
  simp

/-- The inverse of a pure inner twist `(G', ψ, z)` of `G`: the pure inner twist
`(G, ψ⁻¹, σ ↦ ψ(z σ)⁻¹)` of `G'`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose]
noncomputable def symm : PureInnerTwist P.form L where
  form := H
  iso := P.iso.symm
  cocycle := (P.cocycle.ofTwistEquiv.symm 1).map (.id _)
    ⟨P.pointsEquiv.toMonoidHom, by
      refine (continuous_of_discreteTopology (f := mapOver P.iso.hom)).comp
        NonabelianH1.Twist.continuous_toOriginal |>.congr fun x ↦ ?_
      exact (P.pointsEquiv_apply x).symm⟩
    fun σ g ↦ by
      simp only [ContinuousMonoidHom.coe_mk, ContinuousMonoidHom.coe_id, id_eq,
        MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, pointsEquiv_smul]
  scalarConj_iso σ := by
    have hz : P.pointsEquiv (P.cocycle.ofTwistEquiv.symm 1 σ) =
        mapOver P.iso.hom (P.cocycle σ)⁻¹ := by
      rw [pointsEquiv_apply, NonabelianH1.Cocycle.toOriginal_ofTwistEquiv_symm_apply,
        NonabelianH1.Cocycle.one_apply, one_mul]
    rw [NonabelianH1.Cocycle.map_apply]
    simp only [ContinuousMonoidHom.coe_mk, ContinuousMonoidHom.coe_id, id_eq,
      MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, hz]
    have h : _root_.CommHopfAlgCat.ofHom (P.iso.inv.hom.scalarConj σ) ≫
        (P.iso ≪≫ conjIso (P.cocycle σ)).hom = 𝟙 _ := by
      apply _root_.CommHopfAlgCat.hom_ext
      rw [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom, Iso.trans_hom,
        ← P.scalarConj_iso, ← BialgHom.scalarConj_comp, ← _root_.CommHopfAlgCat.hom_comp,
        Iso.inv_hom_id, hom_id_eq_bialgHom_id, AlgEquiv.scalarConj_bialgHom_id]
    have hcomm : P.iso.inv ≫ (conjIso (mapOver P.iso.hom (P.cocycle σ)⁻¹)).hom =
        (conjIso (P.cocycle σ)⁻¹).hom ≫ P.iso.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, conjIso_mapOver_hom_comp]
    rw [Iso.comp_hom_eq_id, Iso.trans_inv, ← Iso.symm_hom (conjIso _), ← conjIso_inv,
      ← hcomm] at h
    exact congrArg _root_.CommHopfAlgCat.Hom.hom h

/-- The form of the inverse twist is the original group. -/
@[simp]
theorem symm_form : P.symm.form = H :=
  (rfl)

/-- The isomorphism over `L` of the inverse twist, in coordinates. -/
@[simp]
theorem symm_iso : P.symm.iso = P.iso.symm :=
  (rfl)

/-- The cocycle of the inverse twist is `σ ↦ ψ(z σ)⁻¹`. -/
@[simp]
theorem symm_cocycle_apply (σ : L ≃ₐ[k] L) :
    P.symm.cocycle σ = (mapOver P.iso.hom (P.cocycle σ))⁻¹ := by
  rw [symm, NonabelianH1.Cocycle.map_apply]
  simp [pointsEquiv_apply]

/-- Composition with the pure inner twist `P = (G', ψ, z)`, from the pure inner twists of `G'` to
those of `G`. It sends an isomorphism `(f, g)` to `(f, ψ⁻¹ g)`. -/
-- Exposed because the types of the components of a morphism depend on the objects.
@[expose]
noncomputable def transFunctor : PureInnerTwist P.form L ⥤ PureInnerTwist H L where
  obj Q := P.trans Q
  map {Q R} a :=
    { iso := (Hom.iso a :)
      point := mapOver P.iso.inv (Hom.point a :)
      baseChangeMap_comp := by
        have hcomm : (conjIso (Hom.point a)).hom ≫ P.iso.hom =
            P.iso.hom ≫ (conjIso (mapOver P.iso.inv (Hom.point a))).hom := by
          rw [← conjIso_mapOver_hom_comp, mapOver_hom_mapOver_inv]
        have h := congrArg (· ≫ P.iso.hom) (Hom.baseChangeMap_comp a)
        simp only [Category.assoc] at h
        exact h.trans (by rw [hcomm]; exact (Category.assoc _ _ _).symm)
      cocycle_eq := fun σ ↦ by
        have hsmul : mapOver P.iso.inv (σ • Hom.point a) =
            P.cocycle σ * σ • mapOver P.iso.inv (Hom.point a) * (P.cocycle σ)⁻¹ := by
          have h := congrArg NonabelianH1.Twist.toOriginal
            (congrArg P.pointsEquiv.symm (P.pointsEquiv_smul σ
              (P.pointsEquiv.symm (Hom.point a))))
          rw [MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply,
            NonabelianH1.Twist.toOriginal_smul, toOriginal_pointsEquiv_symm,
            toOriginal_pointsEquiv_symm] at h
          exact h.symm
        rw [trans_cocycle_apply, trans_cocycle_apply, Hom.cocycle_eq a, map_mul, map_mul, map_inv,
          hsmul]
        group }
  map_id _ := hom_ext (map_one (mapOver P.iso.inv))
  map_comp _ _ := hom_ext (map_mul (mapOver P.iso.inv) _ _)

/-- On objects, composition with `P` is `TauCeti.PureInnerTwist.trans`. -/
@[simp]
theorem transFunctor_obj (Q : PureInnerTwist P.form L) : P.transFunctor.obj Q = P.trans Q :=
  (rfl)

/-- Composition with `P` keeps the isomorphism over `k` of an isomorphism `(f, g)`. -/
@[simp]
theorem transFunctor_map_iso {Q R : PureInnerTwist P.form L} (a : Q ⟶ R) :
    Hom.iso (P.transFunctor.map a) = (Hom.iso a :) :=
  (rfl)

/-- Composition with `P` sends the point `g` of an isomorphism to `ψ⁻¹ g`. -/
@[simp]
theorem transFunctor_map_point {Q R : PureInnerTwist P.form L} (a : Q ⟶ R) :
    Hom.point (P.transFunctor.map a) = mapOver P.iso.inv (Hom.point a) :=
  (rfl)

instance : (transFunctor P).Faithful where
  map_injective {Q R a b} h := hom_ext <| by
    have h' := congrArg (mapOver P.iso.hom) (congrArg Hom.point h)
    simpa only [transFunctor_map_point, mapOver_hom_mapOver_inv] using h'

instance : (transFunctor P).Full where
  map_surjective {Q R} b := by
    obtain ⟨f, x, hx, hz⟩ := b
    have hcomm : (conjIso (mapOver P.iso.hom x)).hom ≫ P.iso.hom =
        P.iso.hom ≫ (conjIso x).hom :=
      conjIso_mapOver_hom_comp _ _
    have hsmul (σ : L ≃ₐ[k] L) : σ • mapOver P.iso.hom x =
        mapOver P.iso.hom (P.cocycle σ * σ • x * (P.cocycle σ)⁻¹) := by
      have h := P.pointsEquiv_smul σ (.ofOriginal x)
      rw [pointsEquiv_apply, pointsEquiv_apply, NonabelianH1.Twist.toOriginal_smul] at h
      exact h.symm
    let a : Q ⟶ R :=
      { iso := f
        point := mapOver P.iso.hom x
        baseChangeMap_comp := ?_
        cocycle_eq := fun σ ↦ ?_ }
    · exact ⟨a, hom_ext (mapOver_inv_mapOver_hom P.iso x)⟩
    · rw [← cancel_mono P.iso.hom, Category.assoc, Category.assoc, hcomm]
      exact hx.trans (Category.assoc _ _ _)
    · have h := hz σ
      simp only [transFunctor_obj, trans_cocycle_apply] at h
      have h' := congrArg (mapOver P.iso.hom) (eq_mul_inv_of_mul_eq h)
      rw [mapOver_hom_mapOver_inv] at h'
      rw [h', hsmul]
      simp only [map_mul, map_inv, mapOver_hom_mapOver_inv]
      group

/-- Composing `P` with its inverse and then with `R` gives `R` again. -/
noncomputable def transSymmTransIso (R : PureInnerTwist H L) : P.trans (P.symm.trans R) ≅ R :=
  (Groupoid.isoEquivHom _ _).symm
    { iso := Iso.refl _
      point := 1
      baseChangeMap_comp := by
        have h : (P.trans (P.symm.trans R)).iso = R.iso := by
          ext1
          exact (by simp : (R.iso.hom ≫ P.iso.inv) ≫ P.iso.hom = R.iso.hom)
        have e : baseChangeMap (K := L) (Iso.refl R.form).hom = 𝟙 _ := by
          rw [Iso.refl_hom, ← baseChangeFunctor_map]
          exact baseChangeFunctor.map_id _
        rw [h, conjIso_one]
        exact (congrArg (· ≫ R.iso.hom) e).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)
      cocycle_eq := fun σ ↦ by
        have h : (P.symm.trans R).cocycle σ = mapOver P.iso.hom (R.cocycle σ) *
            (mapOver P.iso.hom (P.cocycle σ))⁻¹ := by
          rw [P.symm.trans_cocycle_apply R σ, P.symm_cocycle_apply]
          rfl
        rw [P.trans_cocycle_apply (P.symm.trans R) σ, h, map_mul, map_inv,
          mapOver_inv_mapOver_hom, mapOver_inv_mapOver_hom, smul_one, inv_one, one_mul, mul_one,
          inv_mul_cancel_right] }

instance : (transFunctor P).EssSurj where
  mem_essImage R := ⟨P.symm.trans R, ⟨P.transSymmTransIso R⟩⟩

instance : (transFunctor P).IsEquivalence where

/-- Composition with a pure inner twist `P = (G', ψ, z)` of `G` is an equivalence from the pure
inner twists of `G'` to the pure inner twists of `G`. -/
noncomputable def transEquivalence : PureInnerTwist P.form L ≌ PureInnerTwist H L :=
  (transFunctor P).asEquivalence

/-- The functor of the equivalence is composition with `P`. -/
@[simp]
theorem transEquivalence_functor : P.transEquivalence.functor = P.transFunctor :=
  (rfl)

end TauCeti.PureInnerTwist
