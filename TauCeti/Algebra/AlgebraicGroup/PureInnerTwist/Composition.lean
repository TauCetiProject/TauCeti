/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.TwistBijection

/-!
# Composition of pure inner twists

Let `P = (G', ψ, z)` be a pure inner twist of `G` split by `L`, and let `Q = (G'', χ, w)` be a pure
inner twist of `G'`. Their **composite** is the pure inner twist `(G'', χ ∘ ψ, σ ↦ ψ⁻¹(w σ) z σ)`
of `G`. The bijection `TauCeti.PureInnerTwist.cocycleEquiv` sends `w` to the composite cocycle.
Its inverse sends the trivial cocycle of `G` to the cocycle of the **inverse** twist
`(G, ψ⁻¹, σ ↦ ψ(z σ)⁻¹)` of `G'`.

Composition with `P` is an equivalence from the groupoid of pure inner twists of `G'` to the
groupoid of pure inner twists of `G`: an isomorphism `(f, g)` is sent to `(f, ψ⁻¹ g)`. So the
pure inner twists of `G` and of any of its pure inner forms are the same. No Galois hypothesis on
`L/k` is needed.

## Main definitions

* `TauCeti.PureInnerTwist.trans`: the composite of two pure inner twists.
* `TauCeti.PureInnerTwist.symm`: the inverse of a pure inner twist.
* `TauCeti.PureInnerTwist.transFunctor`: composition with `P` on objects and morphisms.
* `TauCeti.PureInnerTwist.transSymmTransIso`: cancellation of `P` and its inverse.
* `TauCeti.PureInnerTwist.transSymmTransNatIso`: natural cancellation of the two functors.
* `TauCeti.PureInnerTwist.transEquivalence`: composition with `P` as an equivalence of groupoids.
* `TauCeti.PureInnerTwist.transEquivalenceInverseIso`: composition with `P.symm` gives the inverse
  up to natural isomorphism. The lemmas `transEquivalenceInverseIso_hom_app_point` and
  `transEquivalenceInverseIso_inv_app_point` give its component points in terms of the counit.

The laws `trans_assoc`, `trivial_trans`, `trans_trivial`, `trans_symm`, `symm_trans` and
`symm_symm` describe composition, the trivial twist and inversion.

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
  cocycle := P.cocycleEquiv Q.cocycle
  scalarConj_iso σ := by
    rw [cocycleEquiv_apply]
    have hσ : (Q.iso ≪≫ P.iso).hom.hom.scalarConj σ =
        ((Q.iso.hom ≫ (conjIso (Q.cocycle σ)).hom) ≫
          (P.iso.hom ≫ (conjIso (P.cocycle σ)).hom)).hom := by
      simp only [Iso.trans_hom, _root_.CommHopfAlgCat.hom_comp, BialgHom.scalarConj_comp,
        P.scalarConj_iso, Q.scalarConj_iso]
    rw [hσ, Category.assoc, conjIso_hom_comp_iso_hom_assoc P.iso (Q.cocycle σ), conjIso_mul]
    simp only [Iso.trans_hom, Category.assoc]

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
  rw [trans, cocycleEquiv_apply]

/-- The inverse of a pure inner twist `(G', ψ, z)` of `G`: the pure inner twist
`(G, ψ⁻¹, σ ↦ ψ(z σ)⁻¹)` of `G'`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose]
noncomputable def symm : PureInnerTwist P.form L where
  form := H
  iso := P.iso.symm
  cocycle := P.cocycleEquiv.symm 1
  scalarConj_iso σ := by
    rw [cocycleEquiv_symm_apply, NonabelianH1.Cocycle.one_apply, one_mul]
    have h : _root_.CommHopfAlgCat.ofHom (P.iso.inv.hom.scalarConj σ) ≫
        (P.iso ≪≫ conjIso (P.cocycle σ)).hom = 𝟙 _ := by
      apply _root_.CommHopfAlgCat.hom_ext
      simpa only [Iso.trans_hom, _root_.CommHopfAlgCat.hom_comp,
        _root_.CommHopfAlgCat.hom_ofHom, BialgHom.scalarConj_comp, P.scalarConj_iso,
        hom_id_eq_bialgHom_id, AlgEquiv.scalarConj_bialgHom_id] using
        congrArg (fun f ↦ BialgHom.scalarConj σ (_root_.CommHopfAlgCat.Hom.hom f))
          P.iso.inv_hom_id
    have hcomm := (conjIso_hom_comp_iso_hom P.iso.symm (P.cocycle σ)⁻¹).symm
    rw [Iso.symm_hom, Iso.symm_inv] at hcomm
    rw [Iso.comp_hom_eq_id, Iso.trans_inv, ← Iso.symm_hom (conjIso _), ← conjIso_inv] at h
    simpa only [Iso.symm_hom, _root_.CommHopfAlgCat.hom_ofHom, hcomm] using
      congrArg _root_.CommHopfAlgCat.Hom.hom h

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
  rw [symm, cocycleEquiv_symm_apply, NonabelianH1.Cocycle.one_apply, one_mul, map_inv]

-- The forms of the twists below coincide by definition. We specify both twists before
-- comparing their isomorphisms, whose source depends on the form.
/-- Composition of pure inner twists is associative. -/
theorem trans_assoc (Q : PureInnerTwist P.form L) (R : PureInnerTwist Q.form L) :
    (P.trans Q).trans R = P.trans (Q.trans R) := by
  refine PureInnerTwist.ext (P := (P.trans Q).trans R) (Q := P.trans (Q.trans R)) rfl ?_ ?_
  · exact heq_of_eq (Iso.trans_assoc R.iso Q.iso P.iso).symm
  · ext σ : 1
    have h : mapOver (P.trans Q).iso.inv (R.cocycle σ) =
        mapOver P.iso.inv (mapOver Q.iso.inv (R.cocycle σ)) :=
      mapOver_comp P.iso.inv Q.iso.inv (R.cocycle σ)
    rw [(P.trans Q).trans_cocycle_apply R σ, P.trans_cocycle_apply (Q.trans R) σ,
      P.trans_cocycle_apply Q σ, Q.trans_cocycle_apply R σ]
    rw [map_mul, mul_assoc]
    -- The argument of the outer cocycle has form `(P.trans Q).form`, definitionally `Q.form`.
    -- Rewriting under this dependent argument fails, so apply the point identity to the product.
    exact congrArg (· * (mapOver P.iso.inv (Q.cocycle σ) * P.cocycle σ)) h

/-- The trivial twist acts as a left identity. -/
@[simp]
theorem trivial_trans : (trivial H L).trans P = P := by
  refine PureInnerTwist.ext (P := (trivial H L).trans P) (Q := P) rfl ?_ ?_
  · exact heq_of_eq (Iso.trans_refl P.iso)
  · ext σ : 1
    calc
      _ = mapOver (𝟙 (baseChange (K := L) H)) (P.cocycle σ) * (trivial H L).cocycle σ :=
        -- The inverse map of `(trivial H L).iso` is the identity by `trivial` and `Iso.refl`.
        (trivial H L).trans_cocycle_apply P σ
      _ = P.cocycle σ := by simp

/-- The trivial twist acts as a right identity. -/
@[simp]
theorem trans_trivial : P.trans (trivial P.form L) = P := by
  refine PureInnerTwist.ext (P := P.trans (trivial P.form L)) (Q := P) rfl ?_ ?_
  · exact heq_of_eq (Iso.refl_trans P.iso)
  · exact P.cocycleEquiv_one

/-- A twist followed by its inverse is trivial. -/
@[simp]
theorem trans_symm : P.trans P.symm = trivial H L := by
  refine PureInnerTwist.ext (P := P.trans P.symm) (Q := trivial H L) rfl ?_ ?_
  · exact heq_of_eq (Iso.symm_self_id P.iso)
  · exact P.cocycleEquiv.apply_symm_apply 1

private theorem symm_trans_cocycle_apply (R : PureInnerTwist H L) (σ : L ≃ₐ[k] L) :
    (P.symm.trans R).cocycle σ = mapOver P.iso.hom (R.cocycle σ) * P.symm.cocycle σ := by
  -- The map depends on `P.symm.form`, which reduces to `H`. Rewriting the map alone
  -- leaves these two forms on opposite sides. By `symm` and `Iso.symm`, the inverse
  -- map of `P.symm.iso` is the forward map of `P.iso`.
  exact P.symm.trans_cocycle_apply R σ

/-- An inverse followed by the original twist is trivial. -/
@[simp]
theorem symm_trans : P.symm.trans P = trivial P.form L := by
  refine PureInnerTwist.ext (P := P.symm.trans P) (Q := trivial P.form L) rfl ?_ ?_
  · exact heq_of_eq (Iso.self_symm_id P.iso)
  · ext σ : 1
    calc
      _ = mapOver P.iso.hom (P.cocycle σ) * P.symm.cocycle σ :=
        P.symm_trans_cocycle_apply P σ
      _ = (trivial P.form L).cocycle σ := by simp

/-- Inverting a pure inner twist twice recovers it. -/
@[simp]
theorem symm_symm : P.symm.symm = P := by
  refine PureInnerTwist.ext (P := P.symm.symm) (Q := P) rfl ?_ ?_
  · exact heq_of_eq (Iso.symm_symm_eq P.iso)
  · exact P.symm.cocycleEquiv.symm_apply_eq.mpr
      (congrArg PureInnerTwist.cocycle P.symm_trans).symm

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
        rw [trans_iso, trans_iso, Iso.trans_hom, Iso.trans_hom]
        refine (Hom.baseChangeMap_comp_assoc a P.iso.hom).trans ?_
        rw [conjIso_hom_comp_iso_hom P.iso (Hom.point a)]
        exact (Category.assoc _ _ _).symm
      cocycle_eq := fun σ ↦ by
        rw [trans_cocycle_apply, trans_cocycle_apply, Hom.cocycle_eq a]
        simp only [map_mul, map_inv, P.mapOver_iso_inv_smul σ (Hom.point a)]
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

/-- Composing `P` with its inverse and then with `R` gives `R` again. -/
noncomputable def transSymmTransIso (R : PureInnerTwist H L) : P.trans (P.symm.trans R) ≅ R :=
  (Groupoid.isoEquivHom _ _).symm
    { iso := Iso.refl _
      point := 1
      baseChangeMap_comp := by
        have h : (P.trans (P.symm.trans R)).iso = R.iso := by
          -- The inner `trans_iso` rewrite expects a twist of `P.symm.form`, while `R`
          -- is a twist of `H`. Unfold both `trans` projections and `symm` at this common form.
          change (R.iso ≪≫ P.iso.symm) ≪≫ P.iso = R.iso
          rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
        rw [h]
        have e := Hom.baseChangeMap_comp (𝟙 R)
        rw [id_iso, id_point] at e
        -- The source of `Iso.refl` depends on the composite's form. Both applications
        -- of `trans` take the second form, so this source reduces to `R.form`.
        exact e
      cocycle_eq := fun σ ↦ by
        rw [P.trans_cocycle_apply (P.symm.trans R) σ, P.symm_trans_cocycle_apply R σ,
          P.symm_cocycle_apply σ]
        simp only [map_mul, map_inv, mapOver_inv_mapOver_hom, smul_one, inv_one, one_mul,
          mul_one, inv_mul_cancel_right] }

/-- The forward cancellation map has point one. -/
@[simp]
theorem transSymmTransIso_hom_point (R : PureInnerTwist H L) :
    Hom.point (P.transSymmTransIso R).hom = 1 :=
  (rfl)

/-- The forward cancellation map induces the identity on the form. -/
@[simp]
theorem transSymmTransIso_hom_iso (R : PureInnerTwist H L) :
    Hom.iso (P.transSymmTransIso R).hom = Iso.refl _ :=
  (rfl)

/-- The inverse cancellation map has point one. -/
@[simp]
theorem transSymmTransIso_inv_point (R : PureInnerTwist H L) :
    Hom.point (P.transSymmTransIso R).inv = 1 := by
  rw [IsIso.eq_inv_of_hom_inv_id (P.transSymmTransIso R).hom_inv_id, inv_point,
    transSymmTransIso_hom_point, inv_one]

/-- The inverse cancellation map induces the identity on the form. -/
@[simp]
theorem transSymmTransIso_inv_iso (R : PureInnerTwist H L) :
    Hom.iso (P.transSymmTransIso R).inv = Iso.refl _ := by
  rw [IsIso.eq_inv_of_hom_inv_id (P.transSymmTransIso R).hom_inv_id, inv_iso]
  -- Both source forms reduce to `R.form`, so use the inverse identity at this common form.
  exact (congrArg Iso.symm (P.transSymmTransIso_hom_iso R)).trans (Iso.refl_symm R.form)

/-- Every twist is isomorphic to a composite with `P`. -/
instance : (transFunctor P).EssSurj where
  mem_essImage R := ⟨P.symm.trans R, ⟨P.transSymmTransIso R⟩⟩

/-- Composition first with `P.symm` and then with `P` is naturally isomorphic to the identity. -/
noncomputable def transSymmTransNatIso :
    P.symm.transFunctor ⋙ P.transFunctor ≅ 𝟭 (PureInnerTwist H L) := by
  let G : PureInnerTwist H L ⥤ PureInnerTwist P.form L := P.symm.transFunctor
  refine NatIso.ofComponents (F := G ⋙ P.transFunctor) P.transSymmTransIso ?_
  intro X Y f
  rw [Functor.id_map]
  apply hom_ext
  have h : Hom.point ((G ⋙ P.transFunctor).map f) = Hom.point f := by
    -- The inverse map of `P.symm.iso` is the forward map of `P.iso`.
    exact mapOver_inv_mapOver_hom P.iso (Hom.point f)
  rw [comp_point, comp_point]
  calc
    _ = 1 * Hom.point f := congrArg₂ (· * ·) (P.transSymmTransIso_hom_point Y) h
    _ = Hom.point f * 1 := by rw [one_mul, mul_one]
    _ = _ := congrArg (Hom.point f * ·) (P.transSymmTransIso_hom_point X).symm

/-- The cancellation isomorphism at a twist is `transSymmTransIso`. -/
@[simp]
theorem transSymmTransNatIso_hom_app (R : PureInnerTwist H L) :
    P.transSymmTransNatIso.hom.app R = (P.transSymmTransIso R).hom :=
  (rfl)

/-- The inverse cancellation at a twist is the inverse of `transSymmTransIso`. -/
@[simp]
theorem transSymmTransNatIso_inv_app (R : PureInnerTwist H L) :
    P.transSymmTransNatIso.inv.app R = (P.transSymmTransIso R).inv :=
  (rfl)

-- Cancellation for `P.symm` has first factor `P.symm.symm.transFunctor`. Transport the
-- properties of this functor along double inversion, since its source depends on the twist.
/-- Composition with a twist is injective on morphisms. -/
instance : (transFunctor P).Faithful := by
  have h := Functor.Faithful.of_comp_iso (H := 𝟭 (PureInnerTwist P.form L))
    P.symm.transSymmTransNatIso
  exact (congrArg (fun T : PureInnerTwist H L ↦ T.transFunctor.Faithful) P.symm_symm).mp h

/-- Every morphism of composite twists comes from a morphism of the second twists. -/
instance : (transFunctor P).Full := by
  have h := Functor.Full.of_comp_faithful_iso (H := 𝟭 (PureInnerTwist P.form L))
    P.symm.transSymmTransNatIso
  exact (congrArg (fun T : PureInnerTwist H L ↦ T.transFunctor.Full) P.symm_symm).mp h

/-- Composition with a twist is an equivalence of groupoids. -/
instance : (transFunctor P).IsEquivalence where

/-- Composition with a pure inner twist `P = (G', ψ, z)` of `G` is an equivalence from the pure
inner twists of `G'` to the pure inner twists of `G`. -/
noncomputable def transEquivalence : PureInnerTwist P.form L ≌ PureInnerTwist H L :=
  (transFunctor P).asEquivalence

/-- The functor of the equivalence is composition with `P`. -/
@[simp]
theorem transEquivalence_functor : P.transEquivalence.functor = P.transFunctor :=
  (rfl)

/-- Composition with the inverse twist is naturally isomorphic to the inverse functor of
`transEquivalence`. -/
noncomputable def transEquivalenceInverseIso :
    P.symm.transFunctor ≅ P.transEquivalence.inverse :=
  Iso.isoCompInverse (H := P.transEquivalence) P.transSymmTransNatIso ≪≫
    Functor.leftUnitor P.transEquivalence.inverse

/-- Mapping the comparison component and composing with the counit gives the point of
`transSymmTransIso`, namely one. -/
-- Use `comp_point` for simp and the two component formulas below for the resulting factors.
theorem transEquivalenceInverseIso_hom_app_comp_counit_point (R : PureInnerTwist H L) :
    Hom.point (P.transEquivalence.functor.map (P.transEquivalenceInverseIso.hom.app R) ≫
      P.transEquivalence.counitIso.hom.app R) = 1 := by
  let E := P.transEquivalence
  let G : PureInnerTwist H L ⥤ PureInnerTwist P.form L := P.symm.transFunctor
  -- The simp lemma for `Iso.isoCompInverse` needs `E.functor` in the type of `i`.
  -- We can give `transSymmTransNatIso` this type because `transEquivalence_functor`
  -- identifies `E.functor` with `P.transFunctor` by definition.
  let i : G ⋙ E.functor ≅ 𝟭 (PureInnerTwist H L) := P.transSymmTransNatIso
  have h : E.functor.map ((Iso.isoCompInverse (H := E) i ≪≫
      Functor.leftUnitor E.inverse).hom.app R) ≫ E.counit.app R = i.hom.app R := by
    simp
  calc
    _ = Hom.point (P.transSymmTransNatIso.hom.app R) := by
      rw [transEquivalenceInverseIso]
      exact congrArg Hom.point h
    _ = Hom.point (P.transSymmTransIso R).hom :=
      congrArg Hom.point (P.transSymmTransNatIso_hom_app R)
    _ = 1 := P.transSymmTransIso_hom_point R

/-- The comparison has point `ψ(g)⁻¹`, where `g` is the point of the counit at `R`. -/
@[simp]
theorem transEquivalenceInverseIso_hom_app_point (R : PureInnerTwist H L) :
    Hom.point (P.transEquivalenceInverseIso.hom.app R) =
      (mapOver P.iso.hom (Hom.point (P.transEquivalence.counitIso.hom.app R)))⁻¹ := by
  have h := P.transEquivalenceInverseIso_hom_app_comp_counit_point R
  have hmap : Hom.point (P.transEquivalence.functor.map (P.transEquivalenceInverseIso.hom.app R)) =
      mapOver P.iso.inv (Hom.point (P.transEquivalenceInverseIso.hom.app R)) := by
    rw [transEquivalence_functor, transFunctor_map_point]
  rw [comp_point, hmap] at h
  simpa only [mapOver_hom_mapOver_inv, map_inv] using
    congrArg (mapOver P.iso.hom) (eq_inv_of_mul_eq_one_right h)

/-- The inverse comparison has point `ψ(g)`, where `g` is the point of the counit at `R`. -/
@[simp]
theorem transEquivalenceInverseIso_inv_app_point (R : PureInnerTwist H L) :
    Hom.point (P.transEquivalenceInverseIso.inv.app R) =
      mapOver P.iso.hom (Hom.point (P.transEquivalence.counitIso.hom.app R)) := by
  rw [IsIso.eq_inv_of_hom_inv_id (P.transEquivalenceInverseIso.hom_inv_id_app R), inv_point,
    transEquivalenceInverseIso_hom_app_point, inv_inv]

end TauCeti.PureInnerTwist
