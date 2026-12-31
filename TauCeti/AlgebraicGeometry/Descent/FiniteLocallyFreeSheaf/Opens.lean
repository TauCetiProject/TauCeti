/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.OpenHom
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
import TauCeti.AlgebraicGeometry.Sites.Zariski.Pair
import TauCeti.CategoryTheory.Sites.Descent.Pair

/-!
# Gluing finite locally free sheaves along two opens

Let `V` and `V'` be two opens of a scheme `X`. Morphisms of finite locally free sheaves defined over
`V` and over `V'` which agree over `V ⊓ V'` glue to a unique morphism over `V ⊔ V'`, and if
`X = V ⊔ V'`, two finite locally free sheaves with an isomorphism over `V ⊓ V'` glue to a sheaf on
`X`. The statements use restriction of morphisms over opens,
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.restrictOpenHom`, so that both the given and the
glued sheaves live on `X`.

## Main results

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.existsUnique_restrictOpenHom_eq`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_iso_restrictOpenHom_eq`: morphisms and
  isomorphisms over opens glue;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.hom_ext_of_sup_eq_top`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.existsUnique_pullback_map_eq_of_sup_eq_top`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_iso_pullback_map_eq_of_sup_eq_top`: the
  corresponding statements for sheaves on `X = V ⊔ V'`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_glue_of_sup_eq_top`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.exists_glue_of_sup_eq_top`: finite
  locally free sheaves, and vector bundles of constant rank, glue.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Opens

universe u

/-- The gluing equation of `Descent.exists_glue_of_pair` for a square `a ≫ f = b ≫ g`, in terms of
the pullbacks along the common composite `j` instead of the iterated pullbacks. -/
private lemma pullbackConj_comp_eq_of_glue {X U V W : Scheme.{u}} {f : U ⟶ X} {g : V ⟶ X}
    {a : W ⟶ U} {b : W ⟶ V} {j : W ⟶ X} (sq : CommSq a b f g) (ha : a ≫ f = j) (hb : b ≫ g = j)
    {P M N : X.Modules}
    (s : (Scheme.Modules.pullback f).obj P ⟶ (Scheme.Modules.pullback f).obj M)
    (t : (Scheme.Modules.pullback g).obj P ⟶ (Scheme.Modules.pullback g).obj N)
    (e : (Scheme.Modules.pullback j).obj M ≅ (Scheme.Modules.pullback j).obj N)
    (h : (Scheme.Modules.pullback a).map s ≫
        ((Scheme.Modules.pullbackComp a f).app M ≪≫
          (Scheme.Modules.pullbackCongr ha).app M ≪≫ e ≪≫
          ((Scheme.Modules.pullbackCongr hb).app N).symm ≪≫
          ((Scheme.Modules.pullbackComp b g).app N).symm).hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app P ≫ (Scheme.Modules.pullback b).map t) :
    (eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj P) ha.symm) ≫
      (Scheme.Modules.pullbackComp a f).inv.app P ≫ (Scheme.Modules.pullback a).map s ≫
      (Scheme.Modules.pullbackComp a f).hom.app M ≫
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj M) ha)) ≫ e.hom =
    eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj P) hb.symm) ≫
      (Scheme.Modules.pullbackComp b g).inv.app P ≫ (Scheme.Modules.pullback b).map t ≫
      (Scheme.Modules.pullbackComp b g).hom.app N ≫
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj N) hb) := by
  subst hb
  have h' := congrArg (· ≫ (Scheme.Modules.pullbackComp b g).hom.app N) h
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id, Scheme.Modules.pullbackCompIsoOfCommSq_hom_app,
    Scheme.Modules.pullbackCongr, eqToIso.inv, eqToIso.hom, eqToHom_app, eqToHom_refl,
    NatTrans.id_app, Functor.comp_obj] at h'
  simp only [Category.assoc, h', Iso.inv_hom_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]

namespace FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X} {V V' W : X.Opens}

/-- A morphism of finite locally free sheaves over an open `W`, as a section over `W` of the
presheaf of morphisms of quasi-coherent modules. Such a section is, by
definition of `qcohPseudofunctor`, a morphism of the pulled-back quasi-coherent modules. -/
private noncomputable def toPresheafHom (W : X.Opens)
    (g : (pullback (ι W)).obj E ⟶ (pullback (ι W)).obj F) :
    (Descent.qcohPseudofunctor.presheafHom ((toQuasicoherent X).obj E)
      ((toQuasicoherent X).obj F)).obj (op (Over.mk (ι W))) :=
  ObjectProperty.homMk (toModuleHom g)

private lemma toPresheafHom_bijective (W : X.Opens) :
    Function.Bijective (toPresheafHom (E := E) (F := F) W) := by
  constructor
  · intro f g h
    have h' : (toPresheafHom W f).hom = (toPresheafHom W g).hom := congrArg _ h
    exact hom_ext_of_toModuleHom_eq h'
  · intro m
    obtain ⟨g, hg⟩ := toModuleHom_surjective m.hom
    exact ⟨g, ObjectProperty.hom_ext _ hg⟩

/-- The inclusion of an open in a larger one, as a morphism of schemes over `X`. -/
private noncomputable abbrev overOfLE (h : V ≤ W) : Over.mk (ι V) ⟶ Over.mk (ι W) :=
  Over.homMk (X.homOfLE h) (X.homOfLE_ι h)

/-- Under `toPresheafHom`, restriction of morphisms to a smaller open is restriction of sections. -/
private lemma map_toPresheafHom (h : V ≤ W)
    (g : (pullback (ι W)).obj E ⟶ (pullback (ι W)).obj F) :
    (Descent.qcohPseudofunctor.presheafHom _ _).map (overOfLE h).op (toPresheafHom W g) =
      toPresheafHom V (restrictOpenHom h g) := by
  let e := Scheme.Modules.pullbackComp (X.homOfLE h) (ι W) ≪≫
    Scheme.Modules.pullbackCongr (X.homOfLE_ι h)
  have hg : toModuleHom (restrictOpenHom h g) = e.inv.app E.obj ≫
      (Scheme.Modules.pullback (X.homOfLE h)).map (toModuleHom g) ≫ e.hom.app F.obj := by
    simp only [e, toModuleHom_restrictOpenHom, Scheme.Modules.pullbackCongr, Iso.trans_inv,
      Iso.trans_hom, NatTrans.comp_app, eqToIso.inv, eqToIso.hom, eqToHom_app, Category.assoc]
  exact ObjectProperty.hom_ext _
    ((Descent.qcohPseudofunctor.presheafHom_map_hom _ _ (overOfLE h) (toPresheafHom W g)).trans
      hg.symm)

/-- **Morphisms of finite locally free sheaves glue over two opens.** If `W` is the union of `V` and
`V'`, two morphisms over `V` and `V'` which agree over `V ⊓ V'` are the restrictions of a unique
morphism over `W`. -/
theorem existsUnique_restrictOpenHom_eq (hV : V ≤ W) (hV' : V' ≤ W) (hW : W ≤ V ⊔ V')
    (g : (pullback (ι V)).obj E ⟶ (pullback (ι V)).obj F)
    (g' : (pullback (ι V')).obj E ⟶ (pullback (ι V')).obj F)
    (h : restrictOpenHom (inf_le_left : V ⊓ V' ≤ V) g =
      restrictOpenHom (inf_le_right : V ⊓ V' ≤ V') g') :
    ∃! f : (pullback (ι W)).obj E ⟶ (pullback (ι W)).obj F,
      restrictOpenHom hV f = g ∧ restrictOpenHom hV' f = g' := by
  have hP := (isSheaf_iff_isSheaf_of_type _ _).mp
    (Pseudofunctor.IsPrestack.isSheaf (J := Scheme.fpqcTopology)
      (F := Descent.qcohPseudofunctor) ((toQuasicoherent X).obj E) ((toQuasicoherent X).obj F))
  have : IsOpenImmersion (overOfLE hV).left := inferInstanceAs (IsOpenImmersion (X.homOfLE hV))
  have : IsOpenImmersion (overOfLE hV').left := inferInstanceAs (IsOpenImmersion (X.homOfLE hV'))
  obtain ⟨t, ht, ht'⟩ := Scheme.existsUnique_map_eq_of_opensRange_sup_eq_top
    Scheme.zariskiTopology_le_fpqcTopology hP (overOfLE hV) (overOfLE hV')
    (Scheme.opensRange_homOfLE_sup_eq_top hV hV' hW)
    (toPresheafHom V g) (toPresheafHom V' g') (by
      intro Y k k' _
      have hw : k.left ≫ ι V = k'.left ≫ ι V' := (Over.w k).trans (Over.w k').symm
      -- A scheme over `X` mapping to `V` and to `V'` maps to `V ⊓ V'`.
      let m : Y ⟶ Over.mk (ι (V ⊓ V')) :=
        Over.homMk ((isPullback_opens_inf V V').lift k.left k'.left hw) (by
          refine (congrArg (_ ≫ ·) (X.homOfLE_ι inf_le_left).symm).trans ?_
          exact ((isPullback_opens_inf V V').lift_fst_assoc _ _ hw _).trans (Over.w k))
      have hk₁ : k = m ≫ overOfLE inf_le_left :=
        Over.OverMorphism.ext ((isPullback_opens_inf V V').lift_fst _ _ hw).symm
      have hk₂ : k' = m ≫ overOfLE inf_le_right :=
        Over.OverMorphism.ext ((isPullback_opens_inf V V').lift_snd _ _ hw).symm
      rw [hk₁, hk₂, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
        map_toPresheafHom, map_toPresheafHom, h])
  obtain ⟨f, rfl⟩ := (toPresheafHom_bijective W).surjective t
  simp only [map_toPresheafHom, (toPresheafHom_bijective _).injective.eq_iff] at ht ht'
  refine ⟨f, ht, fun f' hf' ↦ (toPresheafHom_bijective W).injective (ht' _ ?_)⟩
  simpa only [map_toPresheafHom, (toPresheafHom_bijective _).injective.eq_iff] using hf'

/-- A morphism over the union `W` of `V` and `V'` is determined by its restrictions to `V` and
`V'`. -/
theorem restrictOpenHom_ext (hV : V ≤ W) (hV' : V' ≤ W) (hW : W ≤ V ⊔ V')
    {f g : (pullback (ι W)).obj E ⟶ (pullback (ι W)).obj F}
    (h : restrictOpenHom hV f = restrictOpenHom hV g)
    (h' : restrictOpenHom hV' f = restrictOpenHom hV' g) : f = g :=
  (existsUnique_restrictOpenHom_eq hV hV' hW (restrictOpenHom hV g) (restrictOpenHom hV' g)
    (by simp only [restrictOpenHom_trans])).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

/-- **Isomorphisms of finite locally free sheaves glue over two opens.** If `W` is the union of `V`
and `V'`, two isomorphisms over `V` and `V'` which agree over `V ⊓ V'` are the restrictions of an
isomorphism over `W`, which is unique by
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.restrictOpenHom_ext`. -/
theorem exists_iso_restrictOpenHom_eq (hV : V ≤ W) (hV' : V' ≤ W) (hW : W ≤ V ⊔ V')
    (g : (pullback (ι V)).obj E ≅ (pullback (ι V)).obj F)
    (g' : (pullback (ι V')).obj E ≅ (pullback (ι V')).obj F)
    (h : restrictOpenHom (inf_le_left : V ⊓ V' ≤ V) g.hom =
      restrictOpenHom (inf_le_right : V ⊓ V' ≤ V') g'.hom) :
    ∃ f : (pullback (ι W)).obj E ≅ (pullback (ι W)).obj F,
      restrictOpenHom hV f.hom = g.hom ∧ restrictOpenHom hV' f.hom = g'.hom := by
  have h_inv : restrictOpenHom (inf_le_left : V ⊓ V' ≤ V) g.inv =
      restrictOpenHom (inf_le_right : V ⊓ V' ≤ V') g'.inv := by
    simp only [← IsIso.Iso.inv_hom, restrictOpenHom_inv, h]
  obtain ⟨a, ⟨ha, ha'⟩, -⟩ := existsUnique_restrictOpenHom_eq hV hV' hW g.hom g'.hom h
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := existsUnique_restrictOpenHom_eq hV hV' hW g.inv g'.inv h_inv
  exact ⟨⟨a, b, restrictOpenHom_ext hV hV' hW (by simp [ha, hb]) (by simp [ha', hb']),
    restrictOpenHom_ext hV hV' hW (by simp [ha, hb]) (by simp [ha', hb'])⟩, ha, ha'⟩

/-- If `V` and `V'` cover `X`, a morphism of finite locally free sheaves on `X` is determined by its
restrictions to `V` and `V'`. -/
theorem hom_ext_of_sup_eq_top (hV : V ⊔ V' = ⊤) {f g : E ⟶ F}
    (h : (pullback (ι V)).map f = (pullback (ι V)).map g)
    (h' : (pullback (ι V')).map f = (pullback (ι V')).map g) : f = g :=
  (pullback (ι (⊤ : X.Opens))).map_injective
    (restrictOpenHom_ext le_top le_top hV.ge (by simpa using h) (by simpa using h'))

/-- **Global morphisms of finite locally free sheaves glue along two opens.** If `V` and `V'` cover
`X`, two morphisms over `V` and `V'` which agree over `V ⊓ V'` are the restrictions of a unique
morphism on `X`. -/
theorem existsUnique_pullback_map_eq_of_sup_eq_top (hV : V ⊔ V' = ⊤)
    (g : (pullback (ι V)).obj E ⟶ (pullback (ι V)).obj F)
    (g' : (pullback (ι V')).obj E ⟶ (pullback (ι V')).obj F)
    (h : restrictOpenHom (inf_le_left : V ⊓ V' ≤ V) g =
      restrictOpenHom (inf_le_right : V ⊓ V' ≤ V') g') :
    ∃! f : E ⟶ F, (pullback (ι V)).map f = g ∧ (pullback (ι V')).map f = g' := by
  obtain ⟨a, ⟨ha, ha'⟩, -⟩ := existsUnique_restrictOpenHom_eq le_top le_top hV.ge g g' h
  obtain ⟨f, rfl⟩ := (pullback (ι (⊤ : X.Opens))).map_surjective a
  rw [restrictOpenHom_map] at ha ha'
  exact ⟨f, ⟨ha, ha'⟩, fun f' hf' ↦
    hom_ext_of_sup_eq_top hV (hf'.1.trans ha.symm) (hf'.2.trans ha'.symm)⟩

/-- **Global isomorphisms of finite locally free sheaves glue along two opens.** If `V` and `V'`
cover `X`, two isomorphisms over `V` and `V'` which agree over `V ⊓ V'` are the restrictions of an
isomorphism on `X`, which is unique by
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.hom_ext_of_sup_eq_top`. -/
theorem exists_iso_pullback_map_eq_of_sup_eq_top (hV : V ⊔ V' = ⊤)
    (g : (pullback (ι V)).obj E ≅ (pullback (ι V)).obj F)
    (g' : (pullback (ι V')).obj E ≅ (pullback (ι V')).obj F)
    (h : restrictOpenHom (inf_le_left : V ⊓ V' ≤ V) g.hom =
      restrictOpenHom (inf_le_right : V ⊓ V' ≤ V') g'.hom) :
    ∃ f : E ≅ F, (pullback (ι V)).map f.hom = g.hom ∧ (pullback (ι V')).map f.hom = g'.hom := by
  obtain ⟨a, ha, ha'⟩ := exists_iso_restrictOpenHom_eq le_top le_top hV.ge g g' h
  refine ⟨(pullback (ι (⊤ : X.Opens))).preimageIso a, ?_, ?_⟩
  · rw [← restrictOpenHom_map (le_top : V ≤ ⊤), Functor.preimageIso_hom, Functor.map_preimage, ha]
  · rw [← restrictOpenHom_map (le_top : V' ≤ ⊤), Functor.preimageIso_hom, Functor.map_preimage, ha']

/-- **Finite locally free sheaves glue along two opens.** If `V` and `V'` cover `X`, then two finite
locally free sheaves `E` and `F` with an isomorphism `e` over `V ⊓ V'` glue to a sheaf `G` which is
isomorphic to `E` over `V` and to `F` over `V'`, compatibly with `e`. -/
theorem exists_glue_of_sup_eq_top (hV : V ⊔ V' = ⊤) (E F : FiniteLocallyFreeSheaf X)
    (e : (pullback (ι (V ⊓ V'))).obj E ≅ (pullback (ι (V ⊓ V'))).obj F) :
    ∃ (G : FiniteLocallyFreeSheaf X) (s : (pullback (ι V)).obj G ≅ (pullback (ι V)).obj E)
      (t : (pullback (ι V')).obj G ≅ (pullback (ι V')).obj F),
      restrictOpenHom inf_le_left s.hom ≫ e.hom = restrictOpenHom inf_le_right t.hom := by
  have hcover : Sieve.ofTwoArrows (ι V) (ι V') ∈ Scheme.fpqcTopology X :=
    Scheme.zariskiTopology_le_fpqcTopology X (Scheme.ofTwoArrows_mem_zariskiTopology hV)
  obtain ⟨G, s, t, hst⟩ := exists_glue_of_pair (isPullback_opens_inf V V') hcover
    (Scheme.Modules.isFiniteLocallyFree_pullback (ι V) E.property)
    (Scheme.Modules.isFiniteLocallyFree_pullback (ι V') F.property)
    ((Scheme.Modules.pullbackComp _ (ι V)).app E.obj ≪≫
      (Scheme.Modules.pullbackCongr (X.homOfLE_ι inf_le_left)).app E.obj ≪≫
      asIso (toModuleHom e.hom) ≪≫
      ((Scheme.Modules.pullbackCongr (X.homOfLE_ι inf_le_right)).app F.obj).symm ≪≫
      ((Scheme.Modules.pullbackComp _ (ι V')).app F.obj).symm)
  let s' : (pullback (ι V)).obj G ≅ (pullback (ι V)).obj E := ObjectProperty.isoMk _
    (eqToIso (pullback_obj_obj _ G) ≪≫ s ≪≫ eqToIso (pullback_obj_obj _ E).symm)
  let t' : (pullback (ι V')).obj G ≅ (pullback (ι V')).obj F := ObjectProperty.isoMk _
    (eqToIso (pullback_obj_obj _ G) ≪≫ t ≪≫ eqToIso (pullback_obj_obj _ F).symm)
  have hs' : toModuleHom s'.hom = s.hom := by simp [toModuleHom_def, s']
  have ht' : toModuleHom t'.hom = t.hom := by simp [toModuleHom_def, t']
  refine ⟨G, s', t', hom_ext_of_toModuleHom_eq ?_⟩
  rw [toModuleHom_comp, toModuleHom_restrictOpenHom, toModuleHom_restrictOpenHom, hs', ht']
  exact pullbackConj_comp_eq_of_glue _ _ _ s.hom t.hom (asIso (toModuleHom e.hom)) hst

/-- **Vector bundles of rank `n` glue along two opens.** The sheaf obtained in
`FiniteLocallyFreeSheaf.exists_glue_of_sup_eq_top` from two bundles of constant rank `n` has
constant rank `n`. -/
theorem FixedRank.exists_glue_of_sup_eq_top {n : ℕ} (hV : V ⊔ V' = ⊤) (E F : FixedRank X n)
    (e : (FiniteLocallyFreeSheaf.pullback (ι (V ⊓ V'))).obj E.obj ≅
      (FiniteLocallyFreeSheaf.pullback (ι (V ⊓ V'))).obj F.obj) :
    ∃ (G : FixedRank X n)
      (s : (FiniteLocallyFreeSheaf.pullback (ι V)).obj G.obj ≅
        (FiniteLocallyFreeSheaf.pullback (ι V)).obj E.obj)
      (t : (FiniteLocallyFreeSheaf.pullback (ι V')).obj G.obj ≅
        (FiniteLocallyFreeSheaf.pullback (ι V')).obj F.obj),
      restrictOpenHom inf_le_left s.hom ≫ e.hom = restrictOpenHom inf_le_right t.hom := by
  obtain ⟨G, s, t, h⟩ := FiniteLocallyFreeSheaf.exists_glue_of_sup_eq_top hV E.obj F.obj e
  have hcover : Sieve.ofTwoArrows (ι V) (ι V') ∈ Scheme.fpqcTopology X :=
    Scheme.zariskiTopology_le_fpqcTopology X (Scheme.ofTwoArrows_mem_zariskiTopology hV)
  have hrank (U : X.Opens) (M : FixedRank X n) :
      isConstantRank U n ((FiniteLocallyFreeSheaf.pullback (ι U)).obj M.obj) :=
    (isConstantRank_iff _ n).mpr fun x ↦ by simp
  refine ⟨⟨G, (isConstantRank_iff _ _).mpr <|
    (forall_rank_eq_iff_forall_pullback_of_mem_fpqcTopology (pairArrows (ι V) (ι V')) hcover G
      n).mpr ?_⟩, s, t, h⟩
  rintro (_ | _)
  · exact (isConstantRank_iff _ _).mp ((isConstantRank _ n).prop_of_iso s.symm (hrank V E))
  · exact (isConstantRank_iff _ _).mp ((isConstantRank _ n).prop_of_iso t.symm (hrank V' F))

end FiniteLocallyFreeSheaf
end TauCeti.AlgebraicGeometry
