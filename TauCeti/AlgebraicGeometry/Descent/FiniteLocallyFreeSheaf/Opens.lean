/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.OpenHom
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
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
    ((Scheme.Modules.pullbackCongr ha).inv.app P ≫
      (Scheme.Modules.pullbackComp a f).inv.app P ≫ (Scheme.Modules.pullback a).map s ≫
      (Scheme.Modules.pullbackComp a f).hom.app M ≫
      (Scheme.Modules.pullbackCongr ha).hom.app M) ≫ e.hom =
    (Scheme.Modules.pullbackCongr hb).inv.app P ≫
      (Scheme.Modules.pullbackComp b g).inv.app P ≫ (Scheme.Modules.pullback b).map t ≫
      (Scheme.Modules.pullbackComp b g).hom.app N ≫
      (Scheme.Modules.pullbackCongr hb).hom.app N := by
  subst hb
  have h' := congrArg (· ≫ (Scheme.Modules.pullbackComp b g).hom.app N) h
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id, Scheme.Modules.pullbackCompIsoOfCommSq_hom_app,
    Scheme.Modules.pullbackCongr_refl, Iso.refl_inv, NatTrans.id_app, Functor.comp_obj] at h'
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, h', Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app_assoc, Scheme.Modules.pullbackCongr_refl, Iso.refl_inv, Iso.refl_hom,
    NatTrans.id_app, NatTrans.id_app, Category.id_comp, Category.comp_id]

namespace FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X} {V V' W : X.Opens}

/-- Every morphism between the module pullbacks of two finite locally free sheaves underlies a
morphism of their pullbacks. -/
private lemma toModuleHom_surjective {Y : Scheme.{u}} (j : Y ⟶ X) :
    Function.Surjective (toModuleHom (j := j) (E := E) (F := F)) := fun m ↦
  ⟨ObjectProperty.homMk (eqToHom (pullback_obj_obj _ E) ≫ m ≫
    eqToHom (pullback_obj_obj _ F).symm), by simp [toModuleHom_def]⟩

/-- A morphism of finite locally free sheaves over an open `W`, as a section over `W` of the
presheaf of morphisms of quasi-coherent modules. -/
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
    obtain ⟨g, hg⟩ := toModuleHom_surjective (ι W) m.hom
    exact ⟨g, ObjectProperty.hom_ext _ hg⟩

/-- The inclusion of an open in a larger one, as a morphism of schemes over `X`. -/
private noncomputable abbrev overOfLE (h : V ≤ W) : Over.mk (ι V) ⟶ Over.mk (ι W) :=
  Over.homMk (X.homOfLE h) (X.homOfLE_ι h)

/-- On underlying modules, restriction to a smaller open is conjugation of the pullback by the
comparison of the two pullbacks. -/
private lemma toModuleHom_restrictOpenHom_eq (h : V ≤ W)
    (g : (pullback (ι W)).obj E ⟶ (pullback (ι W)).obj F) :
    toModuleHom (restrictOpenHom h g) =
      (Scheme.Modules.pullbackCongr (X.homOfLE_ι h)).inv.app E.obj ≫
      (Scheme.Modules.pullbackComp (X.homOfLE h) (ι W)).inv.app E.obj ≫
      (Scheme.Modules.pullback (X.homOfLE h)).map (toModuleHom g) ≫
      (Scheme.Modules.pullbackComp (X.homOfLE h) (ι W)).hom.app F.obj ≫
      (Scheme.Modules.pullbackCongr (X.homOfLE_ι h)).hom.app F.obj := by
  rw [toModuleHom_restrictOpenHom]
  simp only [Scheme.Modules.pullbackCongr, eqToIso.inv, eqToIso.hom, eqToHom_app]

/-- Under `toPresheafHom`, restriction of morphisms to a smaller open is restriction of sections. -/
private lemma map_toPresheafHom (h : V ≤ W)
    (g : (pullback (ι W)).obj E ⟶ (pullback (ι W)).obj F) :
    (Descent.qcohPseudofunctor.presheafHom _ _).map (overOfLE h).op (toPresheafHom W g) =
      toPresheafHom V (restrictOpenHom h g) :=
  ObjectProperty.hom_ext _ ((Descent.qcohPseudofunctor_pullHom_hom_eq (toPresheafHom W g)
    (X.homOfLE h) (ι V) (ι V) (X.homOfLE_ι h) (X.homOfLE_ι h)).trans
      (toModuleHom_restrictOpenHom_eq h g).symm)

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
  have hcover : (X.homOfLE hV).opensRange ⊔ (X.homOfLE hV').opensRange = ⊤ := by
    rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE, ← Scheme.Hom.preimage_sup,
      eq_top_iff, ← (ι W).preimage_opensRange, opensRange_ι]
    exact (ι W).preimage_mono hW
  obtain ⟨t, ht, ht'⟩ := Scheme.existsUnique_map_eq_of_opensRange_sup_eq_top
    Scheme.zariskiTopology_le_fpqcTopology hP (overOfLE hV) (overOfLE hV') hcover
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

/-- Restriction to the open `⊤` is an equivalence. -/
private lemma isEquivalence_pullback_ι_top : (pullback (ι (⊤ : X.Opens))).IsEquivalence := by
  have : IsIso (ι (⊤ : X.Opens)) := by rw [← Scheme.topIso_hom]; infer_instance
  infer_instance

/-- If `V` and `V'` cover `X`, a morphism of finite locally free sheaves on `X` is determined by its
restrictions to `V` and `V'`. -/
theorem hom_ext_of_sup_eq_top (hV : V ⊔ V' = ⊤) {f g : E ⟶ F}
    (h : (pullback (ι V)).map f = (pullback (ι V)).map g)
    (h' : (pullback (ι V')).map f = (pullback (ι V')).map g) : f = g :=
  have := isEquivalence_pullback_ι_top (X := X)
  (pullback (ι (⊤ : X.Opens))).map_injective
    (restrictOpenHom_ext le_top le_top hV.ge (by simpa using h) (by simpa using h'))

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
  have := isEquivalence_pullback_ι_top (X := X)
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
  have hE := Scheme.Modules.isFiniteLocallyFree_pullback (ι V) E.property
  have hF := Scheme.Modules.isFiniteLocallyFree_pullback (ι V') F.property
  obtain ⟨⟨(P : X.Modules), hP⟩, s, t, hst⟩ :=
    Descent.exists_glue_of_pair (isPullback_opens_inf V V') hcover
      ⟨_, Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hE⟩
      ⟨_, Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hF⟩
      ((Scheme.Modules.pullbackComp _ (ι V)).app E.obj ≪≫
        (Scheme.Modules.pullbackCongr (X.homOfLE_ι inf_le_left)).app E.obj ≪≫
        asIso (toModuleHom e.hom) ≪≫
        ((Scheme.Modules.pullbackCongr (X.homOfLE_ι inf_le_right)).app F.obj).symm ≪≫
        ((Scheme.Modules.pullbackComp _ (ι V')).app F.obj).symm)
  have : P.IsQuasicoherent := hP
  dsimp only at s t hst
  let G : FiniteLocallyFreeSheaf X :=
    ⟨P, (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology
      (pairArrows (ι V) (ι V')) hcover P).mpr fun
        | .left => (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso s.symm hE
        | .right => (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso t.symm hF⟩
  let s' : (pullback (ι V)).obj G ≅ (pullback (ι V)).obj E := ObjectProperty.isoMk _
    (eqToIso (pullback_obj_obj _ G) ≪≫ s ≪≫ eqToIso (pullback_obj_obj _ E).symm)
  let t' : (pullback (ι V')).obj G ≅ (pullback (ι V')).obj F := ObjectProperty.isoMk _
    (eqToIso (pullback_obj_obj _ G) ≪≫ t ≪≫ eqToIso (pullback_obj_obj _ F).symm)
  have hs' : toModuleHom s'.hom = s.hom := by simp [toModuleHom_def, s', G]
  have ht' : toModuleHom t'.hom = t.hom := by simp [toModuleHom_def, t', G]
  refine ⟨G, s', t', hom_ext_of_toModuleHom_eq ?_⟩
  rw [toModuleHom_comp, toModuleHom_restrictOpenHom_eq, toModuleHom_restrictOpenHom_eq, hs', ht']
  -- `G.obj` is `P` by definition.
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
  refine ⟨⟨G, (isConstantRank_iff _ _).mpr fun x ↦ ?_⟩, s, t, h⟩
  have key {W : X.Opens} {M : FixedRank X n} (r : (FiniteLocallyFreeSheaf.pullback (ι W)).obj G ≅
      (FiniteLocallyFreeSheaf.pullback (ι W)).obj M.obj) (hx : x ∈ W) : G.rank x = n :=
    (rank_pullback_apply (ι W) G ⟨x, hx⟩).symm.trans <|
      (DFunLike.congr_fun (rank_eq_of_iso ((ObjectProperty.ι _).mapIso r)) _).trans <|
        (rank_pullback_apply (ι W) M.obj ⟨x, hx⟩).trans (M.rank_apply x)
  obtain hx | hx : x ∈ V ∨ x ∈ V' := by
    simpa only [← TopologicalSpace.Opens.mem_sup, hV] using TopologicalSpace.Opens.mem_top x
  exacts [key s hx, key t hx]

end FiniteLocallyFreeSheaf
end TauCeti.AlgebraicGeometry
