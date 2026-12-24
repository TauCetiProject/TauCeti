/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Thickening.Iso
public import TauCeti.AlgebraicGeometry.LineBundle.Gluing.Pair
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
import TauCeti.AlgebraicGeometry.Sites.Zariski.Pair

/-!
# Lifting line bundles on a scheme covered by two affine opens

The theorem `LineBundleClass.pullback_surjective_of_two_affine_opens` lifts line-bundle
classes through a nilpotent thickening covered by two affine opens with affine intersection.
The general cube version `InvertibleSheaf.exists_lift_of_pair` lifts a line bundle given
compatible covers and nilpotent closed immersions on the two charts and their overlap.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

section

variable {S X U V W U' V' W' : Scheme.{u}}
  {i : X ⟶ S} {f : U ⟶ S} {g : V ⟶ S} {a : W ⟶ U} {b : W ⟶ V}
  {f' : U' ⟶ X} {g' : V' ⟶ X} {a' : W' ⟶ U'} {b' : W' ⟶ V'}
  {p : U' ⟶ U} {q : V' ⟶ V} {r : W' ⟶ W}

/-- A line bundle lifts through a nilpotent thickening given compatible two-member covers
with affine charts and affine intersection upstairs. -/
theorem exists_lift_of_pair [Mono f] [Mono g] [Mono f'] [Mono g']
    [IsAffine U] [IsAffine V] [IsAffine W]
    [IsClosedImmersion p] [IsClosedImmersion q] [IsClosedImmersion r]
    (hp : IsNilpotent p.ker) (hq : IsNilpotent q.ker) (hr : IsNilpotent r.ker)
    (h : IsPullback a b f g) (h' : IsPullback a' b' f' g')
    (hf : Sieve.ofTwoArrows f g ∈ Scheme.fpqcTopology S)
    (hf' : Sieve.ofTwoArrows f' g' ∈ Scheme.fpqcTopology X)
    (hU : CommSq p f' f i) (hV : CommSq q g' g i)
    (hA : CommSq r a' a p) (L : InvertibleSheaf X) :
    ∃ P : InvertibleSheaf S, Nonempty ((Scheme.Modules.pullback i).obj P.obj ≅ L.obj) := by
  have hB : CommSq r b' b q := ⟨(cancel_mono g).mp (by
    rw [Category.assoc, ← h.w, ← Category.assoc, hA.w, Category.assoc, hU.w,
      ← Category.assoc, h'.w, Category.assoc, ← hV.w, ← Category.assoc])⟩
  -- Lift the two charts and express the overlap transition in those lifted coordinates.
  obtain ⟨N, ⟨eN⟩⟩ := exists_lift_of_isNilpotent_ker p hp ((InvertibleSheaf.pullback f').obj L)
  obtain ⟨M, ⟨eM⟩⟩ := exists_lift_of_isNilpotent_ker q hq ((InvertibleSheaf.pullback g').obj L)
  let sN := eN ≪≫ eqToIso (pullback_obj_obj f' L)
  let sM := eM ≪≫ eqToIso (pullback_obj_obj g' L)
  let l := (pullbackCompIsoOfCommSq hA).app N.obj
  let m := (pullbackCompIsoOfCommSq hB).app M.obj
  let t := (pullbackCompIsoOfCommSq h'.toCommSq).app L.obj
  let v := l ≪≫ (Scheme.Modules.pullback a').mapIso sN ≪≫
      t ≪≫ ((Scheme.Modules.pullback b').mapIso sM).symm ≪≫ m.symm
  -- Lift the transition across the nilpotent overlap and glue the resulting bundles.
  obtain ⟨e, he⟩ := pullback_mapIso_surjective_of_isNilpotent_ker r hr
    ((InvertibleSheaf.pullback a).obj N)
    ((InvertibleSheaf.pullback b).obj M)
    ((Scheme.Modules.pullback r).mapIso (eqToIso (pullback_obj_obj a N)) ≪≫ v ≪≫
      (Scheme.Modules.pullback r).mapIso (eqToIso (pullback_obj_obj b M)).symm)
  let e' := (eqToIso (pullback_obj_obj a N)).symm ≪≫ e ≪≫ eqToIso (pullback_obj_obj b M)
  have he' : (Scheme.Modules.pullback r).mapIso e' = v := by
    apply Iso.ext
    simp [e', Functor.mapIso_trans, Functor.mapIso_symm, he]
  obtain ⟨P, s, tP, hs⟩ := exists_glue_of_pair h hf N M e'
  let A := (pullbackCompIsoOfCommSq hU).app P.obj
  let B := (pullbackCompIsoOfCommSq hV).app P.obj
  refine ⟨P, ?_⟩
  let s' := A.symm ≪≫ (Scheme.Modules.pullback p).mapIso s ≪≫ sN
  let t' := B.symm ≪≫ (Scheme.Modules.pullback q).mapIso tP ≪≫ sM
  refine (Descent.nonempty_iso_of_pair h' hf' ⟨(Scheme.Modules.pullback i).obj P.obj, inferInstance⟩
    ⟨L.obj, inferInstance⟩ s' t' ?_).map
    (ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf)).mapIso
  -- Pull back the gluing equation. The cube and naturality of its face comparisons
  -- move it to the overlap of the original two charts.
  have hR := congrArg ((Scheme.Modules.pullback r).map) hs
  have he_hom : (Scheme.Modules.pullback r).map e'.hom = v.hom := congrArg Iso.hom he'
  rw [Functor.map_comp, Functor.map_comp, he_hom] at hR
  have natA := (pullbackCompIsoOfCommSq hA).inv.naturality s.hom
  have natB := (pullbackCompIsoOfCommSq hB).hom.naturality tP.hom
  simp only [Functor.comp_map] at natA natB
  simp only [s', t', Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc, A, B, Iso.app_inv]
  rw [pullbackCompIsoOfCommSq_cube_comm_assoc h.toCommSq h'.toCommSq hU hV hA hB P.obj,
    ← reassoc_of% natB, ← reassoc_of% hR, ← reassoc_of% natA]
  simp [v, l, m, t, Category.assoc]

end

/-- A nilpotent thickening covered by two affine opens with affine intersection admits a
lift of every line-bundle class on its closed subscheme. -/
theorem _root_.TauCeti.AlgebraicGeometry.LineBundleClass.pullback_surjective_of_two_affine_opens
    {X S : Scheme.{u}} (i : X ⟶ S) [IsClosedImmersion i] (hnil : IsNilpotent i.ker)
    {U V : S.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : IsAffineOpen (U ⊓ V))
    (hcover : U ⊔ V = ⊤) : Function.Surjective (LineBundleClass.pullback i) := by
  intro c
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  let : IsAffine (U ⊓ V : S.Opens).toScheme := hUV
  have hcover' := i.preimage_sup_eq_top hcover
  have hnilRestrict (W : S.Opens) : IsNilpotent (i ∣_ W).ker :=
    Scheme.IdealSheafData.isNilpotent_ker_of_isPullback i (isPullback_morphismRestrict i W) hnil
  let a' : (i ⁻¹ᵁ (U ⊓ V)).toScheme ⟶ (i ⁻¹ᵁ U).toScheme :=
    X.homOfLE (i.preimage_mono inf_le_left)
  let b' : (i ⁻¹ᵁ (U ⊓ V)).toScheme ⟶ (i ⁻¹ᵁ V).toScheme :=
    X.homOfLE (i.preimage_mono inf_le_right)
  have hOverlap : IsPullback a' b' (i ⁻¹ᵁ U).ι (i ⁻¹ᵁ V).ι := by
    let e := X.isoOfEq (i.preimage_inf (U := U) (V := V))
    refine (isPullback_opens_inf (i ⁻¹ᵁ U) (i ⁻¹ᵁ V)).of_iso' e
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · apply (cancel_mono (i ⁻¹ᵁ U).ι).1
      simp only [a', e, Iso.refl_hom, Category.comp_id, Category.assoc, Scheme.homOfLE_ι,
        Scheme.isoOfEq_hom_ι]
    · apply (cancel_mono (i ⁻¹ᵁ V).ι).1
      simp only [b', e, Iso.refl_hom, Category.comp_id, Category.assoc, Scheme.homOfLE_ι,
        Scheme.isoOfEq_hom_ι]
  obtain ⟨P, ⟨e⟩⟩ := exists_lift_of_pair
    (hnilRestrict U) (hnilRestrict V) (hnilRestrict (U ⊓ V))
    (isPullback_opens_inf U V)
    hOverlap
    (Scheme.zariskiTopology_le_fpqcTopology S (Scheme.ofTwoArrows_mem_zariskiTopology hcover))
    (Scheme.zariskiTopology_le_fpqcTopology X (Scheme.ofTwoArrows_mem_zariskiTopology hcover'))
    (isPullback_morphismRestrict i U).toCommSq (isPullback_morphismRestrict i V).toCommSq
    ⟨morphismRestrict_homOfLE i (U ⊓ V) U inf_le_left⟩
    L
  refine ⟨LineBundleClass.mk P, ?_⟩
  simp only [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff,
    InvertibleSheaf.pullback_obj_obj]
  exact ⟨e⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
