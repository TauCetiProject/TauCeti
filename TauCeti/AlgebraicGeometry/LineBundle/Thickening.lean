/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Thickening.Iso
public import TauCeti.AlgebraicGeometry.LineBundle.GluingPair
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Sites.Zariski.Pair

/-!
# Lifting line bundles on a scheme covered by two affine opens

The theorem `LineBundleClass.pullback_surjective_of_two_affine_opens` lifts line-bundle
classes through a first-order thickening covered by two affine opens with affine intersection.
The general cube version `InvertibleSheaf.exists_lift_of_pair` lifts a line bundle given
compatible covers and nilpotent closed immersions on the two charts and their overlap.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

private lemma exists_affine_lift {X S : Scheme.{u}} (i : X ⟶ S) [IsAffine S]
    [IsClosedImmersion i] (hnil : IsNilpotent i.ker) (L : InvertibleSheaf X) :
    ∃ N : InvertibleSheaf S, Nonempty ((Scheme.Modules.pullback i).obj N.obj ≅ L.obj) := by
  obtain ⟨c, hc⟩ := (LineBundleClass.pullback_bijective_of_isNilpotent_ker i hnil).2
    (LineBundleClass.mk L)
  obtain ⟨N, rfl⟩ := LineBundleClass.mk_surjective c
  exact ⟨N, (LineBundleClass.pullback_mk_eq_mk_iff i N L).mp hc⟩

section

variable {S X U V W U' V' W' : Scheme.{u}}
  {i : X ⟶ S} {f : U ⟶ S} {g : V ⟶ S} {a : W ⟶ U} {b : W ⟶ V}
  {f' : U' ⟶ X} {g' : V' ⟶ X} {a' : W' ⟶ U'} {b' : W' ⟶ V'}
  {p : U' ⟶ U} {q : V' ⟶ V} {r : W' ⟶ W}

/-- A line bundle lifts through a nilpotent thickening given compatible two-member covers
with affine charts and affine intersection upstairs. -/
theorem exists_lift_of_pair [IsOpenImmersion f] [IsOpenImmersion g]
    [IsOpenImmersion f'] [IsOpenImmersion g'] [IsAffine U] [IsAffine V] [IsAffine W]
    [IsClosedImmersion p] [IsClosedImmersion q] [IsClosedImmersion r]
    (hp : IsNilpotent p.ker) (hq : IsNilpotent q.ker) (hr : IsNilpotent r.ker)
    (h : IsPullback a b f g) (h' : IsPullback a' b' f' g')
    (hf : Sieve.ofTwoArrows f g ∈ Scheme.zariskiTopology S)
    (hf' : Sieve.ofTwoArrows f' g' ∈ Scheme.zariskiTopology X)
    (hU : CommSq p f' f i) (hV : CommSq q g' g i)
    (hA : CommSq r a' a p) (hB : CommSq r b' b q) (L : InvertibleSheaf X) :
    ∃ P : InvertibleSheaf S, Nonempty ((Scheme.Modules.pullback i).obj P.obj ≅ L.obj) := by
  -- Lift the two charts and express the overlap transition in those lifted coordinates.
  obtain ⟨N, ⟨eN⟩⟩ := exists_affine_lift p hp ((InvertibleSheaf.pullback f').obj L)
  obtain ⟨M, ⟨eM⟩⟩ := exists_affine_lift q hq ((InvertibleSheaf.pullback g').obj L)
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
  let Q : InvertibleSheaf X := ⟨(Scheme.Modules.pullback i).obj P.obj,
    SheafOfModules.isInvertible_pullback i P.obj⟩
  let s' := A.symm ≪≫ (Scheme.Modules.pullback p).mapIso s ≪≫ sN
  let t' := B.symm ≪≫ (Scheme.Modules.pullback q).mapIso tP ≪≫ sM
  refine nonempty_iso_of_pair h' hf' Q L s' t' ?_
  -- Pull back the gluing equation. The cube and naturality of its face comparisons
  -- move it to the overlap of the original two charts.
  have hR := congrArg ((Scheme.Modules.pullback r).map) hs
  have he_hom : (Scheme.Modules.pullback r).map e'.hom = v.hom := congrArg Iso.hom he'
  rw [Functor.map_comp, Functor.map_comp, he_hom] at hR
  have hCube := pullbackCompIsoOfCommSq_cube_comm h.toCommSq h'.toCommSq hU hV hA hB P.obj
  have natA := (pullbackCompIsoOfCommSq hA).inv.naturality s.hom
  have natB := (pullbackCompIsoOfCommSq hB).hom.naturality tP.hom
  simp only [Functor.comp_map] at natA natB
  simp only [s', t', Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc, A, B, Iso.app_inv]
  rw [reassoc_of% hCube, ← reassoc_of% natB, ← reassoc_of% hR, ← reassoc_of% natA]
  simp [v, l, m, t, Category.assoc]

end

/-- A first-order thickening covered by two affine opens with affine intersection admits a
lift of every line-bundle class on its closed subscheme. -/
theorem _root_.TauCeti.AlgebraicGeometry.LineBundleClass.pullback_surjective_of_two_affine_opens
    {X S : Scheme.{u}} (i : X ⟶ S) [IsFirstOrderThickening i] {U V : S.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : IsAffineOpen (U ⊓ V))
    (hcover : U ⊔ V = ⊤) : Function.Surjective (LineBundleClass.pullback i) := by
  intro c
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  let : IsAffine (U ⊓ V : S.Opens).toScheme := hUV
  have hcover' : (i ⁻¹ᵁ U) ⊔ (i ⁻¹ᵁ V) = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, hcover, Scheme.Hom.preimage_top]
  obtain ⟨P, ⟨e⟩⟩ := exists_lift_of_pair
    (IsFirstOrderThickening.isNilpotent_ker (i ∣_ U))
    (IsFirstOrderThickening.isNilpotent_ker (i ∣_ V))
    (IsFirstOrderThickening.isNilpotent_ker (i ∣_ (U ⊓ V)))
    (isPullback_opens_inf U V)
    (by exact isPullback_opens_inf (i ⁻¹ᵁ U) (i ⁻¹ᵁ V))
    (Scheme.ofTwoArrows_mem_zariskiTopology hcover)
    (Scheme.ofTwoArrows_mem_zariskiTopology hcover')
    (isPullback_morphismRestrict i U).toCommSq (isPullback_morphismRestrict i V).toCommSq
    ⟨morphismRestrict_homOfLE i (U ⊓ V) U inf_le_left⟩
    ⟨morphismRestrict_homOfLE i (U ⊓ V) V inf_le_right⟩ L
  exact ⟨LineBundleClass.mk P, (LineBundleClass.pullback_mk_eq_mk_iff i P L).mpr ⟨e⟩⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
