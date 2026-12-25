/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu, The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Sites.Zariski.Pair
import TauCeti.AlgebraicGeometry.VectorBundle.Thickening.Affine
import TauCeti.CategoryTheory.Sites.Descent.Pair

/-!
# Lifting vector bundles on a scheme covered by two affine opens

Let `i : X ⟶ S` be a closed immersion with nilpotent ideal sheaf, and suppose that `S` is covered
by two affine opens with affine intersection. Then every vector bundle on `X` lifts to `S`: it
lifts over each chart, the transition isomorphism lifts over the affine intersection, and two
charts impose no cocycle condition on the lifted transition. In general the obstruction to lifting
a bundle `E` along a square-zero ideal `I` lies in `H²(X, 𝓗om(E, E) ⊗ I)`, which vanishes for such
a scheme.

## Main results

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_lift_of_pair`: the lifting theorem for
  compatible two-member covers, given nilpotent closed immersions on the charts and the overlap.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_lift_of_two_affine_opens`: the lifting
  theorem for a cover of `S` by two affine opens.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.exists_lift_of_two_affine_opens`: the
  same for bundles of constant rank `r`; the lift again has rank `r`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {S X U V W U' V' W' : Scheme.{u}}
  {i : X ⟶ S} {f : U ⟶ S} {g : V ⟶ S} {a : W ⟶ U} {b : W ⟶ V}
  {f' : U' ⟶ X} {g' : V' ⟶ X} {a' : W' ⟶ U'} {b' : W' ⟶ V'}
  {p : U' ⟶ U} {q : V' ⟶ V} {r : W' ⟶ W}

/-- A finite locally free sheaf lifts through a nilpotent thickening given compatible two-member
covers with affine charts and affine intersection upstairs. -/
theorem exists_lift_of_pair [Mono f] [Mono g] [Mono f'] [Mono g']
    [IsAffine U] [IsAffine V] [IsAffine W]
    [IsClosedImmersion p] [IsClosedImmersion q] [IsClosedImmersion r]
    (hp : IsNilpotent p.ker) (hq : IsNilpotent q.ker) (hr : IsNilpotent r.ker)
    (h : IsPullback a b f g) (h' : IsPullback a' b' f' g')
    (hf : Sieve.ofTwoArrows f g ∈ Scheme.fpqcTopology S)
    (hf' : Sieve.ofTwoArrows f' g' ∈ Scheme.fpqcTopology X)
    (hU : CommSq p f' f i) (hV : CommSq q g' g i)
    (hA : CommSq r a' a p) (E : FiniteLocallyFreeSheaf X) :
    ∃ F : FiniteLocallyFreeSheaf S,
      Nonempty ((Scheme.Modules.pullback i).obj F.obj ≅ E.obj) := by
  have hB : CommSq r b' b q := by
    constructor
    apply (cancel_mono g).mp
    simp only [Category.assoc]
    rw [← h.w, reassoc_of% hA.w, hU.w, reassoc_of% h'.w, hV.w]
  obtain ⟨N, ⟨eN⟩⟩ := exists_lift_of_isNilpotent_ker p hp
    ⟨_, isFiniteLocallyFree_pullback f' E.property⟩
  obtain ⟨M, ⟨eM⟩⟩ := exists_lift_of_isNilpotent_ker q hq
    ⟨_, isFiniteLocallyFree_pullback g' E.property⟩
  let v := (Scheme.Modules.pullbackCompIsoOfCommSq hA).app N.obj ≪≫
    (Scheme.Modules.pullback a').mapIso eN ≪≫
      (Scheme.Modules.pullbackCompIsoOfCommSq h'.toCommSq).app E.obj ≪≫
        ((Scheme.Modules.pullback b').mapIso eM).symm ≪≫
          ((Scheme.Modules.pullbackCompIsoOfCommSq hB).app M.obj).symm
  -- Lift the transition across the nilpotent overlap and glue the resulting bundles.
  obtain ⟨e, he⟩ := pullback_mapIso_surjective_of_isNilpotent_ker r hr
    (isFiniteLocallyFree_pullback a N.property) (isFiniteLocallyFree_pullback b M.property) v
  have hN := N.obj.isQuasicoherent_of_isFiniteLocallyFree N.property
  have hM := M.obj.isQuasicoherent_of_isFiniteLocallyFree M.property
  have hE := E.obj.isQuasicoherent_of_isFiniteLocallyFree E.property
  obtain ⟨⟨(P : S.Modules), hP⟩, s, t, hs⟩ :=
    Descent.exists_glue_of_pair h hf ⟨N.obj, hN⟩ ⟨M.obj, hM⟩ e
  have : P.IsQuasicoherent := hP
  dsimp only at s t hs
  refine ⟨⟨P, (isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology
    (pairArrows f g) hf P).mpr fun
      | .left => (isFiniteLocallyFree U).prop_of_iso s.symm N.property
      | .right => (isFiniteLocallyFree V).prop_of_iso t.symm M.property⟩, ?_⟩
  let s' := ((Scheme.Modules.pullbackCompIsoOfCommSq hU).app P).symm ≪≫
    (Scheme.Modules.pullback p).mapIso s ≪≫ eN
  let t' := ((Scheme.Modules.pullbackCompIsoOfCommSq hV).app P).symm ≪≫
    (Scheme.Modules.pullback q).mapIso t ≪≫ eM
  refine (Descent.nonempty_iso_of_pair h' hf'
    ⟨_, Scheme.Modules.isQuasicoherent_pullback i P⟩ ⟨E.obj, hE⟩ s' t' ?_).map
      (ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf)).mapIso
  -- Pull back the gluing equation. The cube and naturality of its face comparisons
  -- move it to the overlap of the original two charts.
  have hR := congrArg ((Scheme.Modules.pullback r).map) hs
  have he_hom : (Scheme.Modules.pullback r).map e.hom = v.hom := congrArg Iso.hom he
  rw [Functor.map_comp, Functor.map_comp, he_hom] at hR
  have natA := (Scheme.Modules.pullbackCompIsoOfCommSq hA).inv.naturality s.hom
  have natB := (Scheme.Modules.pullbackCompIsoOfCommSq hB).hom.naturality t.hom
  simp only [Functor.comp_map] at natA natB
  simp only [s', t', Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc, Iso.app_inv]
  rw [pullbackCompIsoOfCommSq_cube_comm_assoc h.toCommSq h'.toCommSq hU hV hA hB P,
    ← reassoc_of% natB, ← reassoc_of% hR, ← reassoc_of% natA]
  simp [v, Category.assoc]

/-- **Vector bundles lift through a nilpotent thickening covered by two affine opens.** Let
`i : X ⟶ S` be a closed immersion with nilpotent ideal sheaf, and let `S` be the union of two
affine opens with affine intersection. Then every finite locally free sheaf on `X` is the
restriction of one on `S`. -/
theorem exists_lift_of_two_affine_opens (i : X ⟶ S) [IsClosedImmersion i]
    (hnil : IsNilpotent i.ker) {U V : S.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : IsAffineOpen (U ⊓ V))
    (hcover : U ⊔ V = ⊤) (E : FiniteLocallyFreeSheaf X) :
    ∃ F : FiniteLocallyFreeSheaf S,
      Nonempty ((Scheme.Modules.pullback i).obj F.obj ≅ E.obj) := by
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  let : IsAffine (U ⊓ V : S.Opens).toScheme := hUV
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
  exact exists_lift_of_pair (hnilRestrict U) (hnilRestrict V) (hnilRestrict (U ⊓ V))
    (isPullback_opens_inf U V) hOverlap
    (Scheme.zariskiTopology_le_fpqcTopology S (Scheme.ofTwoArrows_mem_zariskiTopology hcover))
    (Scheme.zariskiTopology_le_fpqcTopology X
      (Scheme.ofTwoArrows_mem_zariskiTopology (i.preimage_sup_eq_top hcover)))
    (isPullback_morphismRestrict i U).toCommSq (isPullback_morphismRestrict i V).toCommSq
    ⟨morphismRestrict_homOfLE i (U ⊓ V) U inf_le_left⟩ E

/-- **Lifting bundles of constant rank.** In the situation of
`FiniteLocallyFreeSheaf.exists_lift_of_two_affine_opens`, a bundle of constant rank `r` on `X` lifts
to a bundle of constant rank `r` on `S`, since `i` is surjective on points. -/
theorem FixedRank.exists_lift_of_two_affine_opens (i : X ⟶ S) [IsClosedImmersion i]
    (hnil : IsNilpotent i.ker) {U V : S.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : IsAffineOpen (U ⊓ V))
    (hcover : U ⊔ V = ⊤) {r : ℕ} (E : FixedRank X r) :
    ∃ F : FixedRank S r, Nonempty ((FixedRank.pullback i).obj F ≅ E) := by
  obtain ⟨F, ⟨e⟩⟩ := FiniteLocallyFreeSheaf.exists_lift_of_two_affine_opens i hnil hU hV hUV
    hcover E.obj
  have := isThickening_of_isNilpotent_ker i hnil
  let e' : (FiniteLocallyFreeSheaf.pullback i).obj F ≅ E.obj :=
    ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i F) ≪≫ e)
  refine ⟨⟨F, (isConstantRank_iff _ _).mpr fun s ↦ ?_⟩,
    ⟨ObjectProperty.isoMk _ (eqToIso (FixedRank.pullback_obj_obj i _) ≪≫ e')⟩⟩
  obtain ⟨x, rfl⟩ := i.surjective s
  rw [← rank_pullback_apply, rank_eq_of_iso ((ObjectProperty.ι _).mapIso e'), E.rank_apply]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
