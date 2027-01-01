/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.PointedChart.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion

/-!
# Affinoid neighbourhoods of the completed residue field

A point `x` of `Spa(B, B⁺)` gives a morphism from `(B, B⁺)` to the completed residue pair at `x`,
and every point of the spectrum of this pair specializes to its closed point, which lies over `x`.
So affinoid neighbourhoods of this morphism (`TauCeti.AdicSpace.PointedChart`) are arbitrarily small
neighbourhoods of `x`. This file states this for open subspaces of `Spa(B, B⁺)`.

## Main results

* `TauCeti.AdicSpace.PointedChart.exists_lift_of_isOpenImmersion`: small affinoid neighbourhoods in
  an open subspace of an affinoid.
-/

public section

open CategoryTheory TopologicalSpace Topology

namespace TauCeti.AdicSpace.PointedChart

open Huber PreAdicSpace ValuationSpectrum

universe u

/-- **Small affinoid neighbourhoods in an open subspace of an affinoid.** Let `n` be an open
immersion from `N` into `Spa(B, B⁺)`, and let `q` be a point of `N` with image `x`, whose completed
residue field is a Huber ring, as at every analytic point. Every neighbourhood of `q` contains the
image of an affinoid neighbourhood of the point of `Spa(B, B⁺)` valued in the completed residue
field at `x`. -/
theorem exists_lift_of_isOpenImmersion {B : Type u} [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B] {T : Pair B}
    {hT : IsSheafyForEveryPresentation T.plus} (x : spa T.plus)
    [IsHuberRing (residueFieldValuation x.val).Completion] {N : AdicSpace.{u}} (n : N ⟶ ofPair T hT)
    [hn : PreAdicSpace.IsOpenImmersion n.hom] {q : N.obj}
    (hq : n.hom.base q = (ofPairHomeomorph T hT).symm x) {O : Opens N.obj} (hqO : q ∈ O) :
    ∃ (c : PointedChart hT (residueFieldCompletionHom T x)) (t : ofPair c.pair c.isSheafy ⟶ N),
      t ≫ n = comapOfPair hT c.isSheafy c.hom ∧ Set.range t.hom.base ⊆ O ∧
        q ∈ Set.range t.hom.base := by
  have hx : (ofPairHomeomorph T hT).symm ((residueFieldCompletionHom T x).spaComap
      (residueFieldCompletionPoint x.val)) = n.hom.base q := by
    rw [residueFieldCompletionHom_spaComap_point, hq]
  obtain ⟨c, hc⟩ := exists_range_subset hT (residueFieldCompletionHom T x)
    (specializes_residueFieldCompletionPoint x.val)
    (O := ⟨n.hom.base '' O, hn.base_open.isOpenMap _ O.isOpen⟩) (hx ▸ ⟨q, hqO, rfl⟩)
  let t := liftOfIsOpenImmersion n (comapOfPair hT c.isSheafy c.hom)
    (hc.trans (Set.image_subset_range _ _))
  have ht : t ≫ n = comapOfPair hT c.isSheafy c.hom := liftOfIsOpenImmersion_fac _ _ _
  refine ⟨c, t, ht, ?_, (ofPairHomeomorph _ c.isSheafy).symm
    (c.point.spaComap (residueFieldCompletionPoint x.val)), hn.base_open.injective ?_⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨q', hq', h⟩ := hc ⟨s, rfl⟩
    rw [← ht, comp_hom_base_apply] at h
    exact hn.base_open.injective h ▸ hq'
  · rw [← comp_hom_base_apply, ht, comapOfPair_base_ofPairHomeomorph_symm, ← hx]
    congr 1
    exact (congrFun (Pair.Hom.spaComap_comp c.point c.hom) _).symm.trans
      (congrArg (fun e : T.Hom (residueFieldCompletionPair x.val) ↦
        e.spaComap (residueFieldCompletionPoint x.val)) c.point_comp_hom)

end TauCeti.AdicSpace.PointedChart
