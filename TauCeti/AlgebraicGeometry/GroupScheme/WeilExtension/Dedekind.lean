/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.WeilExtension.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Birational.RationalMap.Normal
import TauCeti.AlgebraicGeometry.Fibers.Density
import TauCeti.AlgebraicGeometry.Fibers.GenericExtension
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Normal
import TauCeti.AlgebraicGeometry.Scheme.Normal.ConnectedComponent
import TauCeti.Topology.KrullDimension.Basic

/-!
# Extension of morphisms into proper group schemes over a Dedekind base

Let `S` be a connected Dedekind scheme, expressed as an integral, locally Noetherian and normal
scheme of dimension at most one, with generic point `η`. For a smooth `S`-scheme `X` and a proper
group scheme `G` over `S`, for instance an abelian scheme, every `S`-morphism from the generic fibre
`X_η` to `G` extends uniquely to an `S`-morphism `X ⟶ G`. The source need not be proper, separated,
quasi-compact or connected.

On a connected component of `X`, which is integral, the morphism on `X_η` gives a rational map to
`G`. It is defined at the points of codimension at most one by the valuative criterion. These
include the generic points of all fibres, because `S` has dimension at most one, so Weil's theorem
(`AlgebraicGeometry.Scheme.PartialMap.existsUnique_hom_of_grpObj`) applies.

## Main results

* `TauCeti.AlgebraicGeometry.existsUnique_hom_of_isProper_of_grpObj`: the extension theorem.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Proposition 8, and §4.4, Theorem 1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}} {G : Over S}

variable [IsIntegral S] [IsLocallyNoetherian S] [IsNormalScheme S]

/-- The integral case of `existsUnique_hom_of_isProper_of_grpObj`. -/
private theorem exists_hom_of_isIntegral [GrpObj G] [IsProper G.hom] [IsIntegral X]
    (hdim : topologicalKrullDim S ≤ 1) (sX : X ⟶ S) [Smooth sX]
    (v : pullback sX (S.fromSpecStalk (genericPoint S)) ⟶ G.left)
    (hv : v ≫ G.hom = pullback.fst _ _ ≫ sX) :
    ∃ g : X ⟶ G.left, g ≫ G.hom = sX ∧ pullback.fst _ _ ≫ g = v := by
  have : IsNormalScheme X := .of_smooth sX
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  -- The point of the generic fibre given by the generic point of `X`.
  have : IsDominant sX := sX.isDominant_of_isOpenMap sX.isOpenMap
  have hη : sX (genericPoint X) = genericPoint S := sX.genericPoint_eq_of_isDominant
  let i : Spec X.functionField ⟶ pullback sX (S.fromSpecStalk (genericPoint S)) :=
    pullback.lift (X.fromSpecStalk _)
      (Spec.map (sX.stalkMap _) ≫ Spec.map (S.presheaf.stalkSpecializes (specializes_of_eq hη)))
      (by simp)
  have hi : i ≫ pullback.fst _ _ = X.fromSpecStalk _ := pullback.lift_fst _ _ _
  have : IsDominant i := ⟨fun z ↦ by
    have hz : i (IsLocalRing.closedPoint _) ⤳ z := by
      rw [← (pullback.fst sX (S.fromSpecStalk _)).isEmbedding.isInducing.specializes_iff,
        show pullback.fst sX (S.fromSpecStalk _) (i (IsLocalRing.closedPoint _)) =
          genericPoint X from (Scheme.Hom.comp_apply _ _ _).symm.trans <|
            hi ▸ Scheme.fromSpecStalk_closedPoint]
      exact genericPoint_specializes _
    exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
      (specializes_iff_mem_closure.mp hz)⟩
  have hiv : (i ≫ v) ≫ G.hom = X.fromSpecStalk _ ≫ sX := by
    rw [Category.assoc, hv, reassoc_of% hi]
  let f : X ⤏ G.left := .ofFunctionField sX G.hom (i ≫ v) hiv
  have : f.IsOver sX G.hom :=
    (RationalMap.equivFunctionFieldOver sX G.hom ⟨i ≫ v, hiv⟩).property
  have hf (x : X) (hx : Order.coheight x ≤ 1) : x ∈ (f.toPartialMapOver sX G.hom).domain := by
    rw [RationalMap.toPartialMapOver_domain]
    by_contra hxf
    exact absurd ((f.two_le_coheight_of_notMem_domainOver hxf).trans hx) (by decide)
  have hS (s : S) : Order.coheight s ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim s).trans hdim
  let w := f.toPartialMapOver sX G.hom
  obtain ⟨g, ⟨hg, hgw⟩, -⟩ := w.existsUnique_hom_of_grpObj sX
    (fun s ↦ sX.dense_fiberι_preimage_of_coheight_le (Flat.generalizingMap sX) (hS s) hf) hf
  have hgi : X.fromSpecStalk _ ≫ g = i ≫ v := by
    rw [← RationalMap.fromFunctionField_ofFunctionField sX G.hom (i ≫ v) hiv,
      ← f.fromFunctionField_toPartialMapOver sX G.hom, PartialMap.fromFunctionField,
      PartialMap.fromSpecStalkOfMem, ← hgw, Opens.fromSpecStalkOfMem_ι_assoc]
  have : IsNormalScheme (pullback sX (S.fromSpecStalk (genericPoint S))) :=
    have : IsNormalScheme (Spec S.functionField) := inferInstance
    .of_smooth (pullback.snd sX (S.fromSpecStalk (genericPoint S)))
  refine ⟨g, hg, ext_of_isDominant_of_isSeparated G.hom ?_ i ?_⟩
  · rw [Category.assoc, hg, hv]
  · rw [← hgi, ← hi, Category.assoc]

/-- **Extension of morphisms into proper group schemes over a Dedekind base.** Let
`S` be an integral, locally Noetherian and normal scheme of dimension at most one, `X` a smooth
`S`-scheme and `G` a proper group scheme over `S`. Every `S`-morphism from the generic fibre of `X`
to `G` extends uniquely to an `S`-morphism `X ⟶ G`. -/
theorem existsUnique_hom_of_isProper_of_grpObj [GrpObj G] [IsProper G.hom]
    (hdim : topologicalKrullDim S ≤ 1) (sX : X ⟶ S) [Smooth sX]
    (v : pullback sX (S.fromSpecStalk (genericPoint S)) ⟶ G.left)
    (hv : v ≫ G.hom = pullback.fst _ _ ≫ sX) :
    ∃! g : X ⟶ G.left, g ≫ G.hom = sX ∧ pullback.fst _ _ ≫ g = v := by
  have : IsNormalScheme X := .of_smooth sX
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  -- The connected components of `X` are integral opens.
  obtain ⟨g, hg, hgv⟩ := exists_pullback_fst_comp_eq_of_forall_exists_opens sX G.hom v fun x ↦ by
    let V := X.connectedComponentOpen x
    let t : pullback (V.ι ≫ sX) (S.fromSpecStalk (genericPoint S)) ⟶
        pullback sX (S.fromSpecStalk (genericPoint S)) :=
      pullback.lift (pullback.fst _ _ ≫ V.ι) (pullback.snd _ _) (by simp [pullback.condition])
    have ht : t ≫ pullback.fst _ _ = pullback.fst _ _ ≫ V.ι := pullback.lift_fst _ _ _
    obtain ⟨g, hg, hgv⟩ := exists_hom_of_isIntegral hdim (V.ι ≫ sX) (t ≫ v) (by
      rw [Category.assoc, hv, reassoc_of% ht])
    refine ⟨V, g, by simp [← SetLike.mem_coe, V, mem_connectedComponent], hg, fun b c hbc ↦ ?_⟩
    let c' := pullback.lift (f := V.ι ≫ sX) (g := S.fromSpecStalk (genericPoint S)) b
      (c ≫ pullback.snd _ _) (by rw [← reassoc_of% hbc, pullback.condition, Category.assoc])
    have hc' : c' ≫ t = c := by ext <;> simp [t, c', hbc]
    rw [← hc', Category.assoc, ← hgv, pullback.lift_fst_assoc]
  exact ⟨g, ⟨hg, hgv⟩, fun h ⟨hh, hhv⟩ ↦
    ext_of_pullback_fst_comp_eq sX G.hom hh hg (hhv.trans hgv.symm)⟩

end TauCeti.AlgebraicGeometry
