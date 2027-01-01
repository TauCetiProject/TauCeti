/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.RingTheory.RegularLocalRing.MiracleFlatness
import TauCeti.AlgebraicGeometry.Scheme.Normal.ConnectedComponent
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.RingTheory.CohenMacaulay.Normal
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Basic
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.Sets.OpenCover

/-!
# Flatness of quasi-finite morphisms from normal surfaces

A quasi-finite morphism is flat at a point if the target local ring is regular, the source
local ring is Cohen–Macaulay, and the two local rings have the same dimension. This is miracle
flatness with zero-dimensional closed fibre; it does not require the morphism to be finite.

In dimension at most two, a Noetherian normal local domain is Cohen–Macaulay. Thus a dominant,
locally quasi-finite morphism of integral schemes, locally of finite type, from a normal scheme
to a regular locally Noetherian scheme whose local rings have dimension at most two is flat.
For schemes which need not be integral, dominance is replaced by flatness on a dense open
subscheme, or after restriction along any dominant morphism to the source.
The pointwise version assumes only normality at the chosen source point and equality of the
local dimensions. A locally quasi-finite morphism from a normal integral scheme to an integral
regular scheme of dimension at most two is dominant as soon as the source has dimension at least
that of the target. For a morphism locally of finite type this gives flatness. This applies to
finite morphisms from normal surfaces to the projective plane. These results supply flatness
before applying ramification criteria for étaleness and before computing degrees of finite
morphisms by intersection numbers.

## References

* The Stacks Project, Lemma 10.128.1 (00R4), miracle flatness.
* The Stacks Project, Lemma 58.21.3 (0BMA), the flatness step in dimension two.

The closed-fibre identification `Ideal.Fiber.algEquivQuotientMap` follows the one in Mathlib's
private `Algebra.QuasiFinite.finite_of_isArtinianRing_of_isLocalRing`.
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A quasi-finite morphism is flat at a point with Cohen–Macaulay source local ring and regular
target local ring of the same dimension. No finiteness assumption on the morphism is needed. -/
theorem flat_stalkMap_of_isCohenMacaulay_of_quasiFiniteAt {x : X}
    [IsNoetherianRing (X.presheaf.stalk x)] [IsRegularLocalRing (Y.presheaf.stalk (f x))]
    (hx : f.QuasiFiniteAt x) (hcm : Module.IsCohenMacaulay (X.presheaf.stalk x)
      (X.presheaf.stalk x))
    (hdim : ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x))) :
    (f.stalkMap x).hom.Flat := by
  algebraize [(f.stalkMap x).hom]
  -- `QuasiFiniteAt` is quasi-finiteness of this stalk map, with its induced algebra structure.
  have : Algebra.QuasiFinite (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := hx
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  -- Over a local base the closed fibre is the tensor-product fibre. It is Artinian by
  -- quasi-finiteness and nonzero because the stalk map is local.
  let R := Y.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  have : IsArtinianRing (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
    (Ideal.Fiber.algEquivQuotientMap (B := S) (maximalIdeal R)).toRingEquiv.isArtinianRing
  have : Nontrivial (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
    Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top (algebraMap R S)).ne
  have hfibre : ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S)) = 0 :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance
  exact TauCeti.Algebra.flat_of_isCohenMacaulay hcm (by rw [hfibre, add_zero]; exact hdim)

/-- A quasi-finite morphism is flat at a point with Noetherian normal source local ring and
regular target local ring of the same dimension, provided that dimension is at most two. -/
theorem flat_stalkMap_of_isIntegrallyClosed_of_quasiFiniteAt_of_ringKrullDim_le_two {x : X}
    [IsNoetherianRing (X.presheaf.stalk x)] [IsDomain (X.presheaf.stalk x)]
    [IsIntegrallyClosed (X.presheaf.stalk x)] [IsRegularLocalRing (Y.presheaf.stalk (f x))]
    (hx : f.QuasiFiniteAt x)
    (hdim : ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)))
    (hle : ringKrullDim (Y.presheaf.stalk (f x)) ≤ 2) : (f.stalkMap x).hom.Flat := by
  have : Ring.KrullDimLE 2 (X.presheaf.stalk x) := Ring.krullDimLE_iff.mpr (hdim.trans_le hle)
  exact f.flat_stalkMap_of_isCohenMacaulay_of_quasiFiniteAt hx
    Module.isCohenMacaulay_self_of_isIntegrallyClosed_of_krullDimLE_two hdim

/-- At a quasi-finite point of a dominant morphism of integral schemes, locally of finite type,
a Noetherian normal source local ring is flat over a regular target local ring of dimension
at most two. -/
theorem flat_stalkMap_of_isDominant_of_quasiFiniteAt_of_ringKrullDim_le_two
    [IsIntegral X] [IsIntegral Y]
    [IsDominant f] [LocallyOfFiniteType f] {x : X} [IsNoetherianRing (X.presheaf.stalk x)]
    [IsIntegrallyClosed (X.presheaf.stalk x)] [IsRegularLocalRing (Y.presheaf.stalk (f x))]
    (hx : f.QuasiFiniteAt x) (hle : ringKrullDim (Y.presheaf.stalk (f x)) ≤ 2) :
    (f.stalkMap x).hom.Flat := by
  exact f.flat_stalkMap_of_isIntegrallyClosed_of_quasiFiniteAt_of_ringKrullDim_le_two hx
    (f.ringKrullDim_stalk_eq_of_quasiFiniteAt hx) hle

/-- A dominant locally quasi-finite morphism of integral schemes, locally of finite type, from
a normal scheme to a regular locally Noetherian scheme of local dimension at most two is flat. -/
theorem flat_of_isDominant_of_locallyQuasiFinite_of_ringKrullDim_le_two
    [IsIntegral X] [IsIntegral Y]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] [IsLocallyNoetherian Y]
    [IsDominant f] [LocallyOfFiniteType f] [LocallyQuasiFinite f]
    [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)]
    (hdim : ∀ y : Y, ringKrullDim (Y.presheaf.stalk y) ≤ 2) : Flat f := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact .of_stalkMap f fun x ↦
    f.flat_stalkMap_of_isDominant_of_quasiFiniteAt_of_ringKrullDim_le_two
      (f.quasiFiniteAt x) (hdim (f x))

/-- Let `f : X ⟶ Y` be a locally quasi-finite morphism, locally of finite type, from a normal scheme
to a regular locally Noetherian scheme of local dimension at most two. If `f` is flat after
restriction along a dominant morphism `i : U ⟶ X`, for instance on a dense open subscheme, then `f`
is flat. Neither `X` nor `Y` need be connected: flatness of `i ≫ f` ensures that every component of
`X` dominates a component of `Y`. -/
theorem flat_of_flat_comp_of_locallyQuasiFinite_of_ringKrullDim_le_two {U : Scheme.{u}}
    (i : U ⟶ X) [IsDominant i] [Flat (i ≫ f)] [TauCeti.AlgebraicGeometry.IsNormalScheme X]
    [IsLocallyNoetherian Y] [LocallyOfFiniteType f] [LocallyQuasiFinite f]
    [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)]
    (hdim : ∀ y : Y, ringKrullDim (Y.presheaf.stalk y) ≤ 2) : Flat f := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : TauCeti.AlgebraicGeometry.IsRegular Y := ⟨inferInstance⟩
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Flat) X.connectedComponentOpen
    ((TopologicalSpace.Opens.iSup_eq_top_iff_forall_exists_mem _).mpr fun x ↦
      ⟨x, by simp [← SetLike.mem_coe, mem_connectedComponent]⟩)).mpr fun x ↦ ?_
  -- `f` restricts to a morphism `g : W ⟶ V` between connected components, which are integral
  let W := X.connectedComponentOpen x
  let V := Y.connectedComponentOpen (f x)
  have hWV : Set.range (W.ι ≫ f) ⊆ Set.range V.ι := by
    obtain ⟨w, hw⟩ : x ∈ Set.range W.ι := by simp [W, mem_connectedComponent]
    have hwx : (W.ι ≫ f) w = f x := by rw [Scheme.Hom.comp_apply, hw]
    have hr := (W.ι ≫ f).range_subset_range_connectedComponentOpen_ι w
    rwa [hwx] at hr
  let g : W.toScheme ⟶ V.toScheme := IsOpenImmersion.lift V.ι (W.ι ≫ f) hWV
  have hg : g ≫ V.ι = W.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hgw (w : W.toScheme) : V.ι (g w) = f (W.ι w) := by
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply]
  have : LocallyOfFiniteType (g ≫ V.ι) := hg ▸ inferInstance
  have : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g V.ι
  have : LocallyQuasiFinite (g ≫ V.ι) := hg ▸ inferInstance
  have : LocallyQuasiFinite g := .of_comp g V.ι
  -- the generic point of `V` is in the image of `g`, since `i ≫ f` is generalizing
  have : IsDominant g := by
    obtain ⟨_, ⟨hw, u, rfl⟩⟩ := i.denseRange.inter_open_nonempty W W.isOpen
      ⟨x, by simp [W, mem_connectedComponent]⟩
    obtain ⟨w, hw⟩ : i u ∈ Set.range W.ι := by simpa using hw
    have hu : V.ι (genericPoint V) ⤳ (i ≫ f) u := by
      rw [Scheme.Hom.comp_apply, ← hw, ← hgw]
      exact (genericPoint_specializes (g w)).map V.ι.continuous
    obtain ⟨v, hv, hvu⟩ := Flat.generalizingMap (i ≫ f) hu
    obtain ⟨z, hz⟩ : i v ∈ Set.range W.ι :=
      (hv.map i.continuous).mem_open W.ι.isOpenEmbedding.isOpen_range ⟨w, hw⟩
    refine ⟨(dense_iff_closure_eq.mpr (genericPoint_spec V)).mono
      (Set.singleton_subset_iff.mpr ⟨z, V.ι.isOpenEmbedding.injective ?_⟩)⟩
    rw [hgw, hz, ← Scheme.Hom.comp_apply, hvu]
  have : Flat g := g.flat_of_isDominant_of_locallyQuasiFinite_of_ringKrullDim_le_two fun y ↦
    (ringKrullDim_eq_of_ringEquiv
      (asIso (V.ι.stalkMap y)).commRingCatIsoToRingEquiv).symm.trans_le (hdim (V.ι y))
  exact hg ▸ inferInstance

/-- A locally quasi-finite morphism locally of finite type from a normal integral scheme to an
integral regular locally Noetherian scheme of dimension at most two is flat, provided the source
has dimension at least that of the target. -/
theorem flat_of_locallyQuasiFinite_of_topologicalKrullDim_le [IsIntegral X] [IsIntegral Y]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] [IsLocallyNoetherian Y]
    [LocallyQuasiFinite f] [LocallyOfFiniteType f]
    [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)] (hY : topologicalKrullDim Y ≤ 2)
    (hXY : topologicalKrullDim Y ≤ topologicalKrullDim X) : Flat f := by
  have : IsDominant f := f.isDominant_of_locallyQuasiFinite_of_topologicalKrullDim_le
    (ne_top_of_le_ne_top (by decide) hY) hXY
  refine f.flat_of_isDominant_of_locallyQuasiFinite_of_ringKrullDim_le_two fun y ↦ ?_
  rw [ringKrullDim_stalk_eq_coheight]
  exact (TauCeti.coheight_le_topologicalKrullDim y).trans hY

end AlgebraicGeometry.Scheme.Hom
