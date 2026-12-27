/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.MaximallyDominating
public import TauCeti.AlgebraicGeometry.Normalization.GenericPoints
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# The universal property of normalization in the generic residue fields

For a scheme `Y` let `η : Y^ν ⟶ Y` be the normalization of `Y` in the residue fields of its
component-generic points. A morphism `q : Z ⟶ Y` that maps component-generic points to
component-generic points (`AlgebraicGeometry.Scheme.Hom.IsMaximallyDominating`) induces a morphism
`Z^ν ⟶ Y^ν` over `q`. If `Z` is normal, then `Z^ν = Z` and `q` lifts to `Y^ν`. The lift is unique;
for uniqueness it is enough that `Z` is reduced. The scheme `Y` need not be reduced, since `Y^ν` is
also the normalization of its reduction.

The condition on `q` cannot be dropped. The origin of the curve `xy = 0` has two lifts to the
normalization, and the inclusion of the singular line of the surface `y² = x²z` has none.

Every flat morphism `c : Y' ⟶ Y` maps generic points to generic points. If the base change
`Y^ν ×_Y Y'` is normal, then it is the normalization of `Y'`
(`AlgebraicGeometry.Scheme.Hom.isPullback_normalizationMap_of_flat`). This applies to
étale morphisms and to separable extensions of a base field.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsMaximallyDominating.normalizationMap`: the morphism
  `Z^ν ⟶ Y^ν`, functorial in `q`.
* `AlgebraicGeometry.Scheme.Hom.IsMaximallyDominating.normalizationLift`: the lift `Z ⟶ Y^ν` for
  normal `Z`.

## Main results

* `AlgebraicGeometry.Scheme.hom_ext_fromNormalization_fromGenericPointScheme`: uniqueness.
* `AlgebraicGeometry.Scheme.Hom.IsMaximallyDominating.existsUnique_comp_fromNormalization_eq`: the
  universal property.
* `AlgebraicGeometry.Scheme.Hom.isPullback_normalizationMap_of_flat`: base change.

## References

* [Stacks Project, Lemma 29.55.5](https://stacks.math.columbia.edu/tag/035Q).
-/

public section

open CategoryTheory Limits Set TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {Z Y : Scheme.{u}} [QuasiCompact Y.fromGenericPointScheme]

/-- **Uniqueness of lifts to the normalization.** Two morphisms from a reduced scheme `Z` to the
normalization of `Y` in its generic residue fields are equal if their composites with the
normalization map agree and map component-generic points to component-generic points. -/
theorem hom_ext_fromNormalization_fromGenericPointScheme [IsReduced Z]
    {l₁ l₂ : Z ⟶ Y.fromGenericPointScheme.normalization}
    (h : l₁ ≫ Y.fromGenericPointScheme.fromNormalization =
      l₂ ≫ Y.fromGenericPointScheme.fromNormalization)
    (hl : (l₁ ≫ Y.fromGenericPointScheme.fromNormalization).IsMaximallyDominating) : l₁ = l₂ := by
  let f := Y.fromGenericPointScheme
  -- At a generic point `z` of `Z`, a lift factors through the generic points of `Y`.
  have key (l : Z ⟶ f.normalization) (hl : (l ≫ f.fromNormalization).IsMaximallyDominating)
      (z : genericPoints Z) : ∃ a : Spec (Z.residueField z) ⟶ Y.genericPointScheme,
      a ≫ f.toNormalization = Z.fromSpecResidueField z ≫ l := by
    have hz : l z ∈ range f.toNormalization := by
      rw [Y.range_toNormalization_fromGenericPointScheme,
        ← Y.fromNormalization_fromGenericPointScheme_mem_genericPoints_iff, ← Hom.comp_apply]
      exact (Hom.isMaximallyDominating_iff _).mp hl z z.property
    obtain ⟨p, hp⟩ := hz
    obtain ⟨s, hs⟩ := f.toNormalization.exists_comp_eq_fromSpecResidueField hp
    exact ⟨Spec.map (l.residueFieldMap z) ≫ s, by
      rw [Category.assoc, hs, Hom.SpecMap_residueFieldMap_fromSpecResidueField]⟩
  refine ext_of_isDominant_of_isSeparated f.fromNormalization h
    Z.fromGenericPointScheme (Sigma.hom_ext _ _ fun z ↦ ?_)
  obtain ⟨a₁, h₁⟩ := key l₁ hl z
  obtain ⟨a₂, h₂⟩ := key l₂ (h ▸ hl) z
  rw [ι_fromGenericPointScheme_assoc, ι_fromGenericPointScheme_assoc, ← h₁, ← h₂]
  congr 1
  -- The generic points of `Y` form a subobject of `Y`.
  rw [← cancel_mono f, ← f.toNormalization_fromNormalization, reassoc_of% h₁, reassoc_of% h₂, h]

namespace Hom

namespace IsMaximallyDominating

noncomputable section

section Map

variable {q : Z ⟶ Y} [QuasiCompact Z.fromGenericPointScheme] (hq : q.IsMaximallyDominating)

/-- **Functoriality of normalization in the generic residue fields.** A morphism `q : Z ⟶ Y` that
maps component-generic points to component-generic points induces a morphism of normalizations. It
is the composite of the morphism from `Z^ν` to the normalization of `Z` in the base change of the
generic points of `Y`, and of Mathlib's comparison of the latter with `Y^ν ×_Y Z`. -/
def normalizationMap :
    Z.fromGenericPointScheme.normalization ⟶ Y.fromGenericPointScheme.normalization :=
  Z.fromGenericPointScheme.normalizationMap (pullback.snd Y.fromGenericPointScheme q)
      (pullback.lift hq.genericPointSchemeMap Z.fromGenericPointScheme
        hq.genericPointSchemeMap_fromGenericPointScheme) (pullback.lift_snd _ _ _) ≫
    Y.fromGenericPointScheme.normalizationPullback q ≫ pullback.fst _ _

/-- The morphism of normalizations lies over `q`. -/
@[reassoc (attr := simp)]
theorem normalizationMap_fromNormalization :
    hq.normalizationMap ≫ Y.fromGenericPointScheme.fromNormalization =
      Z.fromGenericPointScheme.fromNormalization ≫ q := by
  simp [normalizationMap, pullback.condition]

/-- The morphism of normalizations extends the morphism between the schemes of generic points. -/
@[reassoc (attr := simp)]
theorem toNormalization_normalizationMap :
    Z.fromGenericPointScheme.toNormalization ≫ hq.normalizationMap =
      hq.genericPointSchemeMap ≫ Y.fromGenericPointScheme.toNormalization := by
  simp [normalizationMap]

/-- Every morphism `Z^ν ⟶ Y^ν` that lies over `q` is the morphism of normalizations induced by
`q`. -/
theorem eq_normalizationMap
    {l : Z.fromGenericPointScheme.normalization ⟶ Y.fromGenericPointScheme.normalization}
    (hl : l ≫ Y.fromGenericPointScheme.fromNormalization =
      Z.fromGenericPointScheme.fromNormalization ≫ q) : l = hq.normalizationMap :=
  hom_ext_fromNormalization_fromGenericPointScheme
    (hl.trans hq.normalizationMap_fromNormalization.symm)
    (hl ▸ hq.comp Z.isMaximallyDominating_fromNormalization_fromGenericPointScheme)

omit [QuasiCompact Z.fromGenericPointScheme] in
/-- The identity induces the identity of the normalization. -/
@[simp]
theorem normalizationMap_id (h : (𝟙 Y : Y ⟶ Y).IsMaximallyDominating) :
    h.normalizationMap = 𝟙 _ :=
  (h.eq_normalizationMap (by simp)).symm

/-- The morphisms of normalizations are compatible with composition. -/
@[simp]
theorem normalizationMap_comp {W : Scheme.{u}} [QuasiCompact W.fromGenericPointScheme] {g : W ⟶ Z}
    (hg : g.IsMaximallyDominating) :
    (hq.comp hg).normalizationMap = hg.normalizationMap ≫ hq.normalizationMap :=
  ((hq.comp hg).eq_normalizationMap (by simp)).symm

variable [IsNormalScheme Z]

/-- **The lift to the normalization.** A morphism `q : Z ⟶ Y` from a normal scheme that maps
component-generic points to component-generic points lifts to the normalization of `Y` in its
generic residue fields. -/
def normalizationLift : Z ⟶ Y.fromGenericPointScheme.normalization :=
  inv Z.fromGenericPointScheme.fromNormalization ≫ hq.normalizationMap

/-- The lift to the normalization lies over `q`. -/
@[reassoc (attr := simp)]
theorem normalizationLift_fromNormalization :
    hq.normalizationLift ≫ Y.fromGenericPointScheme.fromNormalization = q := by
  rw [normalizationLift, Category.assoc, normalizationMap_fromNormalization,
    IsIso.inv_hom_id_assoc]

/-- The morphism of normalizations induced by `q` is the lift of `q`, preceded by the normalization
of the normal scheme `Z`, which is an isomorphism. -/
@[reassoc (attr := simp)]
theorem fromNormalization_normalizationLift :
    Z.fromGenericPointScheme.fromNormalization ≫ hq.normalizationLift = hq.normalizationMap := by
  rw [normalizationLift, IsIso.hom_inv_id_assoc]

/-- Every morphism to the normalization of `Y` that lies over `q` is the lift of `q`. -/
theorem eq_normalizationLift {l : Z ⟶ Y.fromGenericPointScheme.normalization}
    (hl : l ≫ Y.fromGenericPointScheme.fromNormalization = q) : l = hq.normalizationLift :=
  hom_ext_fromNormalization_fromGenericPointScheme
    (hl.trans hq.normalizationLift_fromNormalization.symm) (hl.symm ▸ hq)

/-- Lifts to the normalization are compatible with maximally dominating morphisms of normal
schemes. -/
theorem comp_normalizationLift {W : Scheme.{u}} [QuasiCompact W.fromGenericPointScheme]
    [IsNormalScheme W] {g : W ⟶ Z} (hg : g.IsMaximallyDominating) :
    g ≫ hq.normalizationLift = (hq.comp hg).normalizationLift :=
  (hq.comp hg).eq_normalizationLift (by simp)

omit [QuasiCompact Z.fromGenericPointScheme] [IsNormalScheme Z] in
/-- The lift of the normalization morphism of `Y` to the normalization of `Y` is the identity. -/
@[simp]
theorem normalizationLift_self
    (h : Y.fromGenericPointScheme.fromNormalization.IsMaximallyDominating) :
    h.normalizationLift = 𝟙 _ :=
  (h.eq_normalizationLift (Category.id_comp _)).symm

include hq in
/-- **The universal property of normalization.** Let `q : Z ⟶ Y` be a morphism from a normal scheme
that maps component-generic points to component-generic points. Then `q` factors
uniquely through the normalization of `Y` in its generic residue fields. -/
theorem existsUnique_comp_fromNormalization_eq :
    ∃! l : Z ⟶ Y.fromGenericPointScheme.normalization,
      l ≫ Y.fromGenericPointScheme.fromNormalization = q :=
  ⟨hq.normalizationLift, hq.normalizationLift_fromNormalization, fun _ ↦ hq.eq_normalizationLift⟩

end Map

end

end IsMaximallyDominating

/-- For a flat base change `Y^ν ×_Y Y'` of the normalization of `Y`, the projection to `Y'` is
injective on component-generic points. Hence the generic-point morphism of `Y^ν ×_Y Y'` is
quasi-compact if that of `Y'` is. -/
private theorem quasiCompact_fromGenericPointScheme_pullback {Y' : Scheme.{u}} (c : Y' ⟶ Y) [Flat c]
    [QuasiCompact Y'.fromGenericPointScheme] :
    QuasiCompact
      (pullback Y.fromGenericPointScheme.fromNormalization c).fromGenericPointScheme := by
  let f := Y.fromGenericPointScheme
  refine (Y.isMaximallyDominating_fromNormalization_fromGenericPointScheme.pullback_snd c)
    |>.quasiCompact_fromGenericPointScheme ?_
  -- Generic points of `Y^ν ×_Y Y'` lie in the image of `T ×_Y Y'`, where `T` is the scheme of
  -- generic points of `Y`. The projection of `T ×_Y Y'` to `Y'` is a monomorphism, as `T ⟶ Y` is.
  let j : pullback f c ⟶ pullback f.fromNormalization c :=
    pullback.map _ _ _ _ f.toNormalization (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hj : genericPoints ↥(pullback f.fromNormalization c) ⊆ range j := fun x hx ↦ by
    rw [Pullback.range_map]
    refine ⟨?_, by simp⟩
    rw [Set.mem_preimage, Y.range_toNormalization_fromGenericPointScheme]
    exact (isMaximallyDominating_iff _).mp (isMaximallyDominating_of_flat _) x hx
  intro x hx y hy hxy
  obtain ⟨a, rfl⟩ := hj hx
  obtain ⟨b, rfl⟩ := hj hy
  have hjs : j ≫ pullback.snd _ _ = pullback.snd f c :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  rw [← Hom.comp_apply, ← Hom.comp_apply, hjs] at hxy
  rw [(pullback.snd f c).injective hxy]

/-- **Normalization commutes with a flat base change that preserves normality.** Let `c : Y' ⟶ Y` be
a flat morphism. If the base change of the normalization of `Y` along `c` is
normal, then it is the normalization of `Y'`. -/
theorem isPullback_normalizationMap_of_flat {Y' : Scheme.{u}} (c : Y' ⟶ Y) [Flat c]
    [QuasiCompact Y'.fromGenericPointScheme]
    [IsNormalScheme (pullback Y.fromGenericPointScheme.fromNormalization c)] :
    IsPullback c.isMaximallyDominating_of_flat.normalizationMap
      Y'.fromGenericPointScheme.fromNormalization Y.fromGenericPointScheme.fromNormalization c := by
  let η := Y.fromGenericPointScheme.fromNormalization
  let η' := Y'.fromGenericPointScheme.fromNormalization
  have hc := c.isMaximallyDominating_of_flat
  have hη := Y.isMaximallyDominating_fromNormalization_fromGenericPointScheme
  have hη' := Y'.isMaximallyDominating_fromNormalization_fromGenericPointScheme
  have hp : (pullback.snd η c).IsMaximallyDominating := hη.pullback_snd c
  have := quasiCompact_fromGenericPointScheme_pullback c
  let φ := pullback.lift hc.normalizationMap η' hc.normalizationMap_fromNormalization
  have hφ : φ ≫ pullback.snd η c = η' := pullback.lift_snd _ _ _
  have h₁ : φ ≫ hp.normalizationLift = 𝟙 _ := by
    refine (hη'.eq_normalizationLift ?_).trans hη'.normalizationLift_self
    rw [Category.assoc, hp.normalizationLift_fromNormalization, hφ]
  have h₂ : hp.normalizationLift ≫ φ = 𝟙 _ := by
    refine pullback.hom_ext ?_ (by
      rw [Category.assoc, hφ, hp.normalizationLift_fromNormalization, Category.id_comp])
    -- Both morphisms to `Y^ν` lift the maximally dominating morphism from the fibre product to `Y`.
    rw [Category.assoc, pullback.lift_fst, Category.id_comp]
    refine ((hc.comp hp).eq_normalizationLift ?_).trans
      ((hc.comp hp).eq_normalizationLift pullback.condition).symm
    rw [Category.assoc, hc.normalizationMap_fromNormalization,
      hp.normalizationLift_fromNormalization_assoc]
  exact .of_iso_pullback ⟨hc.normalizationMap_fromNormalization⟩
    ⟨φ, hp.normalizationLift, h₁, h₂⟩ (pullback.lift_fst _ _ _) hφ

end Hom

end AlgebraicGeometry.Scheme
