/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Birational.Composition
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Inverses and composites of partial isomorphisms

A partial isomorphism `φ`, an isomorphism between dense opens of `X` and `Y` (Mathlib's
`AlgebraicGeometry.Scheme.PartialIso`), has a dominant partial map (Mathlib's
`AlgebraicGeometry.Scheme.PartialIso.isDominant_toPartialMap_hom`), and its rational map
`φ.toRationalMap` has inverse `φ.symm.toRationalMap` on both sides.

For the composite `φ.trans ψ` of partial isomorphisms (Mathlib's
`AlgebraicGeometry.Scheme.PartialIso.trans`), the inverse is `ψ.symm.trans φ.symm`, and on its
source the composite is `ψ` after `φ`: the source lies in that of `φ`, which maps it into the
source of `ψ` (`AlgebraicGeometry.Scheme.PartialIso.transSourceRestrict`).

## Main results

* `AlgebraicGeometry.Scheme.PartialIso.isOpenImmersion_toPartialMap_hom`: the partial map of `φ` is
  an open immersion on its domain.
* `AlgebraicGeometry.Scheme.PartialIso.toPartialMap_comp_symm_equiv`: the partial map of `φ`
  followed by that of `φ.symm` is equivalent to the identity.
* `AlgebraicGeometry.Scheme.PartialIso.toRationalMap_comp_symm` and
  `AlgebraicGeometry.Scheme.PartialIso.toRationalMap_symm_comp`: `φ⁻¹ ∘ φ = id` and
  `φ ∘ φ⁻¹ = id` as rational maps.
* `AlgebraicGeometry.Scheme.PartialIso.toRationalMap_comp_symm_comp` and
  `AlgebraicGeometry.Scheme.PartialIso.toRationalMap_symm_comp_comp`: the same, composed with a
  further rational map.
* `AlgebraicGeometry.Scheme.PartialIso.eq_symm_toRationalMap_of_comp_eq_id`: a left inverse of
  the rational map of `φ` is the rational map of `φ.symm`.
* `AlgebraicGeometry.Scheme.PartialIso.IsOver.toRationalMap`: the rational map of a partial
  isomorphism over `S` is an `S`-rational map.
* `AlgebraicGeometry.Scheme.PartialIso.trans_symm`: `(φ.trans ψ).symm = ψ.symm.trans φ.symm`.
* `AlgebraicGeometry.Scheme.PartialIso.transSourceRestrict`: the restriction of `φ` to the source
  of `φ.trans ψ`, as a morphism into the source of `ψ`, with `transSourceRestrict_ι` and
  `transSourceRestrict_iso_hom`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.PartialIso

variable {X Y : Scheme.{u}}

/-- The underlying morphism of the partial map of a partial isomorphism is an open immersion. -/
instance isOpenImmersion_toPartialMap_hom (φ : X.PartialIso Y) :
    IsOpenImmersion φ.toPartialMap.hom := by
  rw [toPartialMap_hom]
  infer_instance

/-- A partial isomorphism is determined by its underlying partial map. -/
theorem toPartialMap_injective : Function.Injective (toPartialMap (X := X) (Y := Y)) := by
  rintro ⟨U, hU, V, hV, e⟩ ⟨U', hU', V', hV', e'⟩ h
  obtain ⟨rfl : U = U', he⟩ := (PartialMap.ext_iff _ _).mp h
  simp only [toPartialMap_domain, toPartialMap_hom, isoOfEq_rfl, Iso.refl_hom,
    Category.id_comp] at he
  have hVeq : V = V' := by
    have hr := congrArg (fun g : U.toScheme ⟶ Y ↦ Set.range g) he
    apply SetLike.coe_injective
    simpa only [← Hom.coe_opensRange, Hom.opensRange_comp_of_isIso, Opens.opensRange_ι] using hr
  subst V'
  have : e = e' := Iso.ext ((cancel_mono V.ι).mp he)
  subst e'
  rfl

/-- Over a base, representatives with the same source of the same rational map agree
when the target is separated over that base. -/
theorem IsOver.eq_of_source_eq_of_toRationalMap_eq [IsReduced X] {S : Scheme.{u}}
    {sX : X ⟶ S} {sY : Y ⟶ S} [IsSeparated sY] {φ ψ : X.PartialIso Y}
    (hφ : φ.IsOver sX sY) (hψ : ψ.IsOver sX sY) (hs : φ.source = ψ.source)
    (h : φ.toRationalMap = ψ.toRationalMap) : φ = ψ := by
  have : φ.toPartialMap.IsOver sX sY := ⟨(Category.assoc _ _ _).trans hφ⟩
  have : ψ.toPartialMap.IsOver sX sY := ⟨(Category.assoc _ _ _).trans hψ⟩
  apply toPartialMap_injective
  exact (PartialMap.equiv_iff_of_domain_eq_of_isSeparated sX sY hs).mp
    (PartialMap.toRationalMap_eq_iff.mp h)

/-- Representatives with the same source of the same rational map agree. -/
theorem eq_of_source_eq_of_toRationalMap_eq [IsReduced X] [Y.IsSeparated]
    {φ ψ : X.PartialIso Y} (hs : φ.source = ψ.source)
    (h : φ.toRationalMap = ψ.toRationalMap) : φ = ψ :=
  IsOver.eq_of_source_eq_of_toRationalMap_eq (sX := Limits.terminal.from X)
    (sY := Limits.terminal.from Y) (Limits.terminal.hom_ext _ _) (Limits.terminal.hom_ext _ _) hs h

/-- The partial map of a partial isomorphism followed by that of its inverse is equivalent to the
identity. -/
theorem toPartialMap_comp_symm_equiv [PreirreducibleSpace X] [Nonempty Y] (φ : X.PartialIso Y) :
    (φ.toPartialMap.comp φ.symm.toPartialMap).equiv (PartialMap.id X) := by
  obtain ⟨U, hU, V, hV, e⟩ := φ
  have := Opens.isDominant_ι hV
  -- By `toPartialMap_hom` and `symm_iso`, the two partial maps unfold definitionally to these
  -- anonymous constructors.
  change ((⟨U, hU, e.hom ≫ V.ι⟩ : X.PartialMap Y).comp ⟨V, hV, e.inv ≫ U.ι⟩).equiv
    (PartialMap.id X)
  have key : (e.hom ≫ V.ι) ∣_ V ≫ e.inv = ((e.hom ≫ V.ι) ⁻¹ᵁ V).ι := by
    rw [← cancel_mono (e.hom ≫ V.ι), Category.assoc, Iso.inv_hom_id_assoc, morphismRestrict_ι]
  refine ⟨_, (PartialMap.comp _ _).dense_domain, le_rfl,
    le_top.trans_eq (Hom.toPartialMap_domain _).symm, ?_⟩
  rw [PartialMap.restrict_hom, PartialMap.restrict_hom, homOfLE_rfl, Category.id_comp,
    PartialMap.comp_hom]
  -- reduce the projections of the anonymous constructors
  dsimp only
  rw [reassoc_of% key, Hom.isoImage_inv_ι, Hom.toPartialMap_hom, Category.comp_id, topIso_hom]
  exact (X.homOfLE_ι _).symm

/-- **A partial isomorphism is invertible as a rational map**: `φ⁻¹ ∘ φ = id`. -/
@[simp]
theorem toRationalMap_comp_symm [PreirreducibleSpace X] [Nonempty Y] (φ : X.PartialIso Y) :
    φ.toRationalMap.comp φ.symm.toRationalMap = RationalMap.id X := by
  rw [RationalMap.toRationalMap_comp, PartialMap.toRationalMap_eq_iff]
  exact φ.toPartialMap_comp_symm_equiv

/-- **A partial isomorphism is invertible as a rational map**: `φ ∘ φ⁻¹ = id`. -/
@[simp]
theorem toRationalMap_symm_comp [PreirreducibleSpace Y] [Nonempty X] (φ : X.PartialIso Y) :
    φ.symm.toRationalMap.comp φ.toRationalMap = RationalMap.id Y :=
  φ.symm.toRationalMap_comp_symm

/-- `g ∘ φ⁻¹ ∘ φ = g` for a rational map `g`, as rational maps. -/
@[simp]
theorem toRationalMap_comp_symm_comp [IrreducibleSpace X] [IrreducibleSpace Y] {Z : Scheme.{u}}
    (φ : X.PartialIso Y) (g : X ⤏ Z) :
    φ.toRationalMap.comp (φ.symm.toRationalMap.comp g) = g := by
  simp only [← RationalMap.comp_assoc, toRationalMap_comp_symm, RationalMap.id_comp]

/-- `g ∘ φ ∘ φ⁻¹ = g` for a rational map `g`, as rational maps. -/
@[simp]
theorem toRationalMap_symm_comp_comp [IrreducibleSpace X] [IrreducibleSpace Y] {Z : Scheme.{u}}
    (φ : X.PartialIso Y) (g : Y ⤏ Z) :
    φ.symm.toRationalMap.comp (φ.toRationalMap.comp g) = g := by
  simp only [← RationalMap.comp_assoc, toRationalMap_symm_comp, RationalMap.id_comp]

/-- The inverse of the inverse of a partial isomorphism is the partial isomorphism itself. -/
@[simp]
theorem symm_symm (φ : X.PartialIso Y) : φ.symm.symm = φ := rfl

/-- The rational map of a partial isomorphism over `S` is an `S`-rational map. -/
theorem IsOver.toRationalMap {S : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S} {φ : X.PartialIso Y}
    (hφ : φ.IsOver sX sY) : φ.toRationalMap.IsOver sX sY :=
  -- `φ.toPartialMap.domain` is `φ.source` and `φ.toPartialMap.hom` is `φ.iso.hom ≫ φ.target.ι`
  -- by definition, so `hφ` gives the condition up to associativity, applied as a term
  have : φ.toPartialMap.IsOver sX sY := ⟨(Category.assoc _ _ _).trans hφ⟩
  inferInstance

/-- A left inverse `g` of the rational map of a partial isomorphism `φ` is the rational map of
`φ.symm`. -/
theorem eq_symm_toRationalMap_of_comp_eq_id [IrreducibleSpace X] [IrreducibleSpace Y]
    (φ : X.PartialIso Y) (g : Y ⤏ X) (h : φ.toRationalMap.comp g = RationalMap.id X) :
    g = φ.symm.toRationalMap :=
  calc g = (φ.symm.toRationalMap.comp φ.toRationalMap).comp g := by
        simp only [φ.toRationalMap_symm_comp, RationalMap.id_comp]
    _ = φ.symm.toRationalMap := by rw [RationalMap.comp_assoc, h, RationalMap.comp_id]

section Trans

variable {Z : Scheme.{u}}

/-- The inverse of a composite `trans' f g e` of partial isomorphisms along `e : f.target =
g.source` is the composite of the inverses, in the opposite order. -/
@[simp]
theorem trans'_symm (f : X.PartialIso Y) (g : Y.PartialIso Z) (e : f.target = g.source) :
    (trans' f g e).symm = trans' g.symm f.symm e.symm :=
  ext _ _ rfl rfl (by ext1; simp [Scheme.isoOfEq_hom, Scheme.isoOfEq_inv])

/-- `φ.trans ψ` may be computed through any open `V` equal to `φ.target ⊓ ψ.source`. -/
private theorem trans_eq_trans' (φ : X.PartialIso Y) (ψ : Y.PartialIso Z) (V : Y.Opens)
    (hV : Dense (V : Set Y)) (h₁ : V ≤ φ.target) (h₂ : V ≤ ψ.source)
    (hV' : V = φ.target ⊓ ψ.source) :
    φ.trans ψ = (φ.restrictTarget V hV h₁).trans' (ψ.restrictSource V hV h₂) rfl := by
  subst hV'
  rfl

/-- **The inverse of a composite of partial isomorphisms** is the composite of the inverses, in
the opposite order. -/
@[simp]
theorem trans_symm (φ : X.PartialIso Y) (ψ : Y.PartialIso Z) :
    (φ.trans ψ).symm = ψ.symm.trans φ.symm := by
  -- the composite of the inverses is computed through `ψ.source ⊓ φ.target`, which is
  -- `φ.target ⊓ ψ.source` only up to `inf_comm`
  rw [trans_eq_trans' ψ.symm φ.symm (φ.target ⊓ ψ.source)
    (φ.dense_target.inter_of_isOpen_right ψ.dense_source ψ.source.is_open') inf_le_right
    inf_le_left (inf_comm _ _), trans, trans'_symm]
  simp only [restrictTarget, symm_symm]

/-- The source of a composite `φ.trans ψ` lies in the source of `φ`. -/
theorem trans_source_le (φ : X.PartialIso Y) (ψ : Y.PartialIso Z) :
    (φ.trans ψ).source ≤ φ.source := by
  simpa using φ.source.ι_image_le _

/-- The restriction of `φ` to the source of `φ.trans ψ`, as a morphism into the source of `ψ`. -/
noncomputable def transSourceRestrict (φ : X.PartialIso Y) (ψ : Y.PartialIso Z) :
    (φ.trans ψ).source.toScheme ⟶ ψ.source.toScheme :=
  (φ.trans ψ).iso.hom ≫ (ψ.restrictSource _
    (φ.dense_target.inter_of_isOpen_right ψ.dense_source ψ.source.is_open') inf_le_right).iso.inv ≫
    Y.homOfLE inf_le_right

/-- `transSourceRestrict φ ψ`, read in `Y`, is `φ` on the source of `φ.trans ψ`. -/
@[reassoc]
theorem transSourceRestrict_ι (φ : X.PartialIso Y) (ψ : Y.PartialIso Z) :
    transSourceRestrict φ ψ ≫ ψ.source.ι =
      X.homOfLE (trans_source_le φ ψ) ≫ φ.iso.hom ≫ φ.target.ι := by
  simp only [transSourceRestrict, trans_iso, restrictSource_iso, Category.assoc, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    homOfLE_ι, restrictSource_source]
  have h : (φ.iso.inv.isoImage (φ.target.ι ⁻¹ᵁ (φ.target ⊓ ψ.source))).inv ≫
      (φ.target.ι ⁻¹ᵁ (φ.target ⊓ ψ.source)).ι =
      (φ.iso.inv ''ᵁ φ.target.ι ⁻¹ᵁ (φ.target ⊓ ψ.source)).ι ≫ φ.iso.hom := by
    rw [← cancel_mono φ.iso.inv]
    simp
  rw [Opens.isoOfLE_hom_ι, reassoc_of% h, Opens.isoImage_ι_inv_ι_assoc]

/-- `transSourceRestrict φ ψ` followed by `ψ` is the composite `φ.trans ψ`. -/
@[reassoc]
theorem transSourceRestrict_iso_hom (φ : X.PartialIso Y) (ψ : Y.PartialIso Z) :
    transSourceRestrict φ ψ ≫ ψ.iso.hom ≫ ψ.target.ι =
      (φ.trans ψ).iso.hom ≫ (φ.trans ψ).target.ι := by
  rw [transSourceRestrict, ← Opens.isoOfLE_inv_preimage_ι inf_le_right]
  simp only [trans_target, trans_iso, Iso.trans_hom, Iso.symm_hom, restrictSource_source,
    restrictSource_target, restrictSource_iso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    Opens.isoOfLE_inv_preimage_ι, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    Hom.isoImage_hom_ι, Hom.isoImage_hom_ι_assoc, Opens.isoOfLE_inv_preimage_ι_assoc]

end Trans

end AlgebraicGeometry.Scheme.PartialIso
