/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Composition
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Composition of partial and rational maps

Mathlib composes a partial or rational map with a morphism on the right (`compHom`) and composes
partial or rational maps with each other (`comp`). This file shows that the two compositions
associate: composing `f.comp g` with a morphism `h` is composing `f` with `g.compHom h`.

It also gives the restriction `compDomainRestrict` of a partial map `f` to the domain of
`f.comp g`, as a morphism into the domain of `g`, and shows that a composite `f.comp g` equal to
the identity rational map is the inclusion of its domain. These are used to build partial
isomorphisms from mutually inverse partial maps.

The composite of two rational maps is defined at every point at which the first is defined and whose
image lies in the domain of definition of the second. So a composite of rational maps defined
everywhere is defined everywhere, and it is then the composite of the corresponding morphisms.

Finally, a partial map `F` from an irreducible scheme, precomposed with the inclusion of its
domain, is the partial map of its underlying morphism `F.hom`; the same holds for rational maps.

## Main results

* `AlgebraicGeometry.Scheme.PartialMap.comp_compHom` and
  `AlgebraicGeometry.Scheme.RationalMap.comp_compHom`:
  `(f.comp g).compHom h = f.comp (g.compHom h)`.
* `AlgebraicGeometry.Scheme.RationalMap.comp_congr_left`: `f₁ = f₂` gives `f₁.comp g = f₂.comp g`,
  whatever the dominance instances.
* `AlgebraicGeometry.Scheme.RationalMap.toRationalMap_representative_comp_representative`: the
  composite of the representatives of `f` and `g` represents `f.comp g`.
* `AlgebraicGeometry.Scheme.Hom.toRationalMap_comp`: the rational map of a composite of morphisms,
  the first dominant, is the composite of their rational maps.
* `AlgebraicGeometry.Scheme.PartialMap.mem_domain_toRationalMap_comp`: the composite of the rational
  map of a partial map `F` with `g` is defined at the points that `F` sends into the domain of `g`.
* `AlgebraicGeometry.Scheme.RationalMap.domain_comp_eq_top` and
  `AlgebraicGeometry.Scheme.RationalMap.toHom_comp`: composites of rational maps defined everywhere
  are defined everywhere, and are given by the composites of the morphisms.
* `AlgebraicGeometry.Scheme.Hom.isDominant_toRationalMap_iff`: the rational map of a morphism is
  dominant exactly when the morphism is.
* `AlgebraicGeometry.Scheme.PartialMap.compDomainRestrict`: the restriction of `f` to the domain of
  `f.comp g`, as a morphism into the domain of `g`, with `compDomainRestrict_hom` and
  `compDomainRestrict_ι`.
* `AlgebraicGeometry.Scheme.PartialMap.comp_hom_eq_ι`: if `f.comp g` is the identity as a rational
  map, its underlying morphism is the inclusion of its domain.
* `AlgebraicGeometry.Scheme.PartialMap.domain_ι_toPartialMap_comp` and
  `AlgebraicGeometry.Scheme.PartialMap.domain_ι_toRationalMap_comp`: a partial map from an
  irreducible scheme, restricted to its domain, is its underlying morphism.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y Z W : Scheme.{u}} [PreirreducibleSpace X] [Nonempty Y]

/-- Composing a composite of partial maps with a morphism. -/
@[simp]
theorem PartialMap.comp_compHom (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z)
    (h : Z ⟶ W) : (f.comp g).compHom h = f.comp (g.compHom h) := by
  -- the two domains agree only up to unfolding `compHom`, so `ext` would leave an `isoOfEq` that
  -- `simp` cannot remove; both sides are the same structure up to associativity
  simp only [PartialMap.comp, PartialMap.compHom, Category.assoc]

/-- Composing a composite of rational maps with a morphism. -/
@[simp]
theorem RationalMap.comp_compHom (f : X ⤏ Y) [f.IsDominant] (g : Y ⤏ Z) (h : Z ⟶ W) :
    (f.comp g).compHom h = f.comp (g.compHom h) := by
  obtain ⟨g, rfl⟩ := g.exists_rep
  rw [← compHom_toRationalMap, comp_def, comp_def, ← compHom_toRationalMap,
    PartialMap.comp_compHom]

/-- Composition of rational maps respects equality of the dominant first factor. The dominance
instances of the two sides are unrelated, so `rw` along `f₁ = f₂` cannot be used. -/
theorem RationalMap.comp_congr_left {f₁ f₂ : X ⤏ Y} [f₁.IsDominant] [f₂.IsDominant]
    (hf : f₁ = f₂) (g : Y ⤏ Z) : f₁.comp g = f₂.comp g := by
  subst hf
  rfl

/-- The composite of the representatives of `f` and `g` represents `f.comp g`. -/
theorem RationalMap.toRationalMap_representative_comp_representative (f : X ⤏ Y) [f.IsDominant]
    (g : Y ⤏ Z) : (f.representative.comp g.representative).toRationalMap = f.comp g := by
  rw [← RationalMap.comp_def, g.toRationalMap_representative]

/-- The rational map of a composite `a ≫ b` of morphisms, with `a` dominant, is the composite of
their rational maps. -/
theorem Hom.toRationalMap_comp (a : X ⟶ Y) [IsDominant a] (b : Y ⟶ Z) :
    (a ≫ b).toRationalMap = a.toRationalMap.comp b.toRationalMap := by
  rw [RationalMap.comp_toRationalMap, Hom.toRationalMap, Hom.toRationalMap,
    ← RationalMap.compHom_toRationalMap, Hom.toPartialMap_compHom]

/-! ### Composites of rational maps defined everywhere -/

/-- The composite of the rational map of `F` with `g` is defined at every point that `F` sends into
the domain of definition of `g`. -/
theorem PartialMap.mem_domain_toRationalMap_comp (F : X.PartialMap Y) [IsDominant F.hom] (g : Y ⤏ Z)
    {x : F.domain.toScheme} (hx : F.hom x ∈ g.domain) :
    F.domain.ι x ∈ (F.toRationalMap.comp g).domain := by
  obtain ⟨G, hxG, rfl⟩ := RationalMap.mem_domain.mp hx
  rw [RationalMap.toRationalMap_comp]
  refine (F.comp G).le_domain_toRationalMap ?_
  rw [comp_domain]
  exact F.domain.ι.apply_mem_image_iff.mpr hxG

/-- Following `f` by a rational map defined everywhere does not shrink the domain of definition. -/
theorem RationalMap.domain_le_domain_comp (f : X ⤏ Y) [f.IsDominant] {g : Y ⤏ Z}
    (hg : g.domain = ⊤) : f.domain ≤ (f.comp g).domain := by
  intro x hx
  obtain ⟨F, hxF, rfl⟩ := mem_domain.mp hx
  have : IsDominant F.hom := F.isDominant_toRationalMap_iff.mp ‹_›
  exact F.mem_domain_toRationalMap_comp g (x := ⟨x, hxF⟩) (hg.ge (TopologicalSpace.Opens.mem_top _))

/-- A composite of rational maps defined everywhere is defined everywhere. -/
theorem RationalMap.domain_comp_eq_top {f : X ⤏ Y} [f.IsDominant] {g : Y ⤏ Z}
    (hf : f.domain = ⊤) (hg : g.domain = ⊤) : (f.comp g).domain = ⊤ :=
  top_le_iff.mp (hf.ge.trans (f.domain_le_domain_comp hg))

/-- The rational map of a morphism is dominant if and only if the morphism is. -/
theorem Hom.isDominant_toRationalMap_iff {X Y : Scheme.{u}} (g : X ⟶ Y) :
    g.toRationalMap.IsDominant ↔ IsDominant g := by
  rw [PartialMap.isDominant_toRationalMap_iff, Hom.toPartialMap_hom]
  exact IsDominant.comp_iff

/-- The morphism of a dominant rational map defined everywhere is dominant. -/
instance RationalMap.isDominant_toHom {X Y : Scheme.{u}} [IsReduced X] [Y.IsSeparated]
    (f : X ⤏ Y) [f.IsDominant] (hf : f.domain = ⊤) : IsDominant (f.toHom hf) := by
  rwa [← Hom.isDominant_toRationalMap_iff, toRationalMap_toHom]

/-- The morphism of a composite of rational maps defined everywhere is the composite of their
morphisms. -/
@[simp]
theorem RationalMap.toHom_comp [IsReduced X] [IsReduced Y] [Y.IsSeparated] [Z.IsSeparated]
    {f : X ⤏ Y} [f.IsDominant] {g : Y ⤏ Z} (hf : f.domain = ⊤) (hg : g.domain = ⊤) :
    (f.comp g).toHom (domain_comp_eq_top hf hg) = f.toHom hf ≫ g.toHom hg := by
  rw [toHom_eq_iff, Hom.toRationalMap_comp, toRationalMap_toHom g]
  exact comp_congr_left (f.toRationalMap_toHom hf) g

namespace PartialMap

/-- The domain of `F.comp G` lies in the domain of `F`. -/
theorem comp_domain_le (F : X.PartialMap Y) [IsDominant F.hom] (G : Y.PartialMap Z) :
    (F.comp G).domain ≤ F.domain := by
  rw [comp_domain]
  exact F.domain.ι_image_le _

/-- The domain of `F.comp G` is the domain of the corestriction of `F` to the domain of `G`. -/
private theorem comp_domain_eq_restrictPreimage_domain (F : X.PartialMap Y) [IsDominant F.hom]
    (G : Y.PartialMap Z) :
    (F.comp G).domain = (F.restrictPreimage G.domain
      (F.hom.denseRange.exists_mem_open G.domain.isOpen G.dense_domain.nonempty)).domain := by
  rw [comp_domain, restrictPreimage_domain]

/-- The restriction of `F` to the domain of `F.comp G`, as a morphism into the domain of `G`: the
corestriction of `F` to the domain of `G`. -/
noncomputable def compDomainRestrict (F : X.PartialMap Y) [IsDominant F.hom] (G : Y.PartialMap Z) :
    (F.comp G).domain.toScheme ⟶ G.domain.toScheme :=
  X.homOfLE (comp_domain_eq_restrictPreimage_domain F G).le ≫
    (F.restrictPreimage G.domain
      (F.hom.denseRange.exists_mem_open G.domain.isOpen G.dense_domain.nonempty)).hom

/-- `compDomainRestrict F G`, read in `Y`, is `F` on the domain of `F.comp G`. -/
theorem compDomainRestrict_ι (F : X.PartialMap Y) [IsDominant F.hom] (G : Y.PartialMap Z) :
    compDomainRestrict F G ≫ G.domain.ι = X.homOfLE (comp_domain_le F G) ≫ F.hom := by
  rw [compDomainRestrict, Category.assoc, restrictPreimage_hom_ι, homOfLE_homOfLE_assoc]

/-- `compDomainRestrict F G` followed by `G` is the composite `F.comp G`. -/
theorem compDomainRestrict_hom (F : X.PartialMap Y) [IsDominant F.hom] (G : Y.PartialMap Z) :
    compDomainRestrict F G ≫ G.hom = (F.comp G).hom := by
  rw [comp_hom]
  -- the domain of `F.comp G` is the image of `F.hom ⁻¹ᵁ G.domain` only up to unfolding, so the
  -- motive of a `Category.assoc` rewrite is not type-correct: apply it as a term instead
  refine Eq.trans ?_ (Category.assoc _ _ _)
  congr 1
  rw [← cancel_mono G.domain.ι, compDomainRestrict_ι, Category.assoc, morphismRestrict_ι]
  exact (Opens.isoImage_ι_inv_ι_assoc _ _ _).symm

/-- **A composite that is the identity rational map is the inclusion of its domain.** If
`F.comp G` is the identity as a rational map, its underlying morphism is the inclusion of its
domain: morphisms from a reduced scheme to a separated scheme agreeing on a dense open agree. -/
theorem comp_hom_eq_ι [IsReduced X] [X.IsSeparated] (F : X.PartialMap Y) [IsDominant F.hom]
    (G : Y.PartialMap X) (h : (F.comp G).toRationalMap = RationalMap.id X) :
    (F.comp G).hom = (F.comp G).domain.ι := by
  rw [RationalMap.id, toRationalMap_eq_iff] at h
  simpa using (equiv_toPartialMap_iff_of_isSeparated (Limits.terminal.from X)
    (Limits.terminal.from X) (g := 𝟙 X) (by simp)).1 h

end PartialMap

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} [IrreducibleSpace X]

/-- **A partial map restricted to its domain is its underlying morphism**: for a partial map
`F : X ⇀ Y` from an irreducible scheme, the inclusion `F.domain ⟶ X` followed by `F` is the
partial map of `F.hom : F.domain ⟶ Y`. -/
theorem PartialMap.domain_ι_toPartialMap_comp (F : X.PartialMap Y) :
    F.domain.ι.toPartialMap.comp F = F.hom.toPartialMap := by
  have hdom : (F.domain.ι.toPartialMap.comp F).domain = F.hom.toPartialMap.domain := by
    rw [comp_domain, Hom.toPartialMap_domain F.hom, eq_top_iff]
    intro x _
    -- `F.domain.ι.toPartialMap.domain` unfolds to `⊤` and `.hom` to `topIso.hom ≫ F.domain.ι`
    exact ⟨⟨x, trivial⟩, x.property, rfl⟩
  refine PartialMap.ext _ _ hdom ?_
  have key : compDomainRestrict F.domain.ι.toPartialMap F =
      (F.domain.toScheme.isoOfEq hdom).hom ≫ F.domain.toScheme.topIso.hom := by
    rw [← cancel_mono F.domain.ι, compDomainRestrict_ι]
    simp only [Hom.toPartialMap_hom, Scheme.topIso_hom]
    -- `F.domain.ι.toPartialMap.domain` and `F.hom.toPartialMap.domain` unfold definitionally to
    -- `⊤`, so `homOfLE_ι_assoc` and `isoOfEq_hom_ι` match `⊤.ι` only as terms
    exact (homOfLE_ι_assoc _ _ _).trans (congrArg (· ≫ F.domain.ι) (isoOfEq_hom_ι _ hdom)).symm
  rw [← compDomainRestrict_hom, key]
  -- `F.hom.toPartialMap.hom` is `topIso.hom ≫ F.hom` only up to unfolding
  -- `F.hom.toPartialMap.domain` to `⊤`, so a `Category.assoc` rewrite is ill-typed: apply as a term
  exact Category.assoc _ _ _

/-- **A partial map restricted to its domain, as rational maps**: for a partial map `F : X ⇀ Y`
from an irreducible scheme, the inclusion `F.domain ⟶ X` followed by `F` is the rational map of
`F.hom : F.domain ⟶ Y`. -/
theorem PartialMap.domain_ι_toRationalMap_comp (F : X.PartialMap Y) :
    F.domain.ι.toRationalMap.comp F.toRationalMap = F.hom.toRationalMap :=
  (RationalMap.toRationalMap_comp _ _).trans (congrArg _ F.domain_ι_toPartialMap_comp)

end AlgebraicGeometry.Scheme
