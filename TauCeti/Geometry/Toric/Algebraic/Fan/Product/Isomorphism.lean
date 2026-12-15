/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import TauCeti.Geometry.Toric.Algebraic.Fan.Category.Product

/-!
# The scheme of a product fan

The canonical comparison from the scheme of a product fan to the fibre product of the factor
schemes over `Spec ℂ` is an isomorphism. The affine products of cone charts cover the fibre
product, and their intersections are the charts of the intersections of the factor cones.
Consequently the existing affine product isomorphisms identify the global schemes, including
when either fan is empty. No regularity hypothesis is needed.

Categorically, the toric scheme functor over `Spec ℂ`, `TauCeti.Toric.FanCat.overRealization`,
preserves binary products. The pullback square, the comparison isomorphism and the canonical
product isomorphism are derived from this preservation statement. The two ambient real vector
spaces share one universe, as objects of `TauCeti.Toric.FanCat` do.

## Main declarations

* `TauCeti.Toric.FanCat.preservesLimit_pair_overRealization`: the toric scheme functor over
  `Spec ℂ` preserves binary products.
* `TauCeti.Toric.Fan.isIso_algebraicProdComparison`: the product comparison is an isomorphism.
* `TauCeti.Toric.Fan.algebraicProdIso`: the canonical product-fan scheme isomorphism.
* `TauCeti.Toric.Fan.isPullback_fst_snd_algebraicMap`: the fan projections form a pullback
  square over `Spec ℂ`.
* `TauCeti.Toric.Fan.affineToricChartProdMap_comp_algebraicProdComparison_inv`: the inverse formula
  on each product affine chart.

## References

* W. Fulton, *Introduction to Toric Varieties*, §1.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §§3.1 and 3.3.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe v

namespace TauCeti.Toric.Fan

variable {N N' : Type} {V V' : Type v} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} (Φ : Fan i) (Ψ : Fan i')

private theorem surjective_algebraicProdComparison :
    Function.Surjective (Φ.algebraicProdComparison Ψ) := by
  intro x
  obtain ⟨σ, τ, y, hy⟩ := Φ.exists_affineToricChartProdMap_apply_eq Ψ x
  have hx : x ∈ Set.range ((Φ.prod Ψ).affineToricChartι (Φ.prodCone Ψ σ τ) ≫
      Φ.algebraicProdComparison Ψ) := by
    rw [range_affineToricChartι_comp_algebraicProdComparison]
    exact ⟨y, hy⟩
  obtain ⟨z, hz⟩ := hx
  exact ⟨(Φ.prod Ψ).affineToricChartι (Φ.prodCone Ψ σ τ) z, hz⟩

/-- The product comparison is injective. -/
private theorem injective_algebraicProdComparison :
    Function.Injective (Φ.algebraicProdComparison Ψ) := by
  -- Representatives with the same image meet in the chart of the factor intersections.
  intro x y hxy
  obtain ⟨σ, τ, a, rfl⟩ := Φ.exists_affineToricChartι_prodCone_apply_eq Ψ x
  obtain ⟨σ', τ', b, rfl⟩ := Φ.exists_affineToricChartι_prodCone_apply_eq Ψ y
  let c := Φ.algebraicProdComparison Ψ
  let A := (Φ.prod Ψ).affineToricChartι (Φ.prodCone Ψ σ τ)
  let B := (Φ.prod Ψ).affineToricChartι (Φ.prodCone Ψ σ' τ')
  let C := (Φ.prod Ψ).affineToricChartι (Φ.prodCone Ψ (σ ⊓ σ') (τ ⊓ τ'))
  have hq : c (A a) ∈ Set.range (Φ.affineToricChartProdMap Ψ (σ ⊓ σ') (τ ⊓ τ')) := by
    rw [← range_affineToricChartProdMap_inter_range_affineToricChartProdMap]
    constructor
    · rw [← range_affineToricChartι_comp_algebraicProdComparison]
      exact ⟨a, rfl⟩
    · rw [← range_affineToricChartι_comp_algebraicProdComparison]
      exact ⟨b, hxy.symm⟩
  obtain ⟨z, hz⟩ : c (A a) ∈ Set.range (C ≫ c) := by
    rwa [range_affineToricChartι_comp_algebraicProdComparison]
  have hzin : C z ∈ Set.range A ∩ Set.range B := by
    rw [(Φ.prod Ψ).range_affineToricChartι_inter_range_affineToricChartι,
      prodCone_inf_prodCone]
    exact ⟨z, rfl⟩
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := hzin
  have ha : a' = a := (A ≫ c).isOpenEmbedding.injective <| by
    simp only [Scheme.Hom.comp_apply]
    rw [ha']
    exact hz
  have hb : b' = b := (B ≫ c).isOpenEmbedding.injective <| by
    simp only [Scheme.Hom.comp_apply]
    rw [hb']
    exact hz.trans hxy
  exact (ha ▸ ha').trans (hb ▸ hb').symm

/-- The product comparison is an isomorphism, from the bijectivity of the comparison and its
restriction to the product charts. -/
private theorem isIso_algebraicProdComparison_aux : IsIso (Φ.algebraicProdComparison Ψ) := by
  have : Surjective (Φ.algebraicProdComparison Ψ) :=
    ⟨Φ.surjective_algebraicProdComparison Ψ⟩
  have : IsOpenImmersion (Φ.algebraicProdComparison Ψ) := by
    apply IsOpenImmersion.of_openCover_source (Φ.algebraicProdComparison Ψ)
      (Φ.prod Ψ).affineToricOpenCover (Φ.injective_algebraicProdComparison Ψ)
    intro ξ
    obtain ⟨σ, τ, rfl⟩ := Φ.exists_prodCone_eq Ψ ξ
    rw [affineToricOpenCover_f]
    exact Φ.isOpenImmersion_affineToricChartι_comp_algebraicProdComparison Ψ σ τ
  exact (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩


/-- The algebraic maps of the fan projections form a pullback square over `Spec ℂ`. -/
private theorem isPullback_fst_snd_algebraicMap_aux :
    IsPullback (FanHom.fst Φ Ψ).algebraicMap (FanHom.snd Φ Ψ).algebraicMap
      Φ.algebraicRealizationStructureMap Ψ.algebraicRealizationStructureMap := by
  have := Φ.isIso_algebraicProdComparison_aux Ψ
  refine IsPullback.of_iso_pullback ?_ (asIso (Φ.algebraicProdComparison Ψ)) ?_ ?_
  · exact ⟨by
      rw [← Φ.algebraicProdComparison_fst Ψ, ← Φ.algebraicProdComparison_snd Ψ,
        Category.assoc, Category.assoc, pullback.condition]⟩
  · exact Φ.algebraicProdComparison_fst Ψ
  · exact Φ.algebraicProdComparison_snd Ψ

end TauCeti.Toric.Fan

namespace TauCeti.Toric.FanCat

/-- The toric scheme functor over `Spec ℂ` carries the product fan to a binary product. -/
private noncomputable def isLimitMapProdFan (X Y : FanCat.{0, v}) :
    IsLimit (BinaryFan.mk (overRealization.map (prodFan X Y).fst)
      (overRealization.map (prodFan X Y).snd)) :=
  IsLimit.ofIsoLimit
    (X.fan.isPullback_fst_snd_algebraicMap_aux Y.fan).isLimit.pullbackConeEquivBinaryFanFunctor
    (BinaryFan.ext (Over.isoMk (Iso.refl _) ((Category.id_comp _).trans
      (FanHom.algebraicMap_comp_algebraicRealizationStructureMap _).symm))
      (by ext; exact ((Category.id_comp _).trans (overRealization_map_ofHom_left
        (X := of (X.fan.prod Y.fan)) (FanHom.fst X.fan Y.fan))).symm)
      (by ext; exact ((Category.id_comp _).trans (overRealization_map_ofHom_left
        (X := of (X.fan.prod Y.fan)) (FanHom.snd X.fan Y.fan))).symm))

/-- The toric scheme functor over `Spec ℂ` preserves binary products. -/
instance preservesLimit_pair_overRealization (X Y : FanCat.{0, v}) :
    PreservesLimit (pair X Y) overRealization :=
  preservesLimit_of_preserves_limit_cone (isLimitProdFan X Y)
    ((isLimitMapConeBinaryFanEquiv _ _ _).symm (isLimitMapProdFan X Y))

end TauCeti.Toric.FanCat

namespace TauCeti.Toric.Fan

variable {N N' : Type} {V V' : Type v} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} (Φ : Fan i) (Ψ : Fan i')

/-- The algebraic maps of the fan projections exhibit the product-fan scheme as a fibre
product over `Spec ℂ`. This is the preservation of binary products by
`TauCeti.Toric.FanCat.overRealization`. -/
theorem isPullback_fst_snd_algebraicMap :
    IsPullback (FanHom.fst Φ Ψ).algebraicMap (FanHom.snd Φ Ψ).algebraicMap
      Φ.algebraicRealizationStructureMap Ψ.algebraicRealizationStructureMap := by
  have h := IsPullback.of_isLimit (IsLimit.pullbackConeEquivBinaryFanInverse
    (mapIsLimitOfPreservesOfIsLimit FanCat.overRealization _ _
      (FanCat.isLimitProdFan (.of Φ) (.of Ψ))))
  rw [← FanCat.overRealization_map_ofHom_left (X := .of (Φ.prod Ψ)) (Y := .of Φ),
    ← FanCat.overRealization_map_ofHom_left (X := .of (Φ.prod Ψ)) (Y := .of Ψ)]
  exact h

/-- The scheme of a product fan is the fibre product of the fan schemes over `Spec ℂ`. -/
instance isIso_algebraicProdComparison : IsIso (Φ.algebraicProdComparison Ψ) := by
  have h := Φ.isPullback_fst_snd_algebraicMap Ψ
  have : Φ.algebraicProdComparison Ψ = h.isoPullback.hom := by
    apply pullback.hom_ext <;> simp [algebraicProdComparison_fst, algebraicProdComparison_snd]
  rw [this]
  infer_instance

/-- The canonical isomorphism from the product-fan scheme to the fibre product of its factors. -/
noncomputable def algebraicProdIso : (Φ.prod Ψ).algebraicRealization ≅
    pullback Φ.algebraicRealizationStructureMap Ψ.algebraicRealizationStructureMap :=
  asIso (Φ.algebraicProdComparison Ψ)

@[simp]
theorem algebraicProdIso_hom : (Φ.algebraicProdIso Ψ).hom = Φ.algebraicProdComparison Ψ :=
  (rfl)

@[simp]
theorem algebraicProdIso_inv : (Φ.algebraicProdIso Ψ).inv = inv (Φ.algebraicProdComparison Ψ) :=
  (rfl)

/-- On each product open, the inverse global comparison is the inverse affine product
isomorphism followed by the inclusion of the product-cone chart. -/
@[reassoc]
theorem affineToricChartProdMap_comp_algebraicProdComparison_inv (σ : Φ.cones) (τ : Ψ.cones) :
    Φ.affineToricChartProdMap Ψ σ τ ≫ inv (Φ.algebraicProdComparison Ψ) =
      (affineToricSchemeProdIso Φ.lattice Ψ.lattice σ.val τ.val).inv ≫
        (Φ.prod Ψ).affineToricChartι (Φ.prodCone Ψ σ τ) := by
  apply (cancel_mono (Φ.algebraicProdComparison Ψ)).mp
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  simp only [Category.assoc,
    affineToricChartι_comp_algebraicProdComparison, Iso.inv_hom_id_assoc]

end TauCeti.Toric.Fan
