/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Morphism
public import TauCeti.Geometry.Toric.Algebraic.Fan.Over
public import TauCeti.Geometry.Toric.Algebraic.IntegralModel

/-!
# Toric schemes over `ℂ` and the complex realization of a fan

Over the complex numbers, the toric scheme `X_{Φ,ℂ}` of a finite fan, glued from the charts
`Spec ℂ[P_σ]` in additive exponent notation, is the algebraic realization
`TauCeti.Toric.Fan.algebraicRealization` of the fan, glued from the charts of
`TauCeti.Toric.affineToricScheme` in multiplicative exponent notation. The chart comparisons
`TauCeti.Toric.affineToricSchemeIsoAddMonoidAlgebraSpec` change exponent notation by Mathlib's
`AddMonoidAlgebra.toMultiplicativeAlgEquiv`; they commute with the face maps, so they glue to an
isomorphism of toric schemes over `Spec ℂ`. Thus the coefficient-general construction specializes
to the existing complex one. The comparison is natural in morphisms of fans.

## Main declarations

* `TauCeti.Toric.affineToricSchemeMap_comp_affineToricSchemeIsoAddMonoidAlgebraSpec_hom`: naturality
  of the change of exponent notation on affine charts.
* `TauCeti.Toric.Fan.affineChartDiagramComplexIso`: the isomorphism of chart diagrams.
* `TauCeti.Toric.Fan.finiteFanSchemeComplexIso`: `X_{Φ,ℂ}` is the algebraic realization of `Φ`.
* `TauCeti.Toric.Fan.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap`: the
  isomorphism lies over `Spec ℂ`.
* `TauCeti.Toric.FanHom.finiteFanSchemeComplexIso_hom_comp_algebraicMap`: the comparison
  identifies the maps induced by fan morphisms.

## References

* W. Fulton, *Introduction to Toric Varieties*, §§1.2–1.4.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.Toric

section ComplexChartComparison

variable {N N' V V' : Type} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {σ : PointedCone ℝ V} {τ : PointedCone ℝ V'}

private theorem affineCoordinateRingMap_comp_toMultiplicativeAlgEquiv
    (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (h : Set.MapsTo g (σ : Set V) (τ : Set V')) :
    (affineCoordinateRingMap hi hi' f g hfg h).comp
        (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup hi' τ) : _ →ₐ[ℂ] _) =
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup hi σ) : _ →ₐ[ℂ] _).comp
        (coneChartRingMap ℂ hi hi' f g hfg h) :=
  AddMonoidAlgebra.algHom_ext (fun m ↦ by
    simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      AddMonoidAlgebra.toMultiplicativeAlgEquiv_single, affineCoordinateRingMap_single,
      coneChartRingMap_single]) (Subsingleton.elim _ _)

/-- The change of exponent notation is natural in compatible maps of integral lattices. -/
@[reassoc]
theorem affineToricSchemeMap_comp_affineToricSchemeIsoAddMonoidAlgebraSpec_hom
    (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (h : Set.MapsTo g (σ : Set V) (τ : Set V')) :
    affineToricSchemeMap hi hi' f g hfg h ≫
        (affineToricSchemeIsoAddMonoidAlgebraSpec hi' τ).hom.left =
      (affineToricSchemeIsoAddMonoidAlgebraSpec hi σ).hom.left ≫
        coneChartMap ℂ hi hi' f g hfg h := by
  rw [affineToricSchemeMap_def, coneChartMap_def,
    affineToricSchemeIsoAddMonoidAlgebraSpec_hom_left,
    affineToricSchemeIsoAddMonoidAlgebraSpec_hom_left, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun k : _ →ₐ[ℂ] _ ↦ Spec.map (CommRingCat.ofHom k.toRingHom))
    (affineCoordinateRingMap_comp_toMultiplicativeAlgEquiv hi hi' f g hfg h)

end ComplexChartComparison

end TauCeti.Toric

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i)

/-- The change of exponent notation identifies the diagram of affine toric charts in
multiplicative notation with the diagram of complex affine charts in additive notation. -/
noncomputable def affineChartDiagramComplexIso : Φ.affineToricDiagram ≅ Φ.affineChartDiagram ℂ :=
  NatIso.ofComponents
    (fun σ ↦ (Over.forget _).mapIso (affineToricSchemeIsoAddMonoidAlgebraSpec Φ.lattice σ))
    fun {τ σ} f ↦ by
      have hτσ := Φ.isFaceOf_of_le σ.property τ.property (leOfHom f)
      simp only [Functor.mapIso_hom, Over.forget_map, affineToricDiagram_map,
        affineChartDiagram_map, faceAffineToricSchemeMap_eq_affineToricSchemeMap,
        faceAffineChartMap_eq_coneChartMap]
      exact affineToricSchemeMap_comp_affineToricSchemeIsoAddMonoidAlgebraSpec_hom
        Φ.lattice Φ.lattice (AddMonoidHom.id N) LinearMap.id (fun _ ↦ rfl)
        (show Set.MapsTo (LinearMap.id : V →ₗ[ℝ] V) (τ.val : Set V) (σ.val : Set V) from
          fun _ hx ↦ hτσ.le hx)

/-- On the chart of a cone, the comparison of chart diagrams is the change of exponent
notation. -/
@[simp]
theorem affineChartDiagramComplexIso_hom_app (σ : Φ.cones) :
    (Φ.affineChartDiagramComplexIso).hom.app σ =
      (affineToricSchemeIsoAddMonoidAlgebraSpec Φ.lattice σ).hom.left :=
  (rfl)

/-- On the chart of a cone, the inverse comparison of chart diagrams is the inverse change of
exponent notation. -/
@[simp]
theorem affineChartDiagramComplexIso_inv_app (σ : Φ.cones) :
    (Φ.affineChartDiagramComplexIso).inv.app σ =
      (affineToricSchemeIsoAddMonoidAlgebraSpec Φ.lattice σ).inv.left :=
  (rfl)

/-- The toric scheme of a finite fan over `ℂ` is its algebraic realization. -/
noncomputable def finiteFanSchemeComplexIso : Φ.finiteFanScheme ℂ ≅ Φ.algebraicRealization :=
  (Φ.isColimitAffineChartCocone ℂ).coconePointsIsoOfNatIso Φ.isColimitAffineToricCocone
    Φ.affineChartDiagramComplexIso.symm

/-- On the chart of a cone, the comparison is the change of exponent notation followed by the
inclusion of the affine toric chart. -/
@[reassoc (attr := simp)]
theorem affineChartι_finiteFanSchemeComplexIso_hom (σ : Φ.cones) :
    Φ.affineChartι ℂ σ ≫ Φ.finiteFanSchemeComplexIso.hom =
      (affineToricSchemeIsoAddMonoidAlgebraSpec Φ.lattice σ).inv.left ≫
        Φ.affineToricChartι σ := by
  have h := (Φ.isColimitAffineChartCocone ℂ).comp_coconePointsIsoOfNatIso_hom
    Φ.isColimitAffineToricCocone Φ.affineChartDiagramComplexIso.symm σ
  rw [affineToricCocone_ι_app] at h
  exact h

/-- On the affine toric chart of a cone, the inverse comparison is the change of exponent notation
followed by the inclusion of the complex affine chart. -/
@[reassoc (attr := simp)]
theorem affineToricChartι_finiteFanSchemeComplexIso_inv (σ : Φ.cones) :
    Φ.affineToricChartι σ ≫ Φ.finiteFanSchemeComplexIso.inv =
      (affineToricSchemeIsoAddMonoidAlgebraSpec Φ.lattice σ).hom.left ≫ Φ.affineChartι ℂ σ := by
  have h := (Φ.isColimitAffineChartCocone ℂ).comp_coconePointsIsoOfNatIso_inv
    Φ.isColimitAffineToricCocone Φ.affineChartDiagramComplexIso.symm σ
  rw [affineToricCocone_ι_app] at h
  exact h

/-- The comparison of toric schemes lies over `Spec ℂ`. -/
@[reassoc (attr := simp)]
theorem finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap :
    Φ.finiteFanSchemeComplexIso.hom ≫ Φ.algebraicRealizationStructureMap =
      Φ.finiteFanSchemeToSpec ℂ := by
  ext σ : 1
  rw [affineChartι_finiteFanSchemeComplexIso_hom_assoc,
    affineToricChartι_comp_algebraicRealizationStructureMap, affineChartι_finiteFanSchemeToSpec]
  exact Over.w (affineToricSchemeIsoAddMonoidAlgebraSpec Φ.lattice σ).inv

end TauCeti.Toric.Fan

namespace TauCeti.Toric.FanHom

variable {N N' V V' : Type} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'}

/-- The complex fan scheme comparison is natural in morphisms of fans. -/
@[reassoc]
theorem finiteFanSchemeComplexIso_hom_comp_algebraicMap (f : FanHom Φ Ψ) :
    Φ.finiteFanSchemeComplexIso.hom ≫ f.algebraicMap =
      f.schemeMap ℂ ≫ Ψ.finiteFanSchemeComplexIso.hom := by
  symm
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  symm
  ext σ : 1
  rw [f.affineToricChartι_comp_algebraicMap_assoc,
    Fan.affineToricChartι_finiteFanSchemeComplexIso_inv,
    Fan.affineToricChartι_finiteFanSchemeComplexIso_inv_assoc,
    f.affineChartι_comp_schemeMap, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [affineToricChartMap_def, affineChartMap_def]
  exact affineToricSchemeMap_comp_affineToricSchemeIsoAddMonoidAlgebraSpec_hom Φ.lattice Ψ.lattice
    f.latticeMap f.realMap f.map_lattice (f.mapsTo_leastCone σ.property)

end TauCeti.Toric.FanHom
