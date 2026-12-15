/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.Geometry.Toric.Algebraic.Fan.Scheme

/-!
# Toric fan schemes over the complex numbers

The structure morphisms of the affine toric charts descend to a structure morphism from the
scheme of a finite fan to `Spec ℂ`. The chart inclusions and the algebraic maps induced by fan
morphisms commute with these structure morphisms. Thus these schemes and maps can be used in
Mathlib's category of schemes over `Spec ℂ`, and their complex points can be expressed as
morphisms over `Spec ℂ`.

The affine structures are Mathlib's `AlgebraicGeometry.specOverSpec`; the global structure is
obtained from the existing colimit of affine toric charts. The construction also applies to the
empty fan. The integral lattices are in `Type`, so their spectra and `Spec ℂ` are schemes in the
same universe; the ambient real vector spaces need not be in `Type`.

## Main declarations

* `TauCeti.Toric.Fan.algebraicRealizationOver`: the canonical complex-scheme structure.
* `TauCeti.Toric.Fan.isOver_affineToricChartι`: affine chart inclusions are complex morphisms.
* `TauCeti.Toric.FanHom.isOver_algebraicMap`: toric maps are complex morphisms.
* `TauCeti.Toric.FanCat.overRealization`: the toric scheme functor from fans with lattices in
  `Type` to schemes over `Spec ℂ`.

## References

* W. Fulton, *Introduction to Toric Varieties*, §§1.4 and 2.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §§3.1 and 3.3.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe v

namespace TauCeti.Toric

variable {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}

namespace Fan

variable (Φ : Fan i)

/-- The compatible structure morphisms of the affine toric charts. -/
private noncomputable def structureCocone : Cocone Φ.affineToricDiagram where
  pt := Spec (.of ℂ)
  ι :=
    { app := fun σ ↦ Φ.affineToricChart σ ↘ Spec (.of ℂ)
      naturality := by
        intro τ σ h
        -- Pin the affine and constant-functor carriers before using the categorical unit law.
        change faceAffineToricSchemeMap Φ.lattice
          (Φ.isFaceOf_of_le σ.property τ.property (leOfHom h)) ≫ Spec.map _ = Spec.map _ ≫ 𝟙 _
        rw [Category.comp_id, faceAffineToricSchemeMap_def]
        exact comp_over (Spec.map (CommRingCat.ofHom
          (faceAffineCoordinateRingMap Φ.lattice
            (Φ.isFaceOf_of_le σ.property τ.property (leOfHom h))).toRingHom)) (Spec (.of ℂ)) }

/-- The structure morphism to `Spec ℂ` of the scheme of a finite fan. -/
noncomputable def algebraicRealizationStructureMap :
    Φ.algebraicRealization ⟶ Spec (.of ℂ) :=
  Φ.isColimitAffineToricCocone.desc (structureCocone Φ)

/-- The canonical structure over `Spec ℂ` on the scheme of a finite fan, induced by the
complex-algebra structures on its affine coordinate rings. -/
noncomputable instance algebraicRealizationOver :
    Φ.algebraicRealization.Over (Spec (.of ℂ)) :=
  OverClass.ofHom Φ.algebraicRealizationStructureMap

/-- The canonical complex structure morphism is the descended structure morphism. -/
theorem algebraicRealization_over :
    Φ.algebraicRealization ↘ Spec (.of ℂ) = Φ.algebraicRealizationStructureMap :=
  (rfl)

/-- Each affine toric chart inclusion respects the complex-scheme structures. -/
instance isOver_affineToricChartι (σ : Φ.cones) :
    (Φ.affineToricChartι σ).IsOver (Spec (.of ℂ)) where
  comp_over := by
    rw [algebraicRealization_over, specOverSpec_over]
    -- State the factorization on the chart carriers before rewriting their over-structures.
    have h : Φ.affineToricChartι σ ≫ Φ.algebraicRealizationStructureMap =
        Φ.affineToricChart σ ↘ Spec (.of ℂ) := by
      have h := Φ.isColimitAffineToricCocone.fac (structureCocone Φ) σ
      rw [affineToricCocone_ι_app] at h
      exact h
    simpa only [specOverSpec_over] using h

/-- Composing an affine chart inclusion with the global structure morphism gives the
structure morphism of the affine chart. -/
@[reassoc]
theorem affineToricChartι_comp_algebraicRealizationStructureMap (σ : Φ.cones) :
    Φ.affineToricChartι σ ≫ Φ.algebraicRealizationStructureMap =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing Φ.lattice σ.val))) := by
  rw [← algebraicRealization_over, ← specOverSpec_over]
  exact comp_over (Φ.affineToricChartι σ) (Spec (.of ℂ))

end Fan

namespace FanHom

variable {N' : Type} {V' : Type*} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
  {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'}

/-- The algebraic morphism induced by a fan morphism respects the complex-scheme structures. -/
instance isOver_algebraicMap (f : FanHom Φ Ψ) :
    f.algebraicMap.IsOver (Spec (.of ℂ)) where
  comp_over := by
    apply Fan.algebraicRealization_hom_ext Φ
    intro σ
    simp only [affineToricChartι_comp_algebraicMap_assoc, comp_over]
    rw [affineToricChartMap_def, affineToricSchemeMap_def]
    exact comp_over (Spec.map (CommRingCat.ofHom
      (affineCoordinateRingMap Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice
        _).toRingHom)) (Spec (.of ℂ))

/-- The algebraic morphism induced by a fan morphism commutes with the structure morphisms of the
two fan schemes to `Spec ℂ`. -/
@[reassoc (attr := simp)]
theorem algebraicMap_comp_algebraicRealizationStructureMap (f : FanHom Φ Ψ) :
    f.algebraicMap ≫ Ψ.algebraicRealizationStructureMap = Φ.algebraicRealizationStructureMap := by
  rw [← Fan.algebraicRealization_over, ← Fan.algebraicRealization_over]
  exact comp_over f.algebraicMap (Spec (.of ℂ))

end FanHom

namespace FanCat

/-- The toric scheme functor over `Spec ℂ`: a bundled fan with lattice in `Type` goes to its toric
scheme with its structure morphism, and a fan morphism to the induced morphism over `Spec ℂ`. -/
@[expose, simps! obj_left obj_hom map_left]
noncomputable def overRealization : FanCat.{0, v} ⥤ Over (Spec (.of ℂ)) :=
  algebraicRealization.toOver (Spec (.of ℂ)) (fun X ↦ X.fan.algebraicRealizationStructureMap)
    fun f ↦ f.hom.algebraicMap_comp_algebraicRealizationStructureMap

/-- On a fan morphism bundled with `FanCat.ofHom`, the toric scheme functor over `Spec ℂ` acts by
its algebraic map. The underlying morphism of `overRealization.map g` is
`g.hom.algebraicMap` by `Functor.toOver`, so this is `FanCat.hom_ofHom`. -/
theorem overRealization_map_ofHom_left {X Y : FanCat.{0, v}} (f : FanHom X.fan Y.fan) :
    (overRealization.map (ofHom f)).left = f.algebraicMap :=
  congrArg FanHom.algebraicMap (hom_ofHom f)

end FanCat

end TauCeti.Toric
