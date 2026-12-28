/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.TautologicalPoint

/-!
# Base change of the morphism of an isogeny

Let `φ : W₁ → W₂` be an isogeny of elliptic Weierstrass curves over a field `K`, and `f : K → L` a
homomorphism of fields. The base change of `φ` is an isogeny `φ.map f` of the curves `W₁.map f` and
`W₂.map f`. This file shows that its morphism of projective models lies over that of `φ`: the square
```
  projModel (W₁.map f) ⟶ projModel (W₂.map f)
          |                       |
          v                       v
     projModel W₁      ⟶     projModel W₂
```
commutes (`TauCeti.Isogeny.toProjModelHom_projModelBaseChange`). It suffices to compare the two
composites on the generic point of `projModel (W₁.map f)`, where they are the two maps
`K(W₂) → L(W₁)` on function fields.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry WeierstrassCurve

universe u

namespace TauCeti.Isogeny

variable {K L : Type u} [Field K] [Field L] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic]
  [W₂.IsElliptic]

/-- The morphism of an isogeny `φ` carries the generic point of the source to the generic point of
the target, along the pullback `φ^*` of rational functions. -/
@[reassoc]
private theorem SpecMap_algebraMap_tautologicalPoint_toProjModelHom
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    Spec.map (CommRingCat.ofHom (algebraMap W₁.toAffine.CoordinateRing W₁.toAffine.FunctionField)) ≫
        W₁.tautologicalPoint ≫ φ.toProjModelHom.hom =
      Spec.map (CommRingCat.ofHom (φ.fieldPullback : W₂.toAffine.FunctionField →+* _)) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap W₂.toAffine.CoordinateRing W₂.toAffine.FunctionField)) ≫
          W₂.tautologicalPoint := by
  rw [SpecMap_algebraMap_tautologicalPoint, reassoc_of% W₁.SpecMap_algebraMap_tautologicalPoint,
    ← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc]
  congr 2
  ext z
  simpa using projModelFunctionFieldEquiv_functionFieldMap_toProjModelHom φ
    (W₂.projModelFunctionFieldEquiv z)

/-- **The morphism of an isogeny commutes with base change**: for a homomorphism of fields `f`, the
morphism of projective models of `φ.map f` lies over the morphism of `φ`. -/
@[reassoc]
theorem toProjModelHom_projModelBaseChange (φ : Isogeny W₁.toAffine W₂.toAffine) (f : K →+* L) :
    (toProjModelHom (W₁ := W₁.map f) (W₂ := W₂.map f) (φ.map f)).hom ≫ W₂.projModelBaseChange f =
      W₁.projModelBaseChange f ≫ φ.toProjModelHom.hom := by
  let η := Spec.map (CommRingCat.ofHom (algebraMap (W₁.map f).toAffine.CoordinateRing
    (W₁.map f).toAffine.FunctionField)) ≫ (W₁.map f).tautologicalPoint
  have : IsDominant η := by
    simp only [η, SpecMap_algebraMap_tautologicalPoint]
    infer_instance
  have h : Spec.map (CommRingCat.ofHom ((φ.map f).fieldPullback :
        (W₂.map f).toAffine.FunctionField →+* (W₁.map f).toAffine.FunctionField)) ≫
        Spec.map (CommRingCat.ofHom (Affine.FunctionField.map W₂.toAffine f)) =
      Spec.map (CommRingCat.ofHom (Affine.FunctionField.map W₁.toAffine f)) ≫
        Spec.map (CommRingCat.ofHom (φ.fieldPullback : W₂.toAffine.FunctionField →+* _)) := by
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun r ↦ Spec.map (CommRingCat.ofHom r)) (map_fieldPullback_comp_map φ f)
  refine ext_of_isDominant η ?_
  simp only [η, Category.assoc, SpecMap_algebraMap_tautologicalPoint_projModelBaseChange_assoc,
    SpecMap_algebraMap_tautologicalPoint_projModelBaseChange,
    SpecMap_algebraMap_tautologicalPoint_toProjModelHom_assoc,
    SpecMap_algebraMap_tautologicalPoint_toProjModelHom, reassoc_of% h]

end TauCeti.Isogeny
