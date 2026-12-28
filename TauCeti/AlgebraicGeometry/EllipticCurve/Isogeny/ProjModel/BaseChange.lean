/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange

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

variable {K L : Type u} [Field K] [Field L]

/-- The generic point of the projective model of `W`, as a point with values in the function field
of the affine equation. -/
private noncomputable def genericSpecMap (W : WeierstrassCurve K) :
    Spec (.of W.toAffine.FunctionField) ⟶ W.projModel :=
  Spec.map (CommRingCat.ofHom (W.projModelFunctionFieldEquiv :
    W.projModel.functionField →+* W.toAffine.FunctionField)) ≫
      W.projModel.fromSpecStalk (genericPoint W.projModel)

variable {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]

private theorem genericSpecMap_comp_toProjModelHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    genericSpecMap W₁ ≫ φ.toProjModelHom.hom =
      Spec.map (CommRingCat.ofHom (φ.fieldPullback : W₂.toAffine.FunctionField →+* _)) ≫
        genericSpecMap W₂ := by
  rw [genericSpecMap, genericSpecMap, Category.assoc,
    ← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc]
  congr 2
  ext z
  simpa using projModelFunctionFieldEquiv_functionFieldMap_toProjModelHom φ
    (W₂.projModelFunctionFieldEquiv z)

private theorem genericSpecMap_comp_projModelBaseChange (W : WeierstrassCurve K) (f : K →+* L) :
    genericSpecMap (W.map f) ≫ W.projModelBaseChange f =
      Spec.map (CommRingCat.ofHom (Affine.FunctionField.map W.toAffine f)) ≫ genericSpecMap W := by
  rw [genericSpecMap, genericSpecMap, SpecMap_projModelFunctionFieldEquiv_fromSpecStalk,
    SpecMap_projModelFunctionFieldEquiv_fromSpecStalk, projModelPoint_projModelBaseChange,
    SpecMap_projModelPoint]
  refine (projModelPoint_eq_projModelPoint_iff_of_apply_eq (by simp)).mpr ⟨?_, ?_⟩
  · exact (Affine.FunctionField.map_comp_algebraMap W.toAffine f).symm
  · ext k
    fin_cases k <;> simp

/-- **The morphism of an isogeny commutes with base change**: for a homomorphism of fields `f`, the
morphism of projective models of `φ.map f` lies over the morphism of `φ`. -/
@[reassoc]
theorem toProjModelHom_projModelBaseChange (φ : Isogeny W₁.toAffine W₂.toAffine) (f : K →+* L) :
    (toProjModelHom (W₁ := W₁.map f) (W₂ := W₂.map f) (φ.map f)).hom ≫ W₂.projModelBaseChange f =
      W₁.projModelBaseChange f ≫ φ.toProjModelHom.hom := by
  have : IsDominant (genericSpecMap (W₁.map f)) := by
    rw [genericSpecMap]
    infer_instance
  refine ext_of_isDominant (genericSpecMap (W₁.map f)) ?_
  rw [← Category.assoc, genericSpecMap_comp_toProjModelHom, Category.assoc,
    genericSpecMap_comp_projModelBaseChange, ← Category.assoc (genericSpecMap _),
    genericSpecMap_comp_projModelBaseChange, Category.assoc, genericSpecMap_comp_toProjModelHom,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  exact congrArg (fun r ↦ Spec.map (CommRingCat.ofHom r) ≫ _) (map_fieldPullback_comp_map φ f)

end TauCeti.Isogeny
