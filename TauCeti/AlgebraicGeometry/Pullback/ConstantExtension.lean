/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Pullback.FunctionField
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Parameter

/-!
# Extending the constants of a morphism

Let `K'/K` be a field extension, `f : X ⟶ Y` a morphism of `K`-schemes, and `X' = X ×_K K'`,
`Y' = Y ×_K K'` the base changes, given by cartesian squares (Mathlib's `CategoryTheory.IsPullback`)
along `Spec K' ⟶ Spec K` with projections `πX : X' ⟶ X` and `πY : Y' ⟶ Y`. A `K'`-morphism
`f' : X' ⟶ Y'` with `πY ∘ f' = f ∘ πX`, the base change `f_{K'}` of `f`, is the base change of
`f` along `πY`: the square formed by `πX`, `f'`, `f` and `πY` is cartesian. This holds for base
change along any morphism of base schemes `S' ⟶ S`. Hence every property of morphisms stable under
base change passes from `f` to `f'`; in particular `f'` is finite when `f` is.

When `X`, `Y`, `X'` and `Y'` are integral (as when `X` and `Y` are geometrically integral over `K`)
and the maps are dominant, the function fields are described by the fraction fields of tensor
products: `K(X')` is the fraction field of `K(X) ⊗[K] K'`
(`TauCeti.AlgebraicGeometry.isFractionRing_functionField_tensorProduct_of_isPullback`). This file
compares the function-field maps:

* `K(X')` is the compositum of the images of `K(X)` and `K(Y')`, for every `K'/K`, algebraic or
  not. Consequently `f'^* : K(Y') → K(X')` is finite, or separable, when `f^* : K(Y) → K(X)` is.
* When `K(X)/K(Y)` is algebraic, for instance when `f` is finite and dominant, the square of
  function fields is a pushout of commutative rings: multiplication is an isomorphism
  `K(Y') ⊗[K(Y)] K(X) ≅ K(X')`. This is the tensor presentation of the function field of a base
  changed finite cover, for an arbitrary (possibly transcendental) extension `K'/K`.

The degree of `f'` is that of `f`
(`AlgebraicGeometry.Scheme.RationalMap.topologicalDegree_eq_of_isPullback`), and the ramification
ideal sheaf of `f'` is the pullback of that of `f`
(`TauCeti.AlgebraicGeometry.comap_ramificationIdealSheaf`). When `f^*` is separable, so is `f'^*`,
and the ramification ideal sheaf of `f'` is then an effective Cartier divisor as soon as the
relative differentials of `X'` and `Y'` are invertible
(`TauCeti.AlgebraicGeometry.isEffectiveCartier_ramificationIdealSheaf_of_isSeparable`).

## Main results

* `TauCeti.AlgebraicGeometry.isPullback_of_isPullback_of_comp_eq`: the square of `πX`, `f'`, `f`
  and `πY` is cartesian.
* `TauCeti.AlgebraicGeometry.isFinite_of_isPullback_of_comp_eq`: `f'` is finite when `f` is.
* `TauCeti.AlgebraicGeometry.constantCompositum_functionField_eq_top_of_isPullback`:
  `K(X') = K(X) · K(Y')`.
* `TauCeti.AlgebraicGeometry.finite_functionFieldMap_of_isPullback` and
  `TauCeti.AlgebraicGeometry.isSeparable_functionField_of_isPullback`: finiteness and
  separability of `f'^*`.
* `TauCeti.AlgebraicGeometry.isPushout_functionFieldMap_of_isPullback`: the square of function
  fields is a pushout when `f^*` is integral.

## References

* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH), flat base change.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Section III.6.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

section Square

variable {S S' X Y X' Y' : Scheme.{u}} [X.Over S] [Y.Over S] [X'.Over S'] [Y'.Over S']
  {p : S' ⟶ S} {πX : X' ⟶ X} {πY : Y' ⟶ Y} {f : X ⟶ Y} [f.IsOver S] {f' : X' ⟶ Y'} [f'.IsOver S']
  (hX : IsPullback πX (X' ↘ S') (X ↘ S) p) (hY : IsPullback πY (Y' ↘ S') (Y ↘ S) p)
  (w : πX ≫ f = f' ≫ πY)

include hX hY w in
/-- **The base change of a morphism is a base change along the target's projection.** If
`X' = X ×_S S'` and `Y' = Y ×_S S'` along `p : S' ⟶ S`, and the `S'`-morphism `f' : X' ⟶ Y'`
satisfies `πY ∘ f' = f ∘ πX`, then the square formed by `πX`, `f'`, `f` and `πY` is cartesian:
`X' = X ×_Y Y'`. -/
theorem isPullback_of_isPullback_of_comp_eq : IsPullback πX f' f πY := by
  refine (IsPullback.of_right ?_ w.symm hY.flip).flip
  rw [comp_over, comp_over]
  exact hX.flip

include hX hY w in
/-- **A finite morphism stays finite after base change of the base scheme**, in particular after
extending the constants along a field extension `K'/K`: if `f` is finite, then so is `f'`. -/
theorem isFinite_of_isPullback_of_comp_eq [IsFinite f] : IsFinite f' :=
  MorphismProperty.of_isPullback (isPullback_of_isPullback_of_comp_eq hX hY w) ‹_›

end Square

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K']
  {X Y X' Y' : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  [X'.Over (Spec (.of K'))] [Y'.Over (Spec (.of K'))] {πX : X' ⟶ X} {πY : Y' ⟶ Y}
  (hX : IsPullback πX (X' ↘ Spec (.of K')) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
  (hY : IsPullback πY (Y' ↘ Spec (.of K')) (Y ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
  {f : X ⟶ Y} [f.IsOver (Spec (.of K))] {f' : X' ⟶ Y'} [f'.IsOver (Spec (.of K'))]
  (w : πX ≫ f = f' ≫ πY)

section FunctionField

variable [IsIntegral X] [IsIntegral Y] [IsIntegral X'] [IsIntegral Y']

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

include hX in
/-- The scalar towers making `K(X')` the fraction field of `K(X) ⊗[K] K'` through
`TauCeti.AlgebraicGeometry.functionFieldTensorProductMap`, compatibly with `πX^*` and with `K'`. -/
private theorem isFractionRing_functionFieldTensorProductMap [IsDominant πX] :
    letI := πX.functionFieldMap.hom.toAlgebra
    letI := (functionFieldTensorProductMap hX).toAlgebra
    IsFractionRing (X.functionField ⊗[K] K') X'.functionField ∧
      IsScalarTower X.functionField (X.functionField ⊗[K] K') X'.functionField ∧
      IsScalarTower K' (X.functionField ⊗[K] K') X'.functionField := by
  let := πX.functionFieldMap.hom.toAlgebra
  let := (functionFieldTensorProductMap hX).toAlgebra
  exact ⟨isFractionRing_functionField_tensorProduct_of_isPullback hX
      (functionFieldTensorProductMap_tmul hX),
    .of_algebraMap_eq fun a ↦ by simp [RingHom.algebraMap_toAlgebra],
    .of_algebraMap_eq fun c ↦ by simp [RingHom.algebraMap_toAlgebra]⟩

omit [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))] [X'.Over (Spec (.of K'))]
  [Y'.Over (Spec (.of K'))] [f.IsOver (Spec (.of K))] [f'.IsOver (Spec (.of K'))] in
include w in
/-- The two ways around the square of function fields agree: `f'^* ∘ πY^* = πX^* ∘ f^*`, so the
function fields form the scalar towers `K(Y) → K(X) → K(X')` and `K(Y) → K(Y') → K(X')`. -/
private theorem isScalarTower_functionField_of_comp_eq [IsDominant f] [IsDominant f']
    [IsDominant πX] [IsDominant πY] :
    letI := f.functionFieldMap.hom.toAlgebra
    letI := πY.functionFieldMap.hom.toAlgebra
    letI := f'.functionFieldMap.hom.toAlgebra
    letI := πX.functionFieldMap.hom.toAlgebra
    letI := (πX ≫ f).functionFieldMap.hom.toAlgebra
    IsScalarTower Y.functionField X.functionField X'.functionField ∧
      IsScalarTower Y.functionField Y'.functionField X'.functionField := by
  algebraize [f.functionFieldMap.hom, πY.functionFieldMap.hom, f'.functionFieldMap.hom,
    πX.functionFieldMap.hom, (πX ≫ f).functionFieldMap.hom]
  have h : (πX ≫ f).functionFieldMap = (f' ≫ πY).functionFieldMap := by simp only [w]
  exact ⟨.of_algebraMap_eq fun a ↦ by
      simp [RingHom.algebraMap_toAlgebra, Scheme.Hom.functionFieldMap_comp],
    .of_algebraMap_eq fun a ↦ by
      simpa [RingHom.algebraMap_toAlgebra, Scheme.Hom.functionFieldMap_comp] using congr($h a)⟩

include hX in
/-- **The function field of a base change is the compositum of the function fields.** Let
`X' = X ×_K K'` with `X'` integral, and let `f' : X' ⟶ Y'` be any dominant `K'`-morphism to an
integral `K'`-scheme. Then `K(X')` is generated by the images of `K(X)` (under `πX^*`) and of
`K(Y')` (under `f'^*`). The extension `K'/K` need not be algebraic. -/
theorem constantCompositum_functionField_eq_top_of_isPullback [IsDominant πX] [IsDominant f'] :
    letI := πX.functionFieldMap.hom.toAlgebra
    letI := f'.functionFieldMap.hom.toAlgebra
    constantCompositum X.functionField Y'.functionField X'.functionField = ⊤ := by
  let := πX.functionFieldMap.hom.toAlgebra
  let := f'.functionFieldMap.hom.toAlgebra
  let := (functionFieldTensorProductMap hX).toAlgebra
  obtain ⟨_, _, _⟩ := isFractionRing_functionFieldTensorProductMap hX
  have : IsScalarTower K' Y'.functionField X'.functionField :=
    .of_algebraMap_eq fun c ↦ (f'.functionFieldMap_algebraMap K' c).symm
  exact constantCompositum_eq_top_of_isScalarTower
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := K) (K := K'))

omit [Y.Over (Spec (.of K))] [f.IsOver (Spec (.of K))] in
include hX w in
/-- **Finite function-field extensions stay finite after extending the constants.** If
`f^* : K(Y) → K(X)` is finite, then so is `f'^* : K(Y') → K(X')`, for every field extension `K'/K`
and every integral `K'`-scheme `Y'` with a morphism `πY : Y' ⟶ Y` making the square commute. -/
theorem finite_functionFieldMap_of_isPullback [IsDominant f] [IsDominant f']
    (hf : f.functionFieldMap.hom.Finite) : f'.functionFieldMap.hom.Finite := by
  have : Surjective πX := MorphismProperty.of_isPullback hX.flip inferInstance
  have : IsDominant (f' ≫ πY) := w ▸ inferInstance
  have : IsDominant πY := .of_comp f' πY
  have hcomp := constantCompositum_functionField_eq_top_of_isPullback hX (f' := f')
  algebraize [f.functionFieldMap.hom, πY.functionFieldMap.hom, f'.functionFieldMap.hom,
    πX.functionFieldMap.hom, (πX ≫ f).functionFieldMap.hom]
  obtain ⟨_, _⟩ := isScalarTower_functionField_of_comp_eq w
  exact finiteDimensional_of_finiteDimensional_of_constantCompositum_eq_top Y.functionField hcomp

omit [Y.Over (Spec (.of K))] [f.IsOver (Spec (.of K))] in
include hX w in
/-- **Separable function-field extensions stay separable after extending the constants.** If
`K(X)` is separable over `K(Y)` along `f^*`, then `K(X')` is separable over `K(Y')` along `f'^*`,
for every field extension `K'/K` and every integral `K'`-scheme `Y'` with a morphism
`πY : Y' ⟶ Y` making the square commute. The extension `K(X)/K(Y)` need not be finite. -/
theorem isSeparable_functionField_of_isPullback [IsDominant f] [IsDominant f']
    (hf : letI := f.functionFieldMap.hom.toAlgebra
      Algebra.IsSeparable Y.functionField X.functionField) :
    letI := f'.functionFieldMap.hom.toAlgebra
    Algebra.IsSeparable Y'.functionField X'.functionField := by
  have : Surjective πX := MorphismProperty.of_isPullback hX.flip inferInstance
  have : IsDominant (f' ≫ πY) := w ▸ inferInstance
  have : IsDominant πY := .of_comp f' πY
  have hcomp := constantCompositum_functionField_eq_top_of_isPullback hX (f' := f')
  algebraize [f.functionFieldMap.hom, πY.functionFieldMap.hom, f'.functionFieldMap.hom,
    πX.functionFieldMap.hom, (πX ≫ f).functionFieldMap.hom]
  obtain ⟨_, _⟩ := isScalarTower_functionField_of_comp_eq w
  -- `K(X') = K(X) · K(Y')` is read as the compositum `K(Y') · K(X)` over `K(Y)`
  refine isSeparable_of_constantCompositum_eq_top (k := Y.functionField) (k' := X.functionField)
    (F := Y'.functionField) (F' := X'.functionField) ?_
  rw [constantCompositum_def]
  exact (constantCompositum_eq_top_iff_adjoin_range_eq_top _ _ _).mp hcomp

include hX hY w in
/-- **The function field of a base changed cover is a tensor product.** Let `f : X ⟶ Y` be a
dominant morphism of integral `K`-schemes such that `K(X)` is integral (equivalently algebraic)
over `K(Y)`, for instance a finite dominant morphism, and let `f' : X' ⟶ Y'` be its base change to a
field extension `K'/K`, with `X'` and `Y'` integral. Then the square of function fields formed by
`f^*`, `πY^*`, `πX^*` and `f'^*` is a pushout of commutative rings: multiplication is an
isomorphism `K(Y') ⊗[K(Y)] K(X) ≅ K(X')`. The extension `K'/K` need not be algebraic. -/
theorem isPushout_functionFieldMap_of_isPullback [IsDominant f] [IsDominant f'] [IsDominant πX]
    [IsDominant πY] (hf : f.functionFieldMap.hom.IsIntegral) :
    IsPushout f.functionFieldMap πY.functionFieldMap πX.functionFieldMap f'.functionFieldMap := by
  algebraize [f.functionFieldMap.hom, πY.functionFieldMap.hom, f'.functionFieldMap.hom,
    πX.functionFieldMap.hom, (πX ≫ f).functionFieldMap.hom]
  have : Algebra.IsIntegral Y.functionField X.functionField := ⟨hf⟩
  obtain ⟨_, _⟩ := isScalarTower_functionField_of_comp_eq w
  -- the `K`- and `K'`-structures of the four function fields
  have : IsScalarTower K Y.functionField X.functionField :=
    .of_algebraMap_eq fun c ↦ (f.functionFieldMap_algebraMap K c).symm
  let : Algebra K X'.functionField := ((algebraMap K' _).comp (algebraMap K K')).toAlgebra
  have : IsScalarTower K K' X'.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K X.functionField X'.functionField :=
    .of_algebraMap_eq fun c ↦ (functionFieldMap_algebraMap_of_isPullback hX c).symm
  have : IsScalarTower K' Y'.functionField X'.functionField :=
    .of_algebraMap_eq fun c ↦ (f'.functionFieldMap_algebraMap K' c).symm
  -- `K(Y')` and `K(X')` are the fraction fields of `K(Y) ⊗[K] K'` and `K(X) ⊗[K] K'`
  let := (functionFieldTensorProductMap hY).toAlgebra
  obtain ⟨_, _, _⟩ := isFractionRing_functionFieldTensorProductMap hY
  let := (functionFieldTensorProductMap hX).toAlgebra
  obtain ⟨_, _, _⟩ := isFractionRing_functionFieldTensorProductMap hX
  -- so multiplication `K(Y') ⊗[K(Y)] K(X) → K(X')` is an isomorphism
  let e := fractionFieldTowerTensorEquiv (k := K) (K := K') (E := Y.functionField)
    (F := X.functionField) (Q₁ := Y'.functionField) (Q₂ := X'.functionField)
    fun a ↦ (IsScalarTower.algebraMap_apply _ _ _ a).symm.trans
      (IsScalarTower.algebraMap_apply _ _ _ a)
  have : Algebra.IsPushout Y.functionField Y'.functionField X.functionField X'.functionField :=
    Algebra.IsPushout.of_equiv e <| RingHom.ext fun a ↦ by
      simp [e, Algebra.TensorProduct.right_algebraMap_apply]
  exact CommRingCat.isPushout_iff_isPushout.mpr this.symm

end FunctionField

end TauCeti.AlgebraicGeometry
