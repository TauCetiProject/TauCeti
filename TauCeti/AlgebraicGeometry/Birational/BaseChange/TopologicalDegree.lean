/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Pullback.FunctionField
import TauCeti.RingTheory.TensorProduct.BaseChange.Algebra

/-!
# The topological degree after extension of the base field

Let `K'/K` be a field extension and `X' = X ×_K K'`, `Y' = Y ×_K K'` the base changes of integral
schemes `X`, `Y` over `K`, given by cartesian squares (Mathlib's `CategoryTheory.IsPullback`) along
`Spec K' ⟶ Spec K`, with `X'` and `Y'` integral (as when `X` and `Y` are geometrically integral).
Let `f : X ⤏ Y` be a dominant `K`-rational map.

The base change `f_{K'} : X' ⤏ Y'` has the topological degree of `f`: `e(f_{K'}) = e(f)`. Here
`f_{K'}` is given by its characterization, the dominant `K'`-rational map `f'` with
`πY ∘ f' = f ∘ πX` (`AlgebraicGeometry.Scheme.RationalMap.existsUnique_compHom_eq_comp`). Indeed
`K(X')` and `K(Y')` are the fraction fields of `K(X) ⊗[K] K'` and `K(Y) ⊗[K] K'`
(`TauCeti.AlgebraicGeometry.isFractionRing_functionField_tensorProduct_of_isPullback`), compatibly
with `f^*` and `f'^*`. The degree of the fraction fields is the rank of `K(X) ⊗[K] K'` over
`K(Y) ⊗[K] K'` (Mathlib's `IsFractionRing.finrank_eq`), which is the rank `[K(X) : f^*K(Y)]`, by
base change (Mathlib's `IsBaseChange.finrank_eq`). The ranks may be infinite, and then both degrees
are the junk value `0`, so no finiteness hypothesis is needed.

For an arbitrary dominant `K'`-rational map `f' : X' ⤏ Y'`, with `X` and `Y` locally of finite
type over `K`, the junk value is still detected: `e(f') = 0` exactly when `e(f) = 0`, since both
mean `dim X ≠ dim Y` (`AlgebraicGeometry.Scheme.RationalMap.topologicalDegree_eq_zero_iff`), and
extending the base field does not change the dimension
(`TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field`).

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.topologicalDegree_eq_of_isPullback`: `e(f_{K'}) = e(f)`.
* `AlgebraicGeometry.Scheme.RationalMap.topologicalDegree_eq_zero_iff_of_isPullback`:
  `e(f') = 0 ↔ e(f) = 0` for every dominant `K'`-rational map `f'`.
* `AlgebraicGeometry.Scheme.RationalMap.topologicalDegree_eq_of_isPullback_of_ne`:
  `e(f') = e(f)` for every dominant `K'`-rational map `f'` when `dim X ≠ dim Y`.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K']
  {X Y X' Y' : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  [X'.Over (Spec (.of K'))] [Y'.Over (Spec (.of K'))]
  [IsIntegral X] [IsIntegral Y] [IsIntegral X'] [IsIntegral Y']
  [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
  {πX : X' ⟶ X} {πY : Y' ⟶ Y}
  (hX : IsPullback πX (X' ↘ Spec (.of K')) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
  (hY : IsPullback πY (Y' ↘ Spec (.of K')) (Y ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
  (f : X ⤏ Y) [f.IsDominant] [f.IsOver (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))]
  (f' : X' ⤏ Y') [f'.IsDominant] [f'.IsOver (X' ↘ Spec (.of K')) (Y' ↘ Spec (.of K'))]

include hX hY in
/-- **The junk value of the topological degree is stable under extension of the base field.**
For a dominant `K`-rational map `f : X ⤏ Y` and a dominant `K'`-rational map `f' : X' ⤏ Y'`
between the base changes, for instance the base change `f_{K'}`, `e(f') = 0` exactly when
`e(f) = 0`: both mean `dim X ≠ dim Y`. -/
theorem RationalMap.topologicalDegree_eq_zero_iff_of_isPullback :
    f'.topologicalDegree = 0 ↔ f.topologicalDegree = 0 := by
  have : LocallyOfFiniteType (X' ↘ Spec (.of K')) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hX inferInstance
  have : LocallyOfFiniteType (Y' ↘ Spec (.of K')) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hY inferInstance
  rw [topologicalDegree_eq_zero_iff K' f', topologicalDegree_eq_zero_iff K f,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isPullback_Spec_map_of_field hX,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isPullback_Spec_map_of_field hY]

include hX hY in
/-- **`e(f_{K'}) = e(f)` when the dimensions differ.** If `dim X ≠ dim Y`, then a dominant
`K'`-rational map `f'` between the base changes, for instance the base change `f_{K'}`, has the
topological degree of `f`: both are the junk value `0`. -/
theorem RationalMap.topologicalDegree_eq_of_isPullback_of_ne
    (h : topologicalKrullDim X ≠ topologicalKrullDim Y) :
    f'.topologicalDegree = f.topologicalDegree := by
  have hf : f.topologicalDegree = 0 := (topologicalDegree_eq_zero_iff K f).mpr h
  rw [hf, topologicalDegree_eq_zero_iff_of_isPullback hX hY f f', hf]

include hX hY in
/-- **Positivity of the topological degree is stable under extension of the base field.**
`0 < e(f')` exactly when `0 < e(f)`: both mean `dim X = dim Y`. -/
theorem RationalMap.topologicalDegree_pos_iff_of_isPullback :
    0 < f'.topologicalDegree ↔ 0 < f.topologicalDegree := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero,
    Ne, Ne, topologicalDegree_eq_zero_iff_of_isPullback hX hY f f']

omit [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))] in
include hX hY in
/-- **The topological degree is invariant under extension of the base field**: `e(f_{K'}) = e(f)`.
Let `f : X ⤏ Y` be a dominant `K`-rational map and `f' : X' ⤏ Y'` a dominant `K'`-rational map
between the base changes with `πY ∘ f' = f ∘ πX`, that is, the base change `f_{K'}`. Then `f'` and
`f` have the same topological degree. -/
theorem RationalMap.topologicalDegree_eq_of_isPullback [IsDominant πX]
    (hf' : f'.compHom πY = πX.toRationalMap.comp f) :
    f'.topologicalDegree = f.topologicalDegree := by
  have : Surjective πY := MorphismProperty.of_isPullback hY.flip inferInstance
  -- `f'^* ∘ πY^* = πX^* ∘ f^*`
  have hcomm (a : Y.functionField) :
      f'.functionFieldMap (πY.functionFieldMap a) = πX.functionFieldMap (f.functionFieldMap a) := by
    have h := functionFieldMap_congr ((comp_toRationalMap f' πY).trans hf')
    rw [functionFieldMap_comp, functionFieldMap_comp, Hom.functionFieldMap_toRationalMap,
      Hom.functionFieldMap_toRationalMap] at h
    exact ConcreteCategory.congr_hom h a
  -- `K(Y') ⊆ K(X')` are the fraction fields of `K(Y) ⊗[K] K' ⊆ K(X) ⊗[K] K'`
  algebraize [f.functionFieldMap.hom, f'.functionFieldMap.hom]
  have : IsScalarTower K Y.functionField X.functionField := .of_algebraMap_eq fun c ↦
    (f.functionFieldMap_algebraMap K c).symm
  let : Algebra (Y.functionField ⊗[K] K') Y'.functionField :=
    (TauCeti.AlgebraicGeometry.functionFieldTensorProductMap hY).toAlgebra
  let : Algebra (X.functionField ⊗[K] K') X'.functionField :=
    (TauCeti.AlgebraicGeometry.functionFieldTensorProductMap hX).toAlgebra
  have := TauCeti.AlgebraicGeometry.isFractionRing_functionField_tensorProduct_of_isPullback hY
    (TauCeti.AlgebraicGeometry.functionFieldTensorProductMap_tmul hY)
  have := TauCeti.AlgebraicGeometry.isFractionRing_functionField_tensorProduct_of_isPullback hX
    (TauCeti.AlgebraicGeometry.functionFieldTensorProductMap_tmul hX)
  let := TauCeti.baseChangeTensorAlgebra K Y.functionField X.functionField K'
  let : Algebra (Y.functionField ⊗[K] K') X'.functionField :=
    ((algebraMap (X.functionField ⊗[K] K') X'.functionField).comp
      (algebraMap (Y.functionField ⊗[K] K') (X.functionField ⊗[K] K'))).toAlgebra
  have : IsScalarTower (Y.functionField ⊗[K] K') (X.functionField ⊗[K] K') X'.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (Y.functionField ⊗[K] K') Y'.functionField X'.functionField := by
    refine .of_algebraMap_eq' (Algebra.TensorProduct.ringHom_ext (RingHom.ext fun a ↦ ?_)
      (RingHom.ext fun c ↦ ?_))
    · simp [RingHom.algebraMap_toAlgebra, hcomm]
    · simpa [RingHom.algebraMap_toAlgebra] using (f'.functionFieldMap_algebraMap K' c).symm
  have : NoZeroDivisors (Y.functionField ⊗[K] K') :=
    (IsFractionRing.injective (Y.functionField ⊗[K] K') Y'.functionField).noZeroDivisors _
      (map_zero _) (map_mul _)
  rw [topologicalDegree_def, topologicalDegree_def,
    ← Algebra.finrank_eq_of_equiv_equiv f'.functionFieldMap.hom.rangeRestrictFieldEquiv (.refl _)
      (by ext; simp [Subfield.algebraMap_ofSubfield, RingHom.algebraMap_toAlgebra]),
    ← Algebra.finrank_eq_of_equiv_equiv f.functionFieldMap.hom.rangeRestrictFieldEquiv (.refl _)
      (by ext; simp [Subfield.algebraMap_ofSubfield, RingHom.algebraMap_toAlgebra]),
    IsFractionRing.finrank_eq (Y.functionField ⊗[K] K') Y'.functionField
      (X.functionField ⊗[K] K') X'.functionField]
  -- `K(X) ⊗[K] K'` is the base change of `K(X)` from `K(Y)` to `K(Y) ⊗[K] K'`
  have := TauCeti.isScalarTower_baseChangeTensorAlgebra (F := K) (C := Y.functionField)
    (k := X.functionField) (R := K')
  exact TauCeti.isPushout_baseChangeTensorAlgebra.out.finrank_eq

end AlgebraicGeometry.Scheme

