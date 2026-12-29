/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.Sections.BaseChange
import TauCeti.RingTheory.TensorProduct.FractionRing

/-!
# The function field of a base change along a field extension

Let `K'/K` be a field extension, `X` an integral scheme over `K`, and `X' = X ×_K Spec K'` its base
change, given by a cartesian square (Mathlib's `CategoryTheory.IsPullback`) along
`Spec K' ⟶ Spec K` with projection `π : X' ⟶ X`. Suppose that `X'` is integral, as it is when `X`
is geometrically integral. Then `K(X')` is the fraction field of `K(X) ⊗[K] K'`, through the map
`a ⊗ c ↦ π^* a · c`. This holds for every extension `K'/K`, algebraic or not, and needs no
finiteness hypothesis on `X`.

The proof works on a nonempty affine open `U` of `X`. Flat base change for sections
(`TauCeti.AlgebraicGeometry.isPushout_baseRingToStructurePresheaf_app_of_flat`) identifies
`Γ(X', π⁻¹ U)` with `Γ(X, U) ⊗[K] K'`. Since `π⁻¹ U` is a nonempty affine open of the integral
scheme `X'`, the function field `K(X')` is the fraction field of `Γ(X, U) ⊗[K] K'`, and hence of its
localization `K(X) ⊗[K] K'`
(`TauCeti.isFractionRing_tensorProduct_of_isFractionRing_base_tensorProduct`).

This describes the function field of the base change beyond algebraic extensions, where
`TauCeti.AlgebraicGeometry.nonempty_functionField_algEquiv_of_isPullback` identifies it with a
constant field extension. It is what compares the degree `[K(X) : K(Y)]` of a dominant rational
map with the degree of its base change.

## Main declarations

* `TauCeti.AlgebraicGeometry.functionFieldTensorProductMap`: the ring map
  `K(X) ⊗[K] K' → K(X')`, `a ⊗ c ↦ π^* a · c`.
* `TauCeti.AlgebraicGeometry.isFractionRing_functionField_tensorProduct_of_isPullback`: `K(X')` is
  the fraction field of `K(X) ⊗[K] K'`.
* `TauCeti.AlgebraicGeometry.functionFieldTensorProductEquiv`: for `K'/K` algebraic, the
  isomorphism of `K'`-algebras `K(X) ⊗[K] K' ≃ K(X')`, `a ⊗ c ↦ π^* a · c`.

## References

* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH), flat base change.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

section TensorProductMap

variable {K K' : Type u} [CommRing K] [CommRing K'] [Algebra K K']
  {X X' : Scheme.{u}} [X.Over (Spec (.of K))] [X'.Over (Spec (.of K'))] {π : X' ⟶ X}
  [IsIntegral X] [IsIntegral X']
  (hX : CommSq π (X' ↘ Spec (.of K')) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K K'))))

/-- For a dominant morphism `π : X' ⟶ X` over `Spec K' ⟶ Spec K`, the ring map
`K(X) ⊗[K] K' → K(X')`, sending `a ⊗ c` to `π^* a · c`. -/
noncomputable def functionFieldTensorProductMap [IsDominant π] :
    X.functionField ⊗[K] K' →+* X'.functionField :=
  letI : Algebra K X'.functionField := ((algebraMap K' _).comp (algebraMap K K')).toAlgebra
  haveI : IsScalarTower K K' X'.functionField := .of_algebraMap_eq fun _ ↦ rfl
  (Algebra.TensorProduct.lift
    { π.functionFieldMap.hom with
      commutes' := π.functionFieldMap_algebraMap_of_comp_eq hX.w }
    (IsScalarTower.toAlgHom K K' X'.functionField) fun _ _ ↦ .all _ _).toRingHom

/-- `TauCeti.AlgebraicGeometry.functionFieldTensorProductMap` sends `a ⊗ c` to `π^* a · c`. -/
@[simp]
theorem functionFieldTensorProductMap_tmul [IsDominant π] (a : X.functionField) (c : K') :
    functionFieldTensorProductMap hX (a ⊗ₜ c) =
      π.functionFieldMap a * algebraMap K' X'.functionField c := by
  simp [functionFieldTensorProductMap]

end TensorProductMap

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K']
  {X X' : Scheme.{u}} [X.Over (Spec (.of K))] [X'.Over (Spec (.of K'))] {π : X' ⟶ X}
  [IsIntegral X] [IsIntegral X']
  (hX : IsPullback π (X' ↘ Spec (.of K')) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K K'))))

include hX in
/-- **The function field of a base change along a field extension.** Let `X' = X ×_K Spec K'`
be the base change of an integral scheme `X` along a field extension `K'/K`, with `X'` integral.
Then `K(X')` is the fraction field of `K(X) ⊗[K] K'`, for any algebra structure acting by
`a ⊗ c ↦ π^* a · c` (such as `TauCeti.AlgebraicGeometry.functionFieldTensorProductMap`). The
extension `K'/K` need not be algebraic. -/
theorem isFractionRing_functionField_tensorProduct_of_isPullback [IsDominant π]
    [Algebra (X.functionField ⊗[K] K') X'.functionField]
    (h : ∀ (a : X.functionField) (c : K'), algebraMap _ X'.functionField (a ⊗ₜ[K] c) =
      π.functionFieldMap a * algebraMap K' X'.functionField c) :
    IsFractionRing (X.functionField ⊗[K] K') X'.functionField := by
  -- a nonempty affine open `U` of `X`, and its preimage, a nonempty affine open of `X'`
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  replace hU : IsAffineOpen U := hU
  have : IsAffineHom π := MorphismProperty.of_isPullback hX.flip inferInstance
  have hV : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
  -- flat base change: `Γ(X', π⁻¹ U) = Γ(X, U) ⊗[K] K'`
  let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let : Algebra K' Γ(X', π ⁻¹ᵁ U) :=
    ((X'.baseRingToStructurePresheaf K').app (op (π ⁻¹ᵁ U))).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(X', π ⁻¹ᵁ U) := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  let : Algebra K Γ(X', π ⁻¹ᵁ U) := ((algebraMap K' _).comp (algebraMap K K')).toAlgebra
  have : IsScalarTower K K' Γ(X', π ⁻¹ᵁ U) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K Γ(X, U) Γ(X', π ⁻¹ᵁ U) := .of_algebraMap_eq fun r ↦
    (Scheme.baseRingToStructurePresheaf_app_comp_appLE_apply hX.w (W := U) le_rfl r).symm
  have : IsScalarTower K Γ(X, U) X.functionField := .of_algebraMap_eq fun r ↦
    (Scheme.germToFunctionField_baseRingToStructurePresheaf_app U r).symm
  have : Algebra.IsPushout K Γ(X, U) K' Γ(X', π ⁻¹ᵁ U) :=
    CommRingCat.isPushout_iff_isPushout.mp
      (isPushout_baseRingToStructurePresheaf_app_of_flat hX hU.isCompact hU.isQuasiSeparated rfl)
  let e := Algebra.IsPushout.equiv K Γ(X, U) K' Γ(X', π ⁻¹ᵁ U)
  -- so `K(X')` is the fraction field of `Γ(X, U) ⊗[K] K'`, and then of its localization
  -- `K(X) ⊗[K] K'`
  have : IsDomain (Γ(X, U) ⊗[K] K') := e.toMulEquiv.isDomain
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := functionField_isFractionRing_of_isAffineOpen X' _ hV
  let : Algebra (Γ(X, U) ⊗[K] K') X'.functionField :=
    ((algebraMap Γ(X', π ⁻¹ᵁ U) X'.functionField).comp (e : _ →+* _)).toAlgebra
  have : IsFractionRing (Γ(X, U) ⊗[K] K') X'.functionField :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := X'.functionField)
      (h := e.symm.toRingEquiv)).mp ‹_›
  refine isFractionRing_tensorProduct_of_isFractionRing_base_tensorProduct (A := Γ(X, U))
    fun a c ↦ ?_
  simp only [h, e, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, RingHom.coe_coe,
    Algebra.IsPushout.equiv_tmul, map_mul]
  congr 1
  · exact congr($(π.appLE_germToFunctionField U (π ⁻¹ᵁ U) le_rfl).hom a)
  · exact Scheme.germToFunctionField_baseRingToStructurePresheaf_app _ c

/-- For an algebraic extension `K'/K`, the map `K(X) ⊗[K] K' → K(X')` is bijective: the tensor
product is already a field, so it is equal to its fraction field `K(X')`. -/
private theorem bijective_functionFieldTensorProductMap [IsDominant π] [Algebra.IsAlgebraic K K'] :
    Function.Bijective (functionFieldTensorProductMap hX.toCommSq) := by
  let := (functionFieldTensorProductMap hX.toCommSq).toAlgebra
  have := isFractionRing_functionField_tensorProduct_of_isPullback hX
    (functionFieldTensorProductMap_tmul hX.toCommSq)
  have hinj := IsFractionRing.injective (X.functionField ⊗[K] K') X'.functionField
  have := hinj.isDomain
  exact ⟨hinj, IsFractionRing.surjective_iff_isField.mpr
    (Algebra.TensorProduct.isField_of_isAlgebraic K _ _ (.inr inferInstance))⟩

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- **The function field of a base change along an algebraic extension is a tensor product.** For
the base change `π : X' ⟶ X` of an integral `K`-scheme `X` along an algebraic field extension
`K'/K`, with `X'` integral, the map `K(X) ⊗[K] K' → K(X')`, `a ⊗ c ↦ π^* a · c`, is an isomorphism
of `K'`-algebras: `K(X) ⊗[K] K'` is already a field. -/
noncomputable def functionFieldTensorProductEquiv [IsDominant π] [Algebra.IsAlgebraic K K'] :
    X.functionField ⊗[K] K' ≃ₐ[K'] X'.functionField :=
  .ofCommutes (e := .ofBijective _ (bijective_functionFieldTensorProductMap hX)) fun c ↦ by
    rw [Algebra.TensorProduct.right_algebraMap_apply, RingEquiv.ofBijective_apply,
      functionFieldTensorProductMap_tmul, map_one, one_mul]

/-- `TauCeti.AlgebraicGeometry.functionFieldTensorProductEquiv` sends `a ⊗ c` to `π^* a · c`. -/
@[simp]
theorem functionFieldTensorProductEquiv_tmul [IsDominant π] [Algebra.IsAlgebraic K K']
    (a : X.functionField) (c : K') :
    functionFieldTensorProductEquiv hX (a ⊗ₜ c) =
      π.functionFieldMap a * algebraMap K' X'.functionField c := by
  rw [functionFieldTensorProductEquiv, AlgEquiv.ofCommutes_apply, RingEquiv.ofBijective_apply,
    functionFieldTensorProductMap_tmul]

end TauCeti.AlgebraicGeometry
