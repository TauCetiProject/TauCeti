/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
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

* `AlgebraicGeometry.Scheme.germToFunctionField_baseRingToStructurePresheaf_app`: a scalar `r`,
  seen as a section over a nonempty open, has germ `r` in the function field.
* `TauCeti.AlgebraicGeometry.functionFieldMap_algebraMap_of_isPullback`: the pullback
  `π^* : K(X) → K(X')` is compatible with `K → K'`.
* `TauCeti.AlgebraicGeometry.functionFieldTensorProductMap`: the ring map
  `K(X) ⊗[K] K' → K(X')`, `a ⊗ c ↦ π^* a · c`.
* `TauCeti.AlgebraicGeometry.isFractionRing_functionField_tensorProduct_of_isPullback`: `K(X')` is
  the fraction field of `K(X) ⊗[K] K'`.

## References

* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH), flat base change.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme

/-- A scalar `r` of the base ring, seen as a section of the structure sheaf of an integral scheme
over a nonempty open, has germ `r` in the function field. -/
theorem germToFunctionField_baseRingToStructurePresheaf_app {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsIntegral X] (U : X.Opens) [Nonempty U] (r : R) :
    X.germToFunctionField U ((X.baseRingToStructurePresheaf R).app (op U) r) =
      algebraMap R X.functionField r := by
  rw [algebraMap_functionField_eq_baseRingToFunctionField,
    baseRingToFunctionField_eq_comp_appLE R X U, baseRingToStructurePresheaf_app_eq_appLE]
  simp

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K']
  {X X' : Scheme.{u}} [X.Over (Spec (.of K))] [X'.Over (Spec (.of K'))] {π : X' ⟶ X}
  [IsIntegral X] [IsIntegral X']
  (hX : IsPullback π (X' ↘ Spec (.of K')) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K K'))))

include hX in
/-- The pullback of rational functions `π^* : K(X) → K(X')` along the projection of a base change
`X' = X ×_K Spec K'` sends a scalar `c ∈ K` to its image in `K'`. -/
theorem functionFieldMap_algebraMap_of_isPullback [IsDominant π] (c : K) :
    π.functionFieldMap (algebraMap K X.functionField c) =
      algebraMap K' X'.functionField (algebraMap K K' c) := by
  have h := congr($(baseRingToStructurePresheaf_app_comp_appLE_of_isPullback hX
    (W := ⊤) (W' := ⊤) le_top).hom c)
  have h' := congr($(π.appLE_germToFunctionField ⊤ ⊤ le_top).hom
    ((X.baseRingToStructurePresheaf K).app (op ⊤) c))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h h'
  rw [← Scheme.germToFunctionField_baseRingToStructurePresheaf_app ⊤, ← h', h,
    Scheme.germToFunctionField_baseRingToStructurePresheaf_app]

/-- The ring map `K(X) ⊗[K] K' → K(X')`, `a ⊗ c ↦ π^* a · c`, for the projection
`π : X' ⟶ X` of a base change `X' = X ×_K Spec K'`. It makes `K(X')` the fraction field of
`K(X) ⊗[K] K'`
(`TauCeti.AlgebraicGeometry.isFractionRing_functionField_tensorProduct_of_isPullback`). -/
noncomputable def functionFieldTensorProductMap [IsDominant π] :
    X.functionField ⊗[K] K' →+* X'.functionField :=
  letI : Algebra K X'.functionField := ((algebraMap K' _).comp (algebraMap K K')).toAlgebra
  haveI : IsScalarTower K K' X'.functionField := .of_algebraMap_eq fun _ ↦ rfl
  (Algebra.TensorProduct.lift
    { π.functionFieldMap.hom with commutes' := functionFieldMap_algebraMap_of_isPullback hX }
    (IsScalarTower.toAlgHom K K' X'.functionField) fun _ _ ↦ .all _ _).toRingHom

/-- `TauCeti.AlgebraicGeometry.functionFieldTensorProductMap` sends `a ⊗ c` to `π^* a · c`. -/
@[simp]
theorem functionFieldTensorProductMap_tmul [IsDominant π] (a : X.functionField) (c : K') :
    functionFieldTensorProductMap hX (a ⊗ₜ c) =
      π.functionFieldMap a * algebraMap K' X'.functionField c := by
  simp [functionFieldTensorProductMap]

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
    congr($(baseRingToStructurePresheaf_app_comp_appLE_of_isPullback hX le_rfl).hom r).symm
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
    ((algebraMap Γ(X', π ⁻¹ᵁ U) X'.functionField).comp e.toRingHom).toAlgebra
  have : IsFractionRing (Γ(X, U) ⊗[K] K') X'.functionField :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := X'.functionField)
      (h := e.symm.toRingEquiv)).mp ‹_›
  refine isFractionRing_tensorProduct_of_isFractionRing_base_tensorProduct (A := Γ(X, U))
    fun a c ↦ ?_
  rw [h, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, Algebra.IsPushout.equiv_tmul, map_mul]
  congr 1
  · exact congr($(π.appLE_germToFunctionField U (π ⁻¹ᵁ U) le_rfl).hom a)
  · exact Scheme.germToFunctionField_baseRingToStructurePresheaf_app _ c

end TauCeti.AlgebraicGeometry
