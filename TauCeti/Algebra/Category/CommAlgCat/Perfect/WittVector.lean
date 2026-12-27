/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.WittVector
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.WittVector.BaseChange

/-!
# Witt vectors of perfect algebras under change of base

Let `S` be a perfect `R`-algebra of characteristic `p`. This file compares the functors `T ↦ W(T)`
from perfect `S`-algebras to `W(S)`-algebras and from perfect `R`-algebras to `W(R)`-algebras
(`CommAlgCat.wittVector`) along restriction of scalars, and tensor products over `W(S)` with tensor
products over `W(R)`. It also records when maps between tensor products with Witt vectors are
injective.

## Main results

* `TauCeti.CommAlgCat.isScalarTower_wittVector`, `TauCeti.CommAlgCat.toAlgHom_wittVector_eq`: for a
  perfect `S`-algebra `T`, the actions of `W(R)` and `W(S)` on `W(T)` are compatible, and the
  structure map `W(S) → W(T)` is `W` of the structure map of `T`.
* `TauCeti.CommAlgCat.restrictScalars_wittVector_map`: the maps `W(T) → W(T')` over `W(S)` and over
  `W(R)` agree.
* `TauCeti.CommAlgCat.cancelBaseChange_wittVector_tmul`: the isomorphism
  `W(T) ⊗ (W(S) ⊗ Q) ≃ W(T) ⊗ Q` is given by the structure map of `T`.
* `TauCeti.CommAlgCat.lTensor_span_natCast_subtype_injective`: `W(S) ⊗ (p) → W(S) ⊗ W(R)` is
  injective.
* `TauCeti.CommAlgCat.rTensor_wittVector_map_injective`: over a field `k`, the map
  `W(S) ⊗ Q → W(T) ⊗ Q` is injective for an injective map `S → T`.
-/

public section

open CategoryTheory TensorProduct CommAlgCat

universe u

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

local notation "𝕎" => WittVector p

namespace TauCeti.CommAlgCat

attribute [local instance] WittVector.mapAlgebra

/-- For a perfect `S`-algebra `T`, the action of `W(R)` on `W(T)` through `R → T` is the one through
`W(S)`. -/
theorem isScalarTower_wittVector {S : PerfectFpAlgCat.{u} p R}
    (T : PerfectFpAlgCat.{u} p S.obj) :
    letI : Algebra (𝕎 R) (𝕎 T.obj) :=
      WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
    IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) :=
  -- `R` acts on the restriction of `T` through `R → S`.
  letI : Algebra R T.obj := Algebra.compHom T.obj (algebraMap R S.obj)
  haveI : IsScalarTower R S.obj T.obj :=
    .of_algebraMap_eq (algebraMap_restrictScalarsObj (algebraMap R S.obj) T.obj)
  WittVector.isScalarTower_mapAlgebra

/-- For the action of `W(S)` on `W(T)` through `S → T`, the structure map `W(S) → W(T)` is `W`
applied to the structure map of `T`. -/
theorem toAlgHom_wittVector_eq {S : PerfectFpAlgCat.{u} p R}
    (T : PerfectFpAlgCat.{u} p S.obj) :
    letI : Algebra (𝕎 R) (𝕎 T.obj) :=
      WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
    haveI := isScalarTower_wittVector T
    IsScalarTower.toAlgHom (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) =
      ((wittVector p R).map (perfectStructureMap T).hom).hom := by
  let : Algebra (𝕎 R) (𝕎 T.obj) :=
    WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
  have : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) := isScalarTower_wittVector T
  have hST : algebraMap S.obj T.obj = (perfectStructureMap T).hom.hom.toRingHom :=
    RingHom.ext fun s ↦ (perfectStructureMap_hom_hom_apply T s).symm
  exact DFunLike.ext _ _ fun w ↦ (RingHom.congr_fun WittVector.algebraMap_mapAlgebra w).trans <|
    (congrArg (fun f ↦ WittVector.map f w) hST).trans
      (wittVector_map_hom_apply p (perfectStructureMap T).hom w).symm

/-- For a map `χ : T ⟶ T'` of perfect `S`-algebras, the map `W(T) → W(T')` of `W(S)`-algebras,
regarded as a map of `W(R)`-algebras, is `W` applied to the restriction of `χ` to `R`. -/
theorem restrictScalars_wittVector_map {S : PerfectFpAlgCat.{u} p R}
    {T T' : PerfectFpAlgCat.{u} p S.obj} (χ : T ⟶ T') :
    letI : Algebra (𝕎 R) (𝕎 T.obj) :=
      WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
    letI : Algebra (𝕎 R) (𝕎 T'.obj) :=
      WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T').obj
    haveI : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) := isScalarTower_wittVector T
    haveI : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T'.obj) := isScalarTower_wittVector T'
    letI φ : 𝕎 T.obj →ₐ[𝕎 S.obj] 𝕎 T'.obj := ((wittVector p S.obj).map χ.hom).hom
    φ.restrictScalars (𝕎 R) =
      ((wittVector p R).map ((perfectRestrictScalars (algebraMap R S.obj)).map χ).hom).hom := by
  let : Algebra (𝕎 R) (𝕎 T.obj) :=
    WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
  let : Algebra (𝕎 R) (𝕎 T'.obj) :=
    WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T').obj
  -- Restriction of scalars does not change the map of rings underlying `χ`.
  exact DFunLike.ext _ _ fun w ↦ (wittVector_map_hom_apply p χ.hom w).trans
    (wittVector_map_hom_apply p ((perfectRestrictScalars (algebraMap R S.obj)).map χ).hom w).symm

/-- `W(S) ⊗ (p) → W(S) ⊗ W(R)` is injective for a perfect `R`-algebra `S`. -/
theorem lTensor_span_natCast_subtype_injective (S : PerfectFpAlgCat.{u} p R) :
    Function.Injective ((Ideal.span {(p : 𝕎 R)}).subtype.lTensor (𝕎 S.obj)) :=
  Ideal.injectiveLTensorSubtype_iff.1 (injectiveLTensorSubtype_wittVector (S := S.obj))

/-- The isomorphism `W(T) ⊗ (W(S) ⊗ Q) ≃ W(T) ⊗ Q` sends `b ⊗ z` to `b` times the image of `z` under
the map `W(S) ⊗ Q → W(T) ⊗ Q` induced by the structure map of `T`. -/
theorem cancelBaseChange_wittVector_tmul {Q : Type*} [AddCommGroup Q]
    [Module (𝕎 R) Q] {S : PerfectFpAlgCat.{u} p R}
    (T : PerfectFpAlgCat.{u} p S.obj)
    (b : (wittVector p R).obj ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj)
    (z : 𝕎 S.obj ⊗[𝕎 R] Q) :
    letI : Algebra (𝕎 R) (𝕎 T.obj) :=
      WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
    haveI : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) := isScalarTower_wittVector T
    AlgebraTensorModule.cancelBaseChange (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) (𝕎 T.obj) Q (b ⊗ₜ z) =
      b • ((wittVector p R).map (perfectStructureMap T).hom).hom.toLinearMap.rTensor Q z := by
  let : Algebra (𝕎 R) (𝕎 T.obj) :=
    WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
  have h : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) := isScalarTower_wittVector T
  exact (AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor (B := 𝕎 T.obj) b z).trans
    (congrArg (fun φ : 𝕎 S.obj →ₐ[𝕎 R] 𝕎 T.obj ↦
      HSMul.hSMul (α := 𝕎 T.obj) b (φ.toLinearMap.rTensor Q z)) (toAlgHom_wittVector_eq T))

/-- Over a field `k`, an injective map `S → T` of perfect `k`-algebras of characteristic `p` induces
an injective map `W(S) ⊗ Q → W(T) ⊗ Q` for every `W(k)`-module `Q`. -/
theorem rTensor_wittVector_map_injective {k : Type u} [Field k] {S T : PerfectFpAlgCat.{u} p k}
    {f : S ⟶ T} (hf : Function.Injective f.hom.hom) (Q : Type*) [AddCommGroup Q] [Module (𝕎 k) Q] :
    Function.Injective (((wittVector p k).map f.hom).hom.toLinearMap.rTensor Q) := by
  have := S.property.perfectRing
  exact WittVector.rTensor_injective_of_eq_map S.property.natCast_eq_zero
    (f := (f.hom.hom : S.obj →+* T.obj)) hf (g := ((wittVector p k).map f.hom).hom.toLinearMap)
    (wittVector_map_hom_apply p f.hom) Q

end TauCeti.CommAlgCat
