/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.Map
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits

/-!
# Quaternions over the finite adeles, place by place

Let `K` be the fraction field of a Dedekind domain `R`, for example a number field with its ring of
integers, let `𝔸ᶠ` be its ring of finite adeles, and let `a, b ∈ K`. A quaternion of `ℍ[𝔸ᶠ,a,b]` has
a component in `ℍ[K_v,a,b]` at every finite place `v`, and it is determined by its components. This
file places a quaternion of `ℍ[K_v,a,b]` at the single place `v`, with component `1` at the other
places. On unit groups this embeds the group of local points of the multiplicative group of
`ℍ[K,a,b]` into the group of its finite adelic points, as
`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL` does for `GL_n`. The reduced norm is
compatible with this embedding.

The component at `v` is written as `TauCeti.QuaternionAlgebra.map` along the projection
`IsDedekindDomain.FiniteAdeleRing.proj K v`. By definition of `𝔸ᶠ` as a restricted product this is
`TauCeti.QuaternionAlgebra.evalRestrictedProduct v`, but the lemmas about the latter do not rewrite
terms over `𝔸ᶠ`, whose definition `simp` and `rw` do not unfold.

## Main definitions

* `TauCeti.QuaternionAlgebra.ofAdicCompletion`, `TauCeti.QuaternionAlgebra.unitsOfAdicCompletion`:
  a quaternion, or a unit, placed at a finite place.
* `TauCeti.QuaternionAlgebra.finiteAdelicUnitEmbedding`: the diagonal map
  `ℍ[K,a,b]ˣ → ℍ[𝔸ᶠ,a,b]ˣ`.

## Main results

* `TauCeti.QuaternionAlgebra.map_proj_ofAdicCompletion_self`,
  `TauCeti.QuaternionAlgebra.map_proj_ofAdicCompletion_of_ne`: the components of a quaternion placed
  at `v`.
* `TauCeti.QuaternionAlgebra.units_map_normFormMonoidHom_unitsOfAdicCompletion`: the reduced norm of
  a unit placed at `v`.
* `TauCeti.QuaternionAlgebra.finiteAdelicUnitEmbedding_injective`: the diagonal map is injective if
  `R` is not a field.
-/

public section

noncomputable section

open IsDedekindDomain
open scoped Quaternion
open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (a b : K) (v : HeightOneSpectrum R)

/-! ### Local points in the finite adelic points -/

/-- The quaternion over the finite adeles with **component `x` at the place `v`** and `1` at every
other place, as a multiplicative map. -/
def ofAdicCompletion :
    ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b] →*
      ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b] where
  toFun x := ⟨FiniteAdeleRing.ofAdicCompletion K v x.re, FiniteAdeleRing.single K v x.imI,
    FiniteAdeleRing.single K v x.imJ, FiniteAdeleRing.single K v x.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> refine FiniteAdeleRing.ext K fun w ↦ ?_ <;>
      rcases eq_or_ne w v with rfl | h <;>
      simp [FiniteAdeleRing.algebraMap_apply_eq_algebraMap, -FiniteAdeleRing.algebraMap_apply, *]

/-- The coordinates of a quaternion placed at `v`. -/
theorem ofAdicCompletion_apply (x : ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b]) :
    ofAdicCompletion a b v x =
      ⟨FiniteAdeleRing.ofAdicCompletion K v x.re, FiniteAdeleRing.single K v x.imI,
        FiniteAdeleRing.single K v x.imJ, FiniteAdeleRing.single K v x.imK⟩ :=
  (rfl)

/-- The component at `v` of the quaternion `x` placed at `v` is `x`. -/
@[simp]
theorem map_proj_ofAdicCompletion_self
    (x : ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b]) :
    map _ _ _ (FiniteAdeleRing.proj K v : FiniteAdeleRing R K →+* v.adicCompletion K)
      (by rw [RingHom.coe_coe, AlgHomClass.commutes]) (map_zero _)
      (by rw [RingHom.coe_coe, AlgHomClass.commutes])
      (ofAdicCompletion a b v x) = x := by
  ext <;> simp [ofAdicCompletion_apply]

variable {v} in
/-- The component at `w ≠ v` of a quaternion placed at `v` is `1`. -/
@[simp]
theorem map_proj_ofAdicCompletion_of_ne {w : HeightOneSpectrum R} (h : w ≠ v)
    (x : ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b]) :
    map _ _ _ (FiniteAdeleRing.proj K w : FiniteAdeleRing R K →+* w.adicCompletion K)
      (by rw [RingHom.coe_coe, AlgHomClass.commutes]) (map_zero _)
      (by rw [RingHom.coe_coe, AlgHomClass.commutes])
      (ofAdicCompletion a b v x) =
        (1 : ℍ[w.adicCompletion K,algebraMap K _ a,algebraMap K _ b]) := by
  ext <;> simp [ofAdicCompletion_apply, h]

/-- Placing a quaternion at `v` is injective. -/
theorem ofAdicCompletion_injective : Function.Injective (ofAdicCompletion a b v) :=
  Function.LeftInverse.injective (map_proj_ofAdicCompletion_self a b v)

/-- The reduced norm of a quaternion placed at `v` is its reduced norm placed at `v`. -/
@[simp]
theorem normForm_ofAdicCompletion
    (x : ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b]) :
    normForm _ 0 _ (ofAdicCompletion a b v x) =
      FiniteAdeleRing.ofAdicCompletion K v (normForm _ 0 _ x) := by
  refine FiniteAdeleRing.ext K fun w ↦ ?_
  rcases eq_or_ne w v with rfl | h <;>
    simp [normForm_apply_coordinates, ofAdicCompletion_apply,
      FiniteAdeleRing.algebraMap_apply_eq_algebraMap, -FiniteAdeleRing.algebraMap_apply, *]

/-- **The local points inside the finite adelic points**: the unit of `ℍ[𝔸ᶠ,a,b]` with component `u`
at the place `v` and `1` at every other place. -/
def unitsOfAdicCompletion :
    ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b]ˣ →*
      ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ :=
  Units.map (ofAdicCompletion a b v)

/-- The quaternion underlying `unitsOfAdicCompletion a b v u` is `u` placed at `v`. -/
@[simp]
theorem coe_unitsOfAdicCompletion
    (u : ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b]ˣ) :
    (unitsOfAdicCompletion a b v u : ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]) =
      ofAdicCompletion a b v u :=
  (rfl)

/-- The embedding of the local points into the finite adelic points is injective. -/
theorem unitsOfAdicCompletion_injective : Function.Injective (unitsOfAdicCompletion a b v) :=
  Units.map_injective (ofAdicCompletion_injective a b v)

/-- A scalar unit placed at `v` is the scalar unit of the finite idele placed at `v`. -/
@[simp]
theorem unitsOfAdicCompletion_algebraMap (z : (v.adicCompletion K)ˣ) :
    unitsOfAdicCompletion a b v (Units.map (algebraMap (v.adicCompletion K)
        ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b] : v.adicCompletion K →* _) z) =
      Units.map (algebraMap (FiniteAdeleRing R K)
        ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b] : FiniteAdeleRing R K →* _)
          (FiniteAdeleRing.unitsOfAdicCompletion K v z) := by
  ext <;> simp [ofAdicCompletion_apply, algebraMap_eq]

/-- **The reduced norm of a unit placed at `v`** is the finite idele with component its reduced norm
at `v`. -/
@[simp]
theorem units_map_normFormMonoidHom_unitsOfAdicCompletion
    (u : ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b]ˣ) :
    Units.map (normFormMonoidHom _ 0 _) (unitsOfAdicCompletion a b v u) =
      FiniteAdeleRing.unitsOfAdicCompletion K v (Units.map (normFormMonoidHom _ 0 _) u) :=
  Units.ext <| by simp

variable (R)

/-! ### The finite adelic diagonal -/

/-- The diagonal map `Dˣ → ℍ[𝔸ᶠ,a,b]ˣ` for `D = ℍ[K,a,b]`, where `𝔸ᶠ` is the ring of finite adeles
of `K` with respect to `R`. -/
def finiteAdelicUnitEmbedding :
    ℍ[K,a,b]ˣ →* ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ :=
  Units.map (map a 0 b (algebraMap K (FiniteAdeleRing R K)) rfl (map_zero _) rfl).toMonoidHom

/-- The diagonal map applies `K → 𝔸ᶠ` to the coordinates. -/
@[simp]
theorem coe_finiteAdelicUnitEmbedding (γ : ℍ[K,a,b]ˣ) :
    (finiteAdelicUnitEmbedding R a b γ :
        ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]) =
      map a 0 b (algebraMap K (FiniteAdeleRing R K)) rfl (map_zero _) rfl γ :=
  (rfl)

/-- When `R` is not a field, the diagonal map `ℍ[K,a,b]ˣ → ℍ[𝔸ᶠ,a,b]ˣ` is injective. -/
theorem finiteAdelicUnitEmbedding_injective (hR : ¬IsField R) :
    Function.Injective (finiteAdelicUnitEmbedding R a b) :=
  Units.map_injective <| (map_injective_iff ..).mpr (FiniteAdeleRing.algebraMap_injective K hR)

/-- The diagonal image of a scalar `c ∈ Kˣ` is the principal finite idele of `c`, as a scalar. -/
@[simp]
theorem finiteAdelicUnitEmbedding_unitsMap_algebraMap (c : Kˣ) :
    finiteAdelicUnitEmbedding R a b (Units.map (algebraMap K ℍ[K,a,b] : K →* _) c) =
      Units.map (algebraMap (FiniteAdeleRing R K)
        ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b] : FiniteAdeleRing R K →* _)
          (FiniteAdeleRing.unitEmbedding R K c) := by
  ext <;> simp [algebraMap_eq]

end TauCeti.QuaternionAlgebra
