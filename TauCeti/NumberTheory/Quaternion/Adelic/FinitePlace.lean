/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.RestrictedProduct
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

## Main definitions

* `TauCeti.QuaternionAlgebra.finiteAdeleProj`: the component at a finite place.
* `TauCeti.QuaternionAlgebra.ofAdicCompletion`, `TauCeti.QuaternionAlgebra.unitsOfAdicCompletion`:
  a quaternion, or a unit, placed at a finite place.

## Main results

* `TauCeti.QuaternionAlgebra.ext_finiteAdeleProj`: a quaternion over the finite adeles is determined
  by its components.
* `TauCeti.QuaternionAlgebra.finiteAdeleProj_ofAdicCompletion_self`,
  `TauCeti.QuaternionAlgebra.finiteAdeleProj_ofAdicCompletion_of_ne`: the components of a quaternion
  placed at `v`.
* `TauCeti.QuaternionAlgebra.units_map_normFormMonoidHom_unitsOfAdicCompletion`: the reduced norm of
  a unit placed at `v`.
-/

public section

noncomputable section

open IsDedekindDomain
open scoped Quaternion
open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (a b : K) (v : HeightOneSpectrum R)

/-- The component at the finite place `v` of a quaternion over the finite adeles. This is
`TauCeti.QuaternionAlgebra.evalRestrictedProduct` for the restricted product `𝔸ᶠ`, with values in
the quaternion algebra over `K_v` with the parameters `a` and `b`. -/
def finiteAdeleProj :
    ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b] →+*
      ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b] :=
  -- `FiniteAdeleRing R K` is by definition the restricted product of the completions
  evalRestrictedProduct v

/-- The component at `v` is the component of a quaternion over a restricted product. -/
theorem finiteAdeleProj_eq_evalRestrictedProduct :
    finiteAdeleProj a b v = (evalRestrictedProduct v :
      ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b] →+*
        ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b]) :=
  (rfl)

/-- The component at `v` is read off the coordinates. -/
theorem finiteAdeleProj_apply
    (x : ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]) :
    finiteAdeleProj a b v x = ⟨x.re v, x.imI v, x.imJ v, x.imK v⟩ :=
  QuaternionAlgebra.ext (re_evalRestrictedProduct v x) (imI_evalRestrictedProduct v x)
    (imJ_evalRestrictedProduct v x) (imK_evalRestrictedProduct v x)

variable {a b} in
/-- A quaternion over the finite adeles is determined by its components. -/
theorem ext_finiteAdeleProj
    {x y : ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]}
    (h : ∀ v, finiteAdeleProj a b v x = finiteAdeleProj a b v y) : x = y :=
  ext_evalRestrictedProduct h

/-- The reduced norm of the component at `v` is the component at `v` of the reduced norm. -/
theorem normForm_finiteAdeleProj
    (x : ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]) :
    normForm _ 0 _ (finiteAdeleProj a b v x) = normForm _ 0 _ x v := by
  simp [finiteAdeleProj_apply, normForm_apply, FiniteAdeleRing.algebraMap_apply_eq_algebraMap,
    -FiniteAdeleRing.algebraMap_apply]

/-- The quaternion over the finite adeles with **component `x` at the place `v`** and `1` at every
other place, as a multiplicative map. -/
def ofAdicCompletion :
    ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b] →*
      ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b] where
  toFun x := ⟨FiniteAdeleRing.ofAdicCompletion K v x.re, FiniteAdeleRing.single K v x.imI,
    FiniteAdeleRing.single K v x.imJ, FiniteAdeleRing.single K v x.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := ext_finiteAdeleProj fun w ↦ by
    rw [map_mul]
    rcases eq_or_ne w v with rfl | h
    · ext <;> simp [finiteAdeleProj_apply]
    · simp [finiteAdeleProj_apply, h]

/-- The coordinates of a quaternion placed at `v`. -/
theorem ofAdicCompletion_apply (x : ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b]) :
    ofAdicCompletion a b v x =
      ⟨FiniteAdeleRing.ofAdicCompletion K v x.re, FiniteAdeleRing.single K v x.imI,
        FiniteAdeleRing.single K v x.imJ, FiniteAdeleRing.single K v x.imK⟩ :=
  (rfl)

/-- The component at `v` of the quaternion `x` placed at `v` is `x`. -/
@[simp]
theorem finiteAdeleProj_ofAdicCompletion_self
    (x : ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b]) :
    finiteAdeleProj a b v (ofAdicCompletion a b v x) = x := by
  simp [finiteAdeleProj_apply, ofAdicCompletion_apply]

variable {v} in
/-- The component at `w ≠ v` of a quaternion placed at `v` is `1`. -/
@[simp]
theorem finiteAdeleProj_ofAdicCompletion_of_ne {w : HeightOneSpectrum R} (h : w ≠ v)
    (x : ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b]) :
    finiteAdeleProj a b w (ofAdicCompletion a b v x) = 1 := by
  ext <;> simp [finiteAdeleProj_apply, ofAdicCompletion_apply, h]

/-- Placing a quaternion at `v` is injective. -/
theorem ofAdicCompletion_injective : Function.Injective (ofAdicCompletion a b v) :=
  Function.LeftInverse.injective (finiteAdeleProj_ofAdicCompletion_self a b v)

/-- The reduced norm of a quaternion placed at `v` is its reduced norm placed at `v`. -/
@[simp]
theorem normForm_ofAdicCompletion
    (x : ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b]) :
    normForm _ 0 _ (ofAdicCompletion a b v x) =
      FiniteAdeleRing.ofAdicCompletion K v (normForm _ 0 _ x) := by
  refine FiniteAdeleRing.ext K fun w ↦ ?_
  rw [← normForm_finiteAdeleProj]
  rcases eq_or_ne w v with rfl | h
  · simp
  · simp [h]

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

end TauCeti.QuaternionAlgebra
