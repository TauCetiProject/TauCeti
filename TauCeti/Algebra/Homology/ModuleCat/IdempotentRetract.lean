/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Homology of a summand cut out by an idempotent chain map

Let `h : Retract L K` be a retract of a complex of modules, and let `e : K ⟶ K` be a chain map
whose map on degree-`n` homology is a known endomorphism `P` of `H_n(K)`. If the idempotent
`h.r ≫ h.i` of `K` is `e`, the inclusion `h.i` maps `H_n(L)` isomorphically onto the range of `P`
(`CategoryTheory.Retract.homologyEquivRange`). If instead it is `𝟙 K - e` and `P` is idempotent,
the inclusion maps `H_n(L)` isomorphically onto the kernel of `P`
(`CategoryTheory.Retract.homologyEquivKer`).

This is the common form of the statements that the homology of the ordinary (or non-ordinary)
summand of a complex is the ordinary (or non-ordinary) part of its homology: there `e` is a
degreewise ordinary projector and `P` the ordinary projector of the map induced on homology.

## Main definitions

* `CategoryTheory.Retract.homologyEquivRange`: `H_n(L) ≃ range P` when `h.r ≫ h.i = e`.
* `CategoryTheory.Retract.homologyEquivKer`: `H_n(L) ≃ ker P` when `h.r ≫ h.i = 𝟙 K - e`.

## Main results

* `CategoryTheory.Retract.range_homologyMap_i_eq_range` and
  `CategoryTheory.Retract.range_homologyMap_i_eq_ker`: the image of `H_n(L)` in `H_n(K)`.
-/

public section

open CategoryTheory HomologicalComplex

namespace CategoryTheory.Retract

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex (ModuleCat R) c} (h : Retract L K) {e : K ⟶ K} (n : ι)
  {P : Module.End R (K.homology n)}

/-- If the idempotent `h.r ≫ h.i` of a retract `h` of `K` is a chain map `e` inducing `P` on
`H_n(K)`, then the inclusion maps `H_n(L)` onto the range of `P`. -/
theorem range_homologyMap_i_eq_range (he : h.r ≫ h.i = e) (hP : (homologyMap e n).hom = P) :
    LinearMap.range (homologyMap h.i n).hom = LinearMap.range P := by
  rw [h.range_homologyMap_i_eq_range_homologyMap_comp, he, hP]

/-- If the idempotent `h.r ≫ h.i` of a retract `h` of `K` is `𝟙 K - e` for a chain map `e`
inducing an idempotent `P` on `H_n(K)`, then the inclusion maps `H_n(L)` onto the kernel
of `P`. -/
theorem range_homologyMap_i_eq_ker (he : h.r ≫ h.i = 𝟙 K - e) (hP : (homologyMap e n).hom = P)
    (hPi : IsIdempotentElem P) :
    LinearMap.range (homologyMap h.i n).hom = LinearMap.ker P := by
  rw [h.range_homologyMap_i_eq_range_homologyMap_comp, he, homologyMap_sub, homologyMap_id,
    ModuleCat.hom_sub, ModuleCat.hom_id, hP, ← Module.End.one_eq_id]
  exact (LinearMap.IsIdempotentElem.ker_eq_range_one_sub hPi).symm

/-- If the idempotent `h.r ≫ h.i` of a retract `h` of `K` is a chain map `e` inducing `P` on
`H_n(K)`, then `H_n(L)` is the range of `P`, through the map induced by the inclusion. -/
noncomputable def homologyEquivRange (he : h.r ≫ h.i = e) (hP : (homologyMap e n).hom = P) :
    L.homology n ≃ₗ[R] LinearMap.range P :=
  (LinearEquiv.ofInjective _ (h.homologyMap_i_injective n)).trans
    (LinearEquiv.ofEq _ _ (h.range_homologyMap_i_eq_range n he hP))

/-- The identification `CategoryTheory.Retract.homologyEquivRange` is the map induced on homology
by the inclusion. -/
@[simp]
theorem coe_homologyEquivRange_apply (he : h.r ≫ h.i = e) (hP : (homologyMap e n).hom = P)
    (x : L.homology n) : (h.homologyEquivRange n he hP x : K.homology n) = homologyMap h.i n x :=
  (rfl)

/-- If the idempotent `h.r ≫ h.i` of a retract `h` of `K` is `𝟙 K - e` for a chain map `e`
inducing an idempotent `P` on `H_n(K)`, then `H_n(L)` is the kernel of `P`, through the map
induced by the inclusion. -/
noncomputable def homologyEquivKer (he : h.r ≫ h.i = 𝟙 K - e) (hP : (homologyMap e n).hom = P)
    (hPi : IsIdempotentElem P) : L.homology n ≃ₗ[R] LinearMap.ker P :=
  (LinearEquiv.ofInjective _ (h.homologyMap_i_injective n)).trans
    (LinearEquiv.ofEq _ _ (h.range_homologyMap_i_eq_ker n he hP hPi))

/-- The identification `CategoryTheory.Retract.homologyEquivKer` is the map induced on homology by
the inclusion. -/
@[simp]
theorem coe_homologyEquivKer_apply (he : h.r ≫ h.i = 𝟙 K - e) (hP : (homologyMap e n).hom = P)
    (hPi : IsIdempotentElem P) (x : L.homology n) :
    (h.homologyEquivKer n he hP hPi x : K.homology n) = homologyMap h.i n x :=
  (rfl)

end CategoryTheory.Retract
