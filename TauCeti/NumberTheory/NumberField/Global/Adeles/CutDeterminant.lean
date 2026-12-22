/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator

/-!
# The determinant of a matrix cut at a set of finite places

Let `g` be an invertible matrix over the finite adeles of a number field and `S` a finite set of
finite places. The matrix `g_S` with the components of `g` at the places of `S` and `1` elsewhere is
the cut of `g` along the indicator of `S` (`IsIdempotentElem.cutGL`). Its determinant has the
components of `det g` at the places of `S` and `1` elsewhere, so its norm is the product of the
absolute values of `det g` at the places of `S`.

## Main results

* `NumberField.FiniteAdeleRing.norm_det_cutGL_indicatorOne`: `‖det g_S‖ = ∏_{v ∈ S} ‖det g_v‖`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
open scoped NumberField.AdeleRing

namespace NumberField.FiniteAdeleRing

variable {K n : Type*} [Field K] [NumberField K] [Fintype n] [DecidableEq n]

/-- For an invertible matrix `g` over the finite adeles and a finite set `S` of finite places, the
norm of `det g_S` is the product of the local absolute values of `det g` at the places of `S`. -/
theorem norm_det_cutGL_indicatorOne {S : Set (HeightOneSpectrum (𝓞 K))} [Fintype S]
    (g : GL n 𝔸ᶠ[K]) :
    ‖(GeneralLinearGroup.det ((isIdempotentElem_indicatorOne S).cutGL g) : 𝔸ᶠ[K])‖ =
      ∏ w : S, ‖(GeneralLinearGroup.det g : 𝔸ᶠ[K]) w‖ := by
  classical
  rw [norm_eq_finprod_of_unit, ← finprod_eq_prod_of_fintype,
    finprod_set_coe_eq_finprod_mem (f := fun v ↦ ‖(GeneralLinearGroup.det g : 𝔸ᶠ[K]) v‖)]
  refine finprod_congr fun v ↦ ?_
  rw [IsIdempotentElem.val_det_cutGL, finprod_eq_if]
  by_cases hv : v ∈ S <;> simp [hv]

end NumberField.FiniteAdeleRing
