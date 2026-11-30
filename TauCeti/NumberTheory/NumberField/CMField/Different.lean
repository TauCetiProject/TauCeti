/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.DedekindDomain.Different

import TauCeti.RingTheory.Norm.Quadratic

/-!
# Relative different and discriminant of a CM field over its maximal real subfield

This file relates the relative different `differentIdeal (𝓞 E⁺) (𝓞 E)` of a CM field `E` over its
maximal real subfield `E⁺ = maximalRealSubfield E` to complex conjugation on `𝓞 E`:

* `NumberField.IsCMField.isIntegral_sub_complexConj_mul_of_mem_traceDual`: if `x` lies in the trace
  dual of `𝓞 E` over `𝓞 E⁺`, then `(y - ȳ) * x` is integral over `ℤ` for every `y : 𝓞 E`.
* `NumberField.IsCMField.sub_ringOfIntegersComplexConj_mem_differentIdeal`: `y - ȳ` belongs to
  `differentIdeal (𝓞 E⁺) (𝓞 E)` for every `y : 𝓞 E`.
* `NumberField.IsCMField.differentIdeal_eq_top_of_isUnit_sub_complexConj`: if `y - ȳ` is a unit in
  `𝓞 E`, then `differentIdeal (𝓞 E⁺) (𝓞 E) = ⊤`.
* `NumberField.IsCMField.differentIdeal_eq_top_of_add_complexConj_eq_one`: if `𝓞 E` contains a unit
  `i` with `ī = -i` and an element `β` with `β + β̄ = 1`, then `differentIdeal (𝓞 E⁺) (𝓞 E) = ⊤`.
* `NumberField.IsCMField.abs_discr_eq_discr_maximalRealSubfield_sq`: if
  `differentIdeal (𝓞 E⁺) (𝓞 E) = ⊤`, then `|discr E| = (discr E⁺) ^ 2`.
-/

public section

open scoped NumberField

namespace NumberField.IsCMField

open Algebra Submodule

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- If `x` lies in the trace dual of `𝓞 E` over `𝓞 (maximalRealSubfield E)`, then `(y - ȳ) * x` is
integral over `ℤ` for every `y : 𝓞 E`. -/
theorem isIntegral_sub_complexConj_mul_of_mem_traceDual (y : 𝓞 E) {x : E}
    (hx : x ∈ traceDual (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
      (1 : Submodule (𝓞 E) E)) :
    IsIntegral ℤ (((y - ringOfIntegersComplexConj E y : 𝓞 E) : E) * x) := by
  have h_trace (u : 𝓞 E) : IsIntegral ℤ (trace (maximalRealSubfield E) E (x * u) : E) :=
    isIntegral_trans (A := 𝓞 (maximalRealSubfield E)) _
      (mem_traceDual_iff_isIntegral.1 hx u (mem_one.2 ⟨u, rfl⟩)).algebraMap
  have h_tr (z : E) : (trace (maximalRealSubfield E) E z : E) = z + complexConj E z :=
    Algebra.IsQuadraticExtension.algebraMap_trace_eq_add
      (maximalRealSubfield E) E (complexConj_ne_one E) z
  have h_eq : (((y - ringOfIntegersComplexConj E y : 𝓞 E) : E) * x) =
      (trace (maximalRealSubfield E) E (x * y) : E) -
        ((ringOfIntegersComplexConj E y : 𝓞 E) : E) *
          (trace (maximalRealSubfield E) E (x * (1 : 𝓞 E)) : E) := by
    simp only [h_tr, map_mul, map_sub, map_one, mul_one, coe_ringOfIntegersComplexConj]
    ring
  rw [h_eq]
  exact (h_trace y).sub ((ringOfIntegersComplexConj E y).isIntegral_coe.mul (h_trace 1))

/-- For every algebraic integer `y : 𝓞 E` of a CM field `E`, the difference `y - ȳ` lies in the
relative different of `E` over its maximal real subfield. -/
theorem sub_ringOfIntegersComplexConj_mem_differentIdeal (y : 𝓞 E) :
    y - ringOfIntegersComplexConj E y ∈ differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) := by
  have h_mem : ((y - ringOfIntegersComplexConj E y : 𝓞 E) : E) ∈
      IsLocalization.coeSubmodule E (differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E)) := by
    rw [coeSubmodule_differentIdeal _ (maximalRealSubfield E), mem_div_iff_forall_mul_mem]
    intro x hx
    exact mem_one.2 ⟨⟨_, isIntegral_sub_complexConj_mul_of_mem_traceDual y hx⟩, rfl⟩
  obtain ⟨j, hj_mem, hj_eq⟩ := (IsLocalization.mem_coeSubmodule E _).1 h_mem
  obtain rfl : j = y - ringOfIntegersComplexConj E y := RingOfIntegers.coe_injective hj_eq
  exact hj_mem

/-- If `y - ȳ` is a unit in `𝓞 E`, then `E` has trivial relative different over its maximal real
subfield. -/
theorem differentIdeal_eq_top_of_isUnit_sub_complexConj {y : 𝓞 E}
    (hy : IsUnit (y - ringOfIntegersComplexConj E y)) :
    differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (sub_ringOfIntegersComplexConj_mem_differentIdeal y) hy

/-- If `𝓞 E` contains a unit `i` with `ī = -i` and an element `β` with `β + β̄ = 1`, then `E` has
trivial relative different over its maximal real subfield. -/
theorem differentIdeal_eq_top_of_add_complexConj_eq_one {i β : 𝓞 E} (hi : IsUnit i)
    (hi_conj : ringOfIntegersComplexConj E i = -i)
    (hβ : β + ringOfIntegersComplexConj E β = 1) :
    differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤ := by
  refine differentIdeal_eq_top_of_isUnit_sub_complexConj (y := i * β) ?_
  have h_sub : i * β - ringOfIntegersComplexConj E (i * β) = i := by
    rw [map_mul, hi_conj]
    linear_combination i * hβ
  rwa [h_sub]

/-- If a CM field `E` has trivial relative different over its maximal real subfield, then its
absolute discriminant is, up to sign, the square of the discriminant of its maximal real
subfield. -/
theorem abs_discr_eq_discr_maximalRealSubfield_sq
    (hd : differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤) :
    |NumberField.discr E| = NumberField.discr (maximalRealSubfield E) ^ 2 := by
  rw [Int.abs_eq_natAbs,
    natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      (maximalRealSubfield E) (𝓞 (maximalRealSubfield E)) E (𝓞 E),
    hd, Algebra.IsQuadraticExtension.finrank_eq_two]
  simp

end NumberField.IsCMField
