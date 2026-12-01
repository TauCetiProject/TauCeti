/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.NumberTheory.NumberField.Discriminant.Tower
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport

/-!
# Relative different and discriminant of quadratic extensions

For a quadratic extension `L / K` of number fields and any `K`-automorphism `σ : L ≃ₐ[K] L` with
induced automorphism `σ𝓞 = NumberField.RingOfIntegers.mapAlgEquiv σ` on `𝓞 L`, every `y : 𝓞 L`
satisfies `y - σ𝓞 y ∈ differentIdeal (𝓞 K) (𝓞 L)`. For `σ = 1` this is trivial; for `σ ≠ 1`, the
trace-dual argument expresses `(y - σ y) * x` as `Tr_{L/K}(x * y) - σ y * Tr_{L/K}(x)` for `x` in
the trace dual of `𝓞 L` over `𝓞 K`, which is integral over `ℤ`. Consequently, if `y - σ𝓞 y` is a
unit — in particular, if `𝓞 L` contains a unit `i` with `σ𝓞 i = -i` and an element `β` with
`β + σ𝓞 β = 1` — then `differentIdeal (𝓞 K) (𝓞 L) = ⊤`. In that case, the discriminant tower
formula gives `|discr L| = (discr K) ^ 2`.

## Main results

* `NumberField.RingOfIntegers.sub_mapAlgEquiv_mem_differentIdeal`: for a quadratic extension
  `L / K` of number fields and `σ : L ≃ₐ[K] L`,
  `y - mapAlgEquiv σ y ∈ differentIdeal (𝓞 K) (𝓞 L)`.
* `TauCeti.NumberField.differentIdeal_eq_top_of_isUnit_sub_mapAlgEquiv` and
  `TauCeti.NumberField.differentIdeal_eq_top_of_add_mapAlgEquiv_eq_one`: unit and trace-one
  criteria for `differentIdeal (𝓞 K) (𝓞 L) = ⊤`.
* `TauCeti.NumberField.abs_discr_eq_discr_sq_of_differentIdeal_eq_top`: if
  `differentIdeal (𝓞 K) (𝓞 L) = ⊤` for a quadratic extension `L / K`, then
  `|discr L| = (discr K) ^ 2`.

## Provenance

The trace-dual argument and the unit, trace-one, and discriminant-square results are adapted and
factored from `New.differentIdeal_eq_top_of_add_star_eq_one` and
`New.abs_discr_eq_discr_maximalRealSubfield_sq` in
`grh/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean` (lines 135–193,
https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized here from CM fields to
quadratic extensions of number fields.
-/

public section

open scoped NumberField

open Algebra Submodule

section QuadraticExtension

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [Algebra.IsQuadraticExtension K L]

/-- For a quadratic extension `L / K` of number fields and a `K`-automorphism `σ : L ≃ₐ[K] L`, the
difference `y - mapAlgEquiv σ y` lies in `differentIdeal (𝓞 K) (𝓞 L)` for every `y : 𝓞 L`. -/
theorem NumberField.RingOfIntegers.sub_mapAlgEquiv_mem_differentIdeal (σ : L ≃ₐ[K] L) (y : 𝓞 L) :
    y - NumberField.RingOfIntegers.mapAlgEquiv σ y ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  by_cases hσ : σ = 1
  · subst hσ
    rw [NumberField.RingOfIntegers.mapAlgEquiv_one_apply, sub_self]
    exact zero_mem _
  have h_mem : ((y - NumberField.RingOfIntegers.mapAlgEquiv σ y : 𝓞 L) : L) ∈
      IsLocalization.coeSubmodule L (differentIdeal (𝓞 K) (𝓞 L)) := by
    rw [coeSubmodule_differentIdeal _ K, mem_div_iff_forall_mul_mem]
    intro x hx
    have h_trace (u : 𝓞 L) : IsIntegral ℤ (algebraMap K L (trace K L (x * u))) := by
      have hint : IsIntegral (𝓞 K) (trace K L (x * u)) := by
        simpa only [Algebra.traceForm_apply] using
          mem_traceDual_iff_isIntegral.mp hx u (mem_one.mpr ⟨u, rfl⟩)
      exact isIntegral_trans (A := 𝓞 K) _ hint.algebraMap
    have h_tr (z : L) : algebraMap K L (trace K L z) = z + σ z :=
      Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K L hσ z
    have h_eq : (((y - NumberField.RingOfIntegers.mapAlgEquiv σ y : 𝓞 L) : L) * x) =
        algebraMap K L (trace K L (x * y)) -
          ((NumberField.RingOfIntegers.mapAlgEquiv σ y : 𝓞 L) : L) *
            algebraMap K L (trace K L (x * (1 : 𝓞 L))) := by
      simp only [h_tr, map_mul, map_sub, map_one, mul_one,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap,
        NumberField.RingOfIntegers.mapAlgEquiv_apply]
      ring
    have hint_prod : IsIntegral ℤ
        (((y - NumberField.RingOfIntegers.mapAlgEquiv σ y : 𝓞 L) : L) * x) := by
      rw [h_eq]
      exact (h_trace y).sub
        ((NumberField.RingOfIntegers.mapAlgEquiv σ y).isIntegral_coe.mul (h_trace 1))
    exact mem_one.mpr ((IsIntegralClosure.isIntegral_iff (A := 𝓞 L)).mp hint_prod)
  obtain ⟨z, hz, hzy⟩ := (IsLocalization.mem_coeSubmodule L _).mp h_mem
  exact NumberField.RingOfIntegers.coe_injective hzy ▸ hz

/-- If `y - mapAlgEquiv σ y` is a unit in `𝓞 L` for a `K`-automorphism `σ` of a quadratic
extension `L / K` of number fields, then `differentIdeal (𝓞 K) (𝓞 L) = ⊤`. -/
theorem TauCeti.NumberField.differentIdeal_eq_top_of_isUnit_sub_mapAlgEquiv {σ : L ≃ₐ[K] L}
    {y : 𝓞 L} (hy : IsUnit (y - NumberField.RingOfIntegers.mapAlgEquiv σ y)) :
    differentIdeal (𝓞 K) (𝓞 L) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (y.sub_mapAlgEquiv_mem_differentIdeal σ) hy

/-- If `𝓞 L` contains a unit `i` with `mapAlgEquiv σ i = -i` and an element `β` with
`β + mapAlgEquiv σ β = 1` for a `K`-automorphism `σ` of a quadratic extension `L / K` of number
fields, then `differentIdeal (𝓞 K) (𝓞 L) = ⊤`. -/
theorem TauCeti.NumberField.differentIdeal_eq_top_of_add_mapAlgEquiv_eq_one {σ : L ≃ₐ[K] L}
    {i β : 𝓞 L} (hi : IsUnit i) (hi_conj : NumberField.RingOfIntegers.mapAlgEquiv σ i = -i)
    (hβ : β + NumberField.RingOfIntegers.mapAlgEquiv σ β = 1) :
    differentIdeal (𝓞 K) (𝓞 L) = ⊤ := by
  refine TauCeti.NumberField.differentIdeal_eq_top_of_isUnit_sub_mapAlgEquiv (σ := σ)
    (y := i * β) ?_
  have h_sub : i * β - NumberField.RingOfIntegers.mapAlgEquiv σ (i * β) = i := by
    rw [map_mul, hi_conj]
    linear_combination i * hβ
  rwa [h_sub]

/-- If a quadratic extension `L / K` of number fields has trivial relative different, then the
absolute value of the discriminant of `L` equals the square of the discriminant of `K`. -/
theorem TauCeti.NumberField.abs_discr_eq_discr_sq_of_differentIdeal_eq_top
    (hd : differentIdeal (𝓞 K) (𝓞 L) = ⊤) :
    |NumberField.discr L| = NumberField.discr K ^ 2 := by
  rw [TauCeti.NumberField.abs_discr_eq_abs_discr_pow_finrank_of_differentIdeal_eq_top hd,
    Algebra.IsQuadraticExtension.finrank_eq_two, sq_abs]

end QuadraticExtension
