/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

import TauCeti.RingTheory.Norm.Quadratic

/-!
# Relative different and discriminant of quadratic and CM extensions

For a quadratic extension `L / K` of number fields with nontrivial `K`-automorphism
`σ : L ≃ₐ[K] L` and induced automorphism `σ𝓞 = NumberField.RingOfIntegers.mapAlgEquiv σ` on `𝓞 L`,
every `y : 𝓞 L` satisfies `y - σ𝓞 y ∈ differentIdeal (𝓞 K) (𝓞 L)`. The trace-dual argument
expresses `(y - σ y) * x` as `Tr_{L/K}(x * y) - σ y * Tr_{L/K}(x)` for `x` in the trace dual of
`𝓞 L` over `𝓞 K`, which is integral over `ℤ`. Consequently, if `y - σ𝓞 y` is a unit — in
particular, if `𝓞 L` contains a unit `i` with `σ𝓞 i = -i` and an element `β` with
`β + σ𝓞 β = 1` — then `differentIdeal (𝓞 K) (𝓞 L) = ⊤`, and `|discr L| = (discr K) ^ 2`.

Specializing to a CM field `E` over its maximal real subfield `E⁺ = maximalRealSubfield E` with
`σ = complexConj E` yields the corresponding CM-field statements for `ringOfIntegersComplexConj E`.

## Main results

* `NumberField.RingOfIntegers.sub_mapAlgEquiv_mem_differentIdeal`: for a quadratic extension
  `L / K` of number fields and non-identity `σ : L ≃ₐ[K] L`,
  `y - mapAlgEquiv σ y ∈ differentIdeal (𝓞 K) (𝓞 L)`.
* `NumberField.differentIdeal_eq_top_of_isUnit_sub_mapAlgEquiv` and
  `NumberField.differentIdeal_eq_top_of_add_mapAlgEquiv_eq_one`: unit and trace-one criteria for
  `differentIdeal (𝓞 K) (𝓞 L) = ⊤`.
* `NumberField.abs_discr_eq_discr_sq_of_differentIdeal_eq_top`: if
  `differentIdeal (𝓞 K) (𝓞 L) = ⊤` for a quadratic extension `L / K`, then
  `|discr L| = (discr K) ^ 2`.
* `NumberField.RingOfIntegers.sub_ringOfIntegersComplexConj_mem_differentIdeal`,
  `NumberField.IsCMField.differentIdeal_eq_top_of_isUnit_sub_ringOfIntegersComplexConj`,
  `NumberField.IsCMField.differentIdeal_eq_top_of_add_ringOfIntegersComplexConj_eq_one`, and
  `NumberField.IsCMField.abs_discr_eq_discr_maximalRealSubfield_sq`: CM-field specializations.

## Provenance

The trace-dual argument and the CM-field different and discriminant results are adapted and
factored from `New.differentIdeal_eq_top_of_add_star_eq_one` and
`New.abs_discr_eq_discr_maximalRealSubfield_sq` in
`grh/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean` (lines 135–193,
https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized here to arbitrary quadratic
extensions of number fields.
-/

public section

open scoped NumberField

open Algebra Submodule

section QuadraticExtension

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [Algebra.IsQuadraticExtension K L]

/-- For a quadratic extension `L / K` of number fields and a non-identity `K`-automorphism
`σ : L ≃ₐ[K] L`, the difference `y - mapAlgEquiv σ y` lies in `differentIdeal (𝓞 K) (𝓞 L)` for
every `y : 𝓞 L`. -/
theorem NumberField.RingOfIntegers.sub_mapAlgEquiv_mem_differentIdeal {σ : L ≃ₐ[K] L}
    (hσ : σ ≠ AlgEquiv.refl) (y : 𝓞 L) :
    y - NumberField.RingOfIntegers.mapAlgEquiv σ y ∈ differentIdeal (𝓞 K) (𝓞 L) := by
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
    have hσy : ((NumberField.RingOfIntegers.mapAlgEquiv σ y : 𝓞 L) : L) = σ y := by
      simp [NumberField.RingOfIntegers.mapAlgEquiv, NumberField.RingOfIntegers.mapAlgHom,
        NumberField.RingOfIntegers.mapRingHom]
      rfl
    have h_eq : (((y - NumberField.RingOfIntegers.mapAlgEquiv σ y : 𝓞 L) : L) * x) =
        algebraMap K L (trace K L (x * y)) -
          ((NumberField.RingOfIntegers.mapAlgEquiv σ y : 𝓞 L) : L) *
            algebraMap K L (trace K L (x * (1 : 𝓞 L))) := by
      simp only [h_tr, map_mul, map_sub, map_one, mul_one,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap, hσy]
      ring
    have hint_prod : IsIntegral ℤ
        (((y - NumberField.RingOfIntegers.mapAlgEquiv σ y : 𝓞 L) : L) * x) := by
      rw [h_eq]
      exact (h_trace y).sub
        ((NumberField.RingOfIntegers.mapAlgEquiv σ y).isIntegral_coe.mul (h_trace 1))
    exact mem_one.mpr ((IsIntegralClosure.isIntegral_iff (A := 𝓞 L)).mp hint_prod)
  have h_comap : y - NumberField.RingOfIntegers.mapAlgEquiv σ y ∈
      Submodule.comap (Algebra.linearMap (𝓞 L) L)
        (Submodule.map (Algebra.linearMap (𝓞 L) L) (differentIdeal (𝓞 K) (𝓞 L))) := h_mem
  rwa [Submodule.comap_map_eq_of_injective NumberField.RingOfIntegers.coe_injective] at h_comap

/-- If `y - mapAlgEquiv σ y` is a unit in `𝓞 L` for a non-identity `K`-automorphism `σ` of a
quadratic extension `L / K` of number fields, then `differentIdeal (𝓞 K) (𝓞 L) = ⊤`. -/
theorem NumberField.differentIdeal_eq_top_of_isUnit_sub_mapAlgEquiv {σ : L ≃ₐ[K] L}
    (hσ : σ ≠ AlgEquiv.refl) {y : 𝓞 L}
    (hy : IsUnit (y - NumberField.RingOfIntegers.mapAlgEquiv σ y)) :
    differentIdeal (𝓞 K) (𝓞 L) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (y.sub_mapAlgEquiv_mem_differentIdeal hσ) hy

/-- If `𝓞 L` contains a unit `i` with `mapAlgEquiv σ i = -i` and an element `β` with
`β + mapAlgEquiv σ β = 1` for a non-identity `K`-automorphism `σ` of a quadratic extension `L / K`
of number fields, then `differentIdeal (𝓞 K) (𝓞 L) = ⊤`. -/
theorem NumberField.differentIdeal_eq_top_of_add_mapAlgEquiv_eq_one {σ : L ≃ₐ[K] L}
    (hσ : σ ≠ AlgEquiv.refl) {i β : 𝓞 L} (hi : IsUnit i)
    (hi_conj : NumberField.RingOfIntegers.mapAlgEquiv σ i = -i)
    (hβ : β + NumberField.RingOfIntegers.mapAlgEquiv σ β = 1) :
    differentIdeal (𝓞 K) (𝓞 L) = ⊤ := by
  refine NumberField.differentIdeal_eq_top_of_isUnit_sub_mapAlgEquiv hσ (y := i * β) ?_
  have h_sub : i * β - NumberField.RingOfIntegers.mapAlgEquiv σ (i * β) = i := by
    rw [map_mul, hi_conj]
    linear_combination i * hβ
  rwa [h_sub]

/-- If a quadratic extension `L / K` of number fields has trivial relative different, then the
absolute value of the discriminant of `L` equals the square of the discriminant of `K`. -/
theorem NumberField.abs_discr_eq_discr_sq_of_differentIdeal_eq_top
    (hd : differentIdeal (𝓞 K) (𝓞 L) = ⊤) :
    |NumberField.discr L| = NumberField.discr K ^ 2 := by
  rw [Int.abs_eq_natAbs,
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L),
    hd, Algebra.IsQuadraticExtension.finrank_eq_two]
  simp

end QuadraticExtension

section CMField

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]

/-- For every algebraic integer `y : 𝓞 E` of a CM field `E`, the difference
`y - ringOfIntegersComplexConj E y` lies in the relative different of `E` over its maximal real
subfield. -/
theorem NumberField.RingOfIntegers.sub_ringOfIntegersComplexConj_mem_differentIdeal (y : 𝓞 E) :
    y - NumberField.IsCMField.ringOfIntegersComplexConj E y ∈
      differentIdeal (𝓞 (NumberField.maximalRealSubfield E)) (𝓞 E) :=
  y.sub_mapAlgEquiv_mem_differentIdeal (NumberField.IsCMField.complexConj_ne_one E)

/-- If `y - ringOfIntegersComplexConj E y` is a unit in `𝓞 E`, then `E` has trivial relative
different over its maximal real subfield. -/
theorem NumberField.IsCMField.differentIdeal_eq_top_of_isUnit_sub_ringOfIntegersComplexConj
    {y : 𝓞 E} (hy : IsUnit (y - NumberField.IsCMField.ringOfIntegersComplexConj E y)) :
    differentIdeal (𝓞 (NumberField.maximalRealSubfield E)) (𝓞 E) = ⊤ :=
  NumberField.differentIdeal_eq_top_of_isUnit_sub_mapAlgEquiv
    (NumberField.IsCMField.complexConj_ne_one E) hy

/-- If `𝓞 E` contains a unit `i` with `ringOfIntegersComplexConj E i = -i` and an element `β` with
`β + ringOfIntegersComplexConj E β = 1`, then `E` has trivial relative different over its maximal
real subfield. -/
theorem NumberField.IsCMField.differentIdeal_eq_top_of_add_ringOfIntegersComplexConj_eq_one
    {i β : 𝓞 E} (hi : IsUnit i)
    (hi_conj : NumberField.IsCMField.ringOfIntegersComplexConj E i = -i)
    (hβ : β + NumberField.IsCMField.ringOfIntegersComplexConj E β = 1) :
    differentIdeal (𝓞 (NumberField.maximalRealSubfield E)) (𝓞 E) = ⊤ :=
  NumberField.differentIdeal_eq_top_of_add_mapAlgEquiv_eq_one
    (NumberField.IsCMField.complexConj_ne_one E) hi hi_conj hβ

/-- If a CM field `E` has trivial relative different over its maximal real subfield, then the
absolute value of the discriminant of `E` equals the square of the discriminant of its maximal real
subfield. -/
theorem NumberField.IsCMField.abs_discr_eq_discr_maximalRealSubfield_sq
    (hd : differentIdeal (𝓞 (NumberField.maximalRealSubfield E)) (𝓞 E) = ⊤) :
    |NumberField.discr E| = NumberField.discr (NumberField.maximalRealSubfield E) ^ 2 :=
  NumberField.abs_discr_eq_discr_sq_of_differentIdeal_eq_top hd

end CMField
