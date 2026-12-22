/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.NumberTheory.NumberField.CMField.FractionalIdeal
import TauCeti.NumberTheory.NumberField.CMField.Trace
import TauCeti.NumberTheory.NumberField.Discriminant.QuadraticExtension
import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# Relative different and discriminant of CM extensions

Specializes the quadratic-extension relative different and discriminant results from
`TauCeti.NumberTheory.NumberField.Discriminant.QuadraticExtension` to a CM field `E` over its
maximal real subfield `E⁺ = maximalRealSubfield E` with complex conjugation
`ringOfIntegersComplexConj E`.

The file also proves that for an arbitrary extension `L / E` of CM fields the relative inverse
different `𝔇_{L/E}⁻¹` is invariant under conjugation.

## Main results

* `NumberField.RingOfIntegers.sub_ringOfIntegersComplexConj_mem_differentIdeal`: for every
  `y : 𝓞 E`, `y - ringOfIntegersComplexConj E y ∈ differentIdeal (𝓞 E⁺) (𝓞 E)`.
* `NumberField.IsCMField.differentIdeal_eq_top_of_isUnit_sub_ringOfIntegersComplexConj` and
  `NumberField.IsCMField.differentIdeal_eq_top_of_add_ringOfIntegersComplexConj_eq_one`: unit and
  trace-one criteria for `differentIdeal (𝓞 E⁺) (𝓞 E) = ⊤`.
* `NumberField.IsCMField.add_ringOfIntegersComplexConj_eq_one_iff`: `β + conj β = 1` holds in
  `𝓞 E` exactly when it holds in `E`.
* `NumberField.IsCMField.exists_add_ringOfIntegersComplexConj_eq_one_of_differentIdeal_eq_top`:
  conversely, if `differentIdeal (𝓞 E⁺) (𝓞 E) = ⊤`, some `β : 𝓞 E` has
  `β + ringOfIntegersComplexConj E β = 1`.
* `NumberField.IsCMField.abs_discr_eq_discr_maximalRealSubfield_sq_of_differentIdeal_eq_top`: if
  `differentIdeal (𝓞 E⁺) (𝓞 E) = ⊤`, then `|discr E| = (discr E⁺) ^ 2`.
* `NumberField.IsCMField.complexConj_mem_one_iff` and
  `NumberField.IsCMField.complexConj_mem_dual_one_iff`:
  complex conjugation preserves `𝓞 E` and the inverse different `FractionalIdeal.dual ℤ ℚ 1`, as
  fractional ideals of `E`.
* `NumberField.IsCMField.forall_trace_star_mul_mem_one_iff`: for a conjugation-stable nonzero
  fractional ideal `I`, `Tr_{E/ℚ}(conj w · z)` is integral for all `z ∈ I` exactly when `w` lies
  in the trace dual of `I`.
* `TauCeti.NumberField.IsCMField.conjugateFractionalIdeal_dual_one`: for an extension `L / E` of
  CM fields, the relative inverse different `𝔇_{L/E}⁻¹` is invariant under conjugation.

## Provenance

Adapted from `New.differentIdeal_eq_top_of_add_star_eq_one` and
`New.abs_discr_eq_discr_maximalRealSubfield_sq` in
`grh/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean` (lines 135–193,
https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), factored through the general quadratic
extension results in `TauCeti/NumberTheory/NumberField/Discriminant/QuadraticExtension.lean`.
`TauCeti.NumberField.IsCMField.conjugateFractionalIdeal_dual_one` replaces
`New.multiplicity_star_differentIdeal` in `src/Lib/ClassField/Grunwald.lean` of the community
Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
`bc0e48a9c6`, Apache 2.0), which descends from grh-lean and states the conjugation invariance for
the absolute different.
-/

public section

open scoped NumberField nonZeroDivisors

open Algebra

section CMField

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]

/-- For every algebraic integer `y : 𝓞 E` of a CM field `E`, the difference
`y - ringOfIntegersComplexConj E y` lies in the relative different of `E` over its maximal real
subfield. -/
theorem NumberField.RingOfIntegers.sub_ringOfIntegersComplexConj_mem_differentIdeal (y : 𝓞 E) :
    y - NumberField.IsCMField.ringOfIntegersComplexConj E y ∈
      differentIdeal (𝓞 (NumberField.maximalRealSubfield E)) (𝓞 E) :=
  y.sub_mapAlgEquiv_mem_differentIdeal (NumberField.IsCMField.complexConj E)

/-- If `y - ringOfIntegersComplexConj E y` is a unit in `𝓞 E`, then `E` has trivial relative
different over its maximal real subfield. -/
theorem NumberField.IsCMField.differentIdeal_eq_top_of_isUnit_sub_ringOfIntegersComplexConj
    {y : 𝓞 E} (hy : IsUnit (y - NumberField.IsCMField.ringOfIntegersComplexConj E y)) :
    differentIdeal (𝓞 (NumberField.maximalRealSubfield E)) (𝓞 E) = ⊤ :=
  TauCeti.NumberField.differentIdeal_eq_top_of_isUnit_sub_mapAlgEquiv hy

/-- If `𝓞 E` contains a unit `i` with `ringOfIntegersComplexConj E i = -i` and an element `β` with
`β + ringOfIntegersComplexConj E β = 1`, then `E` has trivial relative different over its maximal
real subfield. -/
theorem NumberField.IsCMField.differentIdeal_eq_top_of_add_ringOfIntegersComplexConj_eq_one
    {i β : 𝓞 E} (hi : IsUnit i)
    (hi_conj : NumberField.IsCMField.ringOfIntegersComplexConj E i = -i)
    (hβ : β + NumberField.IsCMField.ringOfIntegersComplexConj E β = 1) :
    differentIdeal (𝓞 (NumberField.maximalRealSubfield E)) (𝓞 E) = ⊤ :=
  TauCeti.NumberField.differentIdeal_eq_top_of_add_mapAlgEquiv_eq_one hi hi_conj hβ

/-- The relation `β + conj β = 1` for an algebraic integer `β` of a CM field `E` holds in `𝓞 E`
exactly when it holds in `E`. -/
theorem NumberField.IsCMField.add_ringOfIntegersComplexConj_eq_one_iff (β : 𝓞 E) :
    β + NumberField.IsCMField.ringOfIntegersComplexConj E β = 1 ↔
      (β : E) + NumberField.IsCMField.complexConj E β = 1 := by
  simp [NumberField.RingOfIntegers.ext_iff]

/-- **Trivial relative different, trace one.** If a CM field `E` has trivial relative different
over its maximal real subfield, then some `β : 𝓞 E` has `β + ringOfIntegersComplexConj E β = 1`,
as the relative trace `𝓞 E → 𝓞 E⁺`, which is `β ↦ β + conj β`, is then surjective. -/
theorem NumberField.IsCMField.exists_add_ringOfIntegersComplexConj_eq_one_of_differentIdeal_eq_top
    (hd : differentIdeal (𝓞 (NumberField.maximalRealSubfield E)) (𝓞 E) = ⊤) :
    ∃ β : 𝓞 E, β + NumberField.IsCMField.ringOfIntegersComplexConj E β = 1 := by
  -- an integer `β` of relative trace `1`, which is `β + conj β`
  obtain ⟨β, hβ⟩ :=
    TauCeti.intTrace_surjective_of_differentIdeal_eq_top
      (𝓞 (NumberField.maximalRealSubfield E)) hd 1
  refine ⟨β, (NumberField.IsCMField.add_ringOfIntegersComplexConj_eq_one_iff β).mpr ?_⟩
  -- the integral trace of `β` is its field trace `Tr_{E/E⁺}(β) = β + conj β`
  have h := Algebra.algebraMap_intTrace (A := 𝓞 (NumberField.maximalRealSubfield E))
    (K := NumberField.maximalRealSubfield E) (L := E) β
  rw [hβ, map_one] at h
  rw [← NumberField.IsCMField.coe_trace_maximalRealSubfield_eq_add_complexConj, ← h,
    OneMemClass.coe_one]

/-- If a CM field `E` has trivial relative different over its maximal real subfield, then the
absolute value of the discriminant of `E` equals the square of the discriminant of its maximal real
subfield. -/
theorem NumberField.IsCMField.abs_discr_eq_discr_maximalRealSubfield_sq_of_differentIdeal_eq_top
    (hd : differentIdeal (𝓞 (NumberField.maximalRealSubfield E)) (𝓞 E) = ⊤) :
    |NumberField.discr E| = NumberField.discr (NumberField.maximalRealSubfield E) ^ 2 :=
  TauCeti.NumberField.abs_discr_eq_discr_sq_of_differentIdeal_eq_top hd

namespace NumberField.IsCMField

/-- Complex conjugation preserves the algebraic integers, viewed as the fractional ideal `1`.
Not `@[simp]`: `FractionalIdeal.mem_one_iff` already rewrites its left-hand side. -/
theorem complexConj_mem_one_iff {z : E} :
    complexConj E z ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) ↔ z ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
  have h {z : E} (hz : z ∈ (1 : FractionalIdeal (𝓞 E)⁰ E)) :
      complexConj E z ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
    rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_one]
    exact complexConj_algebraMap_mem_one a
  exact ⟨fun hz ↦ complexConj_apply_apply E z ▸ h hz, h⟩

/-- For a nonzero fractional ideal `I` stable under conjugation, `star w` has integral trace
against `I` exactly when `w` lies in the trace dual of `I`. -/
theorem forall_trace_star_mul_mem_one_iff {I : FractionalIdeal (𝓞 E)⁰ E} (hI : I ≠ 0)
    (hstar : ∀ z ∈ I, star z ∈ I) {w : E} :
    (∀ z ∈ I, Algebra.trace ℚ E (star w * z) ∈ (1 : Submodule ℤ ℚ)) ↔
      w ∈ FractionalIdeal.dual ℤ ℚ I := by
  have key (z : E) : Algebra.trace ℚ E (star w * z) = Algebra.trace ℚ E (w * star z) := by
    rw [← trace_complexConj, ← star_eq_complexConj, star_mul', star_star]
  simp only [FractionalIdeal.mem_dual hI, Submodule.mem_one, Algebra.traceForm_apply,
    RingHom.mem_range, key]
  exact ⟨fun h z hz ↦ by simpa only [star_star] using h _ (hstar z hz), fun h z hz ↦
    h _ (hstar z hz)⟩

/-- Complex conjugation preserves the inverse different, the trace dual of `𝓞 E`. -/
@[simp]
theorem complexConj_mem_dual_one_iff {z : E} :
    complexConj E z ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) ↔
      z ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
  have h {z : E} (hz : z ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E)) :
      complexConj E z ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) :=
    (FractionalIdeal.mem_dual one_ne_zero).mpr fun a ha ↦ Submodule.mem_one.mp <|
      (forall_trace_star_mul_mem_one_iff one_ne_zero
        fun _ ↦ complexConj_mem_one_iff.mpr).mpr hz a ha
  exact ⟨fun hz ↦ complexConj_apply_apply E z ▸ h hz, h⟩

end NumberField.IsCMField

end CMField

open NumberField NumberField.IsCMField
open scoped nonZeroDivisors

namespace TauCeti.NumberField.IsCMField

variable (E : Type*) {L : Type*} [Field E] [NumberField E] [IsCMField E] [Field L] [NumberField L]
  [IsCMField L] [Algebra E L]

/-- **The relative inverse different of an extension of CM fields is invariant under
conjugation.** -/
@[simp]
theorem conjugateFractionalIdeal_dual_one :
    conjugateFractionalIdeal L (FractionalIdeal.dual (𝓞 E) E (1 : FractionalIdeal (𝓞 L)⁰ L)) =
      FractionalIdeal.dual (𝓞 E) E 1 := by
  -- complex conjugation of `𝓞 E ⊆ E` and `𝓞 L ⊆ L` preserves the trace dual of `1`
  have h (x : L) := (ringOfIntegersComplexConj E).toRingEquiv.mem_traceDual_one_iff_of_equiv
    (complexConj E).toRingEquiv (ringOfIntegersComplexConj L).toRingEquiv
    (complexConj L).toRingEquiv
    (fun a ↦ by
      rw [AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv, ← RingOfIntegers.coe_eq_algebraMap,
        ← RingOfIntegers.coe_eq_algebraMap, coe_ringOfIntegersComplexConj])
    (fun b ↦ by
      rw [AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv, ← RingOfIntegers.coe_eq_algebraMap,
        ← RingOfIntegers.coe_eq_algebraMap, coe_ringOfIntegersComplexConj])
    (RingHom.ext fun y ↦ (complexConj_algebraMap E L y).symm) x
  ext x
  rw [mem_conjugateFractionalIdeal_iff, ← FractionalIdeal.mem_coeToSubmodule,
    ← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_dual_one]
  exact (h x).symm

end TauCeti.NumberField.IsCMField
