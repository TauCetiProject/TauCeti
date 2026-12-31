/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FractionalIdeal
import TauCeti.NumberTheory.NumberField.CMField.ResidueField
public import TauCeti.NumberTheory.NumberField.Discriminant.Different
import TauCeti.NumberTheory.NumberField.CMField.Trace
import TauCeti.NumberTheory.NumberField.Discriminant.QuadraticExtension
import TauCeti.RingTheory.DedekindDomain.Different.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic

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
  `differentIdeal (𝓞 E⁺) (𝓞 E) = ⊤`, then `|discr E| = (discr E⁺) ^ 2`; the real form
  `√|discr E| = |discr E⁺|` is
  `NumberField.IsCMField.sqrt_abs_discr_eq_abs_discr_maximalRealSubfield_of_differentIdeal_eq_top`.
* `NumberField.IsCMField.differentIdeal_eq_top_of_isPrimitiveRoot`,
  `NumberField.IsCMField.sqrt_abs_discr_maximalRealSubfield_eq_of_isPrimitiveRoot`: a CM field
  containing primitive fourth and seventh roots of unity is unramified over `E⁺` at every finite
  place, that is, its relative different is trivial, so `√|discr E⁺| = |discr E|^{1/4}`.
* `NumberField.IsCMField.forall_trace_star_mul_mem_one_iff`: for a conjugation-stable nonzero
  fractional ideal `I`, `Tr_{E/ℚ}(conj w · z)` is integral for all `z ∈ I` exactly when `w` lies
  in the trace dual of `I`.
* `TauCeti.NumberField.IsCMField.conjugateFractionalIdeal_dual_one`: for an extension `L / E` of
  CM fields, the relative inverse different `𝔇_{L/E}⁻¹` is invariant under conjugation.
* `TauCeti.NumberField.IsCMField.conjInverseDifferent`: complex conjugation on the absolute inverse
  different `TauCeti.NumberField.inverseDifferent` of a CM field, as a semilinear map, and
  `TauCeti.NumberField.IsCMField.traceInverseDifferent_conjInverseDifferent`: the trace is invariant
  under it.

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
the absolute different. `differentIdeal_eq_top_of_isPrimitiveRoot` and
`sqrt_abs_discr_maximalRealSubfield_eq_of_isPrimitiveRoot` are steps of
`classSum_eq_mul_normDensity` in `src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of the same
repository at that commit.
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

/-- If a CM field `E` has trivial relative different over its maximal real subfield `E⁺`, then
`√|d_E| = |d_{E⁺}|`. -/
theorem sqrt_abs_discr_eq_abs_discr_maximalRealSubfield_of_differentIdeal_eq_top
    (hd : differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤) :
    √|(discr E : ℝ)| = |(discr (maximalRealSubfield E) : ℝ)| := by
  rw [← Int.cast_abs, abs_discr_eq_discr_maximalRealSubfield_sq_of_differentIdeal_eq_top hd,
    Int.cast_pow, Real.sqrt_sq_eq_abs]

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

/-- **A CM field containing primitive fourth and seventh roots of unity is unramified over its
maximal real subfield at every finite place**, that is, its relative different is trivial. -/
theorem differentIdeal_eq_top_of_isPrimitiveRoot {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) :
    differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤ := by
  -- `i` is a unit with `conj i = -i`, and the Gauss period `β = -(η + η² + η⁴)` of a primitive
  -- seventh root of unity `η` has `β + conj β = 1`.
  exact differentIdeal_eq_top_of_add_ringOfIntegersComplexConj_eq_one
    (h₄.toInteger_isPrimitiveRoot.isUnit (by norm_num))
    (ringOfIntegersComplexConj_eq_neg_of_sq_eq_neg_one
      h₄.toInteger_isPrimitiveRoot.sq_eq_neg_one)
    (add_eq_one_and_mul_eq_two_of_isPrimitiveRoot_seven h₇.toInteger_isPrimitiveRoot).1

/-- For a CM field containing primitive fourth and seventh roots of unity,
`√|d_{E⁺}| = |D_E|^{1/4}`, as `|D_E| = d_{E⁺}²`. -/
theorem sqrt_abs_discr_maximalRealSubfield_eq_of_isPrimitiveRoot {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) :
    √|(discr (maximalRealSubfield E) : ℝ)| = √√|(discr E : ℝ)| := by
  rw [sqrt_abs_discr_eq_abs_discr_maximalRealSubfield_of_differentIdeal_eq_top
    (differentIdeal_eq_top_of_isPrimitiveRoot h₄ h₇)]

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

section InverseDifferent

variable (K : Type*) [Field K] [NumberField K] [IsCMField K]

/-- Complex conjugation on the inverse different of a CM field, as a semilinear map. -/
noncomputable def conjInverseDifferent : inverseDifferent K →ₗ⋆[𝓞 K] inverseDifferent K where
  toFun x := ⟨complexConj K x, mem_inverseDifferent_iff.2 <|
    (apply_mem_traceDual_one_iff (σ := (complexConj K).restrictScalars ℚ)).2 <|
      mem_inverseDifferent_iff.1 x.property⟩
  map_add' x y := by ext; simp
  map_smul' r x := by
    ext
    simp [Algebra.smul_def, starRingEnd_apply]

@[simp]
theorem coe_conjInverseDifferent_apply (x : inverseDifferent K) :
    (conjInverseDifferent K x : K) = complexConj K x :=
  (rfl)

variable {K} in
/-- The trace on the inverse different of a CM field is invariant under complex conjugation. -/
@[simp]
theorem traceInverseDifferent_conjInverseDifferent (x : inverseDifferent K) :
    traceInverseDifferent K (conjInverseDifferent K x) = traceInverseDifferent K x :=
  Int.cast_injective (α := ℚ) (by simp)

end InverseDifferent

end TauCeti.NumberField.IsCMField
