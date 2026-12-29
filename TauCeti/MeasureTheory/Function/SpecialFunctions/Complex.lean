/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Measurability of families of real and complex functions

A family of complex functions and a family of real functions, coerced to `ℂ`, join to one family of
complex functions indexed by the disjoint union of the index types.
Complex powers of a scalar function preserve a.e. strong measurability under a change of exponent
when the scalar function is nonzero and agrees with an a.e. measurable function almost everywhere
on the nonzero locus of the vector-valued function.

## Main results

* `TauCeti.aemeasurable_sumElim_ofReal`: the members of the joint family are a.e.-measurable when
  the members of both families are.
* `MeasureTheory.AEStronglyMeasurable.cpow_smul_of_ae_eq`: a.e. strong measurability for different
  complex exponents of the same scalar factor.
-/

public section

open MeasureTheory

namespace TauCeti

/-- The members of the family `Sum.elim f (ofReal ∘ g)` that joins a family `f` of complex functions
and a family `g` of real functions are a.e.-measurable when the members of `f` and `g` are. For
example, `f` may consist of the entries of a random Hermitian matrix above the diagonal, and `g` of
the diagonal entries. -/
theorem aemeasurable_sumElim_ofReal {Ω α β : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : α → Ω → ℂ} {g : β → Ω → ℝ} (hf : ∀ a, AEMeasurable (f a) μ)
    (hg : ∀ b, AEMeasurable (g b) μ) (k : α ⊕ β) :
    AEMeasurable (Sum.elim f (fun b ω ↦ (g b ω : ℂ)) k) μ := by
  cases k with
  | inl a => exact hf a
  | inr b => exact Complex.measurable_ofReal.comp_aemeasurable (hg b)

end TauCeti

namespace MeasureTheory.AEStronglyMeasurable

/-- Let `a` be nonzero and agree with an a.e. measurable function `b` almost everywhere on
the set where `f` is nonzero. If `a ^ s • f` is a.e. strongly measurable for one complex exponent
`s`, then `a ^ w • f` is a.e. strongly measurable for every complex exponent `w`. -/
theorem cpow_smul_of_ae_eq {X E : Type*} [MeasurableSpace X] {ν : Measure X}
    [Zero E] [MulActionWithZero ℂ E] [TopologicalSpace E] [ContinuousSMul ℂ E]
    {f : X → E} {a b : X → ℂ} {s : ℂ}
    (h : AEStronglyMeasurable (fun x ↦ a x ^ s • f x) ν)
    (ha : ∀ᵐ x ∂ν, f x ≠ 0 → a x ≠ 0) (hb : AEMeasurable b ν)
    (hba : ∀ᵐ x ∂ν, f x ≠ 0 → b x = a x) (w : ℂ) :
    AEStronglyMeasurable (fun x ↦ a x ^ w • f x) ν := by
  refine ((hb.pow_const (w - s)).aestronglyMeasurable.smul h).congr ?_
  filter_upwards [ha, hba] with x hax hbx
  by_cases hf : f x = 0
  · simp [hf]
  simp only [Pi.smul_apply']
  rw [hbx hf, smul_smul, ← Complex.cpow_add _ _ (hax hf), sub_add_cancel]

end MeasureTheory.AEStronglyMeasurable
