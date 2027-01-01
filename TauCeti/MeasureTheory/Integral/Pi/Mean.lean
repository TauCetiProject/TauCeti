/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Centred finite product measures

A finite product of centred sigma-finite measures on Banach spaces is centred. The factors may be
different measures on different spaces, and they need not be probability measures.

## Main statements

* `MeasureTheory.integral_id_pi_eq_zero`: if each factor has mean zero, then so has the product.
-/

public section

namespace MeasureTheory

/-- A finite product of sigma-finite measures with mean zero has mean zero. Integrability is not
assumed: the Bochner integral of a function that is not integrable is zero. -/
theorem integral_id_pi_eq_zero {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    [∀ i, MeasurableSpace (E i)] {μ : ∀ i, Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (hμ : ∀ i, ∫ x, x ∂μ i = 0) : ∫ x, x ∂Measure.pi μ = 0 := by
  classical
  by_cases h : Integrable (fun x : ∀ i, E i ↦ x) (Measure.pi μ)
  · funext i
    rw [eval_integral (f := fun x ↦ x) (fun i ↦ h.eval i), Pi.zero_apply]
    -- Both equivalences below leave the value of each coordinate unchanged.
    have hsplit (x : ∀ j, E j) :
        (MeasurableEquiv.piEquivPiSubtypeProd E (· = i) x).1 ⟨i, rfl⟩ = x i := by
      simp
    -- The `Fintype` instance is a variable, because instance search on `{j // j = i}` finds a
    -- different one from the instance in `measurePreserving_piEquivPiSubtypeProd`.
    have hone (_ : Fintype {j // j = i}) (k : {j // j = i}) :
        ∫ y, y k ∂(Measure.pi fun j : {j // j = i} ↦ μ j) = 0 := by
      obtain rfl := Unique.eq_default k
      have hunique (y : ∀ j : {j // j = i}, E j) :
          MeasurableEquiv.piUnique (fun j : {j // j = i} ↦ E j) y = y default := by
        simp
      refine (integral_congr_ae (.of_forall fun y ↦ (hunique y).symm)).trans ?_
      rw [(measurePreserving_piUnique fun j : {j // j = i} ↦ μ j).integral_comp' fun x ↦ x, hμ]
    -- Split off the coordinate `i`, and integrate out the others.
    refine (integral_congr_ae (.of_forall fun x ↦ (hsplit x).symm)).trans ?_
    rw [(measurePreserving_piEquivPiSubtypeProd μ (· = i)).integral_comp'
      (fun z ↦ z.1 ⟨i, rfl⟩), integral_fun_fst fun y : ∀ j : {j // j = i}, E j ↦ y ⟨i, rfl⟩,
      hone _ ⟨i, rfl⟩, smul_zero]
  · exact integral_undef h

end MeasureTheory
