/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Cocycle.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Cocycles over a nonsingular transformation

A transformation preserving null sets under preimage lets us use almost-everywhere properties
of the generator at every step of a finite orbit. In particular, the cocycle of an almost
everywhere invertible generator is almost everywhere invertible at each time.
-/

public section

open MeasureTheory TauCeti

variable {Ω M : Type*} [MeasurableSpace Ω] [Monoid M] {μ : Measure Ω} {A : Ω → M} {T : Ω → Ω}

/-- Finite cocycle products inherit almost-everywhere strong measurability from the generator. -/
theorem MeasureTheory.AEStronglyMeasurable.cocycle [TopologicalSpace M] [ContinuousMul M]
    (hA : AEStronglyMeasurable A μ) (hT : QuasiMeasurePreserving T μ μ) (n : ℕ) :
    AEStronglyMeasurable (fun x ↦ TauCeti.cocycle A T n x) μ := by
  induction n with
  | zero =>
    simp only [TauCeti.cocycle_zero]
    exact aestronglyMeasurable_const
  | succ n ih =>
    simp only [TauCeti.cocycle_succ]
    exact (hA.comp_quasiMeasurePreserving (hT.iterate n)).mul ih

/-- Each finite cocycle product of an almost everywhere unit-valued generator is a unit
almost everywhere. -/
theorem MeasureTheory.QuasiMeasurePreserving.ae_isUnit_cocycle (hT : QuasiMeasurePreserving T μ μ)
    (hA : ∀ᵐ x ∂μ, IsUnit (A x)) (n : ℕ) : ∀ᵐ x ∂μ, IsUnit (cocycle A T n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [(hT.iterate n).ae hA, ih] with x hx hn
    rw [cocycle_succ]
    exact hx.mul hn
