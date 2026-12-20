/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.NumberTheory.ModularForms.VectorValued.Coefficients.TailCertificate
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
/-!
# Integer lifts of full vector expansions

Permuting components and adding an integer to each exponent lift translates the coefficient
indices by that integer. This preserves the full sum for the specified function. An indexed
predicate equivalence transports support, prefix and tail conditions together with their
component and degree labels.

This contribution was aided by Muse Spark and Codex.
-/
public section
namespace TauCeti.ModularForms.VectorValued.Coefficients

/-- Reindex components and translate their integer coefficient labels. -/
def liftedCoefficients {ι κ : Type*} (e : κ ≃ ι) (q : κ → ℤ)
    (c : ι → ℤ → ℂ) : κ → ℤ → ℂ := fun j n ↦ c (e j) (n + q j)

@[simp]
theorem liftedCoefficients_apply {ι κ : Type*} (e : κ ≃ ι) (q : κ → ℤ)
    (c : ι → ℤ → ℂ) (j : κ) (n : ℤ) :
    liftedCoefficients e q c j n = c (e j) (n + q j) := (rfl)

/-- A full expansion of a specified vector-valued function in a fixed wave dictionary. -/
structure FixedVectorExpansion {X ι : Type*} (F : X → ι → ℂ) (wave : ℂ → X → ℂ) where
  /-- Complex exponent lifts in the original component coordinates. -/
  exponent : ι → ℂ
  /-- Coefficients at every integer degree. -/
  coeff : ι → ℤ → ℂ
  /-- The series sums to the specified function at every point and component. -/
  fullSum : ∀ x i, HasSum (fun n : ℤ ↦ coeff i n * wave (exponent i + (n : ℂ)) x) (F x i)

/-- Component permutation and integer exponent translation preserve the full expansion. -/
def FixedVectorExpansion.lift {X ι κ : Type*} {F : X → ι → ℂ}
    {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave) (e : κ ≃ ι) (q : κ → ℤ) :
    FixedVectorExpansion (fun x j ↦ F x (e j)) wave where
  exponent j := s.exponent (e j) + (q j : ℂ)
  coeff := liftedCoefficients e q s.coeff
  fullSum := by
    intro x j
    have hf := (Equiv.addRight (q j)).hasSum_iff.mpr (s.fullSum x (e j))
    have he : (fun n : ℤ ↦ liftedCoefficients e q s.coeff j n *
        wave ((s.exponent (e j) + (q j : ℂ)) + (n : ℂ)) x) =
        (fun n : ℤ ↦ s.coeff (e j) n * wave (s.exponent (e j) + (n : ℂ)) x) ∘
          Equiv.addRight (q j) := by
      funext n
      simp only [liftedCoefficients_apply, Function.comp_apply, Equiv.coe_addRight]
      rw [Int.cast_add, add_assoc, add_comm (q j : ℂ) (n : ℂ)]
    rw [he]
    exact hf

@[simp]
theorem FixedVectorExpansion.lift_coeff {X ι κ : Type*} {F : X → ι → ℂ}
    {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave) (e : κ ≃ ι) (q : κ → ℤ)
    (j : κ) (n : ℤ) : (s.lift e q).coeff j n = s.coeff (e j) (n + q j) := (rfl)

@[simp]
theorem FixedVectorExpansion.lift_exponent {X ι κ : Type*} {F : X → ι → ℂ}
    {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave) (e : κ ≃ ι) (q : κ → ℤ)
    (j : κ) : (s.lift e q).exponent j = s.exponent (e j) + (q j : ℂ) := (rfl)

/-- Every predicate on component, integer degree and coefficient is equivalent under exact
lift and component reindexing. -/
theorem lifted_all_iff {ι κ : Type*} (e : κ ≃ ι) (q : κ → ℤ)
    (c : ι → ℤ → ℂ) (P : ι → ℤ → ℂ → Prop) :
    (∀ j n, P (e j) (n + q j) (liftedCoefficients e q c j n)) ↔
      ∀ i n, P i n (c i n) := by
  constructor
  · intro h i n
    simpa only [liftedCoefficients_apply, Equiv.apply_symm_apply, sub_add_cancel] using
      h (e.symm i) (n - q (e.symm i))
  · intro h j n
    simpa only [liftedCoefficients_apply] using h (e j) (n + q j)

/-- Integer translation reindexes the certificate's support, inclusive prefix and whole-tail
statements, with the same actual coefficient values. -/
def VectorTailCertificate.lift {ι κ : Type*} {c : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) (e : κ ≃ ι) (q : κ → ℤ) :
    VectorTailCertificate (liftedCoefficients e q c) where
  lower j := s.lower (e j) - q j
  cutoff j := s.cutoff (e j) - q j
  below := by
    simpa only [lt_sub_iff_add_lt] using
      (lifted_all_iff e q c (fun i n z ↦ n < s.lower i → z = 0)).mpr s.below
  finitePrefix := by
    simpa only [sub_le_iff_le_add, le_sub_iff_add_le] using
      (lifted_all_iff e q c (fun i n z ↦
        s.lower i ≤ n → n ≤ s.cutoff i → ∃ a : ℕ, z = (a : ℂ))).mpr s.finitePrefix
  tailIntCast := by
    simpa only [sub_lt_iff_lt_add] using
      (lifted_all_iff e q c (fun i n z ↦
        s.cutoff i < n → ∃ a : ℤ, z = (a : ℂ))).mpr s.tailIntCast
  tailEstimate := by
    simpa only [sub_lt_iff_lt_add] using
      (lifted_all_iff e q c (fun i n z ↦
        s.cutoff i < n → ∃ M E : ℝ, ‖z - (M : ℂ)‖ ≤ E ∧ E ≤ M)).mpr s.tailEstimate

end TauCeti.ModularForms.VectorValued.Coefficients
