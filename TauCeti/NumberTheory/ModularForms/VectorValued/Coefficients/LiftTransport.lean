/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.NumberTheory.ModularForms.CertifiedComputation.CoefficientAdmissibility
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
/-!
# Integer lifts of full vector expansions

Reindexing components along any map `e : κ → ι` (a subfamily, a repetition or a permutation)
and adding an integer to each exponent lift translates the coefficient indices by that integer.
This preserves the full sum for the specified function, and it moves the support bound, inclusive
cutoff and whole-tail sign data of a `TauCeti.ComplexCoefficientSignCertificate` by the same
integer.
-/
public section
namespace TauCeti.ModularForms.VectorValued.Coefficients

/-- Reindex components and translate their integer coefficient labels. -/
def liftedCoefficients {ι κ : Type*} (e : κ → ι) (q : κ → ℤ)
    (c : ι → ℤ → ℂ) : κ → ℤ → ℂ := fun j n ↦ c (e j) (n + q j)

/-- Evaluation of lifted coefficients reads the original dictionary at the translated label. -/
@[simp]
theorem liftedCoefficients_apply {ι κ : Type*} (e : κ → ι) (q : κ → ℤ)
    (c : ι → ℤ → ℂ) (j : κ) (n : ℤ) :
    liftedCoefficients e q c j n = c (e j) (n + q j) := (rfl)

/-- A full expansion of a specified vector-valued function in a fixed wave dictionary. -/
@[ext]
structure FixedVectorExpansion {X ι : Type*} (F : X → ι → ℂ) (wave : ℂ → X → ℂ) where
  /-- Complex exponent lifts in the original component coordinates. -/
  exponent : ι → ℂ
  /-- Coefficients at every integer degree. -/
  coeff : ι → ℤ → ℂ
  /-- The series sums to the specified function at every point and component. -/
  hasSum : ∀ x i, HasSum (fun n : ℤ ↦ coeff i n * wave (exponent i + (n : ℂ)) x) (F x i)

/-- Component reindexing and integer exponent translation preserve the full expansion. -/
def FixedVectorExpansion.lift {X ι κ : Type*} {F : X → ι → ℂ}
    {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave) (e : κ → ι) (q : κ → ℤ) :
    FixedVectorExpansion (fun x j ↦ F x (e j)) wave where
  exponent j := s.exponent (e j) + (q j : ℂ)
  coeff := liftedCoefficients e q s.coeff
  hasSum := by
    intro x j
    have hf := (Equiv.addRight (q j)).hasSum_iff.mpr (s.hasSum x (e j))
    have he : (fun n : ℤ ↦ liftedCoefficients e q s.coeff j n *
        wave ((s.exponent (e j) + (q j : ℂ)) + (n : ℂ)) x) =
        (fun n : ℤ ↦ s.coeff (e j) n * wave (s.exponent (e j) + (n : ℂ)) x) ∘
          Equiv.addRight (q j) := by
      funext n
      simp only [liftedCoefficients_apply, Function.comp_apply, Equiv.coe_addRight]
      rw [Int.cast_add, add_assoc, add_comm (q j : ℂ) (n : ℂ)]
    rw [he]
    exact hf

/-- The lifted expansion has the lifted coefficient dictionary. -/
@[simp]
theorem FixedVectorExpansion.lift_coeff {X ι κ : Type*} {F : X → ι → ℂ}
    {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave) (e : κ → ι) (q : κ → ℤ)
    (j : κ) (n : ℤ) : (s.lift e q).coeff j n = s.coeff (e j) (n + q j) := (rfl)

/-- The lifted expansion translates each exponent lift by the integer shift. -/
@[simp]
theorem FixedVectorExpansion.lift_exponent {X ι κ : Type*} {F : X → ι → ℂ}
    {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave) (e : κ → ι) (q : κ → ℤ)
    (j : κ) : (s.lift e q).exponent j = s.exponent (e j) + (q j : ℂ) := (rfl)

end TauCeti.ModularForms.VectorValued.Coefficients

namespace TauCeti.ComplexCoefficientSignCertificate

open TauCeti.ModularForms.VectorValued.Coefficients

variable {ι κ : Type*} {c : ι → ℤ → ℂ}

/-- Integer translation moves the support bound, inclusive cutoff, main terms and error bounds
of a sign certificate to the lifted coefficient dictionary. -/
def lift (s : ComplexCoefficientSignCertificate c) (e : κ → ι) (q : κ → ℤ) :
    ComplexCoefficientSignCertificate (liftedCoefficients e q c) where
  lower j := s.lower (e j) - q j
  cutoff j := s.cutoff (e j) - q j
  main j n hn := s.main (e j) (n + q j) (sub_lt_iff_lt_add.mp hn)
  error j n hn := s.error (e j) (n + q j) (sub_lt_iff_lt_add.mp hn)
  eq_zero_of_lt_lower j n hn := s.eq_zero_of_lt_lower (e j) (n + q j) (lt_sub_iff_add_lt.mp hn)
  prefix_re_nonneg j n hl hc :=
    s.prefix_re_nonneg (e j) (n + q j) (sub_le_iff_le_add.mp hl) (le_sub_iff_add_le.mp hc)
  tail_norm_sub_main_le_error j n hn :=
    s.tail_norm_sub_main_le_error (e j) (n + q j) (sub_lt_iff_lt_add.mp hn)
  tail_error_le_main j n hn := s.tail_error_le_main (e j) (n + q j) (sub_lt_iff_lt_add.mp hn)

variable (s : ComplexCoefficientSignCertificate c) (e : κ → ι) (q : κ → ℤ)

/-- The lifted certificate's lower support bound is translated by the integer lift. -/
@[simp] theorem lift_lower (j : κ) : (s.lift e q).lower j = s.lower (e j) - q j := (rfl)

/-- The lifted certificate's inclusive cutoff is translated by the integer lift. -/
@[simp] theorem lift_cutoff (j : κ) : (s.lift e q).cutoff j = s.cutoff (e j) - q j := (rfl)

/-- The lifted certificate's main term is the original one at the translated label. -/
@[simp] theorem lift_main (j : κ) (n : ℤ) (hn : (s.lift e q).cutoff j < n) :
    (s.lift e q).main j n hn =
      s.main (e j) (n + q j) (by simpa only [lift_cutoff, sub_lt_iff_lt_add] using hn) := (rfl)

/-- The lifted certificate's error bound is the original one at the translated label. -/
@[simp] theorem lift_error (j : κ) (n : ℤ) (hn : (s.lift e q).cutoff j < n) :
    (s.lift e q).error j n hn =
      s.error (e j) (n + q j) (by simpa only [lift_cutoff, sub_lt_iff_lt_add] using hn) := (rfl)

end TauCeti.ComplexCoefficientSignCertificate
