/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport

/-!
# Multiplicative convolution powers of measures

This file defines the `n`-fold multiplicative convolution power `Measure.mconvPow μ n` of a measure
on a measurable monoid, with `μ.mconvPow 0 = Measure.dirac 1` and
`μ.mconvPow (n + 1) = μ.mconvPow n ∗ₘ μ`.

It provides algebraic, measure-theoretic, integration, and concentration properties analogous to
`Measure.convolutionPower`, together with characterization of positive singleton masses on
countable discrete monoids via products of lists in the support and membership in
`Submonoid.closure`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal MeasureTheory Pointwise

namespace MeasureTheory.Measure

section Monoid

variable {M : Type*} [MeasurableSpace M] [Monoid M]

/-- The `n`-fold multiplicative convolution of a measure. The zeroth power is the point mass at
one. -/
def mconvPow (μ : Measure M) : ℕ → Measure M
  | 0 => Measure.dirac 1
  | n + 1 => mconvPow μ n ∗ₘ μ

/-- The zeroth multiplicative convolution power is the point mass at one. -/
@[simp]
theorem mconvPow_zero (μ : Measure M) : μ.mconvPow 0 = Measure.dirac 1 := (rfl)

/-- A successor multiplicative convolution power appends one copy of the measure on the right. -/
@[simp]
theorem mconvPow_succ (μ : Measure M) (n : ℕ) :
    μ.mconvPow (n + 1) = μ.mconvPow n ∗ₘ μ := (rfl)

/-- Multiplicative convolution powers of an s-finite measure are s-finite. -/
instance sfinite_mconvPow (μ : Measure M) [SFinite μ] (n : ℕ) :
    SFinite (μ.mconvPow n) := by
  induction n with
  | zero => simp only [mconvPow_zero]; infer_instance
  | succ n ih => simp only [mconvPow_succ]; infer_instance

/-- Multiplicative convolution powers of a finite measure are finite. -/
instance isFiniteMeasure_mconvPow (μ : Measure M) [IsFiniteMeasure μ] (n : ℕ) :
    IsFiniteMeasure (μ.mconvPow n) := by
  induction n with
  | zero => simp only [mconvPow_zero]; infer_instance
  | succ n ih => simp only [mconvPow_succ]; infer_instance

variable [MeasurableMul₂ M]

/-- The first multiplicative convolution power of an s-finite measure is the measure itself. -/
theorem mconvPow_one (μ : Measure M) [SFinite μ] : μ.mconvPow 1 = μ := by
  rw [mconvPow_succ, mconvPow_zero, dirac_one_mconv]

/-- Multiplicative convolution powers turn addition of exponents into convolution. -/
theorem mconvPow_add (μ : Measure M) [SFinite μ] (m n : ℕ) :
    μ.mconvPow (m + n) = μ.mconvPow m ∗ₘ μ.mconvPow n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.add_succ, mconvPow_succ, mconvPow_succ, ih, mconv_assoc]

/-- Multiplicative convolution powers also satisfy the left-factor recursion
`μ.mconvPow (n + 1) = μ ∗ₘ μ.mconvPow n`. -/
theorem mconvPow_succ' (μ : Measure M) [SFinite μ] (n : ℕ) :
    μ.mconvPow (n + 1) = μ ∗ₘ μ.mconvPow n := by
  rw [Nat.add_comm, mconvPow_add, mconvPow_one]

/-- Every multiplicative convolution power of a probability measure is a probability measure. -/
instance isProbabilityMeasure_mconvPow (μ : Measure M) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (μ.mconvPow n) := by
  induction n with
  | zero => simp only [mconvPow_zero]; infer_instance
  | succ n ih => simp only [mconvPow_succ]; infer_instance

/-- Multiplicative convolution powers of a point mass multiply its atom repeatedly. -/
@[simp]
theorem mconvPow_dirac (x : M) (n : ℕ) :
    (Measure.dirac x).mconvPow n = Measure.dirac (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, pow_succ]

/-- Every multiplicative convolution power of the point mass at one is again concentrated at
one. -/
theorem mconvPow_dirac_one (n : ℕ) :
    (Measure.dirac (1 : M)).mconvPow n = Measure.dirac 1 := by
  simp

/-- A measurable monoid homomorphism transports multiplicative convolution powers to
multiplicative convolution powers of the pushforward measure. -/
theorem map_mconvPow {N : Type*} [MeasurableSpace N] [Monoid N] [MeasurableMul₂ N]
    (μ : Measure M) [SFinite μ] (f : M →* N) (hf : Measurable f) (n : ℕ) :
    (μ.mconvPow n).map f = (μ.map f).mconvPow n := by
  induction n with
  | zero => simp [Measure.map_dirac' hf]
  | succ n ih =>
      rw [mconvPow_succ, mconvPow_succ, map_mconv_monoidHom f hf, ih]

/-- Integration against a successor multiplicative convolution power is iterated integration
against the preceding power and one further copy of the measure. -/
theorem lintegral_mconvPow_succ (μ : Measure M) [SFinite μ] (n : ℕ)
    {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂μ.mconvPow (n + 1) =
      ∫⁻ x, ∫⁻ y, f (x * y) ∂μ ∂μ.mconvPow n := by
  rw [mconvPow_succ, lintegral_mconv hf]

/-- Convolving a right-invariant s-finite measure on the right with an s-finite measure scales it
by the total mass of the right factor. -/
theorem mconv_eq_smul_of_isMulRightInvariant (π μ : Measure M) [SFinite π] [SFinite μ]
    [π.IsMulRightInvariant] :
    π ∗ₘ μ = (μ Set.univ) • π := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_mconv_eq_lintegral_prod hf,
    lintegral_prod_symm (fun p : M × M ↦ f (p.1 * p.2)) (hf.comp measurable_mul).aemeasurable]
  have hrow (y : M) : ∫⁻ x, f (x * y) ∂π = ∫⁻ x, f x ∂π := by
    conv_rhs => rw [← Measure.IsMulRightInvariant.map_mul_right_eq_self (μ := π) y]
    rw [lintegral_map hf (measurable_mul_const y)]
  simp [hrow, mul_comm]

/-- Convolving a right-invariant s-finite measure on the right with a probability measure fixes
the right-invariant measure. -/
theorem mconv_eq_self_of_isMulRightInvariant (π μ : Measure M) [IsProbabilityMeasure μ] [SFinite π]
    [π.IsMulRightInvariant] :
    π ∗ₘ μ = π := by
  rw [mconv_eq_smul_of_isMulRightInvariant, measure_univ, one_smul]

/-- If `μ` concentrates on `S` and a sequence of measurable sets `C n` satisfies `1 ∈ C 0` and
`C n * S ⊆ C (n + 1)`, then `μ.mconvPow n` concentrates on `C n`. -/
theorem ae_mem_mconvPow_of_mul_subset {μ : Measure M} {C : ℕ → Set M} {S : Set M}
    (hC : ∀ n, MeasurableSet (C n)) (h1 : 1 ∈ C 0) (hmul : ∀ n, C n * S ⊆ C (n + 1))
    (hS : ∀ᵐ x ∂μ, x ∈ S) (n : ℕ) : ∀ᵐ x ∂μ.mconvPow n, x ∈ C n := by
  induction n with
  | zero =>
    rw [mconvPow_zero]
    exact (ae_dirac_iff (hC 0)).2 h1
  | succ n ih =>
    rw [mconvPow_succ]
    exact ae_mem_mconv_of_ae_mem (hC (n + 1)) (hmul n) ih hS

/-- Every multiplicative convolution power concentrates on a measurable set containing one and
closed under multiplication, provided the original measure concentrates there. -/
theorem ae_mem_mconvPow_of_ae_mem {μ : Measure M} {C : Set M}
    (hC : MeasurableSet C) (h1 : 1 ∈ C) (hmul : C * C ⊆ C)
    (hμ : ∀ᵐ x ∂μ, x ∈ C) (n : ℕ) : ∀ᵐ x ∂μ.mconvPow n, x ∈ C :=
  ae_mem_mconvPow_of_mul_subset (fun _ ↦ hC) h1 (fun _ ↦ hmul) hμ n

end Monoid

section Countable

variable {M : Type*} [Monoid M] [Countable M] [MeasurableSpace M] [MeasurableSingletonClass M]

/-- On a countable monoid with measurable singletons, a singleton has positive mass under `μ ∗ₘ ν`
if and only if it is the product of two atoms of positive mass. -/
theorem mconv_apply_singleton_pos_iff (μ ν : Measure M) [SFinite ν] (g : M) :
    0 < (μ ∗ₘ ν) {g} ↔ ∃ x y, 0 < μ {x} ∧ 0 < ν {y} ∧ x * y = g := by
  classical
  have hmul : (μ ∗ₘ ν) {g} =
      ∑' x : M, (∑' y : M, ({g} : Set M).indicator (1 : M → ℝ≥0∞) (x * y) * ν {y}) * μ {x} := by
    rw [← lintegral_indicator_one (measurableSet_singleton g),
      lintegral_mconv (measurable_one.indicator (measurableSet_singleton g))]
    simp_rw [lintegral_countable']
  rw [hmul, pos_iff_ne_zero, ne_eq, tsum_eq_zero_iff]
  simp only [mul_eq_zero, tsum_eq_zero_iff, not_forall, not_or, ← pos_iff_ne_zero]
  constructor
  · rintro ⟨x, ⟨y, hy⟩, hx⟩
    exact ⟨x, y, hx, hy.2, by
      have h1 := hy.1
      simp only [Set.indicator_apply, Set.mem_singleton_iff] at h1
      split_ifs at h1 with hxy
      · exact hxy
      · simp at h1⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨x, ⟨y, by simp [hy]⟩, hx⟩

/-- On a countable monoid with measurable singletons, `g` has positive mass under `μ.mconvPow n`
if and only if it is a product of `n` elements of positive `μ`-mass. -/
theorem mconvPow_apply_singleton_pos_iff (μ : Measure M) [SFinite μ] (n : ℕ) (g : M) :
    0 < (μ.mconvPow n) {g} ↔
      ∃ l : List M, l.length = n ∧ (∀ x ∈ l, 0 < μ {x}) ∧ l.prod = g := by
  induction n generalizing g with
  | zero =>
    rw [mconvPow_zero, dirac_apply' _ (measurableSet_singleton g)]
    constructor
    · intro h
      have hg : g = 1 := by
        by_contra hne
        simp [Ne.symm hne] at h
      exact ⟨[], rfl, by simp, hg.symm⟩
    · rintro ⟨l, hl0, -, rfl⟩
      obtain rfl := List.length_eq_zero_iff.mp hl0
      simp
  | succ n ih =>
    rw [mconvPow_succ, mconv_apply_singleton_pos_iff]
    constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      obtain ⟨l, hlen, hl, rfl⟩ := (ih x).mp hx
      refine ⟨l ++ [y], by simp [hlen], ?_, by simp⟩
      intro z hz
      rw [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hl z hz
      · exact hy
    · rintro ⟨l, hlen, hl, rfl⟩
      have hl_ne : l ≠ [] := List.ne_nil_of_length_eq_add_one hlen
      refine ⟨l.dropLast.prod, l.getLast hl_ne, (ih _).mpr ⟨l.dropLast, ?_, ?_, rfl⟩,
        hl _ (List.getLast_mem hl_ne), ?_⟩
      · simp [hlen]
      · exact fun z hz ↦ hl z (List.dropLast_subset l hz)
      · simpa using congr_arg List.prod (List.dropLast_append_getLast hl_ne)

/-- On a countable monoid with measurable singletons, an element has positive mass under some
convolution power of `μ` if and only if it lies in the submonoid generated by the support
`{x | μ {x} ≠ 0}`. -/
theorem exists_pos_mconvPow_apply_singleton_iff (μ : Measure M) [SFinite μ] (g : M) :
    (∃ n : ℕ, 0 < (μ.mconvPow n) {g}) ↔ g ∈ Submonoid.closure {x | μ {x} ≠ 0} := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨l, -, hl, rfl⟩ := (mconvPow_apply_singleton_pos_iff μ n g).mp hn
    exact Submonoid.list_prod_mem _ fun x hx ↦
      Submonoid.subset_closure (pos_iff_ne_zero.mp (hl x hx))
  · intro hg
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
    exact ⟨l.length, (mconvPow_apply_singleton_pos_iff μ l.length l.prod).mpr
      ⟨l, rfl, fun x hx ↦ pos_iff_ne_zero.mpr (hl x hx), rfl⟩⟩

end Countable

section Group

variable {G : Type*} [Group G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- On a countable group with measurable singletons, the singleton mass of a convolution is
given by the convolution sum `(μ ∗ₘ ν) {g} = ∑' h, μ {h} * ν {h⁻¹ * g}`. -/
theorem mconv_apply_singleton (μ ν : Measure G) [SFinite ν] (g : G) :
    (μ ∗ₘ ν) {g} = ∑' h : G, μ {h} * ν {h⁻¹ * g} := by
  classical
  rw [← lintegral_indicator_one (measurableSet_singleton g),
    lintegral_mconv (measurable_one.indicator (measurableSet_singleton g))]
  have hin (h : G) :
      ∫⁻ k : G, ({g} : Set G).indicator (1 : G → ℝ≥0∞) (h * k) ∂ν = ν {h⁻¹ * g} := by
    have hind : (fun k : G ↦ ({g} : Set G).indicator (1 : G → ℝ≥0∞) (h * k)) =
        ({h⁻¹ * g} : Set G).indicator 1 := by
      ext k
      simp [Set.indicator_apply, eq_inv_mul_iff_mul_eq]
    rw [hind, lintegral_indicator_one (measurableSet_singleton _)]
  simp_rw [hin, lintegral_countable', mul_comm (ν _)]

end Group

section FintypeGroup

variable {G : Type*} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- On a finite group with measurable singletons, the real singleton mass of a convolution of
finite measures is `∑ h, μ.real {h} * ν.real {h⁻¹ * g}`. -/
theorem measureReal_mconv_singleton (μ ν : Measure G)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : G) :
    (μ ∗ₘ ν).real {g} = ∑ h : G, μ.real {h} * ν.real {h⁻¹ * g} := by
  rw [measureReal_def, mconv_apply_singleton, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp [measureReal_def]

end FintypeGroup

end MeasureTheory.Measure
