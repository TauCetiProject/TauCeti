/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport

/-!
# Convolution powers on groups and countable monoids

This file complements `TauCeti.MeasureTheory.Group.Convolution.Power` and
`TauCeti.MeasureTheory.Group.Convolution.MeasureSupport` with right-invariance identities for
convolution (`mconv_eq_smul_of_isMulRightInvariant`, `mconv_eq_self_of_isMulRightInvariant`),
coset concentration along normal subgroups (`ae_mem_pow_smul_mconvPow_of_ae_mem_smul`,
`ae_mem_pow_smul_mconvPow_of_subset_smul`), and characterizations of positive singleton masses on
countable discrete monoids and groups via products of lists in the support and membership in
`Submonoid.closure`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal MeasureTheory Pointwise

namespace MeasureTheory.Measure

section Monoid

variable {M : Type*} [MeasurableSpace M] [Monoid M] [MeasurableMul₂ M]

/-- Convolving a right-invariant s-finite measure on the right with an s-finite measure scales it
by the total mass of the right factor. -/
@[to_additive /-- Convolving an additive right-invariant s-finite measure on the right with an
s-finite measure scales it by the total mass of the right factor. -/]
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
@[to_additive /-- Convolving an additive right-invariant s-finite measure on the right with a
probability measure fixes the right-invariant measure. -/]
theorem mconv_eq_self_of_isMulRightInvariant (π μ : Measure M) [IsProbabilityMeasure μ] [SFinite π]
    [π.IsMulRightInvariant] :
    π ∗ₘ μ = π := by
  rw [mconv_eq_smul_of_isMulRightInvariant, measure_univ, one_smul]

end Monoid

section Countable

variable {M : Type*} [Monoid M] [Countable M] [MeasurableSpace M] [MeasurableSingletonClass M]

/-- On a countable monoid with measurable singletons, a singleton has positive mass under `μ ∗ₘ ν`
if and only if it is the product of two atoms of positive mass. -/
@[to_additive /-- On a countable additive monoid with measurable singletons, a singleton has
positive mass under `μ ∗ ν` if and only if it is the sum of two atoms of positive mass. -/]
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
@[to_additive /-- On a countable additive monoid with measurable singletons, `g` has positive mass
under `μ.convolutionPower n` if and only if it is a sum of `n` elements of positive `μ`-mass. -/]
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
@[to_additive /-- On a countable additive monoid with measurable singletons, an element has positive
mass under some convolution power of `μ` if and only if it lies in the add-submonoid generated by
the support `{x | μ {x} ≠ 0}`. -/]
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

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

/-- If `μ` concentrates on a coset `g • N` of a normal measurable subgroup `N`, then
`μ.mconvPow n` concentrates on `g ^ n • N`. -/
theorem ae_mem_pow_smul_mconvPow_of_ae_mem_smul {μ : Measure G} {N : Subgroup G} (hN : N.Normal)
    (hN_meas : MeasurableSet (N : Set G)) {g : G} (hμ : ∀ᵐ x ∂μ, x ∈ g • (N : Set G)) (n : ℕ) :
    ∀ᵐ x ∂μ.mconvPow n, x ∈ g ^ n • (N : Set G) := by
  refine ae_mem_mconvPow_of_mul_subset (C := fun n ↦ g ^ n • (N : Set G)) (S := g • (N : Set G))
    (fun k ↦ hN_meas.const_smul (g ^ k)) ⟨1, N.one_mem, by simp⟩ ?_ hμ n
  intro k _ hx
  obtain ⟨x, hx', y, hy', rfl⟩ := Set.mem_mul.mp hx
  obtain ⟨u, hu, rfl⟩ := hx'
  obtain ⟨v, hv, rfl⟩ := hy'
  have hconj : g⁻¹ * u * g ∈ N := hN.conj_mem' u hu g
  refine ⟨(g⁻¹ * u * g) * v, N.mul_mem hconj hv, ?_⟩
  simp only [smul_eq_mul, pow_succ]
  group

end Group

section CountableGroup

variable {G : Type*} [Group G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- If the support `{x | μ {x} ≠ 0}` on a countable discrete group is contained in a coset
`g • N` of a normal subgroup `N`, then `μ.mconvPow n` concentrates on `g ^ n • N`. -/
theorem ae_mem_pow_smul_mconvPow_of_subset_smul {μ : Measure G} {N : Subgroup G} (hN : N.Normal)
    {g : G} (hsub : {x | μ {x} ≠ 0} ⊆ g • (N : Set G)) (n : ℕ) :
    ∀ᵐ x ∂μ.mconvPow n, x ∈ g ^ n • (N : Set G) :=
  ae_mem_pow_smul_mconvPow_of_ae_mem_smul hN (Set.to_countable _).measurableSet
    (ae_iff_of_countable.2 fun _ hx ↦ hsub hx) n

/-- On a countable group with measurable singletons, the singleton mass of a convolution is
given by the convolution sum `(μ ∗ₘ ν) {g} = ∑' h, μ {h} * ν {h⁻¹ * g}`. -/
@[to_additive /-- On a countable additive group with measurable singletons, the singleton mass of
a convolution is given by the convolution sum `(μ ∗ ν) {g} = ∑' h, μ {h} * ν {-h + g}`. -/]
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

end CountableGroup

section FintypeGroup

variable {G : Type*} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- On a finite group with measurable singletons, the real singleton mass of a convolution of
finite measures is `∑ h, μ.real {h} * ν.real {h⁻¹ * g}`. -/
@[to_additive /-- On a finite additive group with measurable singletons, the real singleton mass of
a convolution of finite measures is `∑ h, μ.real {h} * ν.real {-h + g}`. -/]
theorem measureReal_mconv_singleton (μ ν : Measure G)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : G) :
    (μ ∗ₘ ν).real {g} = ∑ h : G, μ.real {h} * ν.real {h⁻¹ * g} := by
  rw [measureReal_def, mconv_apply_singleton, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp [measureReal_def]

end FintypeGroup

end MeasureTheory.Measure
