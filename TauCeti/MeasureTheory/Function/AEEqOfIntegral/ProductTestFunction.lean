/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma

/-!
# Locally integrable functions of several variables are determined by products of test functions

A locally integrable function `S` on a finite product `∀ i, X i` of locally compact spaces is
determined almost everywhere by its integrals against the products `x ↦ ∏ i, f i (x i)` of compactly
supported continuous functions of one variable. For a finite power `ι → X` these are the test
functions `f₁ ⊗ ⋯ ⊗ f_n` against which the correlation functions of a field are measured.
-/

public section

open MeasureTheory Set
open scoped CompactlySupported BoundedContinuousFunction

namespace TauCeti

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, LocallyCompactSpace (X i)] [∀ i, SecondCountableTopology (X i)] [∀ i, T2Space (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {μ : ∀ i, Measure (X i)}
  [∀ i, IsFiniteMeasureOnCompacts (μ i)]

omit [∀ i, IsFiniteMeasureOnCompacts (μ i)] in
/-- An integrable function on `∀ i, X i` whose integrals against all products of bounded continuous
functions of one variable vanish is zero almost everywhere. -/
private theorem ae_eq_zero_of_forall_integral_mul_prod_boundedContinuous [∀ i, SigmaFinite (μ i)]
    {a : (∀ i, X i) → ℝ} (ha : Integrable a (Measure.pi μ))
    (h : ∀ f : ∀ i, X i →ᵇ ℝ, ∫ x, a x * ∏ i, f i (x i) ∂Measure.pi μ = 0) :
    a =ᵐ[Measure.pi μ] 0 := by
  have (i : ι) : TopologicalSpace.PseudoMetrizableSpace (X i) := inferInstance
  set ν := Measure.pi μ
  -- The positive and negative parts of `a` are densities of finite measures that agree on
  -- products of bounded continuous functions, so they are equal.
  have := isFiniteMeasure_withDensity_ofReal ha.2
  have : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (-a x)) :=
    isFiniteMeasure_withDensity_ofReal ha.neg.2
  have hint (f : ∀ i, X i →ᵇ ℝ) {b : (∀ i, X i) → ℝ} (hb : Integrable b ν) :
      Integrable (fun x ↦ b x * ∏ i, f i (x i)) ν := by
    refine hb.mul_bdd (c := ∏ i, ‖f i‖)
      (by fun_prop : Continuous fun x : ∀ i, X i ↦ ∏ i, f i (x i)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (f i).norm_coe_le_norm _
  have heq : ν.withDensity (fun x ↦ ENNReal.ofReal (a x)) =
      ν.withDensity fun x ↦ ENNReal.ofReal (-a x) := by
    let e : (∀ i, X i) ≃ᵐ (∀ i, X i) × PUnit := MeasurableEquiv.prodPUnit.symm
    -- By definition the inverse of `MeasurableEquiv.prodPUnit` pairs `x` with the point.
    have he (x : ∀ i, X i) : e x = (x, PUnit.unit) := rfl
    refine e.map_measurableEquiv_injective ?_
    refine Measure.ext_of_integral_prod_mul_boundedContinuousFunction fun f g ↦ ?_
    simp_rw [integral_map_equiv, he, integral_mul_const]
    congr 1
    rw [integral_withDensity_eq_integral_toReal_smul₀ ha.1.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ (f := fun x ↦ ENNReal.ofReal (-a x))
        ha.neg.1.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← sub_eq_zero]
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
    rw [← integral_sub (hint f ha.pos_part) (hint f ha.neg_part)]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (h f)
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have hae := (withDensity_eq_iff_of_sigmaFinite ha.1.aemeasurable.ennreal_ofReal
    ha.neg.1.aemeasurable.ennreal_ofReal).mp heq
  filter_upwards [hae] with x hx
  have h' := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_ofReal'] at h'
  simpa [h'] using (max_zero_sub_max_neg_zero_eq_self (a x)).symm

omit [∀ i, LocallyCompactSpace (X i)] [∀ i, IsFiniteMeasureOnCompacts (μ i)] in
/-- The product of a locally integrable function on `∀ i, X i` with a product of compactly supported
continuous functions of one variable is integrable. -/
theorem _root_.MeasureTheory.LocallyIntegrable.integrable_mul_prod {S : (∀ i, X i) → ℝ}
    (hS : LocallyIntegrable S (Measure.pi μ)) (f : ∀ i, C_c(X i, ℝ)) :
    Integrable (fun x ↦ S x * ∏ i, f i (x i)) (Measure.pi μ) := by
  have hsupp : HasCompactSupport fun x : ∀ i, X i ↦ ∏ i, f i (x i) := by
    refine HasCompactSupport.intro
      (isCompact_univ_pi fun i ↦ (f i).hasCompactSupport.isCompact) fun x hx ↦ ?_
    simp only [mem_univ_pi, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)
  exact hS.integrable_smul_right_of_hasCompactSupport (by fun_prop) hsupp

/-- A locally integrable function on `∀ i, X i` whose integrals against all products of compactly
supported continuous functions of one variable vanish is zero almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_mul_prod_eq_zero {S : (∀ i, X i) → ℝ}
    (hS : LocallyIntegrable S (Measure.pi μ))
    (h : ∀ f : ∀ i, C_c(X i, ℝ), ∫ x, S x * ∏ i, f i (x i) ∂Measure.pi μ = 0) :
    S =ᵐ[Measure.pi μ] 0 := by
  let K (i : ι) := CompactExhaustion.choice (X i)
  -- Cut `S` off by the product of functions equal to `1` on the compact sets `K i n`.
  have hg (n : ℕ) (i : ι) : ∃ g : C_c(X i, ℝ), EqOn g 1 (K i n) := by
    obtain ⟨g, hg1, hgc, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      ((K i).isCompact n) isOpen_univ (subset_univ _)
    exact ⟨⟨g, hgc⟩, hg1⟩
  choose g hg using hg
  have hcut (n : ℕ) : (fun x ↦ S x * ∏ i, g n i (x i)) =ᵐ[Measure.pi μ] 0 := by
    refine ae_eq_zero_of_forall_integral_mul_prod_boundedContinuous
      (hS.integrable_mul_prod (g n)) fun f ↦ ?_
    rw [← h fun i ↦ ⟨(f i).toContinuousMap * (g n i).toContinuousMap,
      (g n i).hasCompactSupport.mul_left⟩]
    congr with x
    simp only [CompactlySupportedContinuousMap.coe_mk, mul_apply,
      Finset.prod_mul_distrib]
    exact mul_right_comm _ _ _ |>.trans (mul_assoc _ _ _)
  filter_upwards [ae_all_iff.mpr hcut] with x hx
  obtain ⟨n, hn⟩ : ∃ n, ∀ i, x i ∈ K i n := by
    choose m hm using fun i ↦ (K i).exists_mem (x i)
    exact ⟨Finset.univ.sup m, fun i ↦ (K i).subset (Finset.le_sup (Finset.mem_univ i)) (hm i)⟩
  simpa [Finset.prod_eq_one fun i _ ↦ hg n i (hn i)] using hx n

/-- Two locally integrable functions on `∀ i, X i` with the same integrals against all products of
compactly supported continuous functions of one variable agree almost everywhere. -/
theorem ae_eq_of_forall_integral_mul_prod_eq {S S' : (∀ i, X i) → ℝ}
    (hS : LocallyIntegrable S (Measure.pi μ))
    (hS' : LocallyIntegrable S' (Measure.pi μ))
    (h : ∀ f : ∀ i, C_c(X i, ℝ), ∫ x, S x * ∏ i, f i (x i) ∂Measure.pi μ =
      ∫ x, S' x * ∏ i, f i (x i) ∂Measure.pi μ) :
    S =ᵐ[Measure.pi μ] S' := by
  refine (ae_eq_zero_of_forall_integral_mul_prod_eq_zero (hS.sub hS') fun f ↦ ?_).mono
    fun x hx ↦ sub_eq_zero.mp hx
  simp_rw [Pi.sub_apply, sub_mul]
  rw [integral_sub (hS.integrable_mul_prod f) (hS'.integrable_mul_prod f), h f, sub_self]

end TauCeti
