/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Topology.Algebra.Support

/-!
# Functions of several variables are determined by products of test functions

Let `ν` be a measure on a finite product `∀ i, X i`, not necessarily a product measure.

* If closed sets of the `X i` have bounded continuous outer approximations
  (`HasOuterApproxClosed`), for instance if the `X i` are metrizable, a `ν`-integrable function is
  determined almost everywhere by its integrals against the products `x ↦ ∏ i, f i (x i)` of bounded
  continuous functions of one variable
  (`MeasureTheory.Integrable.ae_eq_of_forall_integral_mul_prod_boundedContinuousFunction_eq`).
* If the `X i` are locally compact, Hausdorff and second countable, a locally `ν`-integrable
  function is determined almost everywhere by its integrals against products of compactly supported
  continuous functions of one variable
  (`MeasureTheory.LocallyIntegrable.ae_eq_of_forall_integral_mul_prod_compactlySupported_eq`). For a
  finite power `ι → X` these are the test functions `f₁ ⊗ ⋯ ⊗ f_n` against which the correlation
  functions of a field are measured.

In each case the products with the test functions are integrable
(`MeasureTheory.Integrable.mul_prod_boundedContinuousFunction`,
`MeasureTheory.LocallyIntegrable.integrable_mul_prod_compactlySupported`).
-/

public section

open Set
open scoped CompactlySupported BoundedContinuousFunction

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {ν : Measure (∀ i, X i)}

/-! ### Products of bounded continuous functions -/

section BoundedContinuous

/-- The product of an integrable function on `∀ i, X i` with a product of bounded continuous
functions of one variable is integrable. -/
theorem Integrable.mul_prod_boundedContinuousFunction {a : (∀ i, X i) → ℝ}
    (ha : Integrable a ν) (f : ∀ i, X i →ᵇ ℝ) :
    Integrable (fun x ↦ a x * ∏ i, f i (x i)) ν := by
  refine ha.mul_bdd (c := ∏ i, ‖f i‖)
    (by fun_prop : Measurable fun x : ∀ i, X i ↦ ∏ i, f i (x i)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (f i).norm_coe_le_norm _

variable [∀ i, HasOuterApproxClosed (X i)]

/-- An integrable function on `∀ i, X i` whose integrals against all products of bounded continuous
functions of one variable vanish is zero almost everywhere. -/
theorem Integrable.ae_eq_zero_of_forall_integral_mul_prod_boundedContinuousFunction_eq_zero
    {a : (∀ i, X i) → ℝ} (ha : Integrable a ν)
    (h : ∀ f : ∀ i, X i →ᵇ ℝ, ∫ x, a x * ∏ i, f i (x i) ∂ν = 0) :
    a =ᵐ[ν] 0 := by
  -- The positive and negative parts of `a` are densities of finite measures that agree on
  -- products of bounded continuous functions, so they are equal.
  have := isFiniteMeasure_withDensity_ofReal ha.2
  have : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (-a x)) :=
    isFiniteMeasure_withDensity_ofReal ha.neg.2
  have heq : ν.withDensity (fun x ↦ ENNReal.ofReal (a x)) =
      ν.withDensity fun x ↦ ENNReal.ofReal (-a x) := by
    let e : (∀ i, X i) ≃ᵐ (∀ i, X i) × PUnit := MeasurableEquiv.prodPUnit.symm
    -- By definition the inverse of `MeasurableEquiv.prodPUnit` pairs `x` with the point.
    have he (x : ∀ i, X i) : e x = (x, PUnit.unit) := rfl
    refine e.map_measurableEquiv_injective ?_
    refine Measure.ext_of_integral_prod_mul_boundedContinuousFunction fun f g ↦ ?_
    simp_rw [integral_map_equiv, he, integral_mul_const]
    congr 1
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal_eq_integral_max_smul ha.1.aemeasurable,
      TauCeti.MeasureTheory.integral_withDensity_ofReal_eq_integral_max_smul (ρ := fun x ↦ -a x)
        ha.neg.1.aemeasurable,
      ← sub_eq_zero]
    simp only [smul_eq_mul]
    rw [← integral_sub (ha.pos_part.mul_prod_boundedContinuousFunction f)
      (ha.neg_part.mul_prod_boundedContinuousFunction f)]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (h f)
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have hae := (withDensity_eq_iff ha.1.aemeasurable.ennreal_ofReal
    ha.neg.1.aemeasurable.ennreal_ofReal ha.lintegral_lt_top.ne).mp heq
  filter_upwards [hae] with x hx
  have h' := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_ofReal'] at h'
  simpa [h'] using (max_zero_sub_max_neg_zero_eq_self (a x)).symm

/-- Two integrable functions on `∀ i, X i` with the same integrals against all products of bounded
continuous functions of one variable agree almost everywhere. -/
theorem Integrable.ae_eq_of_forall_integral_mul_prod_boundedContinuousFunction_eq
    {a b : (∀ i, X i) → ℝ}
    (ha : Integrable a ν) (hb : Integrable b ν)
    (h : ∀ f : ∀ i, X i →ᵇ ℝ, ∫ x, a x * ∏ i, f i (x i) ∂ν = ∫ x, b x * ∏ i, f i (x i) ∂ν) :
    a =ᵐ[ν] b := by
  refine ((ha.sub hb).ae_eq_zero_of_forall_integral_mul_prod_boundedContinuousFunction_eq_zero
    fun f ↦ ?_).mono fun x hx ↦ sub_eq_zero.mp hx
  simp_rw [Pi.sub_apply, sub_mul]
  rw [integral_sub (ha.mul_prod_boundedContinuousFunction f)
    (hb.mul_prod_boundedContinuousFunction f), h f, sub_self]

end BoundedContinuous

/-! ### Products of compactly supported continuous functions -/

variable [∀ i, SecondCountableTopology (X i)] [∀ i, T2Space (X i)]

/-- The product of a locally integrable function on `∀ i, X i` with a product of compactly supported
continuous functions of one variable is integrable. -/
theorem LocallyIntegrable.integrable_mul_prod_compactlySupported {S : (∀ i, X i) → ℝ}
    (hS : LocallyIntegrable S ν) (f : ∀ i, C_c(X i, ℝ)) :
    Integrable (fun x ↦ S x * ∏ i, f i (x i)) ν :=
  hS.integrable_smul_right_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.fintype_prod fun i ↦ (f i).hasCompactSupport)

variable [∀ i, LocallyCompactSpace (X i)]

/-- A locally integrable function on `∀ i, X i` whose integrals against all products of compactly
supported continuous functions of one variable vanish is zero almost everywhere. -/
theorem LocallyIntegrable.ae_eq_zero_of_forall_integral_mul_prod_compactlySupported_eq_zero
    {S : (∀ i, X i) → ℝ}
    (hS : LocallyIntegrable S ν)
    (h : ∀ f : ∀ i, C_c(X i, ℝ), ∫ x, S x * ∏ i, f i (x i) ∂ν = 0) :
    S =ᵐ[ν] 0 := by
  let K (i : ι) := CompactExhaustion.choice (X i)
  -- Cut `S` off by the product of functions equal to `1` on the compact sets `K i n`.
  have hg (n : ℕ) (i : ι) : ∃ g : C_c(X i, ℝ), EqOn g 1 (K i n) := by
    obtain ⟨g, hg1, hgc, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      ((K i).isCompact n) isOpen_univ (subset_univ _)
    exact ⟨⟨g, hgc⟩, hg1⟩
  choose g hg using hg
  have hcut (n : ℕ) : (fun x ↦ S x * ∏ i, g n i (x i)) =ᵐ[ν] 0 := by
    refine Integrable.ae_eq_zero_of_forall_integral_mul_prod_boundedContinuousFunction_eq_zero
      (hS.integrable_mul_prod_compactlySupported (g n)) fun f ↦ ?_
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
theorem LocallyIntegrable.ae_eq_of_forall_integral_mul_prod_compactlySupported_eq
    {S S' : (∀ i, X i) → ℝ}
    (hS : LocallyIntegrable S ν) (hS' : LocallyIntegrable S' ν)
    (h : ∀ f : ∀ i, C_c(X i, ℝ), ∫ x, S x * ∏ i, f i (x i) ∂ν =
      ∫ x, S' x * ∏ i, f i (x i) ∂ν) :
    S =ᵐ[ν] S' := by
  refine ((hS.sub hS').ae_eq_zero_of_forall_integral_mul_prod_compactlySupported_eq_zero
    fun f ↦ ?_).mono fun x hx ↦ sub_eq_zero.mp hx
  simp_rw [Pi.sub_apply, sub_mul]
  rw [integral_sub (hS.integrable_mul_prod_compactlySupported f)
    (hS'.integrable_mul_prod_compactlySupported f), h f, sub_self]

end MeasureTheory
