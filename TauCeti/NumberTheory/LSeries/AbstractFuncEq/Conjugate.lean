/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Conjugating the completed Mellin transform

For equal-weight weak functional-equation pairs, conjugating the first function on the positive
axis conjugates the entire modified Mellin transform and both polar corrections. The residue
at the weight involves the product of the root number with the dual constant term.
The identity includes the values Mathlib assigns at the two possible poles.
-/

public section

open Complex Filter Set
open scoped Topology ComplexConjugate

namespace WeakFEPair

/-- The constant term of a weak functional-equation pair is its limit at infinity. -/
theorem tendsto_f_atTop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : WeakFEPair E) :
    Tendsto P.f atTop (𝓝 P.f₀) :=
  tendsto_sub_nhds_zero_iff.mp ((P.hf_top (-1)).trans_tendsto (tendsto_rpow_neg_atTop zero_lt_one))

variable {P Q : WeakFEPair ℂ}

/-- Mellin data that are conjugate near infinity have conjugate constant terms there. -/
theorem f₀_eq_conj_of_eventuallyEq (hf : Q.f =ᶠ[atTop] conj ∘ P.f) : Q.f₀ = conj P.f₀ :=
  tendsto_nhds_unique_of_eventuallyEq Q.tendsto_f_atTop
    (continuous_conj.continuousAt.tendsto.comp P.tendsto_f_atTop) hf

/-- For conjugate Mellin data of equal weight, the root-number-weighted dual constant terms
are conjugates. -/
theorem ε_mul_g₀_eq_conj_of_eventuallyEq (hk : Q.k = P.k) (hf : Q.f =ᶠ[𝓝[>] 0] conj ∘ P.f) :
    Q.ε * Q.g₀ = conj (P.ε * P.g₀) := by
  apply tendsto_nhds_unique_of_eventuallyEq (Q.symm.tendsto_f_atTop.const_mul Q.ε)
    (continuous_conj.continuousAt.tendsto.comp (P.symm.tendsto_f_atTop.const_mul P.ε))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hf.comp_tendsto tendsto_inv_atTop_nhdsGT_zero]
    with t ht h
  have h : Q.f (1 / t) = conj (P.f (1 / t)) := by simpa only [one_div, Function.comp_apply] using h
  rw [Q.h_feq t ht, P.h_feq t ht, hk] at h
  simp only [smul_eq_mul, map_mul, conj_ofReal] at h
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht P.k).ne')
  simpa only [Function.comp_apply, symm_f, map_mul, mul_assoc, mul_left_comm, mul_comm]
    using h

/-- The completed Mellin transforms of conjugate data of the same weight are reflected complex
conjugates at every argument, including zero and the weight. -/
theorem Λ_eq_conj_of_eqOn (hk : Q.k = P.k) (hf : EqOn Q.f (conj ∘ P.f) (Ioi 0)) (s : ℂ) :
    Q.Λ s = conj (P.Λ (conj s)) := by
  have hf₀ := f₀_eq_conj_of_eventuallyEq (hf.eventuallyEq_of_mem (Ioi_mem_atTop 0))
  have hg₀ := ε_mul_g₀_eq_conj_of_eventuallyEq hk (hf.eventuallyEq_of_mem self_mem_nhdsWithin)
  have hm : Q.Λ₀ s = conj (P.Λ₀ (conj s)) := by
    rw [Λ₀, Λ₀, ← TauCeti.mellin_conj]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hft : Q.f t = conj (P.f t) := hf ht
    simp only [f_modif, Pi.add_apply, indicator_apply, hk, smul_eq_mul, hf₀, hft]
    split_ifs <;> simp [map_sub, map_mul, mul_right_comm Q.ε _ Q.g₀, hg₀, mul_right_comm P.ε _ P.g₀]
  rw [Λ, Λ, hm, hf₀, hk]
  simp only [smul_eq_mul, map_sub, map_mul, map_div₀, map_one, conj_conj, conj_ofReal]
  simp only [div_mul_eq_mul_div, hg₀, map_mul]

end WeakFEPair
