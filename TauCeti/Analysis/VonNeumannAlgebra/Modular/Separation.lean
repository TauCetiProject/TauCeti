/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Polar
import TauCeti.Analysis.VonNeumannAlgebra.Modulus
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Simultaneous separation on the self-adjoint part of a von Neumann algebra

The self-adjoint operator ball is weak-operator compact. Its image in the weak dual of
the real test space is therefore compact and convex. Hahn–Banach would separate any
missing functional by a single test, contradicting the polar factor estimate.
For `y` in the commutant and `0 < μ.re`, the real moments of `y Ω` thus agree with those
of `μ • x Ω` for one self-adjoint `x ∈ M` of norm at most `‖y‖ / μ.re`. At `μ = 1` this
represents the real orthogonal projection of `y Ω` onto the closed self-adjoint orbit.
Complex weights are used in the bounded modular resolvent identity.

This proves the existence assertion of Rieffel–van Daele (1977), Lemma 4.3.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, §4.
-/

open ContinuousLinearMapWOT ContinuousLinearMap
open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section

open scoped InnerProduct ComplexOrder

variable {M : VonNeumannAlgebra H}

/-- A scaled polar factor of the self-adjoint test operator `a` gives the required
one-sided bound for this test. The choice of `x` here may depend on `a`. -/
private theorem exists_isSelfAdjoint_re_inner_le (Ω : H) (y : H →L[ℂ] H) (hy : y ∈ M.commutant)
    (μ : ℂ) (hμ : 0 < μ.re) (a : H →L[ℂ] H) (ha : a ∈ M) (h : IsSelfAdjoint a) :
    ∃ x : H →L[ℂ] H, x ∈ M ∧ IsSelfAdjoint x ∧ ‖x‖ ≤ ‖y‖ / μ.re ∧
      (⟪a Ω, y Ω⟫_ℂ).re ≤ (μ * ⟪a Ω, x Ω⟫_ℂ).re := by
  let c := ‖y‖ / μ.re
  have hc : 0 ≤ c := div_nonneg (norm_nonneg _) hμ.le
  have hu : IsSelfAdjoint a.polarFactor := by
    rw [isSelfAdjoint_iff', ← polarFactor_adjoint, h.adjoint_eq]
  refine ⟨c • a.polarFactor, M.toStarSubalgebra.toSubalgebra.toSubmodule.smul_of_tower_mem c
    (polarFactor_mem ha), IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) hu, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_of_le_one_right hc a.isPartialIsometry_polarFactor.opNorm_le_one
  have comm : Commute a.modulus (a.polarFactor†) := by
    simp only [commute_iff_eq, mul_def]
    rw [modulus_comp_adjoint_polarFactor,
      hu.adjoint_eq, h.adjoint_eq, polarFactor_comp_modulus]
  have hy' := mem_commutant_iff.mp hy _ (modulus_mem ha)
  have bound := a.norm_inner_le_mul_re_inner_modulus y Ω (comm.mul_right hy')
  have real := (Complex.nonneg_iff.mp (a.isPositive_modulus.inner_nonneg_left Ω)).2.symm
  have hprod : μ.re * c = ‖y‖ := mul_div_cancel₀ _ hμ.ne'
  rw [_root_.smul_apply, ← Complex.coe_smul, inner_smul_right,
    ← adjoint_inner_left a.polarFactor, adjoint_polarFactor_apply_apply]
  rw [← mul_assoc]
  simpa [Complex.mul_re, real, hprod] using (Complex.re_le_norm _).trans bound

end

private noncomputable def selfAdjointTests (M : VonNeumannAlgebra H) : Submodule ℝ (H →L[ℂ] H) :=
  M.toStarSubalgebra.toSubalgebra.toSubmodule.restrictScalars ℝ ⊓
    selfAdjoint.submodule ℝ (H →L[ℂ] H)

private theorem mem_selfAdjointTests {M : VonNeumannAlgebra H} {x : H →L[ℂ] H} :
    x ∈ selfAdjointTests M ↔ x ∈ M ∧ IsSelfAdjoint x := by
  simp [selfAdjointTests, ← Submodule.mem_toAddSubgroup (selfAdjoint.submodule ℝ (H →L[ℂ] H)),
    selfAdjoint.mem_iff, isSelfAdjoint_iff]

private noncomputable def probe (M : VonNeumannAlgebra H) (Ω : H) (μ : ℂ) :
    (H →L[ℂ] H) →ₗ[ℝ] WeakDual ℝ (selfAdjointTests M) :=
  letI := InnerProductSpace.rclikeToReal ℂ H
  let ev := ContinuousLinearMap.apply ℂ H Ω
  let test := (ev.restrictScalars ℝ).comp (selfAdjointTests M).subtypeL
  let riesz : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  let moment : (H →L[ℂ] H) →L[ℝ] H →L[ℝ] ℝ := riesz.comp ((μ • ev).restrictScalars ℝ)
  let pullback := test.precomp ℝ
  let f : (H →L[ℂ] H) →L[ℝ] StrongDual ℝ (selfAdjointTests M) := pullback.comp moment
  StrongDual.toWeakDual.toLinearMap.comp f.toLinearMap

private theorem probe_apply (M : VonNeumannAlgebra H) (Ω : H) (μ : ℂ)
    (x : H →L[ℂ] H) (a : selfAdjointTests M) :
    probe M Ω μ x a = (μ * ⟪a.val Ω, x Ω⟫_ℂ).re := by
  let := InnerProductSpace.rclikeToReal ℂ H
  have ev : probe M Ω μ x a = ⟪μ • x Ω, a.val Ω⟫_ℝ := by
    -- The Riesz map is real-linear here, while innerSL is bundled as semilinear.
    let riesz : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
    refine Eq.trans (b := riesz (μ • x Ω) (a.val Ω)) ?_ (innerSL_apply_apply ℝ _ _)
    simp [probe, riesz]
  rw [ev, real_inner_comm, real_inner_eq_re_inner ℂ, inner_smul_right, RCLike.re_to_complex]

private theorem isCompact_probe_image (M : VonNeumannAlgebra H) (Ω : H) (μ : ℂ) (c : ℝ) :
    IsCompact (probe M Ω μ ''
      ((selfAdjointTests M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 c)) := by
  have hu := M.isCompact_image_ofCLM_inter_closedBall 0 c
  have hf : Continuous (fun x : H →WOT[ℂ] H => probe M Ω μ x.toCLM) := by
    apply WeakDual.continuous_of_continuous_eval
    intro a
    simp only [probe_apply]
    exact (continuous_const.mul (ContinuousLinearMapWOT.continuous_inner_apply
      continuous_id Ω (a.val Ω))).re
  have hi := (hu.inter_right isClosed_image_ofCLM_setOf_isSelfAdjoint).image hf
  rw [← Set.image_inter ofCLM_injective, Set.image_image, Set.inter_right_comm] at hi
  have tests : (selfAdjointTests M : Set (H →L[ℂ] H)) = ↑M ∩ {x | IsSelfAdjoint x} := by
    ext x
    simp [mem_selfAdjointTests]
  simpa only [tests, Function.comp_def, toCLM_ofCLM] using hi

/-- For arbitrary `y ∈ M.commutant` and `μ : ℂ` with `0 < μ.re`, there is a self-adjoint
`x ∈ M` with `‖x‖ ≤ ‖y‖ / μ.re` such that
`(⟪a Ω, y Ω⟫_ℂ).re = (μ * ⟪a Ω, x Ω⟫_ℂ).re` for every self-adjoint `a ∈ M`.
The vector `Ω` need not be cyclic or separating. -/
public theorem exists_isSelfAdjoint_eq_re_inner (M : VonNeumannAlgebra H) (Ω : H)
    (y : H →L[ℂ] H) (hy : y ∈ M.commutant) (μ : ℂ) (hμ : 0 < μ.re) :
    ∃ x : H →L[ℂ] H, x ∈ M ∧ IsSelfAdjoint x ∧ ‖x‖ ≤ ‖y‖ / μ.re ∧
      ∀ a : H →L[ℂ] H, a ∈ M → IsSelfAdjoint a →
        (⟪a Ω, y Ω⟫_ℂ).re = (μ * ⟪a Ω, x Ω⟫_ℂ).re := by
  let c := ‖y‖ / μ.re
  let S := probe M Ω μ '' ((selfAdjointTests M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 c)
  have mem : probe M Ω 1 y ∈ S := by
    have convex : Convex ℝ S :=
      ((selfAdjointTests M).convex.inter (convex_closedBall _ _)).linear_image (probe M Ω μ)
    have closed : IsClosed S := (isCompact_probe_image M Ω μ c).isClosed
    rw [← iInter_halfSpaces_eq convex closed, Set.mem_iInter]
    intro f
    obtain ⟨a, e⟩ := WeakDual.exists_forall_apply_eq_apply f
    obtain ⟨ha, hsa⟩ := mem_selfAdjointTests.mp a.property
    obtain ⟨x, hx, hs, hn, hw⟩ := exists_isSelfAdjoint_re_inner_le Ω y hy μ hμ a.val ha hsa
    have m : x ∈ (selfAdjointTests M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 c :=
      ⟨mem_selfAdjointTests.mpr ⟨hx, hs⟩, by simpa [Metric.mem_closedBall, c] using hn⟩
    refine ⟨_, ⟨x, m, rfl⟩, ?_⟩
    simp only [e, probe_apply, one_mul]
    exact hw
  obtain ⟨x, ⟨ht, hn⟩, he⟩ := mem
  obtain ⟨hx, hs⟩ := mem_selfAdjointTests.mp ht
  refine ⟨x, hx, hs, by simpa [Metric.mem_closedBall] using hn, ?_⟩
  intro a ha hsa
  let test : selfAdjointTests M := ⟨a, mem_selfAdjointTests.mpr ⟨ha, hsa⟩⟩
  have e := congrArg (fun f : WeakDual ℝ (selfAdjointTests M) => f test) he.symm
  simpa only [probe_apply, one_mul, test] using e

end VonNeumannAlgebra
