/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Extending maps on finite-rank operators in Schatten norm

The finite-rank operators form a common dense domain for all Schatten exponents.
A bound in the extended Schatten gauge both places the images in the target class
and controls the operator norm of the unique extension. At the infinite exponent
the target consists of compact operators. Extensions at ordered exponents agree on
the smaller class by density of the common finite-rank domain.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Include a finite-rank endomorphism in the Schatten class of any exponent. -/
def finiteRankToSchatten : finiteRankOperators 𝕜 H →ₗ[𝕜] SchattenClass 𝕜 p H H where
  toFun A := ⟨A.val, by
    have : Module.Finite 𝕜 A.val.toLinearMap.range :=
      Module.Finite.of_fg (mem_finiteRankOperators.mp A.property).fg_range
    exact mem_finiteSubmodule_schattenOperatorGauge_of_rank_le p
      (Module.finrank_eq_rank 𝕜 A.val.toLinearMap.range).ge⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toContinuousLinearMap_finiteRankToSchatten (A : finiteRankOperators 𝕜 H) :
    (finiteRankToSchatten p A).toContinuousLinearMap = A.val := by rfl

/-- The common finite-rank domain is dense for the Schatten norm. -/
theorem denseRange_finiteRankToSchatten :
    DenseRange (finiteRankToSchatten (𝕜 := 𝕜) (H := H) p) := by
  apply (SchattenClass.dense_setOf_rank_le (𝕜 := 𝕜) (E := H) (F := H) p).mono
  rintro A ⟨k, hk⟩
  have : Module.Finite 𝕜 A.toContinuousLinearMap.toLinearMap.range :=
    Module.rank_lt_aleph0_iff.mp (hk.trans_lt Cardinal.natCast_lt_aleph0)
  exact ⟨⟨A.toContinuousLinearMap, mem_finiteRankOperators.mpr Submodule.FG.of_finite⟩, rfl⟩

/-- A linear map on finite-rank operators bounded in the extended Schatten gauge
has a unique continuous extension to the Schatten class, with the same bound.
Uniqueness holds among all continuous linear maps agreeing on finite-rank operators. -/
theorem exists_schattenExtension (T : finiteRankOperators 𝕜 H →ₗ[𝕜] (K →L[𝕜] K))
    (C : ℝ≥0) (hT : ∀ A, schattenGauge p (T A) ≤ C * schattenGauge p A.val) :
    ∃ S : SchattenClass 𝕜 p H H →L[𝕜] SchattenClass 𝕜 p K K,
      ‖S‖ ≤ C ∧ (∀ A, (S (finiteRankToSchatten p A)).toContinuousLinearMap = T A) ∧
      ∀ R : SchattenClass 𝕜 p H H →L[𝕜] SchattenClass 𝕜 p K K,
        (∀ A, (R (finiteRankToSchatten p A)).toContinuousLinearMap = T A) → S = R := by
  let i := finiteRankToSchatten (𝕜 := 𝕜) (H := H) p
  let f : finiteRankOperators 𝕜 H →ₗ[𝕜] SchattenClass 𝕜 p K K :=
    { toFun := fun A ↦ ⟨T A, by
        rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply]
        apply (hT A).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top _)
        change schattenGauge p (i A).toContinuousLinearMap < ∞
        simpa only [schattenOperatorGauge_apply] using (i A).gauge_lt_top⟩
      map_add' := fun A B ↦ OperatorGauge.Carrier.ext (T.map_add A B)
      map_smul' := fun c A ↦ OperatorGauge.Carrier.ext (T.map_smul c A) }
  have hd : DenseRange i := denseRange_finiteRankToSchatten p
  have hb (A) : ‖f A‖ ≤ C * ‖i A‖ := by
    have h : ‖f A‖ₑ ≤ (C : ℝ≥0∞) * ‖i A‖ₑ := by
      rw [SchattenClass.enorm_eq_schattenGauge, SchattenClass.enorm_eq_schattenGauge]
      exact hT A
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) h
  refine ⟨f.extendOfNorm i, LinearMap.opNorm_extendOfNorm_le hd C.coe_nonneg hb, ?_, ?_⟩
  · intro A
    change (f.extendOfNorm i (i A)).toContinuousLinearMap = T A
    rw [LinearMap.extendOfNorm_eq hd ⟨C, hb⟩]
    rfl
  · intro R hR
    apply LinearMap.extendOfNorm_unique hd C hb
    exact LinearMap.ext fun A ↦ OperatorGauge.Carrier.ext (hR A)

variable {p} {q : ℝ≥0∞} [Fact (1 ≤ q)]

@[simp]
theorem inclusion_finiteRankToSchatten (hpq : p ≤ q) (A : finiteRankOperators 𝕜 H) :
    SchattenClass.inclusion hpq (finiteRankToSchatten p A) = finiteRankToSchatten q A :=
  OperatorGauge.Carrier.ext (by simp)

/-- Extensions at two ordered Schatten exponents commute with inclusion whenever
they agree as bounded operators on the common finite-rank domain. -/
theorem schattenExtension_compatible (hpq : p ≤ q)
    (S : SchattenClass 𝕜 p H H →L[𝕜] SchattenClass 𝕜 p K K)
    (R : SchattenClass 𝕜 q H H →L[𝕜] SchattenClass 𝕜 q K K)
    (h : ∀ A : finiteRankOperators 𝕜 H, (S (finiteRankToSchatten p A)).toContinuousLinearMap =
      (R (finiteRankToSchatten q A)).toContinuousLinearMap) :
    (SchattenClass.inclusion hpq).comp S = R.comp (SchattenClass.inclusion hpq) := by
  apply DFunLike.coe_injective
  apply (denseRange_finiteRankToSchatten p).equalizer
    ((SchattenClass.inclusion hpq).comp S).continuous
    (R.comp (SchattenClass.inclusion hpq)).continuous
  funext A
  apply OperatorGauge.Carrier.ext
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    SchattenClass.toContinuousLinearMap_inclusion, inclusion_finiteRankToSchatten] using h A

end TauCeti
