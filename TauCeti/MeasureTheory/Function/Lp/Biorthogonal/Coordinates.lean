/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Coordinates of the dual of a finite coefficient space

The range of `TauCeti.synthesisLp` is the space of finite coefficient sums, with the norm
inherited from the ambient Bochner space. Every continuous functional on this range is
determined by its restrictions to the elementary sums `a i • x`. When the scalar coordinates
admit biorthogonal tests, every tuple of continuous functionals occurs in this way.

`TauCeti.BiorthogonalAt.finiteDualEquiv` gives this continuous linear identification. The functional
associated with a tuple evaluates by the finite dual pairing and has operator norm exactly
`TauCeti.jointDualNorm`. On finite measure spaces, the existing quotient formula therefore
describes the norm of every functional by its Bochner representatives. The coordinate
identification itself allows arbitrary measures, includes both endpoint exponents, and does
not require completeness of the vector space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and its proof, pp. 29–33.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace TauCeti

variable {Ω ι 𝕜 X : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {μ : Measure Ω} {p : ℝ≥0∞} [Fintype ι] [Fact (1 ≤ p)]
  {a : ι → Ω → 𝕜}

omit [Fact (1 ≤ p)] in
/-- Synthesis of a singleton tuple is the corresponding elementary coefficient sum. -/
@[simp]
theorem synthesisLp_single [DecidableEq ι] (ha : ∀ i, MemLp (a i) p μ) (i : ι) (x : X) :
    synthesisLp ha (Pi.single i x) = ((ha i).smul (memLp_top_const x)).toLp _ := by
  apply Lp.ext
  filter_upwards [coeFn_synthesisLp ha (Pi.single i x),
    ((ha i).smul (r := p) (memLp_top_const x)).coeFn_toLp] with ω h₁ h₂
  simp [h₁, h₂, Pi.single_apply]

/-- The continuous map inserting the `i`-th vector coefficient in the finite coefficient space. -/
def synthesisLpSingle (ha : ∀ i, MemLp (a i) p μ) (i : ι) :
    X →L[𝕜] LinearMap.range (synthesisLp (X := X) ha) := by
  classical
  let L := (synthesisLp (X := X) ha).rangeRestrict.comp (LinearMap.single 𝕜 (fun _ ↦ X) i)
  exact L.mkContinuous (eLpNorm (a i) p μ).toReal fun x ↦ by
    calc
      ‖L x‖ = ‖synthesisLp ha (Pi.single i x)‖ := rfl
      _ = (eLpNorm (a i) p μ).toReal * ‖x‖ := by
        rw [synthesisLp_single, Lp.norm_toLp]
        have hnorm := congrArg ENNReal.toReal ((ha i).aestronglyMeasurable.eLpNorm_smul_const x p)
        simpa only [Pi.smul_def', ENNReal.toReal_mul, toReal_eNorm] using hnorm
      _ ≤ _ := le_rfl

/-- The elementary coefficient map is synthesis of a singleton tuple, restricted to its range. -/
@[simp]
theorem synthesisLpSingle_apply [DecidableEq ι] (ha : ∀ i, MemLp (a i) p μ)
    (i : ι) (x : X) :
    synthesisLpSingle ha i x = (synthesisLp ha).rangeRestrict (Pi.single i x) := by
  classical
  simp only [synthesisLpSingle, LinearMap.mkContinuous_apply, LinearMap.comp_apply,
    LinearMap.single_apply]
  apply congrArg (synthesisLp ha).rangeRestrict
  ext j
  by_cases hj : j = i <;> simp [hj]

/-- Restricting a continuous functional to each elementary coefficient sum gives its coordinates. -/
def finiteDualCoordinates (ha : ∀ i, MemLp (a i) p μ) :
    StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) ha)) →L[𝕜] ι → StrongDual 𝕜 X where
  toFun Φ i := Φ.comp (synthesisLpSingle ha i)
  map_add' Φ Ψ := by ext i x; simp
  map_smul' c Φ := by ext i x; simp
  cont := continuous_pi fun i ↦ continuous_id.clm_comp_const (synthesisLpSingle ha i)

/-- A dual coordinate evaluates a functional on an elementary coefficient sum. -/
@[simp]
theorem finiteDualCoordinates_apply (ha : ∀ i, MemLp (a i) p μ)
    (Φ : StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) ha))) (i : ι) (x : X) :
    finiteDualCoordinates ha Φ i x = Φ (synthesisLpSingle ha i x) :=
  (rfl)

/-- Evaluation on a finite synthesis is the sum of the coordinate evaluations. -/
theorem sum_finiteDualCoordinates_apply (ha : ∀ i, MemLp (a i) p μ)
    (Φ : StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) ha))) (x : ι → X) :
    ∑ i, finiteDualCoordinates ha Φ i (x i) = Φ ((synthesisLp ha).rangeRestrict x) := by
  classical
  simp only [finiteDualCoordinates_apply, synthesisLpSingle_apply, ← map_sum,
    LinearMap.sum_single_apply]

/-- The dual-coordinate norm is the operator norm of the original functional. This does not
require independence or biorthogonal tests. -/
@[simp]
theorem jointDualNorm_finiteDualCoordinates (ha : ∀ i, MemLp (a i) p μ)
    (Φ : StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) ha))) :
    jointDualNorm a p μ (finiteDualCoordinates ha Φ) = ‖Φ‖ₑ := by
  have hle : jointDualNorm a p μ (finiteDualCoordinates ha Φ) ≤ ‖Φ‖ₑ := by
    refine jointDualNorm_le_iff.2 fun x hx ↦ ?_
    rw [sum_finiteDualCoordinates_apply]
    have hnorm : ‖(synthesisLp ha).rangeRestrict x‖ₑ ≤ 1 := by
      rw [← enorm_synthesisLp ha] at hx
      exact hx
    exact (Φ.le_opENorm _).trans (mul_le_of_le_one_right' hnorm)
  refine le_antisymm hle ?_
  have hfin : jointDualNorm a p μ (finiteDualCoordinates ha Φ) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) hle
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  refine ContinuousLinearMap.opNorm_le_of_unit_norm ENNReal.toReal_nonneg fun F hF ↦ ?_
  obtain ⟨x, hx⟩ := F.property
  have hball : jointSumNorm a p μ x ≤ 1 := by
    rw [← enorm_synthesisLp ha, hx, ← ofReal_norm, Submodule.norm_coe]
    exact ENNReal.ofReal_le_one.2 hF.le
  have hval : Φ F = ∑ i, finiteDualCoordinates ha Φ i (x i) := by
    rw [sum_finiteDualCoordinates_apply]
    congr 1
    exact Subtype.ext hx.symm
  rw [hval]
  exact (ENNReal.toReal_mono hfin (enorm_sum_apply_le_jointDualNorm hball)).trans_eq'
    (toReal_eNorm _).symm

/-- Biorthogonal scalar coordinates identify the whole continuous dual of the finite
coefficient space with tuples of continuous functionals on the vector space. -/
def BiorthogonalAt.finiteDualEquiv {b : ι → Ω → 𝕜} (hab : BiorthogonalAt a b p μ) :
    StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) hab.memLp_left)) ≃L[𝕜]
      (ι → StrongDual 𝕜 X) := by
  classical
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have : p.conjExponent.HolderConjugate p := (inferInstance : p.HolderConjugate _).symm
  refine ContinuousLinearEquiv.ofBijective
    (𝕜 := 𝕜) (𝕜' := 𝕜) (σ := RingHom.id 𝕜)
    (E := StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) hab.memLp_left)))
    (F := ι → StrongDual 𝕜 X) (finiteDualCoordinates hab.memLp_left)
    (LinearMap.ker_eq_bot.mpr ?_) (LinearMap.range_eq_top.mpr ?_)
  · intro Φ Ψ h
    ext F
    obtain ⟨x, hx⟩ := F.property
    have hF : F = (synthesisLp hab.memLp_left).rangeRestrict x := Subtype.ext hx.symm
    rw [hF, ← sum_finiteDualCoordinates_apply, ← sum_finiteDualCoordinates_apply]
    exact congrArg (fun f : ι → StrongDual 𝕜 X ↦ ∑ i, f i (x i)) h
  · intro f
    have hG := hab.memLp_sum_conj_smul f
    let ψ := bochnerDualMap 𝕜 X μ p p.conjExponent (hG.toLp _)
    refine ⟨ψ.comp (LinearMap.range (synthesisLp hab.memLp_left)).subtypeL, ?_⟩
    ext i x
    simp only [ContinuousLinearMap.coe_coe, finiteDualCoordinates_apply, synthesisLpSingle_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    have hψ (y : ι → X) : ψ (synthesisLp hab.memLp_left y) = ∑ j, f j (y j) := by
      rw [bochnerDualMap_apply_of_ae_eq hG.coeFn_toLp (coeFn_synthesisLp _ _),
        ← sum_integral_smul_apply hab.memLp_left hG]
      simp [hab.integral_smul_sum_conj_smul]
    simpa [Pi.single_apply, apply_ite] using hψ (Pi.single i x)

/-- The dual equivalence extracts the restrictions to the elementary coefficient sums. -/
@[simp]
theorem BiorthogonalAt.finiteDualEquiv_apply {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ)
    (Φ : StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) hab.memLp_left))) :
    hab.finiteDualEquiv Φ = finiteDualCoordinates hab.memLp_left Φ :=
  (rfl)

/-- The functional associated with a coordinate tuple evaluates by the finite dual pairing. -/
@[simp]
theorem BiorthogonalAt.finiteDualEquiv_symm_apply_synthesis {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ) (f : ι → StrongDual 𝕜 X) (x : ι → X) :
    hab.finiteDualEquiv.symm f ((synthesisLp hab.memLp_left).rangeRestrict x) =
      ∑ i, f i (x i) := by
  rw [← sum_finiteDualCoordinates_apply, ← hab.finiteDualEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The coordinate tuple has exactly the operator norm of its associated functional. -/
@[simp]
theorem BiorthogonalAt.enorm_finiteDualEquiv_symm {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ) (f : ι → StrongDual 𝕜 X) :
    ‖hab.finiteDualEquiv.symm f‖ₑ = jointDualNorm a p μ f := by
  rw [← jointDualNorm_finiteDualCoordinates hab.memLp_left, ← hab.finiteDualEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply]

end TauCeti
