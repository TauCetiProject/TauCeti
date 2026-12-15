/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Cube
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Binary operator decoupling detects randomized UMD bounds

Fix a vector `x` in an input space. Apply a predictable operator to successive fair signs
times `x`, and compare their sum with the sum obtained by replacing each current sign by
an independent sign while keeping the operator unchanged. Either randomized cube bound
of the output space gives the corresponding comparison with the same constant.

Conversely, if `x` has nonzero seminorm, each operator comparison implies the corresponding
randomized cube bound of the output space, with no loss in the constant. Rank-one operators
already suffice: a continuous functional taking value one on `x` realizes every predictable
output amplitude. Thus the input space needs no UMD assumption. The two directions of the
randomized comparison remain separate. The independent signs are real for both real-linear
and complex-linear coefficient operators.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, pp. 319–321.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

section General

variable {𝕜 X E : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {upper : Bool} {p : ℝ≥0∞} {C : ℝ≥0}

/-- A one-sided randomized cube bound compares a predictably transformed sign sequence
along any input vector with its independently copied sequence. Only the output space is
subject to the randomized bound. -/
theorem CubeRandomBound.eLpNorm_operator_decoupling_le (h : CubeRandomBound E upper p C)
    (x : X) (n : ℕ) (T : (k : ℕ) → (Fin k → Bool) → X →L[𝕜] E) :
    let D := eLpNorm (fun ω : Fin n → Bool ↦ ∑ i : Fin n,
      T i (bitPrefix (finiteWordBits n) i ω)
        (paleyWalshIncrement (finiteWordBits n) (fun _ _ ↦ x) i ω)) p (uniformOn Set.univ)
    let R := eLpNorm (fun z : (Fin n → ℤˣ) × (Fin n → Bool) ↦ ∑ i : Fin n,
      T i (bitPrefix (finiteWordBits n) i z.2) (z.1 i • x)) p
        ((uniformOn Set.univ).prod (uniformOn Set.univ))
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  have hD (ω : Fin n → Bool) (i : Fin n) :
      T i (bitPrefix (finiteWordBits n) i ω)
          (paleyWalshIncrement (finiteWordBits n) (fun _ _ ↦ x) i ω) =
        paleyWalshIncrement (finiteWordBits n) (fun k a ↦ T k a x) i ω := by
    simp only [paleyWalshIncrement_apply]
    split <;> simp
  have hR := rademacherELpNorm_paleyWalshIncrement_eq_eLpNorm_decoupled
    (finiteWordBits n) n p (uniformOn Set.univ) (fun _ ↦ Measurable.of_discrete)
    (fun k a ↦ T k a x)
  have ht := cubeRandomBound_iff.mp h n (fun k a ↦ T k a x)
  dsimp only at ht ⊢
  simpa only [hD, hR, Units.smul_def, map_zsmul] using ht

end General

section RCLike

variable {𝕜 X E : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {upper : Bool} {p : ℝ≥0∞} {C : ℝ≥0}

/-- Operator decoupling along an input vector with nonzero seminorm recovers either randomized
cube bound with the same constant. No completeness or UMD property of the input space is
required. Real-linear and complex-linear coefficient operators are both allowed. -/
theorem cubeRandomBound_of_operator_decoupling (x : X) (hx : ‖x‖ ≠ 0)
    (h : ∀ (n : ℕ) (T : (k : ℕ) → (Fin k → Bool) → X →L[𝕜] E),
      let D := eLpNorm (fun ω : Fin n → Bool ↦ ∑ i : Fin n,
        T i (bitPrefix (finiteWordBits n) i ω)
          (paleyWalshIncrement (finiteWordBits n) (fun _ _ ↦ x) i ω)) p (uniformOn Set.univ)
      let R := eLpNorm (fun z : (Fin n → ℤˣ) × (Fin n → Bool) ↦ ∑ i : Fin n,
        T i (bitPrefix (finiteWordBits n) i z.2) (z.1 i • x)) p
          ((uniformOn Set.univ).prod (uniformOn Set.univ))
      (if upper then R else D) ≤ C * (if upper then D else R)) :
    CubeRandomBound E upper p C := by
  obtain ⟨φ, -, hφ⟩ := exists_dual_vector 𝕜 x hx
  let ψ : X →L[𝕜] 𝕜 := (‖x‖ : 𝕜)⁻¹ • φ
  have hψ : ψ x = 1 := by simp [ψ, hφ, hx]
  rw [cubeRandomBound_iff]
  intro n v
  let T (k : ℕ) (a : Fin k → Bool) : X →L[𝕜] E := ψ.smulRight (v k a)
  have hT (k : ℕ) (a : Fin k → Bool) : T k a x = v k a := by simp [T, hψ]
  have hD (ω : Fin n → Bool) (i : Fin n) :
      T i (bitPrefix (finiteWordBits n) i ω)
          (paleyWalshIncrement (finiteWordBits n) (fun _ _ ↦ x) i ω) =
        paleyWalshIncrement (finiteWordBits n) v i ω := by
    simp only [paleyWalshIncrement_apply]
    split <;> simp [hT]
  have hR := rademacherELpNorm_paleyWalshIncrement_eq_eLpNorm_decoupled
    (finiteWordBits n) n p (uniformOn Set.univ) (fun _ ↦ Measurable.of_discrete) v
  have ht := h n T
  dsimp only at ht ⊢
  rw [hR]
  simpa only [hD, Units.smul_def, map_zsmul, hT] using ht

end RCLike

end TauCeti.UMD
