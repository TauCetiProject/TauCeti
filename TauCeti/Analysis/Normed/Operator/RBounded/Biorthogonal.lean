/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Basic
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual

/-!
# R-bound tests from biorthogonal coordinates

The constant `TauCeti.RBounded.familyBound ν p q S` is a supremum of ratios. If the coordinates of
the product law have biorthogonal tests at the input moment `q`, then the input norm of a tuple is
finite, and it vanishes only for the zero tuple. So every finite test holds with the constant
`familyBound ν p q S`, also when this constant is infinite
(`TauCeti.RBounded.lawNorm_le_familyBound_mul_of_biorthogonalAt`).

Let the output moment `p` be nonzero and let the family contain a nonzero operator. Testing this
operator shows that the constant is positive
(`TauCeti.RBounded.familyBound_ne_zero_of_biorthogonalAt`), if there is at least one coordinate, and
that the coordinates lie in `Lᵖ` if the constant is finite
(`TauCeti.RBounded.memLp_eval_of_familyBound_ne_top`).

The law need not be a probability measure and need not be symmetric.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.RBounded

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {ν : Measure 𝕜} {p q : ℝ≥0∞} [Fact (1 ≤ q)] {k : ℕ}
  {β : Fin k → (Fin k → 𝕜) → 𝕜}
  (h : BiorthogonalAt (fun (i : Fin k) (z : Fin k → 𝕜) ↦ z i) β q (Measure.pi fun _ ↦ ν))
  {S : Set (X →L[𝕜] Y)}

include h

/-- If the coordinates have biorthogonal tests at the input moment, every finite test holds with the
optimal constant `familyBound ν p q S`, even when that constant is infinite. -/
theorem lawNorm_le_familyBound_mul_of_biorthogonalAt {T : Fin k → X →L[𝕜] Y} (hT : ∀ i, T i ∈ S)
    (x : Fin k → X) :
    lawNorm ν p (fun i ↦ T i (x i)) ≤ familyBound ν p q S * lawNorm ν q x := by
  rcases eq_or_ne (lawNorm ν q x) 0 with h0 | h0
  · rw [lawNorm_def] at h0
    simp [h.eq_zero_of_eLpNorm_sum_smul_eq_zero h0, ← Pi.zero_def]
  · refine (ENNReal.div_le_iff_le_mul (.inl h0) (.inl ?_)).1 (div_le_familyBound hT x)
    rw [lawNorm_def]
    exact (memLp_sum_smul_const h.memLp_left x).eLpNorm_ne_top

/-- The finite test with a single nonzero vector compares the moments of one coordinate. -/
theorem eLpNorm_eval_mul_eNorm_le_familyBound_mul {T : X →L[𝕜] Y} (hT : T ∈ S) (i : Fin k)
    (x : X) :
    eLpNorm (fun z : Fin k → 𝕜 ↦ z i) p (Measure.pi fun _ ↦ ν) * ‖T x‖ₑ ≤
      familyBound ν p q S *
        (eLpNorm (fun z : Fin k → 𝕜 ↦ z i) q (Measure.pi fun _ ↦ ν) * ‖x‖ₑ) := by
  have hm := (h.memLp_left i).aestronglyMeasurable
  have h₁ := lawNorm_le_familyBound_mul_of_biorthogonalAt h (p := p) (fun _ ↦ hT) (Pi.single i x)
  have hx (z : Fin k → 𝕜) : ∑ j, z j • (Pi.single i x : Fin k → X) j = z i • x := by
    rw [Fintype.sum_eq_single i fun j hj ↦ by simp [hj], Pi.single_eq_same]
  have hy (z : Fin k → 𝕜) : ∑ j, z j • T ((Pi.single i x : Fin k → X) j) = z i • T x := by
    rw [Fintype.sum_eq_single i fun j hj ↦ by simp [hj], Pi.single_eq_same]
  simpa only [lawNorm_def, hx, hy, hm.eLpNorm_smul_const] using h₁

/-- If a family with finite bound contains a nonzero operator, then the coordinates lie in `Lᵖ` for
the output moment `p ≠ 0`. -/
theorem memLp_eval_of_familyBound_ne_top (hp : p ≠ 0) (hS : familyBound ν p q S ≠ ∞)
    {T : X →L[𝕜] Y} (hT : T ∈ S) (hT0 : T ≠ 0) (i : Fin k) :
    MemLp (fun z : Fin k → 𝕜 ↦ z i) p (Measure.pi fun _ ↦ ν) := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hT0
  rw [memLp_iff_eLpNorm_of_ne_zero hp]
  refine ENNReal.lt_top_of_mul_ne_top_left (ne_top_of_le_ne_top ?_
    (eLpNorm_eval_mul_eNorm_le_familyBound_mul h hT i x)) (eNorm_ne_zero.2 hx)
  exact ENNReal.mul_ne_top hS (ENNReal.mul_ne_top (h.memLp_left i).eLpNorm_ne_top eNorm_ne_top)

/-- A family that contains a nonzero operator has positive bound at every nonzero output moment, if
at least one coordinate can be tested. -/
theorem familyBound_ne_zero_of_biorthogonalAt (hp : p ≠ 0) {T : X →L[𝕜] Y} (hT : T ∈ S)
    (hT0 : T ≠ 0) (i : Fin k) : familyBound ν p q S ≠ 0 := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hT0
  intro hS
  have hle := eLpNorm_eval_mul_eNorm_le_familyBound_mul h (p := p) hT i x
  rw [hS, zero_mul, nonpos_iff_eq_zero, mul_eq_zero, or_iff_left (eNorm_ne_zero.2 hx),
    eLpNorm_eq_zero_iff hp] at hle
  refine zero_ne_one' 𝕜 ((integral_eq_zero_of_ae ?_).symm.trans (h.integral_mul_conj_self i))
  filter_upwards [hle] with z hz
  simp [hz]

end TauCeti.RBounded
