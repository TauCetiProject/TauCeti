/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
public import TauCeti.Probability.RandomSums.FiniteSpace

/-!
# Finite diagonal operators and family bounds

The range of `TauCeti.synthesisLp` for the coordinate functions on a finite product of a
sign-symmetric probability law carries the random-sum norm inherited from the ambient
Bochner space.
`TauCeti.RBounded.finiteDiagonal` applies a different bounded operator to each vector
coefficient. The construction works for normed spaces, without completeness, and includes
the essential-supremum exponent when the scalar law is bounded. The scalar moment
is assumed finite and nonzero; this includes signs, phases and finite Gaussian moments.

The norm of a finite diagonal is the supremum of its finite-test ratios. Consequently,
`TauCeti.RBounded.familyBound_eq_iSup_enorm_finiteDiagonal` identifies the family bound with
the supremum of the norms of all finite diagonals whose entries belong to the family.
Repetitions and the empty diagonal are included.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.a, pp. 168–170.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  [ν.IsNegInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ι : Type*} [Fintype ι]

/-- The finite diagonal associated with `T i`, acting on the finite coordinate spaces of a
sign-symmetric law with finite nonzero scalar moment. It sends `∑ i, z i • x i` to
`∑ i, z i • T i (x i)`. Neither vector space needs to be complete. -/
def finiteDiagonal (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0) (T : ι → X →L[𝕜] Y) :
    finiteCoefficientSpace hν ι X →L[𝕜]
      finiteCoefficientSpace hν ι Y := by
  let eX := finiteCoefficientEquiv (X := X) (ι := ι) hν h0
  let eY := finiteCoefficientEquiv (X := Y) (ι := ι) hν h0
  let L := eY.toLinearMap ∘ₗ
    (LinearMap.pi fun i ↦ (T i).toLinearMap.comp (LinearMap.proj i)) ∘ₗ eX.symm.toLinearMap
  have hR : familyBound ν p p (Set.range T) ≠ ∞ :=
    (familyBound_lt_top_of_finite Fact.out (Set.finite_range T)).ne
  refine L.mkContinuous (familyBound ν p p (Set.range T)).toReal fun v ↦ ?_
  obtain ⟨x, rfl⟩ := eX.surjective v
  have h := (ENNReal.div_le_iff_le_mul (.inr hR)
    (.inl (hν.lawNorm_ne_top x))).mp
      (div_le_familyBound_of_fintype (ν := ν) (p := p) (q := p) (T := T)
        (fun i ↦ Set.mem_range_self i) x)
  have hL : L (eX x) = eY (fun i ↦ T i (x i)) := by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    rfl
  rw [hL, ← toReal_eNorm, ← toReal_eNorm,
    enorm_finiteCoefficientEquiv, enorm_finiteCoefficientEquiv]
  simpa only [ENNReal.toReal_mul] using ENNReal.toReal_mono (ENNReal.mul_ne_top hR
    (hν.lawNorm_ne_top x)) h

/-- A finite diagonal has the prescribed action on every coefficient tuple. -/
@[simp]
theorem finiteDiagonal_apply (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (T : ι → X →L[𝕜] Y) (x : ι → X) :
    finiteDiagonal (p := p) hν h0 T (finiteCoefficientEquiv (p := p) hν h0 x) =
      finiteCoefficientEquiv (p := p) hν h0 (fun i ↦ T i (x i)) := by
  simp only [finiteDiagonal, LinearMap.mkContinuous_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rfl

/-- The norm of a finite diagonal is exactly the supremum of its finite-test ratios. -/
theorem enorm_finiteDiagonal (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0) (T : ι → X →L[𝕜] Y) :
    ‖finiteDiagonal (p := p) hν h0 T‖ₑ =
      ⨆ x : ι → X, lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν p x := by
  have hfin : (⨆ x : ι → X,
      lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν p x) ≠ ∞ :=
    ne_top_of_le_ne_top (familyBound_lt_top_of_finite (ν := ν) Fact.out
      (Set.finite_range T)).ne (iSup_le fun x ↦
        div_le_familyBound_of_fintype (ν := ν) (p := p) (q := p) (T := T)
          (fun i ↦ Set.mem_range_self i) x)
  apply le_antisymm
  · apply ContinuousLinearMap.opENorm_le_bound
    intro v
    obtain ⟨x, rfl⟩ := (finiteCoefficientEquiv (X := X) (ι := ι) (p := p) hν h0).surjective v
    rw [finiteDiagonal_apply, enorm_finiteCoefficientEquiv, enorm_finiteCoefficientEquiv]
    refine (ENNReal.div_le_iff_le_mul (.inr hfin)
      (.inl (hν.lawNorm_ne_top x))).mp
      (le_iSup (fun x : ι → X ↦ lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν p x) x)
  · refine iSup_le fun x ↦ ENNReal.div_le_of_le_mul ?_
    have h := (finiteDiagonal (p := p) hν h0 T).le_opENorm (finiteCoefficientEquiv (p := p) hν h0 x)
    simpa only [finiteDiagonal_apply, enorm_finiteCoefficientEquiv] using h

/-- An empty diagonal has norm zero. -/
@[simp]
theorem enorm_finiteDiagonal_of_isEmpty [IsEmpty ι] (hν : MemLp id p ν)
    (h0 : eLpNorm id p ν ≠ 0) (T : ι → X →L[𝕜] Y) :
    ‖finiteDiagonal hν h0 T‖ₑ = 0 := by
  simp [enorm_finiteDiagonal]

/-- A nonempty constant diagonal has exactly the norm of its repeated operator. -/
@[simp]
theorem enorm_finiteDiagonal_const [Nonempty ι] (hν : MemLp id p ν)
    (h0 : eLpNorm id p ν ≠ 0) (T : X →L[𝕜] Y) :
    ‖finiteDiagonal hν h0 (fun _ : ι ↦ T)‖ₑ = ‖T‖ₑ := by
  classical
  refine le_antisymm ?_ (T.opENorm_le_bound fun x ↦ ?_)
  · rw [enorm_finiteDiagonal]
    exact iSup_le fun x ↦ (div_le_familyBound_of_fintype (ν := ν) (p := p) (q := p)
      (T := fun _ : ι ↦ T) (S := {T}) (fun _ ↦ rfl) x).trans
        (familyBound_singleton_le T)
  · let i : ι := Classical.arbitrary ι
    have he : (fun j : ι ↦ T ((Pi.single i x : ι → X) j)) = Pi.single i (T x) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    have h := (finiteDiagonal hν h0 (fun _ : ι ↦ T)).le_opENorm
      (finiteCoefficientEquiv hν h0 (Pi.single i x))
    rw [finiteDiagonal_apply, enorm_finiteCoefficientEquiv, enorm_finiteCoefficientEquiv,
      he, lawNorm_single, lawNorm_single] at h
    apply (ENNReal.mul_le_mul_iff_left h0 hν.eLpNorm_ne_top).mp
    convert h using 1 <;> ac_rfl

/-- The family bound is the supremum of the norms of its finite diagonals, with repetitions
allowed. This holds for normed spaces and every `1 ≤ p ≤ ∞` when the sign-symmetric
probability law has finite nonzero scalar moment. -/
theorem familyBound_eq_iSup_enorm_finiteDiagonal (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (S : Set (X →L[𝕜] Y)) :
    familyBound ν p p S = ⨆ (n : ℕ) (T : Fin n → X →L[𝕜] Y) (_ : ∀ i, T i ∈ S),
      ‖finiteDiagonal (p := p) hν h0 T‖ₑ := by
  simp only [enorm_finiteDiagonal, familyBound_def]

end TauCeti.RBounded
