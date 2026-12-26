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
`TauCeti.RBounded.familyBound_eq_iSup_eNorm_finiteDiagonal` identifies the family bound with
the supremum of the norms of all finite diagonals whose entries belong to the family.
Repetitions and the empty diagonal are included.
`ContinuousLinearMap.eNorm_eq_iSup_lawNorm_div` gives the norm formula in any linearly
isometric tuple models, with possibly different input and output moments.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.a, pp. 168–170.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace ContinuousLinearMap

/-- The norm of a diagonal action is the supremum of its random-sum test ratios in any
linearly isometric models of the tuple spaces, also with different input and output moments.
No completeness or symmetry of the coefficient law is required. -/
theorem eNorm_eq_iSup_lawNorm_div {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [MeasurableSpace 𝕜] {ν : Measure 𝕜} {p q : ℝ≥0∞}
    {ι : Type*} [Fintype ι] {X Y E F : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (D : E →L[𝕜] F) (eX : (ι → X) ≃ₗ[𝕜] E) (eY : (ι → Y) ≃ₗ[𝕜] F)
    (hX : ∀ x, ‖eX x‖ₑ = lawNorm ν q x) (hY : ∀ y, ‖eY y‖ₑ = lawNorm ν p y)
    (T : ι → X →L[𝕜] Y) (hD : ∀ x, D (eX x) = eY (fun i ↦ T i (x i))) :
    ‖D‖ₑ = ⨆ x : ι → X, lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν q x := by
  apply le_antisymm
  · by_cases hfin : (⨆ x : ι → X,
        lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν q x) = ∞
    · simp [hfin]
    apply D.opENorm_le_bound
    intro v
    obtain ⟨x, rfl⟩ := eX.surjective v
    rw [hD, hY, hX]
    exact (ENNReal.div_le_iff_le_mul (.inr hfin)
      (.inl (by rw [← hX]; exact eNorm_ne_top))).mp (le_iSup
        (fun x : ι → X ↦ lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν q x) x)
  · refine iSup_le fun x ↦ ENNReal.div_le_of_le_mul ?_
    simpa only [hD, hX, hY] using D.le_opENorm (eX x)

end ContinuousLinearMap

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  [ν.IsNegInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ι : Type*} [Fintype ι]

private def finiteDiagonalLinearMap (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (T : ι → X →L[𝕜] Y) : finiteCoefficientSpace hν ι X →ₗ[𝕜]
      finiteCoefficientSpace hν ι Y :=
  (finiteCoefficientEquiv hν h0).toLinearMap ∘ₗ
    LinearMap.piMap (fun i ↦ (T i).toLinearMap) ∘ₗ
      (finiteCoefficientEquiv hν h0).symm.toLinearMap

private theorem finiteDiagonalLinearMap_apply (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (T : ι → X →L[𝕜] Y) (x : ι → X) :
    finiteDiagonalLinearMap hν h0 T (finiteCoefficientEquiv hν h0 x) =
      finiteCoefficientEquiv hν h0 (fun i ↦ T i (x i)) := by
  simp only [finiteDiagonalLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.coe_piMap, ContinuousLinearMap.coe_coe]
  exact congrArg (finiteCoefficientEquiv hν h0)
    (funext fun i ↦ Pi.map_apply (fun j ↦ ⇑(T j)) x i)

/-- The finite diagonal associated with `T i`, acting on the finite coordinate spaces of a
sign-symmetric law with finite nonzero scalar moment. It sends `∑ i, z i • x i` to
`∑ i, z i • T i (x i)`. Neither vector space needs to be complete. -/
def finiteDiagonal (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0) (T : ι → X →L[𝕜] Y) :
    finiteCoefficientSpace hν ι X →L[𝕜]
      finiteCoefficientSpace hν ι Y := by
  let L := finiteDiagonalLinearMap hν h0 T
  have hR : familyBound ν p p (Set.range T) ≠ ∞ :=
    (familyBound_lt_top_of_finite Fact.out (Set.finite_range T)).ne
  refine L.mkContinuous (familyBound ν p p (Set.range T)).toReal fun v ↦ ?_
  obtain ⟨x, rfl⟩ := (finiteCoefficientEquiv hν h0).surjective v
  have h := (ENNReal.div_le_iff_le_mul (.inr hR)
    (.inl (hν.lawNorm_ne_top x))).mp
      (div_le_familyBound_of_fintype (ν := ν) (p := p) (q := p) (T := T)
        (fun i ↦ Set.mem_range_self i) x)
  rw [finiteDiagonalLinearMap_apply, ← toReal_eNorm, ← toReal_eNorm,
    eNorm_finiteCoefficientEquiv, eNorm_finiteCoefficientEquiv]
  simpa only [ENNReal.toReal_mul] using ENNReal.toReal_mono (ENNReal.mul_ne_top hR
    (hν.lawNorm_ne_top x)) h

/-- A finite diagonal has the prescribed action on every coefficient tuple. -/
@[simp]
theorem finiteDiagonal_apply (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (T : ι → X →L[𝕜] Y) (x : ι → X) :
    finiteDiagonal (p := p) hν h0 T (finiteCoefficientEquiv (p := p) hν h0 x) =
      finiteCoefficientEquiv (p := p) hν h0 (fun i ↦ T i (x i)) := by
  simp only [finiteDiagonal, LinearMap.mkContinuous_apply, finiteDiagonalLinearMap_apply]

/-- The norm of a finite diagonal is exactly the supremum of its finite-test ratios. -/
theorem eNorm_finiteDiagonal (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0) (T : ι → X →L[𝕜] Y) :
    ‖finiteDiagonal (p := p) hν h0 T‖ₑ =
      ⨆ x : ι → X, lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν p x := by
  exact (finiteDiagonal hν h0 T).eNorm_eq_iSup_lawNorm_div
    (finiteCoefficientEquiv hν h0) (finiteCoefficientEquiv hν h0)
    (eNorm_finiteCoefficientEquiv hν h0) (eNorm_finiteCoefficientEquiv hν h0)
    T (finiteDiagonal_apply hν h0 T)

/-- A finite diagonal with entries in a family has norm at most the family bound. -/
theorem eNorm_finiteDiagonal_le_familyBound (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    {T : ι → X →L[𝕜] Y} {S : Set (X →L[𝕜] Y)} (hT : ∀ i, T i ∈ S) :
    ‖finiteDiagonal hν h0 T‖ₑ ≤ familyBound ν p p S := by
  rw [eNorm_finiteDiagonal]
  exact iSup_le fun x ↦ div_le_familyBound_of_fintype hT x

/-- Every entry of a finite diagonal has norm at most the norm of the diagonal. -/
theorem eNorm_le_eNorm_finiteDiagonal (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (T : ι → X →L[𝕜] Y) (i : ι) : ‖T i‖ₑ ≤ ‖finiteDiagonal hν h0 T‖ₑ := by
  classical
  refine (T i).opENorm_le_bound fun x ↦ ?_
  have he : (fun j : ι ↦ T j ((Pi.single i x : ι → X) j)) = Pi.single i (T i x) :=
    funext fun j ↦ Pi.apply_single (fun k ↦ ⇑(T k)) (fun k ↦ map_zero (T k)) i x j
  have h := (finiteDiagonal hν h0 T).le_opENorm
    (finiteCoefficientEquiv hν h0 (Pi.single i x))
  rw [finiteDiagonal_apply, eNorm_finiteCoefficientEquiv, eNorm_finiteCoefficientEquiv,
    he, hν.aestronglyMeasurable.lawNorm_single, hν.aestronglyMeasurable.lawNorm_single] at h
  apply (ENNReal.mul_le_mul_iff_left h0 hν.eLpNorm_ne_top).mp
  convert h using 1 <;> ac_rfl

/-- An empty diagonal has norm zero. -/
@[simp]
theorem eNorm_finiteDiagonal_of_isEmpty [IsEmpty ι] (hν : MemLp id p ν)
    (h0 : eLpNorm id p ν ≠ 0) (T : ι → X →L[𝕜] Y) :
    ‖finiteDiagonal hν h0 T‖ₑ = 0 := by
  simp [eNorm_finiteDiagonal]

/-- A nonempty constant diagonal has exactly the norm of its repeated operator. -/
@[simp]
theorem eNorm_finiteDiagonal_const [Nonempty ι] (hν : MemLp id p ν)
    (h0 : eLpNorm id p ν ≠ 0) (T : X →L[𝕜] Y) :
    ‖finiteDiagonal hν h0 (fun _ : ι ↦ T)‖ₑ = ‖T‖ₑ := by
  refine le_antisymm ?_ ?_
  · exact (eNorm_finiteDiagonal_le_familyBound hν h0
      (T := fun _ : ι ↦ T) (S := {T}) (fun _ ↦ rfl)).trans (familyBound_singleton_le T)
  · exact eNorm_le_eNorm_finiteDiagonal hν h0 (fun _ : ι ↦ T) (Classical.arbitrary ι)

/-- The family bound is the supremum of the norms of its finite diagonals, with repetitions
allowed. This holds for normed spaces and every `1 ≤ p ≤ ∞` when the sign-symmetric
probability law has finite nonzero scalar moment. -/
theorem familyBound_eq_iSup_eNorm_finiteDiagonal (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (S : Set (X →L[𝕜] Y)) :
    familyBound ν p p S = ⨆ (n : ℕ) (T : Fin n → X →L[𝕜] Y) (_ : ∀ i, T i ∈ S),
      ‖finiteDiagonal (p := p) hν h0 T‖ₑ := by
  simp only [eNorm_finiteDiagonal, familyBound_def]

end TauCeti.RBounded
