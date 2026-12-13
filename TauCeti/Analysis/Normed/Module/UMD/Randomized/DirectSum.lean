/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.DirectSum

/-!
# Randomized martingale bounds on ℓᵖ direct sums

At the matching finite exponent, each one-sided randomized bound is admissible on an
arbitrary ℓᵖ direct sum exactly when the same bound is admissible on every component.
The upper and lower bounds are treated separately, using finite probability filtrations
with arbitrary atom masses. No comparison of one-sided dyadic constants is needed.

This criterion passes uniform component bounds to infinite direct sums and detects failure
of a randomized bound from components requiring unbounded constants. Empty index sets and
infinite admissible constants are included. Real linear structure suffices, so it also
applies to the underlying real spaces of complex Banach fibres.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 291–294.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.UMD

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  {p C : ℝ≥0∞} [Fact (1 ≤ p)] {upper : Bool}

/-- Each one-sided randomized bound on an arbitrary ℓᵖ direct sum, at the matching finite
exponent, is equivalent to the same bound on every coordinate space. -/
@[simp]
theorem randomBound_lp_iff_forall (hp : p ≠ ∞) :
    RandomBound (lp E p) upper p C ↔ ∀ i, RandomBound (E i) upper p C := by
  classical
  constructor
  · intro h i
    let T : E i →ₗᵢ[ℝ] lp E p :=
      { toLinearMap := lp.lsingle p i
        norm_map' := lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) i }
    exact h.finitelyRepresentable T.finitelyRepresentable
  · intro h
    simp_rw [randomBound_iff] at h
    rw [randomBound_iff]
    intro N μ _ F n d hd
    let plain : Fin N → lp E p := fun ω ↦ ∑ j, d j ω
    let rand : (Fin n → ℤˣ) × Fin N → lp E p := fun z ↦ ∑ j, z.1 j • d j z.2
    have hplain (i : ι) : (fun ω ↦ plain ω i) = fun ω ↦ ∑ j, d j ω i := by
      funext ω
      exact map_sum (lp.evalₗ (𝕜 := ℝ) E p i) (fun j ↦ d j ω) Finset.univ
    have hrand (i : ι) : (fun z ↦ rand z i) = fun z ↦ ∑ j, z.1 j • d j z.2 i := by
      funext z
      simpa only [rand, Units.smul_def, map_zsmul, lp.evalₗ_apply] using
        map_sum (lp.evalₗ (𝕜 := ℝ) E p i) (fun j ↦ z.1 j • d j z.2) Finset.univ
    have hcoord (i : ι) := h i N μ F n (fun j ω ↦ d j ω i)
      (hd.map (lp.evalCLM ℝ E p i))
    simp_rw [rademacherELpNorm_eq_eLpNorm_prod _ p μ (fun _ ↦ .of_discrete)] at hcoord ⊢
    cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcoord ⊢
    · exact eLpNorm_lp_le_mul_of_forall_coordinate plain rand hp
        (fun i ↦ by simpa only [hplain, hrand] using hcoord i)
    · exact eLpNorm_lp_le_mul_of_forall_coordinate rand plain hp
        (fun i ↦ by simpa only [hplain, hrand] using hcoord i)

end TauCeti.UMD
