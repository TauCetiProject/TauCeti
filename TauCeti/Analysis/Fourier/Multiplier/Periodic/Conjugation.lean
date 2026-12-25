/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Fourier.Uniqueness
public import TauCeti.Probability.Distributions.Gaussian.Complexification.Conjugation

/-!
# Real restrictions of periodic Fourier multipliers

Conjugation reflects Fourier frequencies. A periodic multiplier whose symbol intertwines
conjugation at opposite frequencies therefore commutes with pointwise conjugation on `Lᵖ`.
For scalar conjugate-symmetric symbols on a Gaussian complexification, this gives a unique
restriction to the original real Bochner space, with exactly the same operator norm.
The circle can have any positive period, and its measure is Haar probability.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 2.1 and 5.2–5.3.
-/

public noncomputable section

open MeasureTheory TauCeti
open AddCircle (haarAddCircle)
open scoped ENNReal

namespace LinearMap

variable {T : ℝ} [Fact (0 < T)] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [StarAddMonoid E] [NormedStarGroup E] [StarModule ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [StarAddMonoid F] [NormedStarGroup F] [StarModule ℂ F]

/-- A periodic multiplier commutes with conjugation when its symbol intertwines conjugation
at opposite integer frequencies. No operator-norm bound is needed for this identity. -/
theorem apply_star_of_periodicMultiplier
    (A : Lp E p (haarAddCircle (T := T)) →ₗ[ℂ] Lp F p (haarAddCircle (T := T)))
    {m : ℤ → E →L[ℂ] F}
    (hA : ∀ f n, AddCircle.fourierCoeff (A f) n = m n (AddCircle.fourierCoeff f n))
    (hm : ∀ n x, m n (star x) = star (m (-n) x))
    (f : Lp E p (haarAddCircle (T := T))) : A (star f) = star (A f) := by
  apply Lp.ext
  refine ((Lp.memLp _).integrable Fact.out).ae_eq_of_forall_fourierCoeff_eq
    ((Lp.memLp _).integrable Fact.out) fun n ↦ ?_
  rw [hA, Lp.fourierCoeff_star, Lp.fourierCoeff_star, hA, hm]

end LinearMap

namespace ContinuousLinearMap

open GaussianComplexification renaming ofRealLI → gaussianReal

variable {T : ℝ} [Fact (0 < T)] {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A conjugate-symmetric scalar periodic multiplier on a Gaussian complexification has a
unique real restriction, with exactly the same operator norm. -/
theorem existsUnique_real_restriction_of_periodicMultiplier
    (A : Lp (GaussianComplexification p X) p (haarAddCircle (T := T)) →L[ℂ]
      Lp (GaussianComplexification p X) p (haarAddCircle (T := T)))
    {m : ℤ → ℂ}
    (hA : ∀ f n, AddCircle.fourierCoeff (A f) n = m n • AddCircle.fourierCoeff f n)
    (hm : ∀ n, m (-n) = star (m n)) :
    ∃! B : Lp X p (haarAddCircle (T := T)) →L[ℝ] Lp X p (haarAddCircle (T := T)),
      (∀ f, (gaussianReal (p := p)).compLpₗᵢ p haarAddCircle (B f) =
        A ((gaussianReal (p := p)).compLpₗᵢ p haarAddCircle f)) ∧ ‖B‖ = ‖A‖ := by
  apply A.existsUnique_real_restriction_of_map_star
  exact A.toLinearMap.apply_star_of_periodicMultiplier
    (m := fun n ↦ m n • ContinuousLinearMap.id ℂ (GaussianComplexification p X)) hA
    (fun n x ↦ by simp [hm n, star_smul])

end ContinuousLinearMap
