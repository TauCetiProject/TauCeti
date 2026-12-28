/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.FinitePi
public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.TypeCotype.FiniteTest
import TauCeti.Analysis.Normed.Module.TypeCotype.NearExtremizer

/-!
# Finite representability in spaces without finite cotype

Every normed space over the real or complex numbers is finitely representable in a space over
the same field without finite cotype. This transfers local estimates such as bounds on
triangular truncations to all finite-dimensional spaces.

The argument works over either field and for every unit law: if the optimal cotype-two constants
at moment two are at least `√n` at every length `n`, near extremizers of the cotype-two inequality
provide the finite supremum spaces required by `TauCeti.finitelyRepresentable_of_forall_fin_pi`.
The finite tests supply these lower bounds in the absence of finite cotype, for real signs and
for independent phases.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 96–100 and 103–108.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal NNReal Real

namespace TauCeti.TypeCotype

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- If the optimal cotype-two constants of `E` for a unit law, taken at moment two, are at least
`√n` at every length `n`, every normed space over the same field is finitely representable in
`E`. Neither space needs to be complete. -/
theorem finitelyRepresentable_of_forall_sqrt_le_cotypeAt {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
    (hν : IsUnitLaw ν) (h : ∀ n : ℕ, ENNReal.ofReal √n ≤ cotypeAt E ν 2 2 n) :
    FinitelyRepresentable 𝕜 F E := by
  apply finitelyRepresentable_of_forall_fin_pi
  intro n D hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 1, one_pos, fun a ↦ ?_⟩
    simp only [Subsingleton.elim a 0, norm_zero, map_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  let ε := min (D - 1) 1
  have hε : 0 < ε := lt_min (sub_pos.mpr hD) one_pos
  let δ := (ε / (20 * n)) ^ (2 * (n + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : ENNReal.ofReal √(n / (1 + δ)) < cotypeAt E ν 2 2 n :=
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (Real.sqrt_lt_sqrt (by positivity)
      (div_lt_self (by positivity) (by linarith)))).trans_le (h n)
  obtain ⟨T, b, hb, hT⟩ := exists_continuousLinearMap_pi_of_lt_cotypeAt
    hν hε (min_le_right _ _) hδ.le le_rfl hd
  refine ⟨T, b, hb, fun x ↦ ⟨(hT x).1, (hT x).2.trans ?_⟩⟩
  have : 1 + ε ≤ D := by rw [add_comm]; exact le_sub_iff_add_le.mp (min_le_left _ _)
  gcongr

/-- Every real normed space is finitely representable in a space without finite
Rademacher cotype. Neither space needs to be complete. -/
theorem finitelyRepresentable_of_not_exists_cot_rademacherMeasure_lt_top
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    (h : ¬ ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E rademacherMeasure q q < ∞) :
    FinitelyRepresentable ℝ F E :=
  finitelyRepresentable_of_forall_sqrt_le_cotypeAt isUnitLaw_rademacherMeasure fun _ ↦
    not_lt.mp fun hlt ↦ h (exists_cot_rademacherMeasure_lt_top_of_cotypeAt_lt_sqrt hlt)

/-- Every complex normed space is finitely representable, by complex-linear maps, in a complex
space without finite phase cotype. Neither space needs to be complete. -/
theorem finitelyRepresentable_of_not_exists_cot_phaseLaw_lt_top
    [NormedSpace ℂ E] [NormedSpace ℂ F]
    (h : ¬ ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E phaseLaw q q < ∞) :
    FinitelyRepresentable ℂ F E :=
  finitelyRepresentable_of_forall_sqrt_le_cotypeAt isUnitLaw_phaseLaw fun _ ↦
    not_lt.mp fun hlt ↦ h (exists_cot_phaseLaw_lt_top_of_cotypeAt_lt_sqrt hlt)

end TauCeti.TypeCotype
