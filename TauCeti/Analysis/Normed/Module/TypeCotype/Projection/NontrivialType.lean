/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.WalshResolvent
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.Analysis.Normed.Module.TypeCotype.RademacherProjection
import TauCeti.Probability.Process.JohnNirenberg.UnitSum
import TauCeti.Probability.RandomSums.FirstChaos.ProjectionNorm.Sign
import TauCeti.Probability.RandomSums.Norm.UnitLaw

/-!
# Nontrivial type implies K-convexity for real and complex spaces

Let `E` be a Banach space over `𝕜 = ℝ` or `ℂ` and let `ν` be the unit law over `𝕜`: random signs
over `ℝ`, uniform phases over `ℂ`. For independent coordinates `a i` of law `ν` consider the
projections `f ↦ ∑ i ∈ t, a i ⊗ ∫ conj (a i) • f` of `L^q(μ; E)`. The space `E` is K-convex if their
norms are bounded uniformly in the finite set `t`, for some `1 < q < ∞`.

If `E` has type `p > 1` for `ν`, for any nonzero moment, then these projections are uniformly
bounded for every `1 < q < ∞`
(`TauCeti.TypeCotype.exists_forall_enorm_truncation_le_of_tau_lt_top`). This is one implication of
Pisier's theorem, for both scalar fields. The constant depends neither on the coordinates nor on
the probability space.

If the type constant is taken at a moment `r ≥ p`, then the bounds on `Lʳ(μ; E)` are explicit. Write
`K(L) = exp (π L) (e + 1 / π) (4 L² + 1)`.

* Let `T` bound the type constant of `E` for real signs, and let `L = resolventConstant p T`. The
  projections onto independent real signs, regarded as scalars in `𝕜`, have norm at most `K(L)`
  (`TauCeti.TypeCotype.enorm_truncation_rademacherMeasure_le_of_tau_le`).
* Let `T` bound the type constant of `E` for `ν`, and let `L = resolventConstant p (π / 2 * T)`. The
  projections for `ν` have norm at most `π² / 4 * K(L)`
  (`TauCeti.TypeCotype.enorm_truncation_isUnitLaw_le_of_tau_le`).

The first bound is the one for the Rademacher projection on the cube
(`TauCeti.TypeCotype.eLpNorm_rademacherProjection_le_of_tau_le`). The second compares `ν` with real
signs twice: the type constant for real signs is at most `π / 2` times that for `ν`, and the
projections for `ν` have at most `π² / 4` times the norm of those for real signs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.23–7.4.24 and 7.4.28, pp. 124, 128–129.
* G. Pisier, *Holomorphic semigroups and the geometry of Banach spaces*, Ann. of Math. (2) 115
  (1982), 375–392.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open TauCeti.Probability (rademacherMeasure)
open scoped ENNReal NNReal Real

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E] {ν : Measure 𝕜}

section Quantitative

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a : ι → Ω → 𝕜} {t : Finset ι} {p r : ℝ}
  {T : ℝ≥0} [Fact (1 ≤ ENNReal.ofReal r)]

/-- **Type bounds the projections onto real signs.** Let the real or complex Banach space `E` have
type `p > 1` for real signs, with constant at most `T` at the moment `r ≥ p`, and let
`L = resolventConstant p T`. The projection of `Lʳ(μ; E)` onto the sums in finitely many independent
real signs, regarded as scalars in `𝕜`, has norm at most `exp (π L) (e + 1 / π) (4 L² + 1)`. -/
theorem enorm_truncation_rademacherMeasure_le_of_tau_le (hp : 1 < p) (hpr : p ≤ r)
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ T)
    (h : BiorthogonalAt a a (.ofReal r) μ) (hi : iIndepFun (fun i : t ↦ a i) μ)
    (ha : ∀ i : t, HasLaw (a i) (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) μ) :
    ‖h.truncation E t‖ₑ ≤ ENNReal.ofReal (Real.exp (π * resolventConstant p T) *
      ((Real.exp 1 + 1 / π) * (4 * resolventConstant p T ^ 2 + 1))) :=
  (h.enorm_truncation_le_iff_rademacherProjection hi ha t.equivFin.symm).2
    (eLpNorm_rademacherProjection_le_of_tau_le hp hpr hT)

/-- **Type bounds the projections for unit laws.** Let `ν` be a unit law over `𝕜 = ℝ` or
`ℂ`, let the Banach space `E` have type `p > 1` for `ν`, with constant at most `T` at the moment
`r ≥ p`, and let `L = resolventConstant p (π / 2 * T)`. The projection of `Lʳ(μ; E)` onto the sums
in finitely many independent coordinates of law `ν` has norm at most
`π² / 4 * (exp (π L) (e + 1 / π) (4 L² + 1))`. -/
theorem enorm_truncation_isUnitLaw_le_of_tau_le (hν : ν.IsUnitLaw)
    (hp : 1 < p) (hpr : p ≤ r) (hT : tau E ν (.ofReal p) (.ofReal r) ≤ T)
    (h : BiorthogonalAt a a (.ofReal r) μ) (hi : iIndepFun (fun i : t ↦ a i) μ)
    (ha : ∀ i : t, HasLaw (a i) ν μ) :
    ‖h.truncation E t‖ₑ ≤ ENNReal.ofReal (π ^ 2 / 4 *
      (Real.exp (π * resolventConstant p (π / 2 * T)) * ((Real.exp 1 + 1 / π) *
        (4 * resolventConstant p (π / 2 * T) ^ 2 + 1)))) := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨i, hi'⟩
  · exact h.enorm_truncation_empty.trans_le bot_le
  have : IsProbabilityMeasure ν := (ha ⟨i, hi'⟩).isProbabilityMeasure_iff.1 hi.isProbabilityMeasure
  have hT' : tau E rademacherMeasure (.ofReal p) (.ofReal r) ≤ ((π / 2).toNNReal * T : ℝ≥0) := by
    rw [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]
    exact (tau_le_mul_of_lawNorm_le fun _ x ↦
      hν.lawNorm_rademacherMeasure_le_pi_div_two_mul Fact.out x).trans (by gcongr)
  have hc : (((π / 2).toNNReal * T : ℝ≥0) : ℝ) = π / 2 * T := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
  rw [ENNReal.ofReal_mul (by positivity), ← hc]
  exact h.enorm_truncation_le_of_forall_rademacherProjection_le hi ha hν t.equivFin.symm
    (eLpNorm_rademacherProjection_le_of_tau_le hp hpr hT')

end Quantitative

/-- **Nontrivial type implies K-convexity, for real and complex spaces.** Let `ν` be a unit
law over `𝕜 = ℝ` or `ℂ`, and let the Banach space `E` have finite type constant for `ν`
at some exponent `p > 1` and some nonzero moment `s`. For every `1 < q < ∞` there is a constant that
bounds the canonical first-order coordinate projections of `L^q(μ; E)` for every finite family of
independent coordinates of law `ν`, on all probability spaces. -/
theorem exists_forall_enorm_truncation_le_of_tau_lt_top {p q s : ℝ≥0∞}
    [Fact (1 ≤ q)] (hν : ν.IsUnitLaw) (hp : 1 < p) (hs : s ≠ 0) (hT : tau E ν p s < ∞)
    (hq : 1 < q) (hq' : q ≠ ∞) :
    ∃ C : ℝ≥0, ∀ {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a : ι → Ω → 𝕜}
      (h : BiorthogonalAt a a q μ) (t : Finset ι), iIndepFun (fun i : t ↦ a i) μ →
        (∀ i : t, HasLaw (a i) ν μ) → ‖h.truncation E t‖ₑ ≤ C := by
  by_cases hprob : IsProbabilityMeasure ν
  case neg =>
    refine ⟨0, fun h t hi ha ↦ ?_⟩
    rcases t.eq_empty_or_nonempty with rfl | ⟨i, hi'⟩
    · exact h.enorm_truncation_empty.trans_le bot_le
    exact (hprob ((ha ⟨i, hi'⟩).isProbabilityMeasure_iff.1 hi.isProbabilityMeasure)).elim
  -- Take the first moment for `ν`, and then compare the type constants for real signs and for `ν`.
  have hs₁ : min s 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right s 1)
  have hs₀ : 0 < (min s 1).toReal :=
    ENNReal.toReal_pos (lt_min (pos_iff_ne_zero.2 hs) one_pos).ne' hs₁
  have hT₁ : tau E ν p (.ofReal 1) < ∞ := by
    refine (tau_le_mul_of_lawNorm_le fun _ x ↦
      hν.lawNorm_le_LpAddConst_mul_johnNirenbergFactor_mul one_pos hs₀ x).trans_lt ?_
    rw [ENNReal.ofReal_toReal hs₁]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _)
      ENNReal.ofReal_lt_top) ((tau_mono_moment (min_le_left s 1)).trans_lt hT)
  have hT' : tau E rademacherMeasure p (.ofReal 1) < ∞ :=
    (tau_le_mul_of_lawNorm_le fun _ x ↦
      hν.lawNorm_rademacherMeasure_le_pi_div_two_mul ENNReal.ofReal_one.ge x).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT₁)
  obtain ⟨C, hC⟩ :=
    exists_uniform_rademacherProjection_bound_of_tau_lt_top hp (by simp) hT' hq hq'
  refine ⟨(π ^ 2 / 4).toNNReal * C, fun h t hi ha ↦ ?_⟩
  rw [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]
  exact h.enorm_truncation_le_of_forall_rademacherProjection_le hi ha hν t.equivFin.symm (hC _)

end TauCeti.TypeCotype
