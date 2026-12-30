/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.MeasureTheory.Function.SimpleFunc.Lp
import TauCeti.Probability.RandomSums.Duality

/-!
# Multiplying the coefficients of a sum and of its dual sum

Let `a i`, `i ∈ ι`, be finitely many scalar functions in `Lᵖ(μ)`, `1 ≤ p ≤ ∞`, with biorthogonal
tests `b i`, and let `E` be a Banach space. Write `q` for the conjugate exponent and `P` for the
projection `F ↦ ∑ i, a i ⊗ ∫ conj (b i) • F` of `Lᵖ(μ; E)` onto the coefficient sums,
`TauCeti.BiorthogonalAt.truncation` at the full index set. This file compares the coefficient sums
`∑ i, a i • x i` with vectors `x i ∈ E` and the dual sums `∑ i, conj (b i) • f i` with functionals
`f i ∈ E⋆`, whose norm is taken in `L^q(μ; E⋆)`.

* `TauCeti.BiorthogonalAt.jointSumNorm_conj_le_enorm_truncation_mul_jointDualNorm`: the norm of the
  dual sum is at most `‖P‖` times the norm of the functional `x ↦ ∑ i, f i (x i)` on the coefficient
  sums. By Hölder's inequality it is at least the norm of that functional.
* Let `m i` be scalars. If replacing every `x i` by `m i • x i` multiplies the norm of each
  coefficient sum by at most `M`, then replacing every `f i` by `m i • f i` multiplies the norm of
  each dual sum by at most `‖P‖ M`
  (`TauCeti.BiorthogonalAt.jointSumNorm_conj_smul_le_of_forall_jointSumNorm_smul_le`).
* Conversely, a bound `M` for the dual sums gives the bound `‖P‖ M` for the coefficient sums
  (`TauCeti.BiorthogonalAt.jointSumNorm_smul_le_of_forall_jointSumNorm_conj_smul_le`), again with
  the projection on `Lᵖ(μ; E)`.

The space `E` need not be reflexive, and the dual of `Lᵖ(μ; E)` need not be `L^q(μ; E⋆)`. The
constant `M` may be infinite. For `1 < p < ∞` the measure space is arbitrary; at the endpoints it is
assumed σ-finite where the integral pairing has to determine norms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.1–7.4.6 and 7.5.15, pp. 109–113 and 140.
-/

public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace TauCeti.BiorthogonalAt

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E] {μ : Measure Ω}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] {a b : ι → Ω → 𝕜} {m : ι → 𝕜} {M : ℝ≥0∞}

/-- The norm of the dual sum `∑ i, conj (b i) • f i` in `L^q(μ; E⋆)` is at most the norm of the
functional `x ↦ ∑ i, f i (x i)` on the coefficient sums `∑ i, a i • x i` in `Lᵖ(μ; E)`, multiplied
by the norm of the projection of `Lᵖ(μ; E)` onto these sums. If `p = 1`, the measure is assumed
σ-finite. -/
theorem jointSumNorm_conj_le_enorm_truncation_mul_jointDualNorm (h : BiorthogonalAt a b p μ)
    (hμ : p ≠ 1 ∨ SigmaFinite μ) (f : ι → StrongDual 𝕜 E) :
    jointSumNorm (fun i ω ↦ conj (b i ω)) q μ f ≤
      ‖h.truncation E Finset.univ‖ₑ * jointDualNorm a p μ f := by
  obtain rfl := ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  have hG := h.memLp_sum_conj_smul f
  have hD : jointDualNorm a p μ f ≠ ∞ := ne_top_of_le_ne_top hG.eLpNorm_ne_top
    (jointDualNorm_le_eLpNorm h.memLp_left hG (h.integral_smul_sum_conj_smul f))
  -- The dual sum has the norm of the functional `F ↦ ∑ i, f i (∫ conj (b i) • F)` on `Lᵖ(μ; E)`.
  rw [jointSumNorm_def, ← Lp.eNorm_toLp hG, ← ofReal_norm,
    ← norm_bochnerDualMap_of_ne_one_or_sigmaFinite (p := p) hμ, ofReal_norm]
  refine ContinuousLinearMap.opENorm_le_bound _ fun F ↦ ?_
  have hint (i : ι) := h.integrable_conj_smul i (Lp.memLp F)
  have hpair : bochnerDualMap 𝕜 E μ p p.conjExponent (hG.toLp _) F =
      ∑ i, f i (∫ ω, conj (b i ω) • F ω ∂μ) := by
    rw [bochnerDualMap_apply_of_ae_eq hG.coeFn_toLp .rfl]
    simp only [← (f _).integral_comp_comm (hint _), sum_apply, smul_apply, map_smul]
    exact integral_finsetSum _ fun i _ ↦ by simpa using (f i).integrable_comp (hint i)
  have hP : jointSumNorm a p μ (fun i ↦ ∫ ω, conj (b i ω) • F ω ∂μ) =
      ‖h.truncation E Finset.univ F‖ₑ := by
    rw [← enorm_synthesisLp h.memLp_left, synthesisLp_eq_sum_compLp,
      ← ofReal_norm (h.truncation E Finset.univ F), ← Submodule.norm_coe, ofReal_norm,
      h.coe_truncation_apply]
    simp only [h.coord_def]
  calc ‖bochnerDualMap 𝕜 E μ p p.conjExponent (hG.toLp _) F‖ₑ
      ≤ jointDualNorm a p μ f * ‖h.truncation E Finset.univ F‖ₑ := by
        rw [hpair, ← hP]
        exact enorm_sum_apply_le_jointDualNorm_mul_jointSumNorm hD (hP ▸ eNorm_ne_top)
    _ ≤ jointDualNorm a p μ f * (‖h.truncation E Finset.univ‖ₑ * ‖F‖ₑ) := by
        gcongr
        exact ContinuousLinearMap.le_opENorm _ _
    _ = _ := by ring

/-- **Dualizing a coefficient multiplier.** If multiplying the coefficients by the scalars `m i`
increases the norm of every sum `∑ i, a i • x i` in `Lᵖ(μ; E)` by at most the factor `M`, then it
increases the norm of every dual sum `∑ i, conj (b i) • f i` in `L^q(μ; E⋆)` by at most `M` times
the norm of the projection of `Lᵖ(μ; E)` onto the sums `∑ i, a i • x i`. If `p = 1`, the measure is
assumed σ-finite. -/
theorem jointSumNorm_conj_smul_le_of_forall_jointSumNorm_smul_le (h : BiorthogonalAt a b p μ)
    (hμ : p ≠ 1 ∨ SigmaFinite μ)
    (hM : ∀ x : ι → E, jointSumNorm a p μ (m • x) ≤ M * jointSumNorm a p μ x)
    (f : ι → StrongDual 𝕜 E) :
    jointSumNorm (fun i ω ↦ conj (b i ω)) q μ (m • f) ≤
      ‖h.truncation E Finset.univ‖ₑ * M * jointSumNorm (fun i ω ↦ conj (b i ω)) q μ f := by
  refine (h.jointSumNorm_conj_le_enorm_truncation_mul_jointDualNorm hμ (m • f)).trans ?_
  rw [mul_assoc]
  gcongr
  refine jointDualNorm_le_iff.2 fun x hx ↦ ?_
  calc ‖∑ i, (m • f) i (x i)‖ₑ = ‖∑ i, f i ((m • x) i)‖ₑ := by simp
    _ ≤ jointSumNorm (fun i ω ↦ conj (b i ω)) q μ f * jointSumNorm a p μ (m • x) := by
        simpa only [jointSumNorm_def, ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)]
          using h.enorm_sum_apply_le f (m • x)
    _ ≤ jointSumNorm (fun i ω ↦ conj (b i ω)) q μ f * (M * 1) := by
        gcongr
        exact (hM x).trans (by gcongr)
    _ = _ := by ring

/-- **Recovering a coefficient multiplier from its dual.** If multiplying the coefficients by the
scalars `m i` increases the norm of every dual sum `∑ i, conj (b i) • f i` in `L^q(μ; E⋆)` by at
most the factor `M`, then it increases the norm of every sum `∑ i, a i • x i` in `Lᵖ(μ; E)` by at
most `M` times the norm of the projection of `Lᵖ(μ; E)` onto these sums. If `p = 1` or `p = ∞`, the
measure is assumed σ-finite. -/
theorem jointSumNorm_smul_le_of_forall_jointSumNorm_conj_smul_le (h : BiorthogonalAt a b p μ)
    (hμ : p ≠ 1 ∨ SigmaFinite μ) (hμ' : p ≠ ∞ ∨ SigmaFinite μ)
    (hM : ∀ f : ι → StrongDual 𝕜 E, jointSumNorm (fun i ω ↦ conj (b i ω)) q μ (m • f) ≤
      M * jointSumNorm (fun i ω ↦ conj (b i ω)) q μ f) (x : ι → E) :
    jointSumNorm a p μ (m • x) ≤
      ‖h.truncation E Finset.univ‖ₑ * M * jointSumNorm a p μ x := by
  obtain rfl := ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)
  have hY (x : E) (r : ℝ) (hr : r < ‖x‖) :
      ∃ φ ∈ (⊤ : Submodule 𝕜 (StrongDual 𝕜 E)), ‖φ‖ ≤ 1 ∧ r < ‖φ x‖ := by
    obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector'' 𝕜 x
    exact ⟨φ, trivial, hφ, by simpa [hφx] using hr⟩
  have hx := memLp_sum_smul_const h.memLp_left (m • x)
  -- Test the sum against `E⋆`-valued simple functions `g`; only the moments `f i` of `g` matter.
  have key (g : SimpleFunc Ω (StrongDual 𝕜 E)) (hg : Integrable g μ) :
      ‖∫ ω, g ω (∑ i, a i ω • (m • x) i) ∂μ‖ₑ ≤
        ‖h.truncation E Finset.univ‖ₑ * M * jointSumNorm a p μ x * eLpNorm g p.conjExponent μ := by
    have hgq : MemLp g p.conjExponent μ := SimpleFunc.memLp_of_integrable hg _
    let f (i : ι) : StrongDual 𝕜 E := ∫ ω, a i ω • g ω ∂μ
    calc ‖∫ ω, g ω (∑ i, a i ω • (m • x) i) ∂μ‖ₑ = ‖∑ i, (m • f) i (x i)‖ₑ := by
          rw [← sum_integral_smul_apply h.memLp_left hgq]
          simp [f]
      _ ≤ jointSumNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ (m • f) *
            jointSumNorm a p μ x := by
          simpa only [jointSumNorm_def] using h.enorm_sum_apply_le (m • f) x
      _ ≤ M * (‖h.truncation E Finset.univ‖ₑ * eLpNorm g p.conjExponent μ) *
            jointSumNorm a p μ x := by
          gcongr
          refine (hM f).trans ?_
          gcongr
          refine (h.jointSumNorm_conj_le_enorm_truncation_mul_jointDualNorm hμ f).trans ?_
          gcongr
          exact jointDualNorm_le_eLpNorm h.memLp_left hgq fun _ ↦ rfl
      _ = _ := by ring
  rw [jointSumNorm_def (x := m • x)]
  rcases hμ' with hp | _
  · exact hx.eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top hY hp fun g _ ↦ key g
  · exact hx.aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le hY fun g _ ↦ key g

end TauCeti.BiorthogonalAt
