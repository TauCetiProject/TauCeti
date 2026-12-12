/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Parseval's identity for Hilbert-valued martingale differences

Let `H` be a Hilbert space over `𝕜 = ℝ` or `ℂ`, let `F` be a filtration indexed by `ℤ`, and let
`f : ℤ → Ω → H` be a process such that each level `f (j - 1)` is a relative conditional
expectation of the next level `f j` with respect to `F (j - 1)`
(`TauCeti.IsRelativeCondExp`). The ambient measure may be infinite, and the levels need not be
integrable. This is the martingale property of `f`, tested on consecutive levels.

If moreover each `f j` is σ-integrable with respect to `F (j - 1)`, then
`∫ ⟪f i - f (i - 1), f j - f (j - 1)⟫ = 0` for `i ≠ j`
(`TauCeti.integral_inner_sub_sub_eq_zero`). Whenever these pairings are integrable, for instance
when the levels are square integrable, this says that the differences `f j - f (j - 1)` are
pairwise orthogonal. It holds because the integral of the pairing of each difference with any
`F (j - 1)`-measurable function vanishes, and the earlier differences are such functions.

If the filtration is σ-finite, the levels are square integrable, and the levels converge in `L²`
to `l` as `j → -∞` and to `u` as `j → +∞`, then Parseval's identity
`‖u‖₂² = ‖l‖₂² + ∑ⱼ ‖f j - f (j - 1)‖₂²` holds
(`TauCeti.eLpNorm_sq_eq_eLpNorm_sq_add_tsum_eLpNorm_sub_sq`). It follows in `L²` from the
Pythagorean identity along a sequence whose increments are orthogonal to its past
(`TauCeti.hasSum_norm_sub_sq_of_inner_sub_eq_zero`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.1 and §3.5.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace TauCeti

variable {Ω 𝕜 H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
  [CompleteSpace H] {F : Filtration ℤ m0} {f : ℤ → Ω → H}

/-- **Orthogonality of martingale differences.** If each level `f (j - 1)` of a process indexed by
`ℤ` is a relative conditional expectation of the next level `f j` with respect to `F (j - 1)`, and
`f j` is σ-integrable with respect to `F (j - 1)`, then
`∫ ⟪f i - f (i - 1), f j - f (j - 1)⟫ = 0` for `i ≠ j`. When the pairing is integrable, for
instance when the levels are square integrable, this says that distinct differences are
orthogonal; otherwise the integral is `0` by the convention for non-integrable functions. -/
theorem integral_inner_sub_sub_eq_zero
    (hf : ∀ j, IsRelativeCondExp (F.le (j - 1)) μ (f j) (f (j - 1)))
    (hσ : ∀ j, SigmaIntegrable (F (j - 1)) (f j) μ) {i j : ℤ} (hij : i ≠ j) :
    ∫ ω, ⟪f i ω - f (i - 1) ω, f j ω - f (j - 1) ω⟫_𝕜 ∂μ = 0 := by
  -- Each level is almost everywhere strongly measurable for its own σ-algebra.
  have hmeas (k : ℤ) : AEStronglyMeasurable[F k] (f k) μ := by
    have h := hf (k + 1)
    rw [add_sub_cancel_right] at h
    exact h.aestronglyMeasurable
  -- An earlier difference is `F (j - 1)`-measurable, hence orthogonal to the later one.
  have hlt {i j : ℤ} (hij : i < j) :
      ∫ ω, ⟪f i ω - f (i - 1) ω, f j ω - f (j - 1) ω⟫_𝕜 ∂μ = 0 :=
    (hf j).integral_inner_sub_eq_zero (hσ j)
      (((hmeas i).mono (F.mono (by omega))).sub ((hmeas (i - 1)).mono (F.mono (by omega))))
  rcases hij.lt_or_gt with h | h
  · exact hlt h
  · simp_rw [← inner_conj_symm (f i _ - f (i - 1) _)]
    rw [integral_conj, hlt h, map_zero]

variable (𝕜) in
include 𝕜 in
/-- **Parseval's identity for martingale differences.** Let `F` be a σ-finite filtration indexed by
`ℤ` and let `f` be a process of square integrable levels such that each level `f (j - 1)` is a
relative conditional expectation of the next level `f j` with respect to `F (j - 1)`. If the levels
converge in `L²` to `l` as `j → -∞` and to `u` as `j → +∞`, then
`‖u‖₂² = ‖l‖₂² + ∑ⱼ ‖f j - f (j - 1)‖₂²`. The scalar field `𝕜` of the Hilbert space `H` does not
appear in the statement and is given explicitly. -/
theorem eLpNorm_sq_eq_eLpNorm_sq_add_tsum_eLpNorm_sub_sq [SigmaFiniteFiltration μ F]
    (hf : ∀ j, IsRelativeCondExp (F.le (j - 1)) μ (f j) (f (j - 1)))
    (hL : ∀ j, MemLp (f j) 2 μ) {l u : Ω → H}
    (hleft : Tendsto (fun j ↦ eLpNorm (f j - l) 2 μ) atBot (𝓝 0))
    (hright : Tendsto (fun j ↦ eLpNorm (f j - u) 2 μ) atTop (𝓝 0)) :
    eLpNorm u 2 μ ^ 2 = eLpNorm l 2 μ ^ 2 + ∑' j, eLpNorm (f j - f (j - 1)) 2 μ ^ 2 := by
  -- The limits are square integrable, since they are close in `L²` to square integrable levels.
  have hmem {L : Filter ℤ} [L.NeBot] {v : Ω → H}
      (hlim : Tendsto (fun j ↦ eLpNorm (f j - v) 2 μ) L (𝓝 0)) : MemLp v 2 μ := by
    obtain ⟨j, hj⟩ := (hlim.eventually (eventually_lt_nhds ENNReal.zero_lt_top)).exists
    simpa only [sub_sub_cancel] using (hL j).sub ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hj)
  have hl2 := hmem hleft
  have hu2 := hmem hright
  -- In `L²`, each increment is orthogonal to the preceding level.
  set X : ℤ → Lp H 2 μ := fun j ↦ (hL j).toLp (f j)
  have hX (j : ℤ) : ⟪X (j - 1), X j - X (j - 1)⟫_𝕜 = 0 := by
    rw [← MemLp.toLp_sub, L2.inner_toLp, ← (hf j).integral_inner_sub_eq_zero
      ((hL j).sigmaIntegrable (F.le (j - 1)) one_le_two) (hf j).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hL (j - 1))] with ω h
    rw [h, Pi.sub_apply]
  have hsum := hasSum_norm_sub_sq_of_inner_sub_eq_zero hX
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hL l hl2).2 hleft)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hL u hu2).2 hright)
  have hD (j : ℤ) : X j - X (j - 1) = ((hL j).sub (hL (j - 1))).toLp (f j - f (j - 1)) :=
    (MemLp.toLp_sub _ _).symm
  simp only [hD] at hsum
  -- Pass from the real identity in `L²` to the extended `L²` seminorms.
  have hsq {v : Ω → H} (hv : MemLp v 2 μ) :
      eLpNorm v 2 μ ^ 2 = ENNReal.ofReal (‖hv.toLp v‖ ^ 2) := by
    rw [Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hv.eLpNorm_ne_top]
  have hreal := hsum.tsum_eq
  calc eLpNorm u 2 μ ^ 2 = ENNReal.ofReal (‖hu2.toLp u‖ ^ 2) := hsq hu2
    _ = ENNReal.ofReal (‖hl2.toLp l‖ ^ 2) + ENNReal.ofReal
          (∑' j, ‖((hL j).sub (hL (j - 1))).toLp (f j - f (j - 1))‖ ^ 2) := by
      rw [← ENNReal.ofReal_add (sq_nonneg _) (tsum_nonneg fun j ↦ sq_nonneg _)]
      congr 1
      linarith
    _ = eLpNorm l 2 μ ^ 2 + ∑' j, eLpNorm (f j - f (j - 1)) 2 μ ^ 2 := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ sq_nonneg _) hsum.summable, hsq hl2,
        tsum_congr fun j ↦ hsq ((hL j).sub (hL (j - 1)))]

end TauCeti
