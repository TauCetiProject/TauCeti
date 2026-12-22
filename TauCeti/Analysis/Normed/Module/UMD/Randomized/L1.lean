/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.L1Space.FiniteRepresentability
import TauCeti.Probability.Distributions.Rademacher.Moment
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Difference.OnCover
import TauCeti.Probability.Martingale.SquareFunction.Davis
import TauCeti.Probability.RandomSums.SquareFunction

/-!
# Garling's lower randomized estimate for `ℓ¹` and `L¹`

Real `ℓ¹` satisfies the lower randomized martingale estimate at every exponent `1 ≤ p < ∞`: for
every finite sequence of `Lᵖ` martingale differences `dᵢ` with values in `ℓ¹`, on a finite
probability filtration with arbitrary atom masses,

`‖∑ᵢ dᵢ‖ₚ ≤ (339 p / 2) K ‖∑ᵢ rᵢ dᵢ‖ₚ`,

where the `rᵢ` are independent fair signs on an auxiliary probability space and
`K = TauCeti.kahaneConst 1 2` is the constant of Kahane's inequality between the first and the
second Rademacher moments (`TauCeti.UMD.randomBound_lp_one`); the same holds for `ℓ¹(α)` over
any countable index type. Every real `L¹(ν)` is finitely representable in `ℓ¹`, so it satisfies
the same estimate (`TauCeti.UMD.randomBound_L1`). Infinite-dimensional `L¹` spaces fail UMD
(`TauCeti.UMD.beta_bochner_one_eq_top_of_not_finiteDimensional`), so by
`TauCeti.UMD.beta_ne_top_iff_betaRandom_ne_top` their upper randomized constant is infinite: the
lower randomized estimate alone does not characterize UMD.

## Main results

* `TauCeti.tsum_ofReal_sqrt_sum_sq_le_kahaneConst_mul_eLpNorm`: Khintchine's lower inequality in
  `ℓ¹`; the sum over the coordinates of the Euclidean norms `(∑ᵢ xᵢ(k)²)^{1/2}` is at most `K` times
  the average of `‖∑ᵢ εᵢ xᵢ‖` over the sign cube.
* `TauCeti.UMD.randomBound_lp_one`: Garling's lower randomized estimate for real `ℓ¹`.
* `TauCeti.UMD.randomBound_L1`: the same estimate for real `L¹(ν)`, for an arbitrary measure `ν`.

## Implementation notes

The terminal value of the martingale `fₙ = ∑_{i < n} dᵢ` has `ℓ¹` norm `∑ₖ |fₙ(k)|`, and each
coordinate `f(k)` is a real martingale. The Davis inequality for sequences of martingales
(`TauCeti.eLpNorm_tsum_iSup_eNorm_le_tsum_jumpNorm_two`) bounds the `Lᵖ` norm of
`∑ₖ maxⱼ |fⱼ(k)|` by `339 p / 2` times that of `∑ₖ Sₖ`, where
`Sₖ = (∑ᵢ dᵢ(k)²)^{1/2}` is the square function of the `k`-th coordinate. Pointwise on the sample
space, Khintchine's lower inequality in `ℓ¹` bounds `∑ₖ Sₖ` by `K` times the `L¹` average over the
signs of `‖∑ᵢ rᵢ dᵢ‖`, which is at most its `Lᵖ` average.

## References

* D. J. H. Garling, *Random martingale transform inequalities*, in *Probability in Banach
  Spaces 6*, Progr. Probab. 20, Birkhäuser, 1990, 101–119.
* M. C. Veraar, *Randomized UMD Banach spaces and decoupling inequalities for stochastic
  integrals*, Proc. Amer. Math. Soc. 135 (2007), 1477–1486, §1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, §4.2, Remark 4.2.4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- **Khintchine's lower inequality in `ℓ¹`.** For finitely many `xᵢ ∈ ℓ¹`, the sum over the
coordinates `k` of the Euclidean norms `(∑ᵢ xᵢ(k)²)^{1/2}` is at most `kahaneConst 1 2` times the
average of `‖∑ᵢ εᵢ xᵢ‖` over the uniform sign cube. -/
theorem tsum_ofReal_sqrt_sum_sq_le_kahaneConst_mul_eLpNorm {ι α : Type*} [Fintype ι]
    [Countable α] (x : ι → lp (fun _ : α ↦ ℝ) 1) :
    ∑' k, ENNReal.ofReal √(∑ i, x i k ^ 2) ≤
      kahaneConst 1 2 * eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) 1 (uniformOn Set.univ) := by
  classical
  let _ : MeasurableSpace α := ⊤
  -- The square function estimate in `L¹` of the counting measure, with Kahane's inequality
  -- between the first and the second moment as the scalar comparison.
  have h := squareFunctionNorm_le_mul_eLpNorm_eLpNorm_sum_smul (μ := Measure.count) (s := 1)
    (p := 1) (P := uniformOn (Set.univ : Set (ι → ℤˣ))) (ξ := fun i ε ↦ ((ε i : ℤ) : ℝ))
    (f := fun i k ↦ x i k) (fun _ ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable)
    (fun _ ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable) (a := kahaneConst 1 2)
    fun c ↦ by
      have hK := rademacherSecondMoment_le_kahaneConst_mul_rademacherMoment one_pos c
      rw [rademacherSecondMoment_eq_norm_toLp_two (𝕜 := ℝ), EuclideanSpace.norm_eq] at hK
      have hmom := eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment one_pos c
      rw [ENNReal.ofReal_one] at hmom
      calc ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2)
          ≤ ENNReal.ofReal (kahaneConst 1 2 * rademacherMoment 1 c) :=
            ENNReal.ofReal_le_ofReal (by simpa using hK)
        _ = kahaneConst 1 2 * eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ((ε i : ℤ) : ℝ) • c i) (min 1 1)
              (uniformOn Set.univ) := by
            rw [ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal, ← hmom, min_self]
            simp [Units.smul_def]
  -- Both sides are `ℓ¹` norms, read as `L¹` norms for the counting measure.
  simp only [squareFunctionNorm_def, Real.norm_eq_abs, sq_abs] at h
  rw [eLpNorm_one_eq_lintegral_eNorm StronglyMeasurable.of_discrete.aestronglyMeasurable,
    lintegral_count] at h
  refine (le_of_eq (tsum_congr fun k ↦ ?_)).trans (h.trans_eq ?_)
  · rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
  · congr 1
    rw [← eLpNorm_eNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i)
      StronglyMeasurable.of_discrete.aestronglyMeasurable]
    congr 1
    ext ε
    rw [eLpNorm_one_eq_lintegral_eNorm StronglyMeasurable.of_discrete.aestronglyMeasurable,
      lintegral_count]
    simpa [Units.smul_def] using (lp.enorm_rpow_eq_tsum (by simp) (∑ i, ε i • x i)).symm

/-- The jump norm with exponent `2` of a real path starting at `0` is the Euclidean norm of its
first `n` increments. -/
private theorem jumpNorm_two_eq_ofReal_sqrt {Ω : Type*} (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (h0 : f 0 ω = 0) :
    jumpNorm f n 2 ω = ENNReal.ofReal √(∑ i : Fin n, (f (i + 1) ω - f i ω) ^ 2) := by
  rw [← ofReal_norm_toLp_jumpDiff f n two_pos ω, ENNReal.ofReal_ofNat, EuclideanSpace.norm_eq,
    Fin.sum_univ_succ]
  simp [jumpDiff_zero, jumpDiff_succ, h0]

end TauCeti

namespace TauCeti.UMD

/-- **Garling's lower randomized estimate for `ℓ¹`.** Real `ℓ¹(α)` over a countable index type
satisfies the lower randomized martingale bound at every exponent `1 ≤ p < ∞`, with constant
`339 p / 2` times the constant `kahaneConst 1 2` of Kahane's inequality between the first and the
second Rademacher moments. -/
theorem randomBound_lp_one {α : Type*} [Countable α] {p : ℝ} (hp : 1 ≤ p) :
    RandomBound (lp (fun _ : α ↦ ℝ) 1) false (.ofReal p)
      (.ofReal (339 / 2 * p) * kahaneConst 1 2) := by
  rw [randomBound_iff]
  intro N μ _ F n d hd
  simp only [Bool.false_eq_true, ↓reduceIte]
  have : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  have hp1 : (1 : ℝ≥0∞) ≤ .ofReal p := ENNReal.one_le_ofReal.2 hp
  -- The partial sums form an `ℓ¹`-valued martingale `f` with `f 0 = 0` and increments `dᵢ`.
  obtain ⟨f, hfm, hf0, hfL, -, hinc, hterm⟩ := hd.exists_martingaleOnCover hp1
  have hf : Martingale f F μ := (martingaleOnCover_iff fun j ↦ (hfL j).integrable hp1).1 hfm
  have hg (k : α) : Martingale (fun j ω ↦ f j ω k) F μ :=
    (lp.evalCLM ℝ (fun _ : α ↦ ℝ) 1 k).martingale_comp hf
  rw [eLpNorm_congr_ae hterm.symm, rademacherELpNorm_congr_ae _ _ _ fun i ↦ (hinc i).symm]
  set P : Measure (Fin n → ℤˣ) := uniformOn Set.univ
  calc eLpNorm (f n) (.ofReal p) μ
      ≤ eLpNorm (fun ω ↦ ∑' k, ⨆ j ≤ n, ‖f j ω k‖ₑ) (.ofReal p) μ := by
        refine eLpNorm_mono_eNorm StronglyMeasurable.of_discrete.aestronglyMeasurable fun ω ↦ ?_
        rw [eNorm_eq_self]
        calc ‖f n ω‖ₑ = ∑' k, ‖f n ω k‖ₑ := by
              simpa using lp.enorm_rpow_eq_tsum (by simp) (f n ω)
          _ ≤ ∑' k, ⨆ j ≤ n, ‖f j ω k‖ₑ := tsum_le_tsum fun k ↦ le_iSup₂_of_le n le_rfl le_rfl
    _ ≤ .ofReal (339 / 2 * p) *
          eLpNorm (fun ω ↦ ∑' k, jumpNorm (fun j ω ↦ f j ω k) n 2 ω) (.ofReal p) μ :=
        eLpNorm_tsum_iSup_eNorm_le_tsum_jumpNorm_two hg hp n
    _ ≤ .ofReal (339 / 2 * p) * (kahaneConst 1 2 * eLpNorm (fun ω ↦
          eLpNorm (fun ε : Fin n → ℤˣ ↦ ∑ i, ε i • (f (i + 1) - f i) ω) 1 P) (.ofReal p) μ) := by
        -- Pointwise, Khintchine's lower inequality in `ℓ¹` applied to the increments.
        refine mul_le_mul_right ?_ _
        rw [← eLpNorm_const_mul_ennreal Measurable.of_discrete.aestronglyMeasurable]
        refine eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun ω ↦ ?_
        rw [eNorm_eq_self, eNorm_eq_self]
        refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_))
          (tsum_ofReal_sqrt_sum_sq_le_kahaneConst_mul_eLpNorm
            fun i : Fin n ↦ (f ((i : ℕ) + 1) - f i) ω)
        rw [jumpNorm_two_eq_ofReal_sqrt _ n ω (by simp [hf0])]
        simp
    _ ≤ .ofReal (339 / 2 * p) * (kahaneConst 1 2 *
          rademacherELpNorm (fun i : Fin n ↦ f (i + 1) - f i) (.ofReal p) μ) := by
        -- The average over the signs is at most their `Lᵖ` average.
        rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _
          fun i ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable]
        gcongr
        refine eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun ω ↦ ?_
        rw [eNorm_eq_self, eNorm_eq_self]
        exact eLpNorm_le_eLpNorm_of_exponent_le hp1
    _ = _ := (mul_assoc _ _ _).symm

/-- **Garling's lower randomized estimate for `L¹`.** For an arbitrary measure `ν`, real `L¹(ν)`
satisfies the lower randomized martingale bound at every exponent `1 ≤ p < ∞`, with the constant
of `TauCeti.UMD.randomBound_lp_one`. -/
theorem randomBound_L1 {α : Type*} [MeasurableSpace α] (ν : Measure α) {p : ℝ} (hp : 1 ≤ p) :
    RandomBound (Lp ℝ 1 ν) false (.ofReal p) (.ofReal (339 / 2 * p) * kahaneConst 1 2) :=
  (randomBound_lp_one hp).finitelyRepresentable (finitelyRepresentable_L1_lp ν)

end TauCeti.UMD
