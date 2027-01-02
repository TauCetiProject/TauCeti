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
import TauCeti.MeasureTheory.Function.Lp.FiniteRepresentability
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Difference.OnCover
import TauCeti.Probability.Martingale.SquareFunction.Davis
import TauCeti.Probability.RandomSums.SquareFunction.Rademacher

/-!
# Garling's lower randomized estimate for `ℓ¹` and `L¹`

Real `ℓ¹`, and more generally `ℓ¹(H)` for a real Hilbert space `H`, satisfies the lower randomized
martingale estimate at every exponent `1 ≤ p < ∞`: for every finite sequence of `Lᵖ` martingale
differences `dᵢ` with values in `ℓ¹(H)`, on a finite probability filtration with arbitrary atom
masses,

`‖∑ᵢ dᵢ‖ₚ ≤ (339 p / 2) K ‖∑ᵢ rᵢ dᵢ‖ₚ`,

where the `rᵢ` are independent fair signs on an auxiliary probability space and
`K = TauCeti.kahaneConst 1 2` is the constant of Kahane's inequality between the first and the
second Rademacher moments (`TauCeti.UMD.randomBound_lp_one`); the same holds for `ℓ¹(α; H)` over
any index type. Every `L¹(ν; H)` is finitely representable in `ℓ¹(H)`, so it satisfies
the same estimate (`TauCeti.UMD.randomBound_bochner_one`); the real case is `H = ℝ`, and
complex `L¹` is `H = ℂ`. Infinite-dimensional `L¹` spaces fail UMD
(`TauCeti.UMD.beta_bochner_one_eq_top_of_not_finiteDimensional`), so by
`TauCeti.UMD.beta_ne_top_iff_betaRandom_ne_top` their upper randomized constant is infinite: the
lower randomized estimate alone does not characterize UMD.

## Main results

* `TauCeti.UMD.randomBound_lp_one`: Garling's lower randomized estimate for `ℓ¹(α; H)`.
* `TauCeti.UMD.randomBound_bochner_one`: the same estimate for `L¹(ν; H)`, for an arbitrary
  measure `ν`.

## Implementation notes

The terminal value of the martingale `fₙ = ∑_{i < n} dᵢ` has `ℓ¹` norm `∑ₖ ‖fₙ(k)‖`, and each
coordinate `f(k)` is an `H`-valued martingale; only countably many coordinates of the finitely
many values of `f` are nonzero. The Davis inequality for sequences of martingales
(`TauCeti.eLpNorm_tsum_iSup_eNorm_le_tsum_jumpNorm_two`) bounds the `Lᵖ` norm of
`∑ₖ maxⱼ ‖fⱼ(k)‖` by `339 p / 2` times that of `∑ₖ Sₖ`, where
`Sₖ = (∑ᵢ ‖dᵢ(k)‖²)^{1/2}` is the square function of the `k`-th coordinate. Pointwise on the sample
space, Khintchine's lower inequality in `ℓ¹`
(`TauCeti.tsum_ofReal_sqrt_sum_sq_le_kahaneConst_mul_eLpNorm`) bounds `∑ₖ Sₖ` by `K` times the
`L¹` average over the signs of `‖∑ᵢ rᵢ dᵢ‖`, which is at most its `Lᵖ` average.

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

namespace TauCeti.UMD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Khintchine's lower inequality in `ℓ¹`, applied pointwise to the increments of a path starting
at `0`: the square functions of the coordinates in any set `C` sum to at most `kahaneConst 1 2`
times the average over the signs of the randomized sum of the first `n` increments. -/
private theorem tsum_jumpNorm_le_kahaneConst_mul_eLpNorm {Ω α : Type*}
    (f : ℕ → Ω → lp (fun _ : α ↦ H) 1) (hf0 : f 0 = 0) (C : Set α) (n : ℕ) (ω : Ω) :
    ∑' k : C, jumpNorm (fun j ω ↦ f j ω k) n 2 ω ≤ kahaneConst 1 2 *
      eLpNorm (fun ε : Fin n → ℤˣ ↦ ∑ i, ε i • (f (i + 1) - f i) ω) 1 (uniformOn Set.univ) := by
  refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_))
    ((tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := (· ∈ C))) _).trans
      (tsum_ofReal_sqrt_sum_sq_le_kahaneConst_mul_eLpNorm
        fun i : Fin n ↦ (f ((i : ℕ) + 1) - f i) ω))
  rw [jumpNorm_two_eq_ofReal_sqrt]
  simp [hf0]

/-- **Garling's lower randomized estimate for `ℓ¹`.** For a real Hilbert space `H`, `ℓ¹(α; H)`
over an arbitrary index type satisfies the lower randomized martingale bound at every exponent
`1 ≤ p < ∞`, with constant `339 p / 2` times the constant `kahaneConst 1 2` of Kahane's inequality
between the first and the second Rademacher moments. -/
theorem randomBound_lp_one [CompleteSpace H] {α : Type*} {p : ℝ} (hp : 1 ≤ p) :
    RandomBound (lp (fun _ : α ↦ H) 1) false (.ofReal p)
      (.ofReal (339 / 2 * p) * kahaneConst 1 2) := by
  rw [randomBound_iff]
  intro N μ _ F n d hd
  simp only [Bool.false_eq_true, ↓reduceIte]
  have : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  have hp1 : (1 : ℝ≥0∞) ≤ .ofReal p := ENNReal.one_le_ofReal.2 hp
  -- The partial sums form an `ℓ¹`-valued martingale `f` with `f 0 = 0` and increments `dᵢ`.
  obtain ⟨f, hfm, hf0, hfL, -, hinc, hterm⟩ := hd.exists_martingaleOnCover hp1
  have hf : Martingale f F μ := (martingaleOnCover_iff fun j ↦ (hfL j).integrable hp1).1 hfm
  -- Only a countable set `C` of coordinates of the values of `f` is ever nonzero.
  set C : Set α := ⋃ j : ℕ, ⋃ ω : Fin N, {k | f j ω k ≠ 0}
  have : Countable C := (Set.countable_iUnion fun j ↦ Set.countable_iUnion fun ω ↦
    (lp.memℓp (f j ω)).countable_dsupport ENNReal.one_ne_top).to_subtype
  have hg (k : C) : Martingale (fun j ω ↦ f j ω k) F μ :=
    (lp.evalCLM ℝ (fun _ : α ↦ H) 1 k).martingale_comp hf
  rw [eLpNorm_congr_ae hterm.symm, rademacherELpNorm_congr_ae _ _ _ fun i ↦ (hinc i).symm]
  calc eLpNorm (f n) (.ofReal p) μ
      ≤ eLpNorm (fun ω ↦ ∑' k : C, ⨆ j ≤ n, ‖f j ω k‖ₑ) (.ofReal p) μ := by
        refine eLpNorm_mono_eNorm StronglyMeasurable.of_discrete.aestronglyMeasurable fun ω ↦ ?_
        rw [eNorm_eq_self]
        calc ‖f n ω‖ₑ = ∑' k, ‖f n ω k‖ₑ := by
              simpa using lp.enorm_rpow_eq_tsum (by simp) (f n ω)
          _ = ∑' k : C, ‖f n ω k‖ₑ := (tsum_subtype_eq_of_support_subset fun k hk ↦
              Set.mem_iUnion₂.2 ⟨n, ω, by simpa using hk⟩).symm
          _ ≤ ∑' k : C, ⨆ j ≤ n, ‖f j ω k‖ₑ :=
              tsum_le_tsum fun k ↦ le_iSup₂_of_le n le_rfl le_rfl
    _ ≤ .ofReal (339 / 2 * p) *
          eLpNorm (fun ω ↦ ∑' k : C, jumpNorm (fun j ω ↦ f j ω k) n 2 ω) (.ofReal p) μ :=
        eLpNorm_tsum_iSup_eNorm_le_tsum_jumpNorm_two hg hp n
    _ ≤ .ofReal (339 / 2 * p) * (kahaneConst 1 2 * eLpNorm (fun ω ↦
          eLpNorm (fun ε : Fin n → ℤˣ ↦ ∑ i, ε i • (f (i + 1) - f i) ω) 1 (uniformOn Set.univ))
          (.ofReal p) μ) := by
        -- Pointwise, Khintchine's lower inequality in `ℓ¹` applied to the increments.
        refine mul_le_mul_right ?_ _
        rw [← eLpNorm_const_mul_ennreal Measurable.of_discrete.aestronglyMeasurable]
        refine eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun ω ↦ ?_
        rw [eNorm_eq_self, eNorm_eq_self]
        exact tsum_jumpNorm_le_kahaneConst_mul_eLpNorm f hf0 C n ω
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

/-- **Garling's lower randomized estimate for `L¹`.** For an arbitrary measure `ν` and a real
Hilbert space `H`, `L¹(ν; H)` satisfies the lower randomized martingale bound at every exponent
`1 ≤ p < ∞`, with the constant of `TauCeti.UMD.randomBound_lp_one`. -/
theorem randomBound_bochner_one [CompleteSpace H] {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {p : ℝ} (hp : 1 ≤ p) :
    RandomBound (Lp H 1 ν) false (.ofReal p) (.ofReal (339 / 2 * p) * kahaneConst 1 2) :=
  (randomBound_lp_one hp).finitelyRepresentable
    (finitelyRepresentable_Lp_lp ℝ H ENNReal.one_ne_top ν)

end TauCeti.UMD
