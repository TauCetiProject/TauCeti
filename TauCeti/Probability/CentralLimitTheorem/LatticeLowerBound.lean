/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Probability.Cdf.KolmogorovDist
import TauCeti.Probability.Cdf.Lattice
import TauCeti.Probability.CentralLimitTheorem.KolmogorovDist
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# No continuous expansion of the mean of a lattice law

Let `X 0, X 1, …` be independent identically distributed real random variables with mean `m` and
variance `v`, whose law is carried by a lattice `b + h ℤ`. The distribution function of the
normalized mean `√n (Mₙ - m)` of the first `n` variables has jumps of order `n^(-1/2)`. We show that
no sequence of continuous functions `Hₙ` approximates these distribution functions uniformly up to
`o(n^(-1/2))`: for every `ε > 0` the uniform distance, multiplied by `√n`, is eventually at least
`h φ(0) / 2 - ε`, where `φ` is the density of `N(0, v)`
(`TauCeti.eventually_exists_le_sqrt_mul_abs_measureReal_sub`).

The functions `Hₙ` may depend on `n`, as an Edgeworth approximation `Φ + n^(-1/2) q φ` does. So a
one-term Edgeworth expansion of a lattice mean needs a discontinuous correction. For random signs
(`h = 2`, `v = 1`) the bound is `φ(0) = 1 / √(2π)`.

Only continuity of the `Hₙ` from the left is used. Continuity from the right would not be enough,
since the distribution functions themselves have it. The span `h` need not be maximal, but the bound
is best for the largest one. A third moment is not needed. If `v = 0`, or if the second moment is
infinite and `v = 0` by Mathlib's convention, then `φ = 0` and the statement is trivial.

The proof uses the central limit theorem and the pigeonhole principle, instead of the local limit
theorem: the mass that the law of the normalized mean gives to a short interval next to `0` is close
to its Gaussian value, and the lattice points in the interval share it.

## Main results

* `TauCeti.eventually_exists_le_sqrt_mul_abs_measureReal_sub`: the lower bound for the approximation
  by left-continuous functions.
* `TauCeti.eventually_le_sqrt_mul_kolmogorovDist_of_lattice`: the lower bound for the Kolmogorov
  distance to laws with continuous distribution functions.

## References

* C.-G. Esseen, *Fourier analysis of distribution functions. A mathematical study of the
  Laplace–Gaussian law*, Acta Mathematica 77 (1945), 1–125.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Chapter VI.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ} {b h : ℝ}

/-- The normalized mean of the first `n` variables is measurable. -/
private theorem aemeasurable_sqrt_mul_finiteMean_sub (hX : ∀ i, AEMeasurable (X i) P) (m : ℝ)
    (n : ℕ) : AEMeasurable (fun ω ↦ √n * (finiteMean ℝ (fun i : Fin n ↦ X i ω) - m)) P :=
  ((continuous_finiteMean.measurable.comp_aemeasurable
    (AEMeasurable.of_eval fun i : Fin n ↦ hX i)).sub_const m).const_mul _

/-- If the common law of the `X i` is carried by `b + h ℤ`, then the law of `√n` times the centred
mean of the first `n` variables is carried by a lattice of span `h / √n`. -/
private theorem map_sqrt_mul_finiteMean_sub_setOf_eq_zero
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hcarrier : P.map (X 0) {x | ¬ ∃ j : ℤ, x = b + h * j} = 0) (m : ℝ) (n : ℕ) :
    P.map (fun ω ↦ √n * (finiteMean ℝ (fun i : Fin n ↦ X i ω) - m))
      {x | ¬ ∃ j : ℤ, x = √n * (b - m) + h / √n * j} = 0 := by
  have hX (i) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  have hmeas (c d : ℝ) : MeasurableSet {x | ∃ j : ℤ, x = c + d * j} := by
    simpa [Set.range, eq_comm] using (countable_range fun j : ℤ ↦ c + d * j).measurableSet
  have hae : ∀ᵐ ω ∂P, ∀ i, ∃ j : ℤ, X i ω = b + h * j :=
    ae_all_iff.2 fun i ↦ (hident i).symm.ae_snd (hmeas b h) (ae_of_ae_map (hX 0) hcarrier)
  refine (ae_map_iff (aemeasurable_sqrt_mul_finiteMean_sub hX m n) (hmeas _ _)).2 ?_
  filter_upwards [hae] with ω hω
  choose j hj using hω
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, by simp⟩
  refine ⟨∑ i : Fin n, j i, ?_⟩
  have hs : √(n : ℝ) ≠ 0 := by positivity
  have hs2 : √(n : ℝ) * √n = n := Real.mul_self_sqrt n.cast_nonneg
  simp only [hj, finiteMean_eq_inv_smul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, Int.cast_sum]
  generalize √(n : ℝ) = s at hs hs2 ⊢
  rw [← hs2]
  field_simp
  ring

/-- **No continuous expansion of a lattice mean.** Let `X 0, X 1, …` be independent identically
distributed random variables whose law is carried by `b + h ℤ`, and let `φ` be the density of the
centred Gaussian law with the same variance; the statement is trivial if the variance is `0`, which
includes by convention the case of an infinite second moment. For all functions `H n : ℝ → ℝ` that
are continuous from the left, and every `ε > 0`, eventually `√n` times the uniform distance between
`H n` and the distribution function of `√n` times the centred mean of the first `n` variables is at
least `h φ(0) / 2 - ε`. -/
theorem eventually_exists_le_sqrt_mul_abs_measureReal_sub (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hcarrier : P.map (X 0) {x | ¬ ∃ j : ℤ, x = b + h * j} = 0) {H : ℕ → ℝ → ℝ}
    (hH : ∀ᶠ n in atTop, ∀ x, ContinuousWithinAt (H n) (Iio x) x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ x, h * gaussianPDFReal 0 Var[X 0; P].toNNReal 0 / 2 - ε ≤
      √n * |P.real {ω | √n * (finiteMean ℝ (fun i : Fin n ↦ X i ω) - P[X 0]) ≤ x} - H n x| := by
  have := hind.isProbabilityMeasure
  have hXm (i) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  set v := Var[X 0; P].toNNReal
  have hnonneg (n : ℕ) (y : ℝ) : 0 ≤ √(n : ℝ) * |y| := by positivity
  -- For `h ≤ 0` or `v = 0` the lower bound is negative.
  rcases le_or_gt h 0 with hh | hh
  · refine Eventually.of_forall fun n ↦ ⟨0, le_trans ?_ (hnonneg _ _)⟩
    linarith [mul_nonpos_of_nonpos_of_nonneg hh (gaussianPDFReal_nonneg 0 v 0)]
  by_cases hv : v = 0
  · refine Eventually.of_forall fun n ↦ ⟨0, le_trans ?_ (hnonneg _ _)⟩
    simp [hv, hε.le]
  have hX : MemLp (X 0) 2 P := by
    by_contra hX
    exact hv (by simp [v, variance_of_not_memLp (hXm 0).aestronglyMeasurable hX])
  let Y (n : ℕ) (ω : Ω) : ℝ := √n * (finiteMean ℝ (fun i : Fin n ↦ X i ω) - P[X 0])
  have hY (n : ℕ) : AEMeasurable (Y n) P := aemeasurable_sqrt_mul_finiteMean_sub hXm _ n
  have hprob (n : ℕ) : IsProbabilityMeasure (P.map (Y n)) :=
    (Measure.isProbabilityMeasure_map_iff (hY n)).2 ‹_›
  have hd : ∀ᶠ n : ℕ in atTop, 0 < h / √(n : ℝ) :=
    (eventually_gt_atTop 0).mono fun n hn ↦ div_pos hh (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
  have hF (x : ℝ) : Tendsto (fun n ↦ cdf (P.map (Y n)) x) atTop (𝓝 (cdf (gaussianReal 0 v) x)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun n ↦ abs_cdf_sub_cdf_le_kolmogorovDist _ _ x)
      (tendsto_kolmogorovDist_sqrt_mul_finiteMean_sub hX hind hident)
  filter_upwards [eventually_exists_mul_le_abs_cdf_sub hd (Eventually.of_forall
      (map_sqrt_mul_finiteMean_sub_setOf_eq_zero hident hcarrier P[X 0]))
    (Eventually.of_forall hF) (Probability.hasDerivAt_cdf_gaussianReal 0 hv 0).hasDerivWithinAt hH
    (div_pos hε hh), eventually_gt_atTop 0] with n ⟨x, hx⟩ hn
  refine ⟨x, ?_⟩
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rw [Measure.cdf_map _ _ (hY n)] at hx
  calc h * gaussianPDFReal 0 v 0 / 2 - ε
      = √n * ((gaussianPDFReal 0 v 0 / 2 - ε / h) * (h / √n)) := by field_simp
    _ ≤ _ := by
      simpa only [Y, preimage, mem_Iic] using mul_le_mul_of_nonneg_left hx hs.le

/-- **A lower bound for the Kolmogorov distance.** Let `X 0, X 1, …` be independent identically
distributed random variables whose law is carried by `b + h ℤ`. For all measures
`G n` with continuous distribution functions, and every `ε > 0`, eventually `√n` times the
Kolmogorov distance between `G n` and the law of `√n` times the centred mean of the first `n`
variables is at least `h φ(0) / 2 - ε`, with `φ` the density of the centred Gaussian law with the
same variance. -/
theorem eventually_le_sqrt_mul_kolmogorovDist_of_lattice (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hcarrier : P.map (X 0) {x | ¬ ∃ j : ℤ, x = b + h * j} = 0) {G : ℕ → Measure ℝ}
    (hG : ∀ᶠ n in atTop, Continuous (cdf (G n))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, h * gaussianPDFReal 0 Var[X 0; P].toNNReal 0 / 2 - ε ≤
      √n * kolmogorovDist
        (P.map fun ω ↦ √n * (finiteMean ℝ (fun i : Fin n ↦ X i ω) - P[X 0])) (G n) := by
  have := hind.isProbabilityMeasure
  have hXm (i) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  filter_upwards [eventually_exists_le_sqrt_mul_abs_measureReal_sub hind hident hcarrier
    (hG.mono fun n hn x ↦ hn.continuousWithinAt) hε] with n ⟨x, hx⟩
  set Y : Ω → ℝ := fun ω ↦ √n * (finiteMean ℝ (fun i : Fin n ↦ X i ω) - P[X 0])
  have hY : AEMeasurable Y P := aemeasurable_sqrt_mul_finiteMean_sub hXm _ n
  have := (Measure.isProbabilityMeasure_map_iff hY).2 ‹_›
  have hle := abs_cdf_sub_cdf_le_kolmogorovDist (P.map Y) (G n) x
  rw [Measure.cdf_map _ _ hY] at hle
  exact hx.trans (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _))

end TauCeti
