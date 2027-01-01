/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Orthogonal.BulkLimit
import Mathlib.Algebra.Order.Field.Pointwise
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Gaudin
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.BulkLimit

/-!
# The bulk gap probability of the Gaussian orthogonal ensemble as a Fredholm determinant

The probability that the rescaled eigenvalues of the Gaussian orthogonal ensemble (GOE) of even size
`N = 2m` leave an interval empty tends, in the bulk and as `m → ∞`, to the Fredholm Pfaffian of the
matrix sine kernel on the interval. This file proves Gaudin's formula for this limit along the even
sizes: for an interval of length `2s`,

`lim_{m → ∞} P(no rescaled eigenvalue of the GOE of size 2m in (a, a + 2s)) = det(I - K₊)`

on `L²(-s, s)`, with `K₊(x, y) = (S(x - y) + S(x + y)) / 2` and `S(t) = sinc (π t)`, that is
`S(t) = sin (π t) / (π t)` for `t ≠ 0` and `S(0) = 1`. This is the Fredholm determinant of the even
part of the sine kernel. The limit for the Gaussian unitary ensemble (GUE), `det(I - K)` with the
sine kernel `K(x, y) = S(x - y)`, is the product `det(I - K₊) det(I - K₋)` over both parities
(`TauCeti.fredholmDet_sineKernel_restrict_Ioo`), so that it is the limit for the GOE times
`det(I - K₋)`.

At finite size `2m` the formula holds on symmetric intervals, with the even part of the Hermite
kernel (`TauCeti.Probability.fredholmPfaffian_goeKernel_restrict_Ioo_neg`). Rescaled about `E = 0`,
both sides converge, the Fredholm Pfaffians by the bulk limit of the GOE and the Fredholm
determinants by that of the Hermite kernel. This identifies the Fredholm Pfaffian of the matrix sine
kernel on symmetric intervals; the matrix sine kernel is translation invariant, and it is the limit
at every point `E` of the bulk.

## Main results

* `TauCeti.Probability.measureReal_goeMeasure_particleCount_orderedEigenvalues_Ioo_neg_eq_zero`:
  Gaudin's formula for the GOE of size `2m`.
* `TauCeti.Probability.fredholmPfaffian_goeSineKernel_restrict_Ioo`: the Fredholm Pfaffian of the
  matrix sine kernel on an interval.
* `TauCeti.Probability.tendsto_measureReal_goeMeasure_particleCount_Ioo_bulk_eq_zero`,
  `TauCeti.Probability.tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_one_Ioo_bulk_notMem`:
  the limit of the bulk gap probabilities of the GOE of size `2m`, under the GOE measure and in
  Gaussian coordinates.

## References

* M. Gaudin, *Sur la loi limite de l'espacement des valeurs propres d'une matrice aléatoire*,
  Nucl. Phys. 25 (1961), 447–458.
* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier (2004),
  Chapters 6 and 7.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.1 and §3.9 (the bulk limits of the GUE and of the GOE).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Real Function Matrix selfAdjoint
open scoped Pointwise

namespace TauCeti.Probability

/-! ### Finite size -/

/-- **Gaudin's formula for the GOE.** For the GOE of size `2m`, no eigenvalue lies in `(-s, s)` with
probability the Fredholm determinant on `(-s, s)` of the even part of the Hermite kernel. -/
theorem measureReal_goeMeasure_particleCount_orderedEigenvalues_Ioo_neg_eq_zero (m : ℕ) (s : ℝ) :
    (goeMeasure (2 * m)).real {H | particleCount (orderedEigenvalues H) (Ioo (-s) s) = 0} =
      fredholmDet (evenKernel (hermiteKernel (2 * m))) (volume.restrict (Ioo (-s) s)) := by
  rw [measureReal_goeMeasure_particleCount_orderedEigenvalues_eq_zero measurableSet_Ioo,
    fredholmPfaffian_goeKernel_restrict_Ioo_neg]

/-- Gaudin's formula for the eigenvalues of the GOE of size `2m` rescaled about `0`. -/
private theorem measureReal_goeMeasure_particleCount_mul_Ioo_neg_eq_zero (m : ℕ) {h : ℝ}
    (hh : 0 < h) (s : ℝ) :
    (goeMeasure (2 * m)).real
        {H | particleCount (fun i ↦ h⁻¹ * orderedEigenvalues H i) (Ioo (-s) s) = 0} =
      fredholmDet (fun x y ↦ h * evenKernel (hermiteKernel (2 * m)) (h * x) (h * y))
        (volume.restrict (Ioo (-s) s)) := by
  have hI : h • Ioo (-s) s = Ioo (-(h * s)) (h * s) := by
    rw [LinearOrderedField.smul_Ioo hh, mul_neg]
  have hdet := fredholmDet_restrict_smul (evenKernel (hermiteKernel (2 * m))) volume hh.ne'
    (Ioo (-s) s)
  simp only [hI, Module.finrank_self, pow_one, abs_of_pos hh, smul_eq_mul,
    RCLike.ofReal_real_eq_id, id] at hdet
  rw [← hdet, ← measureReal_goeMeasure_particleCount_orderedEigenvalues_Ioo_neg_eq_zero]
  simp only [particleCount_eq_zero_iff, mem_Ioo, inv_mul_lt_iff₀ hh, lt_inv_mul_iff₀ hh, mul_neg]

/-! ### The matrix sine kernel on an interval -/

/-- The even parts of the Hermite kernels of sizes `2m`, rescaled about `0`, tend to the even part
of the sine kernel, uniformly on squares. -/
private theorem tendstoUniformlyOn_evenKernel_hermiteKernel (s : ℝ) :
    TendstoUniformlyOn (fun m : ℕ ↦ uncurry fun x y ↦ 2 * π / ((2 * m : ℕ) * √(4 - 0 ^ 2)) *
        evenKernel (hermiteKernel (2 * m)) (2 * π / ((2 * m : ℕ) * √(4 - 0 ^ 2)) * x)
          (2 * π / ((2 * m : ℕ) * √(4 - 0 ^ 2)) * y))
      (uncurry (evenKernel sineKernel)) atTop (Ioo (-s) s ×ˢ Ioo (-s) s) := by
  have hK := (tendstoLocallyUniformly_iff_forall_isCompact.1
    (tendstoLocallyUniformly_hermiteKernel_two_mul_bulk (E := 0) (by simp)))
    (Icc (-s) s ×ˢ Icc (-s) s) (isCompact_Icc.prod isCompact_Icc)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hK ε hε] with m hm
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [zero_add] at hm
  set h := 2 * π / ((2 * m : ℕ) * √(4 - 0 ^ 2))
  have h1 := hm (x, y) ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩
  have h2 := hm (x, -y) ⟨Ioo_subset_Icc_self hx, neg_le_neg hy.2.le, by linarith [hy.1]⟩
  simp only [uncurry_apply_pair, Real.dist_eq, mul_neg] at h1 h2 ⊢
  rw [evenKernel_apply, evenKernel_apply]
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The Fredholm Pfaffian of the matrix sine kernel on a symmetric interval. -/
private theorem fredholmPfaffian_goeSineKernel_restrict_Ioo_neg (s : ℝ) :
    fredholmPfaffian goeSineKernel (volume.restrict (Ioo (-s) s)) =
      fredholmDet (evenKernel sineKernel) (volume.restrict (Ioo (-s) s)) := by
  -- Both sides are the limit of the gap probabilities at the centre of the bulk.
  have hE : |(0 : ℝ)| < 2 := by simp
  refine tendsto_nhds_unique (tendsto_measureReal_goeMeasure_particleCount_bulk_eq_zero hE
    measurableSet_Ioo (Metric.isBounded_Ioo (-s) s)) ?_
  have hb (x y : ℝ) : ‖evenKernel sineKernel x y‖ ≤ 1 :=
    norm_evenKernel_le (abs_sineKernel_le_one _ _) (abs_sineKernel_le_one _ _)
  have h := (tendstoUniformlyOn_evenKernel_hermiteKernel s).tendsto_fredholmDet
    (μ := volume.restrict (Ioo (-s) s)) (ae_restrict_mem measurableSet_Ioo) (fun x _ y _ ↦ hb x y)
    (.of_forall fun m ↦ by
      simp only [evenKernel_hermiteKernel_two_mul]
      exact Continuous.measurable (by fun_prop))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [← measureReal_goeMeasure_particleCount_mul_Ioo_neg_eq_zero m (by positivity) s]
  simp only [inv_div, sub_zero]

/-- **Gaudin's formula for the matrix sine kernel.** On an interval `(a, b)`, the Fredholm Pfaffian
of the matrix sine kernel is the Fredholm determinant of the even part of the sine kernel on the
symmetric interval of the same length. -/
theorem fredholmPfaffian_goeSineKernel_restrict_Ioo (a b : ℝ) :
    fredholmPfaffian goeSineKernel (volume.restrict (Ioo a b)) =
      fredholmDet (evenKernel sineKernel)
        (volume.restrict (Ioo (-((b - a) / 2)) ((b - a) / 2))) := by
  rw [← (measurePreserving_add_midpoint_restrict_Ioo a b).map_eq,
    fredholmPfaffian_map _ _ (measurableEmbedding_addRight _)]
  simp only [goeSineKernel_add_right]
  exact fredholmPfaffian_goeSineKernel_restrict_Ioo_neg _

/-! ### The bulk limit -/

variable {E : ℝ}

/-- **Gaudin's formula for the bulk gap probability of the GOE** (Gaudin; Mehta, Chapter 7). For
`|E| < 2`, the probability that no eigenvalue of the GOE of size `N = 2m`, rescaled about `E` by
`N ρ_sc(E) = N √(4 - E²) / (2π)`, lies in `(a, b)` tends to the Fredholm determinant of the even
part of the sine kernel on the symmetric interval of the same length. -/
theorem tendsto_measureReal_goeMeasure_particleCount_Ioo_bulk_eq_zero (hE : |E| < 2) (a b : ℝ) :
    Tendsto (fun m : ℕ ↦ (goeMeasure (2 * m)).real {H | particleCount
      (fun i ↦ (2 * m : ℕ) * √(4 - E ^ 2) / (2 * π) * (orderedEigenvalues H i - E)) (Ioo a b) = 0})
      atTop (𝓝 (fredholmDet (evenKernel sineKernel)
        (volume.restrict (Ioo (-((b - a) / 2)) ((b - a) / 2))))) :=
  fredholmPfaffian_goeSineKernel_restrict_Ioo a b ▸
    tendsto_measureReal_goeMeasure_particleCount_bulk_eq_zero hE measurableSet_Ioo
      (Metric.isBounded_Ioo a b)

/-- **Gaudin's formula for the bulk gap probability of the GOE, in Gaussian coordinates** (Gaudin;
Mehta, Chapter 7). Let `G m`, on a probability space `Ω m` that may depend on `m`, have independent
standard Gaussian coordinates, so that `gaussianEnsemble 1 (2 * m) (G m)` is a GOE matrix of size
`N = 2m`. For `|E| < 2`, the probability that none of its eigenvalues, rescaled about `E` by
`N ρ_sc(E) = N √(4 - E²) / (2π)`, lies in `(a, b)` tends to the Fredholm determinant of the even
part of the sine kernel on the symmetric interval of the same length. -/
theorem tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_one_Ioo_bulk_notMem {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    {G : ∀ m : ℕ, Ω m → Fin (2 * m) × Fin (2 * m) → ℝ}
    (hG : ∀ m, HasLaw (G m) (Measure.pi fun _ ↦ gaussianReal 0 1) (P m)) (hE : |E| < 2) (a b : ℝ) :
    Tendsto (fun m : ℕ ↦ (P m).real {ω | ∀ i, (2 * m : ℕ) * √(4 - E ^ 2) / (2 * π) *
        ((isHermitian_gaussianEnsemble 1 (2 * m) (G m ω)).eigenvalues i - E) ∉ Ioo a b})
      atTop (𝓝 (fredholmDet (evenKernel sineKernel)
        (volume.restrict (Ioo (-((b - a) / 2)) ((b - a) / 2))))) :=
  fredholmPfaffian_goeSineKernel_restrict_Ioo a b ▸
    tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_one_bulk_notMem hG hE measurableSet_Ioo
      (Metric.isBounded_Ioo a b)

end TauCeti.Probability
