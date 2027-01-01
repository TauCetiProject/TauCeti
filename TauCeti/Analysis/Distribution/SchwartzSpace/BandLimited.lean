/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
public import TauCeti.Analysis.Distribution.SchwartzSpace.WeightedPlancherel
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Integral.CalderonZygmund.TranslationTail

/-!
# Kernels of band-limited symbols and Hörmander's condition

Let `V` be a finite-dimensional real inner product space of dimension `n`, `b` an orthonormal
basis of `V`, and `2N > n`. Call a Schwartz function `σ` on `V`, with values in a complex Hilbert
space, *adapted to the scale `t > 0` with constant `A`* if it vanishes outside `closedBall 0 t`
and its derivatives of order `k ≤ N` along `b` are bounded by `A t ^ (-k)`. A smooth symbol `m`
satisfying the Mihlin conditions `‖∂^α m(ξ)‖ ≤ A ‖ξ‖ ^ (-|α|)`, cut off by a Littlewood–Paley
partition of unity to the annulus `‖ξ‖ ~ 2 ^ j`, gives such a piece at a scale comparable to
`2 ^ j`, with constant a fixed multiple of `A`.

The estimates of `SchwartzMap.exists_setIntegral_norm_fourierInv_le` and
`SchwartzMap.exists_integral_norm_fourierInv_le` then become scale-invariant bounds on the kernel
`𝓕⁻ σ`, with constants independent of `σ`, `t` and `A`:

* the tail bound `∫_{‖x‖ > R} ‖𝓕⁻ σ x‖ dx ≤ C A (t R) ^ (n/2 - N)`;
* the `L¹` bound `∫ ‖𝓕⁻ σ x‖ dx ≤ C A`, which only needs the derivatives of orders `0` and `N`;
* the weighted `L²` bound `‖(1 + t ‖x‖) ^ N 𝓕⁻ σ‖₂ ≤ C A t ^ (n/2)`, which needs the same
  derivatives and holds for every `N`, by the weighted Plancherel inequality;
* the smoothness bound `∫ ‖𝓕⁻ σ (x + h) - 𝓕⁻ σ x‖ dx ≤ C A t ‖h‖`. Translating the kernel by
  `h` is controlled by the symbol `⟪h, ξ⟫ σ ξ`, whose derivatives the Leibniz rule
  `SchwartzMap.iterate_lineDerivOp_smulLeftCLM_clm` bounds.

For pieces `σ j` adapted to the dyadic scales `2 ^ j`, `j ∈ s`, the smoothness bound is the
better one when `2 ^ j ‖h‖ ≤ 1` and the tail bound when `2 ^ j ‖h‖ > 1`. Summing the better of the
two over `j` (`TauCeti.sum_min_zpow_mul_rpow_neg_le`) gives **Hörmander's condition**

`∫_{‖x‖ > 2 ‖h‖} ‖K (x - h) - K x‖ dx ≤ C A` for `K = 𝓕⁻ (∑ j ∈ s, σ j)`,

with `C` independent of the finite set `s` and of `h`. This is the kernel estimate in the proof
of the Mihlin–Hörmander multiplier theorem: the finite partial sums of the Littlewood–Paley pieces
of a Mihlin symbol have kernels satisfying Hörmander's condition uniformly in the partial sum.

The `L¹` norm of the kernel of a symbol is also bounded by finitely many Schwartz seminorms of the
symbol. Hence the decomposition `SchwartzMap.exists_eq_add_seminorm_le_of_support_subset` of a
symbol supported in the ball of radius `R`, whose remainder is an iterated difference of dilates,
shrinks its support to the ball of radius `R / (1 + t)` up to a symbol whose kernel has `L¹` norm
`O(t ^ M)`.

## Main declarations

* `SchwartzMap.norm_toLp_two_le_of_support_subset_closedBall`: the `L²` norm of a bounded
  Schwartz function vanishing outside a ball.
* `SchwartzMap.exists_setIntegral_norm_fourierInv_le_of_support_subset`: the tail bound.
* `SchwartzMap.exists_integral_norm_fourierInv_le_of_support_subset`: the `L¹` bound.
* `SchwartzMap.exists_eLpNorm_two_pow_smul_fourierInv_le_of_support_subset`: the weighted `L²`
  bound.
* `SchwartzMap.exists_integral_norm_fourierInv_add_sub_le_of_support_subset`: the smoothness
  bound.
* `SchwartzMap.exists_setIntegral_norm_fourierInv_sub_sub_le_of_support_subset`: Hörmander's
  condition for one band-limited piece, the better of the smoothness and tail bounds.
* `SchwartzMap.exists_setIntegral_norm_fourierInv_sum_sub_sub_le`: Hörmander's condition for
  dyadic sums.
* `SchwartzMap.exists_norm_toLp_fourier_smulLeftCLM_lowPassSchwartz_le`: if `f` is flat to a high
  enough order at the origin, the Fourier transform of its truncation `φ (ε⁻¹ ·) • f`, `ε ≤ 1`, by
  the low-pass symbol `ContDiffBump.lowPassSchwartz` has `L¹` norm `O(ε ^ m)`, with a constant that
  is a multiple of one Schwartz seminorm of `f`; this is the `L¹` bound applied to the truncation.
* `SchwartzMap.exists_eq_add_integral_norm_fourierInv_le_of_support_subset`: shrinking the support
  of a symbol up to a kernel of small `L¹` norm.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 6.2 (proof of Theorem 6.2.7).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter IV,
  §3.
* L. Hörmander, *Estimates for translation invariant operators in Lᵖ spaces*, Acta Math. **104**
  (1960), 93–140.
-/

public section

open scoped FourierTransform SchwartzMap RealInnerProductSpace Real LineDeriv ENNReal NNReal
open FourierTransform MeasureTheory Metric Module Function LineDeriv

namespace SchwartzMap

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

section Real

variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A Schwartz function bounded by `M` and vanishing outside `closedBall 0 t` has `L²` norm at
most `M √|B(0, 1)| t ^ (n/2)`. -/
theorem norm_toLp_two_le_of_support_subset_closedBall (f : 𝓢(V, H)) {t M : ℝ} (ht : 0 ≤ t)
    (hf : support f ⊆ closedBall 0 t) (hfM : ∀ ξ, ‖f ξ‖ ≤ M) :
    ‖f.toLp 2‖ ≤ M * √(volume.real (ball (0 : V) 1)) * t ^ ((finrank ℝ V : ℝ) / 2) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hfM 0)
  have hvol : volume (closedBall (0 : V) t) =
      ENNReal.ofReal (t ^ finrank ℝ V * volume.real (ball (0 : V) 1)) := by
    rw [Measure.addHaar_closedBall _ _ ht, ← ofReal_measureReal,
      ← ENNReal.ofReal_mul (by positivity)]
  have hle := eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero (p := 2) (μ := volume)
    f.continuous.aestronglyMeasurable (.of_forall (support_subset_iff'.1 hf)) (.of_forall hfM)
  rw [hvol, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)] at hle
  rw [norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hle.trans_eq ?_)
  congr 1
  rw [Real.mul_rpow (by positivity) measureReal_nonneg, ← Real.rpow_natCast, ← Real.rpow_mul ht,
    Real.sqrt_eq_rpow, one_div, div_eq_mul_inv]
  ring

/-- If the `k`-th derivatives of `f` along an orthonormal basis `b` are bounded by `M` and `f`
vanishes outside `closedBall 0 t`, the root of the sum of their squared `L²` norms is at most
`√#ι M √|B(0, 1)| t ^ (n/2)`. -/
private theorem sqrt_sum_norm_toLp_iterate_lineDerivOp_sq_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (f : 𝓢(V, H)) (k : ℕ) {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hf : tsupport f ⊆ closedBall 0 t) (hfM : ∀ i ξ, ‖(∂_{b i})^[k] f ξ‖ ≤ M) :
    √(∑ i, ‖((∂_{b i})^[k] f).toLp 2‖ ^ 2) ≤
      √(Fintype.card ι) * (M * √(volume.real (ball (0 : V) 1)) * t ^ ((finrank ℝ V : ℝ) / 2)) := by
  have hB (i : ι) := norm_toLp_two_le_of_support_subset_closedBall _ ht ((subset_tsupport _).trans
    ((iteratedLineDerivOp_const_eq_iter_lineDerivOp k (b i) f ▸
      tsupport_iteratedLineDerivOp_subset _ f).trans hf)) (hfM i)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ M * √(volume.real (ball (0 : V) 1)) *
    t ^ ((finrank ℝ V : ℝ) / 2)), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hB i) 2).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- If `σ` is bounded by `M` and vanishes outside `closedBall 0 t`, then multiplying it by a
continuous linear functional `L` gives `L²` norm at most `t ‖L‖ M √|B(0, 1)| t ^ (n/2)`. -/
private theorem norm_toLp_smulLeftCLM_clm_le (σ : 𝓢(V, H)) {t M : ℝ} (ht : 0 ≤ t)
    (hσ : tsupport σ ⊆ closedBall 0 t) (hσM : ∀ ξ, ‖σ ξ‖ ≤ M) (L : V →L[ℝ] ℝ) :
    ‖(smulLeftCLM H L σ).toLp 2‖ ≤
      t * ‖L‖ * M * √(volume.real (ball (0 : V) 1)) * t ^ ((finrank ℝ V : ℝ) / 2) := by
  refine norm_toLp_two_le_of_support_subset_closedBall _ ht ((subset_tsupport _).trans
    ((tsupport_smulLeftCLM_subset _ σ).trans (Set.inter_subset_left.trans hσ))) fun ξ ↦ ?_
  rw [smulLeftCLM_apply_apply L.hasTemperateGrowth]
  refine (L.norm_apply_smul_le_of_support_subset_closedBall
    ((subset_tsupport _).trans hσ) ξ).trans ?_
  gcongr
  exact hσM ξ

/-- If `σ` vanishes outside `closedBall 0 t` and its derivatives of orders `k` and `k + 1` along
the orthonormal basis `b` are bounded by `A t ^ (-k)` and `A t ^ (-(k + 1))`, then the
`(k + 1)`-st derivatives of `L σ` along `b` have root sum of squared `L²` norms at most
`√#ι (k + 2) ‖L‖ A t ^ (-k) √|B(0, 1)| t ^ (n/2)`. -/
private theorem sqrt_sum_norm_toLp_iterate_lineDerivOp_smulLeftCLM_clm_sq_le {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) (σ : 𝓢(V, H)) {t A : ℝ} (ht : 0 < t) (hA : 0 ≤ A)
    (hσ : tsupport σ ⊆ closedBall 0 t) (L : V →L[ℝ] ℝ) (k : ℕ)
    (hσk : ∀ i ξ, ‖(∂_{b i})^[k] σ ξ‖ ≤ A / t ^ k)
    (hσk' : ∀ i ξ, ‖(∂_{b i})^[k + 1] σ ξ‖ ≤ A / t ^ (k + 1)) :
    √(∑ i, ‖((∂_{b i})^[k + 1] (smulLeftCLM H L σ)).toLp 2‖ ^ 2) ≤
      √(Fintype.card ι) * ((k + 2) * ‖L‖ * A / t ^ k * √(volume.real (ball (0 : V) 1)) *
        t ^ ((finrank ℝ V : ℝ) / 2)) := by
  refine sqrt_sum_norm_toLp_iterate_lineDerivOp_sq_le b _ (k + 1) ht.le (by positivity)
    ((tsupport_smulLeftCLM_subset _ σ).trans (Set.inter_subset_left.trans hσ)) fun i ξ ↦ ?_
  calc ‖(∂_{b i})^[k + 1] (smulLeftCLM H L σ) ξ‖
      ≤ t * ‖L‖ * ‖(∂_{b i})^[k + 1] σ ξ‖ + (k + 1) * ‖L‖ * ‖(∂_{b i})^[k] σ ξ‖ := by
        simpa only [b.norm_eq_one, mul_one] using
          norm_iterate_lineDerivOp_smulLeftCLM_clm_le_of_support_subset_closedBall σ L
            ((subset_tsupport _).trans hσ) (b i) k ξ
    _ ≤ t * ‖L‖ * (A / t ^ (k + 1)) + (k + 1) * ‖L‖ * (A / t ^ k) := by
        gcongr
        exacts [hσk' i ξ, hσk i ξ]
    _ = (k + 2) * ‖L‖ * A / t ^ k := by
        rw [pow_succ]
        field_simp
        ring

end Real

section Hilbert

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The tail of the kernel of a band-limited symbol.** Let `b` be an orthonormal basis of the
`n`-dimensional space `V` and `2N > n`. There is a constant `C ≥ 0` such that, whenever a
Schwartz function `σ` vanishes outside `closedBall 0 t` and its `N`-th derivatives along `b` are
bounded by `A t ^ (-N)`,

`∫_{‖x‖ > R} ‖𝓕⁻ σ x‖ dx ≤ C A (t R) ^ (n/2 - N)` for every `R > 0`. -/
theorem exists_setIntegral_norm_fourierInv_le_of_support_subset {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {N : ℕ} (hN : finrank ℝ V < 2 * N) :
    ∃ C, 0 ≤ C ∧ ∀ (σ : 𝓢(V, H)) {t A : ℝ}, 0 < t → support σ ⊆ closedBall 0 t →
      (∀ i ξ, ‖(∂_{b i})^[N] σ ξ‖ ≤ A / t ^ N) → ∀ R, 0 < R →
        ∫ x in {x | R < ‖x‖}, ‖𝓕⁻ σ x‖ ≤ C * A * (t * R) ^ ((finrank ℝ V : ℝ) / 2 - N) := by
  by_cases hH : CompleteSpace H
  swap
  · refine ⟨0, le_rfl, fun σ _ _ _ _ _ R _ ↦ ?_⟩
    simp [fourierInv_eq_zero_of_not_completeSpace hH]
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    -- `V` is the zero space, so the set `{x | R < ‖x‖}` is empty.
    refine ⟨0, le_rfl, fun σ _ _ _ _ _ R hR ↦ ?_⟩
    have := b.subsingleton_of_isEmpty
    have hs : {x : V | R < ‖x‖} = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
      rw [Set.mem_ofPred_eq, Subsingleton.elim x 0, norm_zero] at hx
      exact absurd hx (not_lt.2 hR.le)
    simp [hs]
  | inr _ =>
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  obtain ⟨C₀, hC₀, hC⟩ := exists_setIntegral_norm_fourierInv_le (H := H) b hN
  refine ⟨C₀ * √(Fintype.card ι) * √(volume.real (ball (0 : V) 1)), by positivity,
    fun σ t A ht hσ hσN R hR ↦ ?_⟩
  have hA : 0 ≤ A := TauCeti.nonneg_of_le_div_pow ht (hσN i₀ 0) (norm_nonneg _)
  have hsum := sqrt_sum_norm_toLp_iterate_lineDerivOp_sq_le b σ N ht.le (by positivity)
    (closure_minimal hσ isClosed_closedBall) hσN
  have hte : t ^ ((finrank ℝ V : ℝ) / 2 - N) = t ^ ((finrank ℝ V : ℝ) / 2) / t ^ N := by
    rw [Real.rpow_sub ht, Real.rpow_natCast]
  refine (hC σ R hR).trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow ht.le hR.le, hte]
  ring

/-- **The `L¹` norm of the kernel of a band-limited symbol.** Let `b` be an orthonormal basis of
the `n`-dimensional space `V` and `2N > n`. There is a constant `C ≥ 0` such that, whenever a
Schwartz function `σ` vanishes outside `closedBall 0 t`, is bounded by `A` and its `N`-th
derivatives along `b` are bounded by `A t ^ (-N)`,

`∫ ‖𝓕⁻ σ x‖ dx ≤ C A`. -/
theorem exists_integral_norm_fourierInv_le_of_support_subset {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {N : ℕ} (hN : finrank ℝ V < 2 * N) :
    ∃ C, 0 ≤ C ∧ ∀ (σ : 𝓢(V, H)) {t A : ℝ}, 0 < t → support σ ⊆ closedBall 0 t →
      (∀ ξ, ‖σ ξ‖ ≤ A) → (∀ i ξ, ‖(∂_{b i})^[N] σ ξ‖ ≤ A / t ^ N) →
        ∫ x, ‖𝓕⁻ σ x‖ ≤ C * A := by
  by_cases hH : CompleteSpace H
  swap
  · refine ⟨0, le_rfl, fun σ _ _ _ _ _ _ ↦ ?_⟩
    simp [fourierInv_eq_zero_of_not_completeSpace hH]
  obtain ⟨C₀, hC₀, hC⟩ := exists_integral_norm_fourierInv_le (H := H) b hN
  refine ⟨C₀ * √(volume.real (ball (0 : V) 1)) * (1 + √(Fintype.card ι)), by positivity,
    fun σ t A ht hσ hσA hσN ↦ ?_⟩
  have hA : 0 ≤ A := (norm_nonneg _).trans (hσA 0)
  -- At `R = t⁻¹`, the `L¹` bound `exists_integral_norm_fourierInv_le` is controlled by the `L²`
  -- norms of `σ` and of its `N`-th derivatives, which the support and the bounds control.
  have h₀ := norm_toLp_two_le_of_support_subset_closedBall σ ht.le hσ hσA
  have hsum := sqrt_sum_norm_toLp_iterate_lineDerivOp_sq_le b σ N ht.le
    (div_nonneg hA (by positivity)) (closure_minimal hσ isClosed_closedBall) hσN
  have h₁ : t⁻¹ ^ ((finrank ℝ V : ℝ) / 2) = (t ^ ((finrank ℝ V : ℝ) / 2))⁻¹ :=
    Real.inv_rpow ht.le _
  have h₂ : t⁻¹ ^ ((finrank ℝ V : ℝ) / 2 - N) = t ^ N / t ^ ((finrank ℝ V : ℝ) / 2) := by
    rw [Real.inv_rpow ht.le, Real.rpow_sub ht, Real.rpow_natCast, inv_div]
  grw [hC σ t⁻¹ (inv_pos.2 ht), h₁, h₂, h₀, hsum]
  refine le_of_eq ?_
  field_simp

/-- The integral of `(t ‖x‖) ^ (2N) ‖𝓕⁻ σ x‖ ^ 2` for a Schwartz function `σ` supported in
`closedBall 0 t` whose `N`-th derivatives along an orthonormal basis are bounded by `A / t ^ N`. The
case `N = 0` is the hypothesis `hP`. -/
private theorem pow_mul_integral_norm_pow_mul_norm_fourierInv_sq_le {ι : Type*} [Fintype ι]
    [CompleteSpace H] (b : OrthonormalBasis ι ℝ V) {N : ℕ} (σ : 𝓢(V, H)) {t A : ℝ}
    (ht : 0 < t) (hσ : support σ ⊆ closedBall 0 t)
    (hP : ∫ x, ‖𝓕⁻ σ x‖ ^ 2 ≤
      (A * √(volume.real (ball (0 : V) 1)) * t ^ ((finrank ℝ V : ℝ) / 2)) ^ 2)
    (hσN : ∀ j ξ, ‖(∂_{b j})^[N] σ ξ‖ ≤ A / t ^ N) :
    t ^ (2 * N) * ∫ x, ‖x‖ ^ (2 * N) * ‖𝓕⁻ σ x‖ ^ 2 ≤ (Fintype.card ι : ℝ) ^ N *
      (A * √(volume.real (ball (0 : V) 1)) * t ^ ((finrank ℝ V : ℝ) / 2)) ^ 2 := by
  set v : ℝ := √(volume.real (ball (0 : V) 1))
  set s : ℝ := t ^ ((finrank ℝ V : ℝ) / 2)
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using hP
  have h := integral_norm_pow_mul_norm_fourierInv_sq_le σ b hN
  have hj (j) : ‖((∂_{b j})^[N] σ).toLp 2‖ ^ 2 ≤ (A / t ^ N * v * s) ^ 2 := by
    gcongr
    refine norm_toLp_two_le_of_support_subset_closedBall _ ht.le ((subset_tsupport _).trans ?_)
      (hσN j)
    rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp]
    exact (tsupport_iteratedLineDerivOp_subset _ σ).trans (closure_minimal hσ isClosed_closedBall)
  have hI : 0 ≤ ∫ x, ‖x‖ ^ (2 * N) * ‖𝓕⁻ σ x‖ ^ 2 := by positivity
  have h1 : (1 : ℝ) ≤ (2 * π) ^ (2 * N) := one_le_pow₀ (by linarith [Real.two_le_pi])
  calc t ^ (2 * N) * ∫ x, ‖x‖ ^ (2 * N) * ‖𝓕⁻ σ x‖ ^ 2
      ≤ t ^ (2 * N) * ((Fintype.card ι : ℝ) ^ (N - 1) *
          ∑ _j : ι, (A / t ^ N * v * s) ^ 2) := by
        gcongr
        refine ((le_mul_of_one_le_left hI h1).trans h).trans ?_
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hj j) (by positivity)
    _ = (Fintype.card ι : ℝ) ^ N * (A * v * s) ^ 2 := by
        obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.add_sub_cancel]
        field_simp
        ring

/-- **The kernel of a band-limited symbol in weighted `L²`.** Let `b` be an orthonormal basis of the
`n`-dimensional space `V` and `N : ℕ`. There is a constant `C` such that, whenever a Schwartz
function `σ` vanishes outside `closedBall 0 t`, is bounded by `A` and its `N`-th derivatives along
`b` are bounded by `A t ^ (-N)`,

`(∫ ‖(1 + t ‖x‖) ^ N 𝓕⁻ σ x‖² dx) ^ (1 / 2) ≤ C A t ^ (n / 2)`. -/
theorem exists_eLpNorm_two_pow_smul_fourierInv_le_of_support_subset {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (σ : 𝓢(V, H)) {t A : ℝ}, 0 < t → support σ ⊆ closedBall 0 t →
      (∀ ξ, ‖σ ξ‖ ≤ A) → (∀ j ξ, ‖(∂_{b j})^[N] σ ξ‖ ≤ A / t ^ N) →
        eLpNorm (fun x ↦ (1 + t * ‖x‖) ^ N • 𝓕⁻ σ x) 2 volume ≤
          C * ENNReal.ofReal (A * t ^ ((finrank ℝ V : ℝ) / 2)) := by
  by_cases hH : CompleteSpace H
  swap
  · exact ⟨0, fun σ _ _ _ _ _ _ ↦ by simp [fourierInv_eq_zero_of_not_completeSpace hH]⟩
  set v : ℝ := √(volume.real (ball (0 : V) 1))
  set c : ℝ := (Fintype.card ι : ℝ) ^ N
  refine ⟨(2 ^ N * v * √(1 + c)).toNNReal, fun σ {t A} ht hσ hσA hσN ↦ ?_⟩
  have hA : 0 ≤ A := (norm_nonneg _).trans (hσA 0)
  set s : ℝ := t ^ ((finrank ℝ V : ℝ) / 2)
  have h₀ := norm_toLp_two_le_of_support_subset_closedBall σ ht.le hσ hσA
  -- The unweighted integral, by Plancherel.
  have hP : ∫ x, ‖𝓕⁻ σ x‖ ^ 2 ≤ (A * v * s) ^ 2 := by
    have := integral_inner_pow_mul_norm_fourierInv_sq σ (0 : V) 0
    simp only [mul_zero, pow_zero, one_mul, iterate_zero, id] at this
    rw [this]
    gcongr
  -- The weighted integral, by the weighted Plancherel bound.
  have hW : t ^ (2 * N) * ∫ x, ‖x‖ ^ (2 * N) * ‖𝓕⁻ σ x‖ ^ 2 ≤ c * (A * v * s) ^ 2 :=
    pow_mul_integral_norm_pow_mul_norm_fourierInv_sq_le b σ ht hσ hP hσN
  -- The weight `(1 + t ‖x‖) ^ (2N)` is at most a multiple of `1 + (t ‖x‖) ^ (2N)`.
  have hint (k : ℕ) : Integrable fun x ↦ ‖x‖ ^ (2 * k) * ‖𝓕⁻ σ x‖ ^ 2 :=
    integrable_norm_pow_mul_norm_sq _ _
  have hpt (x : V) : ‖(1 + t * ‖x‖) ^ N • 𝓕⁻ σ x‖ ^ 2 ≤ 2 ^ (2 * N) *
      (‖x‖ ^ (2 * 0) * ‖𝓕⁻ σ x‖ ^ 2 + t ^ (2 * N) * (‖x‖ ^ (2 * N) * ‖𝓕⁻ σ x‖ ^ 2)) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← pow_mul, mul_comm N 2]
    calc (1 + t * ‖x‖) ^ (2 * N) * ‖𝓕⁻ σ x‖ ^ 2
        ≤ 2 ^ (2 * N) * (1 ^ (2 * N) + (t * ‖x‖) ^ (2 * N)) * ‖𝓕⁻ σ x‖ ^ 2 := by
          gcongr
          refine (add_pow_le zero_le_one (by positivity) _).trans ?_
          gcongr
          · exact one_le_two
          · omega
      _ = _ := by ring
  have hmem : MemLp (fun x ↦ (1 + t * ‖x‖) ^ N • 𝓕⁻ σ x) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
    refine (((hint 0).add ((hint N).const_mul (t ^ (2 * N)))).const_mul (2 ^ (2 * N))).mono'
      (by fun_prop) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt x
  refine (hmem.eLpNorm_two_le_ofReal_mul_sqrt (M := 2 ^ N * (A * v * s)) (c := 1 + c)
    (by positivity) ?_).trans ?_
  · refine (integral_mono_of_nonneg (.of_forall fun x ↦ by positivity)
      (((hint 0).add ((hint N).const_mul _)).const_mul _) (.of_forall hpt)).trans ?_
    rw [integral_const_mul, integral_add' (hint 0) ((hint N).const_mul _), integral_const_mul]
    simp only [mul_zero, pow_zero, one_mul]
    calc _ ≤ 2 ^ (2 * N) * ((A * v * s) ^ 2 + c * (A * v * s) ^ 2) := by gcongr
      _ = _ := by ring
  · rw [ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **The smoothness of the kernel of a band-limited symbol.** Let `b` be an orthonormal basis of
the `n`-dimensional space `V` and `2N > n`. There is a constant `C ≥ 0` such that, whenever a
Schwartz function `σ` vanishes outside `closedBall 0 t` and its derivatives of order `k ≤ N` along
`b` are bounded by `A t ^ (-k)`,

`∫ ‖𝓕⁻ σ (x + h) - 𝓕⁻ σ x‖ dx ≤ C A t ‖h‖` for every `h`. -/
theorem exists_integral_norm_fourierInv_add_sub_le_of_support_subset {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {N : ℕ} (hN : finrank ℝ V < 2 * N) :
    ∃ C, 0 ≤ C ∧ ∀ (σ : 𝓢(V, H)) {t A : ℝ}, 0 < t → support σ ⊆ closedBall 0 t →
      (∀ k ≤ N, ∀ i ξ, ‖(∂_{b i})^[k] σ ξ‖ ≤ A / t ^ k) → ∀ h,
        ∫ x, ‖𝓕⁻ σ (x + h) - 𝓕⁻ σ x‖ ≤ C * A * (t * ‖h‖) := by
  by_cases hH : CompleteSpace H
  swap
  · refine ⟨0, le_rfl, fun σ _ _ _ _ _ _ ↦ ?_⟩
    simp [fourierInv_eq_zero_of_not_completeSpace hH]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨C₁, hC₁, hC⟩ := exists_integral_norm_fourierInv_le (H := H) b hN
  refine ⟨2 * π * C₁ * √(volume.real (ball (0 : V) 1)) * (1 + √(Fintype.card ι) * (M + 2)),
    by positivity, fun σ t A ht hσ hσk h ↦ ?_⟩
  -- Translating the kernel by `h` costs `2π ∫ ‖𝓕⁻ τ‖` with `τ = ⟪·, h⟫ σ`. At `R = t⁻¹`, the
  -- `L¹` bound `exists_integral_norm_fourierInv_le` controls this by `‖τ‖_{L²}` and the `L²` norms
  -- of the `N`-th derivatives of `τ`, which the Leibniz rule bounds through those of `σ`.
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    -- `V` is the zero space, so `h = 0` and the integrand vanishes.
    have := b.subsingleton_of_isEmpty
    simp only [Subsingleton.elim h 0, add_zero, sub_self, norm_zero, integral_zero, mul_zero,
      le_refl]
  | inr _ =>
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  have hA : 0 ≤ A := TauCeti.nonneg_of_le_div_pow ht (hσk 0 (Nat.zero_le _) i₀ 0) (norm_nonneg _)
  have hσt : tsupport σ ⊆ closedBall 0 t := closure_minimal hσ isClosed_closedBall
  -- The symbol `τ ξ = ⟪h, ξ⟫ σ ξ` of the derivative of the kernel along `h`.
  have hi : (inner ℝ · h : V → ℝ) = ⇑(innerSL ℝ h) := funext fun _ ↦ real_inner_comm _ _
  set τ : 𝓢(V, H) := smulLeftCLM H (innerSL ℝ h) σ
  -- `τ` is bounded by `A t ‖h‖`, and its `(M + 1)`-st derivatives by `(M + 2) A t ^ (-M) ‖h‖`.
  have hτ := norm_toLp_smulLeftCLM_clm_le σ ht.le hσt (M := A)
    (fun ξ ↦ by simpa using hσk 0 (Nat.zero_le _) i₀ ξ) (innerSL ℝ h)
  have hsum := sqrt_sum_norm_toLp_iterate_lineDerivOp_smulLeftCLM_clm_sq_le b σ ht hA hσt
    (innerSL ℝ h) M (hσk M (by omega)) (hσk (M + 1) le_rfl)
  rw [innerSL_apply_norm] at hτ hsum
  have h₁ : t⁻¹ ^ ((finrank ℝ V : ℝ) / 2) = (t ^ ((finrank ℝ V : ℝ) / 2))⁻¹ :=
    Real.inv_rpow ht.le _
  have h₂ : t⁻¹ ^ ((finrank ℝ V : ℝ) / 2 - (M + 1 : ℕ)) =
      t ^ (M + 1) / t ^ ((finrank ℝ V : ℝ) / 2) := by
    rw [Real.inv_rpow ht.le, Real.rpow_sub ht, Real.rpow_natCast, inv_div]
  refine (hi ▸ integral_norm_fourierInv_add_sub_le σ h).trans ?_
  grw [hC τ t⁻¹ (inv_pos.2 ht), h₁, h₂, hτ, hsum]
  refine le_of_eq ?_
  field_simp
  ring

/-- **Hörmander's condition for the kernel of a band-limited symbol.** Let `b` be an orthonormal
basis of the `n`-dimensional space `V` and `2N > n`. There is a constant `C ≥ 0` such that, whenever
a Schwartz function `σ` vanishes outside `closedBall 0 t` and its derivatives of order `k ≤ N`
along `b` are bounded by `A t ^ (-k)`,

`∫_{‖x‖ > 2 ‖h‖} ‖𝓕⁻ σ (x - h) - 𝓕⁻ σ x‖ dx ≤ C A min (t ‖h‖, (t ‖h‖) ^ (n/2 - N))`

for every `h`: the smoothness bound is the better one when `t ‖h‖ ≤ 1`, the tail bound when
`t ‖h‖ > 1`. -/
theorem exists_setIntegral_norm_fourierInv_sub_sub_le_of_support_subset {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {N : ℕ} (hN : finrank ℝ V < 2 * N) :
    ∃ C, 0 ≤ C ∧ ∀ (σ : 𝓢(V, H)) {t A : ℝ}, 0 < t → support σ ⊆ closedBall 0 t →
      (∀ k ≤ N, ∀ i ξ, ‖(∂_{b i})^[k] σ ξ‖ ≤ A / t ^ k) → ∀ h,
        ∫ x in {x | 2 * ‖h‖ < ‖x‖}, ‖𝓕⁻ σ (x - h) - 𝓕⁻ σ x‖ ≤
          C * A * min (t * ‖h‖) ((t * ‖h‖) ^ ((finrank ℝ V : ℝ) / 2 - N)) := by
  by_cases hH : CompleteSpace H
  swap
  · refine ⟨0, le_rfl, fun σ _ _ _ _ _ _ ↦ ?_⟩
    simp [fourierInv_eq_zero_of_not_completeSpace hH]
  obtain ⟨C₁, _, hC₁'⟩ := exists_setIntegral_norm_fourierInv_le_of_support_subset (H := H) b hN
  obtain ⟨C₂, hC₂, hC₂'⟩ :=
    exists_integral_norm_fourierInv_add_sub_le_of_support_subset (H := H) b hN
  refine ⟨max (2 * C₁) C₂, hC₂.trans (le_max_right _ _), fun σ t A ht hσ hσk h ↦ ?_⟩
  have hexp : (finrank ℝ V : ℝ) / 2 - N ≠ 0 := by
    have : (finrank ℝ V : ℝ) < 2 * N := by exact_mod_cast hN
    linarith
  rcases eq_or_ne h 0 with rfl | hh
  · -- the exponent is nonzero, so the right-hand side is `C * A * min 0 0 = 0`
    simp [Real.zero_rpow hexp]
  -- for `h ≠ 0` the space is nonzero, so the index type is nonempty
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := b.subsingleton_of_isEmpty
    exact hh (Subsingleton.elim h 0)
  have hA : 0 ≤ A := TauCeti.nonneg_of_le_div_pow ht (hσk 0 (Nat.zero_le _) i₀ 0) (norm_nonneg _)
  have hK := (𝓕⁻ σ).integrable (μ := volume)
  rw [mul_min_of_nonneg _ _ (mul_nonneg (hC₂.trans (le_max_right _ _)) hA)]
  refine le_min ?_ ?_
  · -- the smoothness of the kernel
    refine (setIntegral_le_integral ((hK.comp_sub_right h).sub hK).norm
      (.of_forall fun _ ↦ norm_nonneg _)).trans ?_
    have := hC₂' σ ht hσ hσk (-h)
    simp only [← sub_eq_add_neg, norm_neg] at this
    refine this.trans ?_
    gcongr
    exact le_max_right _ _
  · -- the tail of the kernel
    calc ∫ x in {x | 2 * ‖h‖ < ‖x‖}, ‖𝓕⁻ σ (x - h) - 𝓕⁻ σ x‖
        ≤ 2 * ∫ x in {x | ‖h‖ < ‖x‖}, ‖𝓕⁻ σ x‖ :=
          hK.integrableOn.setIntegral_norm_comp_sub_sub_le (two_mul _).ge
      _ ≤ 2 * (C₁ * A * (t * ‖h‖) ^ ((finrank ℝ V : ℝ) / 2 - N)) := by
          gcongr
          exact hC₁' σ ht hσ (hσk N le_rfl) ‖h‖ (norm_pos_iff.2 hh)
      _ ≤ max (2 * C₁) C₂ * A * (t * ‖h‖) ^ ((finrank ℝ V : ℝ) / 2 - N) := by
          rw [← mul_assoc, ← mul_assoc]
          gcongr
          exact le_max_left _ _

/-- **Hörmander's condition for dyadic sums of band-limited symbols.** Let `b` be an orthonormal
basis of the `n`-dimensional space `V` and `2N > n`. There is a constant `C ≥ 0` with the following
property. Let `σ j` be Schwartz functions, for `j` in a finite set `s ⊆ ℤ`, such that `σ j`
vanishes outside `closedBall 0 (2 ^ j)` and its derivatives of order `k ≤ N` along `b` are bounded
by `A 2 ^ (-j k)`. Then the kernel `K = 𝓕⁻ (∑ j ∈ s, σ j)` satisfies

`∫_{‖x‖ > 2 ‖h‖} ‖K (x - h) - K x‖ dx ≤ C A` for every `h`. -/
theorem exists_setIntegral_norm_fourierInv_sum_sub_sub_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {N : ℕ} (hN : finrank ℝ V < 2 * N) :
    ∃ C, 0 ≤ C ∧ ∀ (σ : ℤ → 𝓢(V, H)) (s : Finset ℤ) {A : ℝ}, 0 ≤ A →
      (∀ j ∈ s, support (σ j) ⊆ closedBall 0 (2 ^ j)) →
      (∀ j ∈ s, ∀ k ≤ N, ∀ i ξ, ‖(∂_{b i})^[k] (σ j) ξ‖ ≤ A / (2 ^ j) ^ k) → ∀ h,
        ∫ x in {x | 2 * ‖h‖ < ‖x‖}, ‖𝓕⁻ (∑ j ∈ s, σ j) (x - h) - 𝓕⁻ (∑ j ∈ s, σ j) x‖ ≤
          C * A := by
  obtain ⟨D, hD, hD'⟩ :=
    exists_setIntegral_norm_fourierInv_sub_sub_le_of_support_subset (H := H) b hN
  set δ : ℝ := N - (finrank ℝ V : ℝ) / 2
  have hδ : 0 < δ := by
    have : (finrank ℝ V : ℝ) < 2 * N := by exact_mod_cast hN
    simp only [δ]
    linarith
  have hq : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine ⟨D * (2 + (1 - (2 : ℝ) ^ (-δ))⁻¹), mul_nonneg hD (by
    have := inv_pos.2 (sub_pos.2 hq); positivity), fun σ s A hA hσ hσk h ↦ ?_⟩
  have he : (finrank ℝ V : ℝ) / 2 - N = -δ := by simp only [δ, neg_sub]
  set S : Set V := {x | 2 * ‖h‖ < ‖x‖}
  -- Each dyadic piece contributes at most `D A min (2 ^ j ‖h‖, (2 ^ j ‖h‖) ^ (-δ))`.
  have hterm (j : ℤ) (hj : j ∈ s) : ∫ x in S, ‖𝓕⁻ (σ j) (x - h) - 𝓕⁻ (σ j) x‖ ≤
      D * A * min (2 ^ j * ‖h‖) ((2 ^ j * ‖h‖) ^ (-δ)) :=
    he ▸ hD' (σ j) (zpow_pos two_pos j) (hσ j hj) (hσk j hj) h
  have hint : ∀ j ∈ s, Integrable (fun x ↦ ‖𝓕⁻ (σ j) (x - h) - 𝓕⁻ (σ j) x‖) (volume.restrict S) :=
    fun j _ ↦ (((𝓕⁻ (σ j)).integrable.comp_sub_right h).sub (𝓕⁻ (σ j)).integrable).norm.restrict
  have hK := (𝓕⁻ (∑ j ∈ s, σ j)).integrable (μ := volume)
  calc ∫ x in S, ‖𝓕⁻ (∑ j ∈ s, σ j) (x - h) - 𝓕⁻ (∑ j ∈ s, σ j) x‖
      ≤ ∫ x in S, ∑ j ∈ s, ‖𝓕⁻ (σ j) (x - h) - 𝓕⁻ (σ j) x‖ := by
        refine setIntegral_mono ((hK.comp_sub_right h).sub hK).norm.integrableOn
          (integrable_finsetSum _ hint) fun x ↦ ?_
        simp only [fourierInv_sum, sum_apply, ← Finset.sum_sub_distrib]
        exact norm_sum_le _ _
    _ = ∑ j ∈ s, ∫ x in S, ‖𝓕⁻ (σ j) (x - h) - 𝓕⁻ (σ j) x‖ := integral_finsetSum _ hint
    _ ≤ ∑ j ∈ s, D * A * min (2 ^ j * ‖h‖) ((2 ^ j * ‖h‖) ^ (-δ)) := Finset.sum_le_sum hterm
    _ = D * A * ∑ j ∈ s, min (2 ^ j * ‖h‖) ((2 ^ j * ‖h‖) ^ (-δ)) := by rw [Finset.mul_sum]
    _ ≤ D * A * (2 + (1 - (2 : ℝ) ^ (-δ))⁻¹) := by
        gcongr
        exact (TauCeti.sum_min_zpow_mul_rpow_neg_le one_lt_two hδ ‖h‖ s).trans_eq (by norm_num)
    _ = D * (2 + (1 - (2 : ℝ) ^ (-δ))⁻¹) * A := by ring

end Hilbert

section FourierTruncation

open FourierTransform MeasureTheory Module LineDeriv

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- **Fourier transforms of truncations of flat functions.** Let `φ` be a bump function supported in
the closed unit ball. For every `m` there are `N` and `C` such that, if `h` is flat to order `N` at
the origin, its truncation `φ (ε⁻¹ ·) h` to the ball of radius `ε ≤ 1` has a Fourier transform of
`L¹` norm at most `C ε ^ m` times a seminorm of `h`. -/
theorem exists_norm_toLp_fourier_smulLeftCLM_lowPassSchwartz_le (φ : ContDiffBump (0 : E))
    (hφ : φ.rOut ≤ 1) (m : ℕ) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : 𝓢(E, G), (∀ i ≤ N, iteratedFDeriv ℝ i h 0 = 0) →
      ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        ‖(𝓕 (smulLeftCLM G (φ.lowPassSchwartz hε.ne') h)).toLp 1 volume‖ ≤
          C * SchwartzMap.seminorm ℝ 0 (N + 1) h * ε ^ m := by
  set N := finrank ℝ E + m + 1
  set b := stdOrthonormalBasis ℝ E
  obtain ⟨C₁, hC₁, hker⟩ := exists_integral_norm_fourierInv_le_of_support_subset
    (H := G) b (N := N) (by omega)
  have hsupp : tsupport φ ⊆ closedBall 0 1 :=
    φ.tsupport_eq.subset.trans (closedBall_subset_closedBall hφ)
  obtain ⟨C₂, hC₂, hcut⟩ := TauCeti.exists_norm_iteratedFDeriv_smul_le_mul (F := G) (r := N)
    φ.contDiff hsupp
  refine ⟨N, C₁ * C₂, by positivity, fun h hh ε hε hε1 ↦ ?_⟩
  set M := SchwartzMap.seminorm ℝ 0 (N + 1) h
  have hM : 0 ≤ M := apply_nonneg _ _
  set σ := smulLeftCLM G (φ.lowPassSchwartz hε.ne') h
  have hσ : ⇑σ = fun ξ ↦ φ (ε⁻¹ • (ξ - 0)) • h ξ := by
    ext ξ
    simp [σ, smulLeftCLM_apply_apply
      (φ.lowPassSchwartz hε.ne').hasTemperateGrowth]
  have hσs : Function.support σ ⊆ closedBall 0 ε := by
    rw [hσ]
    refine (Function.support_smul_subset_left (fun ξ ↦ φ (ε⁻¹ • (ξ - 0))) h).trans
      ((subset_tsupport _).trans ?_)
    simpa only [mul_one] using TauCeti.tsupport_comp_inv_smul_sub_subset_closedBall hsupp hε 0
  -- The rescaled derivatives of the truncation are `O(ε ^ (N + 1))`.
  have hder (i : ℕ) (hi : i ≤ N) (ξ : E) :
      ‖iteratedFDeriv ℝ i σ ξ‖ ≤ C₂ * M * ε ^ (N + 1) / ε ^ i := by
    rw [hσ, mul_div_assoc, div_eq_mul_inv, ← pow_sub₀ _ hε.ne' (by omega)]
    exact hcut (h.smooth _) hh (fun z _ ↦ h.norm_iteratedFDeriv_le_seminorm ℝ (N + 1) z) ε hε hε1
      i hi ξ
  have hint : ∫ x, ‖𝓕 σ x‖ = ∫ x, ‖𝓕⁻ σ x‖ := by
    simp_rw [fourierInv_apply_eq_fourier_neg]
    exact (integral_neg_eq_self (fun x ↦ ‖𝓕 σ x‖) volume).symm
  rw [norm_toLp_one, hint]
  calc ∫ x, ‖𝓕⁻ σ x‖ ≤ C₁ * (C₂ * M * ε ^ (N + 1)) := by
        refine hker σ hε hσs (fun ξ ↦ by simpa using hder 0 (Nat.zero_le _) ξ) fun j ξ ↦ ?_
        rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp,
          iteratedLineDerivOp_eq_iteratedFDeriv]
        refine ((iteratedFDeriv ℝ N σ ξ).le_opNorm _).trans ?_
        simpa using hder N le_rfl ξ
    _ ≤ C₁ * (C₂ * M * ε ^ m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hε.le hε1 (by omega)) (mul_nonneg hC₂ hM)) hC₁
    _ = C₁ * C₂ * M * ε ^ m := by ring

end FourierTruncation

/-- **Shrinking the support of a symbol up to a kernel of small `L¹` norm.** Let `M` be a natural
number, let `σ` be a Schwartz function supported in the closed ball of radius `R`, and let
`0 < t ≤ 1 / 2`. There is a decomposition `σ = g + h` in which `h` is supported in the ball of
radius `R / (1 + t)` and the kernel `𝓕⁻ g` has `L¹` norm at most `C t ^ M` times the maximum of
finitely many Schwartz seminorms of `σ`, with `C` and the seminorms independent of `σ`, `R` and
`t`. -/
theorem exists_eq_add_integral_norm_fourierInv_le_of_support_subset
    [NormedAddCommGroup H] [NormedSpace ℂ H] (M : ℕ) :
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ (σ : 𝓢(V, H)) {R : ℝ},
      support σ ⊆ closedBall 0 R → ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ g h : 𝓢(V, H), σ = g + h ∧
        ∫ x, ‖𝓕⁻ (g : V → H) x‖ ≤ C * s.sup (schwartzSeminormFamily ℝ V H) σ * t ^ M ∧
        support h ⊆ closedBall 0 (R / (1 + t)) := by
  -- The `L¹` norm of the kernel is a continuous seminorm on Schwartz space.
  let T : 𝓢(V, H) →L[ℝ] Lp H 1 (volume : Measure V) :=
    (toLpCLM ℝ H 1 volume).comp (fourierInvCLM ℝ 𝓢(V, H))
  let q : Seminorm ℝ 𝓢(V, H) := (normSeminorm ℝ (Lp H 1 (volume : Measure V))).comp T.toLinearMap
  have hqT (g : 𝓢(V, H)) : q g = ‖T g‖ := by
    simp only [q, Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe]
  have hq : Continuous q := by simpa only [← hqT] using T.continuous.norm
  have hqv (g : 𝓢(V, H)) : q g = ∫ x, ‖𝓕⁻ (g : V → H) x‖ := by
    rw [hqT, ContinuousLinearMap.comp_apply, fourierInvCLM_apply, toLpCLM_apply, norm_toLp_one,
      fourierInv_coe]
  obtain ⟨s, K, -, hK⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ V H) q hq
  obtain ⟨C, s', hC, h⟩ := exists_eq_add_seminorm_le_of_support_subset (E := V) (F := H) M
  refine ⟨K * ∑ i ∈ s, C i.1 i.2, s.biUnion fun i ↦ s' i.1 i.2,
    mul_nonneg K.coe_nonneg (Finset.sum_nonneg fun i _ ↦ hC _ _), fun σ R hσ t ht ht' ↦ ?_⟩
  obtain ⟨g, h, hgh, hg, hh⟩ := h σ hσ t ht ht'
  refine ⟨g, h, hgh, ?_, hh⟩
  rw [← hqv, mul_assoc, mul_assoc]
  refine (hK g).trans ?_
  rw [_root_.smul_apply, NNReal.smul_def, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le
    (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hC _ _) (by positivity)) fun i hi ↦ ?_) K.coe_nonneg
  rw [← mul_assoc]
  refine (hg i.1 i.2).trans ?_
  gcongr
  · exact Finset.sum_nonneg fun i _ ↦ hC _ _
  · exact Finset.single_le_sum (f := fun i ↦ C i.1 i.2) (fun i _ ↦ hC _ _) hi
  · exact Finset.sup_mono (f := schwartzSeminormFamily ℝ V H)
      (Finset.subset_biUnion_of_mem (fun i : ℕ × ℕ ↦ s' i.1 i.2) hi) σ

end SchwartzMap
