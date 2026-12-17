/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.ExponentialMoment
public import TauCeti.Probability.Determinantal.Kernel.Fredholm
import Mathlib.Data.ENat.BigOperators
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Generating functions of counts of determinantal point processes

Let `N` be a determinantal point process with an almost everywhere positive semidefinite kernel
`K` with respect to `μ`, and let `B 0, …, B (m - 1)` be pairwise disjoint bounded windows on which
the diagonal of `K` has finite integral. The joint probability generating function of the counts
`N(B j)` is a Fredholm determinant: for every `z`,

`𝔼 ∏ⱼ z j ^ N(B j) = det(I + K M_g)`,

where `W = ⋃ⱼ B j`, `g = ∑ⱼ (z j - 1) 1_{B j}`, and `det(I + K M_g)` is Fredholm's series
(`TauCeti.fredholmDet`) of the kernel `-K(x, y) g(y)` with respect to `μ` restricted to `W`; it
keeps the blocks of `K` between different windows. With one window this is
`𝔼 z ^ N(W) = det(I - (1 - z) K)`, and at `z = 0` the void probability: the probability that `W`
holds no point is Fredholm's series `det(I - K)` of `K` with respect to `μ` restricted to `W`.
Since a law on `ℕᵐ` is determined by its generating function, the kernel determines the joint law
of the counts.

Fredholm's series is computed from the values of the kernel on the diagonals, which may be null
sets, so these identities concern the kernel and not only its integral operator on `L²(W)`. For
instance, the Poisson process of a nonatomic intensity `μ` has the kernel `1_{x = y}`, whose
integral operator is zero, while its void probability `e^{-μ(W)}` is Fredholm's series of
`1_{x = y}`. For suitable kernels, such as continuous positive semidefinite ones, the series is
the determinant of the integral operator on `L²(W)`.

The proof expands `∏ⱼ (1 + w j) ^ a j`, with `w j = z j - 1` and counts `a j`, in the factorial
count moments `∏ⱼ (a j)^{(nⱼ)}` of the assignments `c` of `k` indices to the windows, `nⱼ` being
the number of indices assigned to `B j`: realizing the counts by labels, the sum over the
assignments is a sum over injective tuples of labels, and these group into `k!` copies of each
`k`-element set of labels (`TauCeti.sum_prod_mul_prod_descFactorial_eq_sum_embedding`,
`TauCeti.sum_embedding_prod_eq_factorial_mul_sum_powersetCard`). The absolute series is at most
`(1 + M) ^ N(W)` with `M = ∑ⱼ ‖w j‖`, by Vandermonde's identity for falling factorials, which has
finite expectation by the exponential moment bound; so the expansion may be integrated term by
term, and the factorial count moments integrate to the integrals of the kernel determinants over
the products of the windows (`TauCeti.IsDeterminantal.integral_prod_descFactorial_count`).
Expanding `∏ₚ g (x p)` over the assignments turns the resulting series
into the Fredholm series of `-K(x, y) g(y)`.

## Main results

* `TauCeti.IsDeterminantal.integral_prod_pow_count_eq_tsum`: the joint generating function as a
  series of factorial count moments.
* `TauCeti.IsDeterminantal.integral_prod_pow_count_eq_fredholmDet`: the joint generating function
  is Fredholm's series `det(I + K M_g)` with respect to `μ` restricted to `W`.
* `TauCeti.IsDeterminantal.integral_pow_count_eq_fredholmDet`: `𝔼 z ^ N(W) = det(I - (1 - z) K)`,
  as Fredholm's series with respect to `μ` restricted to `W`.
* `TauCeti.IsDeterminantal.measureReal_count_eq_zero_eq_fredholmDet`:
  `P(N(W) = 0) = det(I - K)`, as Fredholm's series with respect to `μ` restricted to `W`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.2.1.
* A. Soshnikov, *Determinantal random point fields*, Russian Math. Surveys 55 (2000), Theorem 2
  and (1.28).
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal ComplexOrder Finset

namespace TauCeti

variable {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S} {W : Set S}

namespace IsDeterminantal

/-- The kernel determinants of a determinantal point process are almost everywhere real. -/
private theorem ae_ofReal_re_det_eq (h : IsDeterminantal P N K μ) (k : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin k ↦ μ),
      ((RCLike.re ((Matrix.of K).submatrix x x).det : ℝ) : 𝕜) = ((Matrix.of K).submatrix x x).det :=
  (h.ae_det_nonneg k).mono fun x hx ↦
    RCLike.ext (by simp) (by simp [(RCLike.nonneg_iff.1 hx).2])

/-- The integral of a kernel determinant over a box `s 0 × ⋯ × s (k - 1)` is real: the kernel
determinants of a determinantal point process are almost everywhere nonnegative. -/
private theorem setIntegral_det_eq_ofReal (h : IsDeterminantal P N K μ) {k : ℕ}
    (s : Fin k → Set S) :
    ∫ x in univ.pi s, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ) =
      ((∫ x in univ.pi s, RCLike.re ((Matrix.of K).submatrix x x).det
        ∂(Measure.pi fun _ ↦ μ) : ℝ) : 𝕜) := by
  rw [← integral_ofReal]
  exact integral_congr_ae ((ae_restrict_of_ae (h.ae_ofReal_re_det_eq k)).mono fun _ hx ↦ hx.symm)

/-- For an almost everywhere positive semidefinite kernel, the kernel determinant is integrable
over every box `s 0 × ⋯ × s (k - 1)` on whose sides the diagonal has finite integral, by
Hadamard's inequality. -/
private theorem integrableOn_det [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) {k : ℕ} (s : Fin k → Set S)
    (hfin : ∀ i, ∫⁻ x in s i, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) :
    IntegrableOn (fun x : Fin k → S ↦ ((Matrix.of K).submatrix x x).det) (univ.pi s)
      (Measure.pi fun _ ↦ μ) := by
  refine ⟨(measurable_det_submatrix h.measurable_kernel).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ x in univ.pi s, ‖((Matrix.of K).submatrix x x).det‖ₑ ∂(Measure.pi fun _ ↦ μ)
      = ∫⁻ x in univ.pi s, ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det)
          ∂(Measure.pi fun _ ↦ μ) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (h.ae_det_nonneg k),
          ae_restrict_of_ae (h.ae_ofReal_re_det_eq k)] with x hx hD
        conv_lhs => rw [← hD, ← ofReal_norm, RCLike.norm_ofReal,
          abs_of_nonneg (RCLike.nonneg_iff.1 hx).1]
    _ ≤ ∏ i, ∫⁻ x in s i, ENNReal.ofReal (RCLike.re (K x x)) ∂μ :=
        hK.setLIntegral_ofReal_re_det_le_prod h.measurable_kernel s
    _ < ⊤ := ENNReal.prod_lt_top fun i _ ↦ (hfin i).lt_top

private theorem measurable_prod_descFactorial_count (h : IsDeterminantal P N K μ) {m k : ℕ}
    {B : Fin m → Set S} (hB : ∀ j, MeasurableSet (B j)) (c : Fin k → Fin m) :
    Measurable fun ω ↦ ∏ j, ((N ω).count (B j)).toNat.descFactorial #{p | c p = j} :=
  Finset.measurable_prod _ fun j _ ↦ (PointMeasure.measurable_comp_toNat_count (hB j)
    fun a ↦ a.descFactorial #{p | c p = j}).comp h.measurable

/-- For an almost everywhere positive semidefinite kernel, the factorial count moments of
disjoint windows on which the diagonal has finite integral are finite. -/
private theorem integrable_prod_descFactorial_count [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) {m k : ℕ} {B : Fin m → Set S} (hB : ∀ j, MeasurableSet (B j))
    (hBc : ∀ j, IsCompact (closure (B j))) (hd : Pairwise (Disjoint on B))
    (hfin : ∀ j, ∫⁻ x in B j, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) (c : Fin k → Fin m) :
    Integrable
      (fun ω ↦ ((∏ j, ((N ω).count (B j)).toNat.descFactorial #{p | c p = j} : ℕ) : 𝕜)) P := by
  refine ⟨((Measurable.of_discrete (f := (Nat.cast : ℕ → 𝕜))).comp
    (h.measurable_prod_descFactorial_count hB c)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hnorm (ω : Ω) :
      ‖((∏ j, ((N ω).count (B j)).toNat.descFactorial #{p | c p = j} : ℕ) : 𝕜)‖ₑ =
        (N ω).factorialCountMoment B c := by
    rw [← ofReal_norm, RCLike.norm_natCast, ENNReal.ofReal_natCast,
      PointMeasure.factorialCountMoment_def, Nat.cast_prod]
  simp_rw [hnorm]
  exact (h.lintegral_factorialCountMoment_le_prod hK B c hB hBc hd).trans_lt
    (ENNReal.prod_lt_top fun i _ ↦ (hfin _).lt_top)

end IsDeterminantal

/-- The terms of the expansion of `∏ⱼ (1 + w j) ^ a j` in factorial count moments are bounded by
those of `(1 + M) ^ (∑ⱼ a j)`, where `M = ∑ⱼ ‖w j‖`. -/
private theorem enorm_inv_factorial_mul_sum_le {m : ℕ} (a : Fin m → ℕ) (w : Fin m → 𝕜) (k : ℕ) :
    ‖(k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m,
        (∏ p, w (c p)) * ((∏ j, (a j).descFactorial #{p | c p = j} : ℕ) : 𝕜)‖ₑ ≤
      ((∑ j, a j).descFactorial k : ℝ≥0∞) * (((∑ j, ‖w j‖₊ : ℝ≥0) : ℝ≥0∞) ^ k / k.factorial) := by
  set M : ℝ≥0 := ∑ j, ‖w j‖₊ with hM
  have hwM (j : Fin m) : ‖w j‖ ≤ M := by
    simpa [hM] using Finset.single_le_sum (f := fun j ↦ ‖w j‖) (fun j _ ↦ norm_nonneg _)
      (Finset.mem_univ j)
  have hreal : ‖(k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m,
      (∏ p, w (c p)) * ((∏ j, (a j).descFactorial #{p | c p = j} : ℕ) : 𝕜)‖ ≤
      (k.factorial : ℝ)⁻¹ * ((M : ℝ) ^ k * (∑ j, a j).descFactorial k) := by
    rw [norm_mul, norm_inv, RCLike.norm_natCast, ← sum_prod_descFactorial_eq_descFactorial_sum,
      Nat.cast_sum, Finset.mul_sum]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [norm_mul, norm_prod, RCLike.norm_natCast]
    gcongr
    calc ∏ p, ‖w (c p)‖ ≤ ∏ _p : Fin k, (M : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦ hwM _
      _ = M ^ k := by simp
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_inv_of_pos,
    ENNReal.ofReal_pow, ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal, div_eq_mul_inv]
  ring

omit [TopologicalSpace S] [MeasurableSpace S] in
/-- The kernel determinant of `-K(x, y) g(y)` with `g = ∑ⱼ w j 1_{B j}` expands over the
assignments `c` of the points to the windows. -/
private theorem det_submatrix_neg_mul_sum_indicator {m k : ℕ} (K : S → S → 𝕜) (B : Fin m → Set S)
    (w : Fin m → 𝕜) (x : Fin k → S) :
    ((Matrix.of fun x y ↦ -(K x y * ∑ j, (B j).indicator (fun _ ↦ w j) y)).submatrix x x).det =
      (-1) ^ k * ∑ c : Fin k → Fin m, (∏ p, w (c p)) *
        (univ.pi fun p ↦ B (c p)).indicator (fun x ↦ ((Matrix.of K).submatrix x x).det) x := by
  classical
  have hM : (Matrix.of fun x y ↦ -(K x y * ∑ j, (B j).indicator (fun _ ↦ w j) y)).submatrix
      x x = Matrix.of fun a b ↦ (-∑ j, (B j).indicator (fun _ ↦ w j) (x b)) *
        (Matrix.of K).submatrix x x a b := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    ring
  rw [hM, Matrix.det_mul_row, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, mul_assoc,
    Fintype.prod_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hx : x ∈ univ.pi fun p ↦ B (c p)
  · rw [indicator_of_mem hx]
    congr 1
    exact Finset.prod_congr rfl fun p _ ↦ indicator_of_mem (hx p (mem_univ p)) _
  · rw [indicator_of_notMem hx, mul_zero]
    obtain ⟨p, hp⟩ : ∃ p, x p ∉ B (c p) := by simpa [Set.mem_pi] using hx
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (indicator_of_notMem hp _), zero_mul]

namespace IsDeterminantal

/-- Absolute convergence of the expansion of `∏ⱼ (1 + w j) ^ N(B j)` in factorial count moments:
its absolute series is at most `(1 + M) ^ N(⋃ⱼ B j)`, of finite expectation. -/
private theorem tsum_lintegral_enorm_ne_top [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) {m : ℕ} {B : Fin m → Set S} (hB : ∀ j, MeasurableSet (B j))
    (hBc : ∀ j, IsCompact (closure (B j))) (hd : Pairwise (Disjoint on B))
    (hfin : ∀ j, ∫⁻ x in B j, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) (w : Fin m → 𝕜) :
    ∑' k, ∫⁻ ω, ‖(k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m, (∏ p, w (c p)) *
      ((∏ j, ((N ω).count (B j)).toNat.descFactorial #{p | c p = j} : ℕ) : 𝕜)‖ₑ ∂P ≠ ∞ := by
  have hWm : MeasurableSet (⋃ j, B j) := MeasurableSet.iUnion hB
  have hWc : IsCompact (closure (⋃ j, B j)) := by
    rw [closure_iUnion_of_finite]
    exact isCompact_iUnion hBc
  have hWfin : ∫⁻ x in ⋃ j, B j, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [tsum_fintype]; exact ENNReal.sum_ne_top.2 fun j _ ↦ hfin j)
      (lintegral_iUnion_le _ _)
  have hcount (ω : Ω) :
      ((N ω).count (⋃ j, B j)).toNat = ∑ j, ((N ω).count (B j)).toNat := by
    rw [PointMeasure.count_iUnion _ hd hB, tsum_fintype,
      ENat.toNat_sum fun j _ ↦ ((N ω).count_lt_top (hBc j)).ne]
  have hmeas (k : ℕ) :
      Measurable fun ω ↦ (((N ω).count (⋃ j, B j)).toNat.descFactorial k : ℝ≥0∞) :=
    (PointMeasure.measurable_comp_toNat_count hWm fun a ↦ (a.descFactorial k : ℝ≥0∞)).comp
      h.measurable
  have hle (k : ℕ) : ∫⁻ ω, ‖(k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m, (∏ p, w (c p)) *
      ((∏ j, ((N ω).count (B j)).toNat.descFactorial #{p | c p = j} : ℕ) : 𝕜)‖ₑ ∂P ≤
      ∫⁻ ω, (((N ω).count (⋃ j, B j)).toNat.descFactorial k : ℝ≥0∞) *
        (((∑ j, ‖w j‖₊ : ℝ≥0) : ℝ≥0∞) ^ k / k.factorial) ∂P :=
    lintegral_mono fun ω ↦ by
      rw [hcount ω]
      exact enorm_inv_factorial_mul_sum_le _ w k
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [← lintegral_tsum fun k ↦ ((hmeas k).mul_const _).aemeasurable]
  simp_rw [← ENNReal.one_add_pow_eq_tsum_descFactorial]
  exact ((h.lintegral_one_add_pow_count_le hK hWm hWc hWfin _).trans_lt
    ENNReal.ofReal_lt_top).ne

/-- **The joint generating function of the counts of disjoint windows**, in factorial-moment
form. For an almost everywhere positive semidefinite kernel, pairwise disjoint bounded windows
`B j` on which the diagonal of `K` has finite integral, and every `z : Fin m → 𝕜`,
`𝔼 ∏ⱼ z j ^ N(B j) = ∑ₖ (1 / k!) ∑_{c : Fin k → Fin m} (∏ₚ (z (c p) - 1)) ∫ det [K (xᵢ, xⱼ)] dμᵏ`,
the integral being over `B (c 0) × ⋯ × B (c (k - 1))`. -/
theorem integral_prod_pow_count_eq_tsum [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) {m : ℕ} {B : Fin m → Set S} (hB : ∀ j, MeasurableSet (B j))
    (hBc : ∀ j, IsCompact (closure (B j))) (hd : Pairwise (Disjoint on B))
    (hfin : ∀ j, ∫⁻ x in B j, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) (z : Fin m → 𝕜) :
    ∫ ω, ∏ j, z j ^ ((N ω).count (B j)).toNat ∂P =
      ∑' k, (k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m, (∏ p, (z (c p) - 1)) *
        ((∫ x in univ.pi fun p ↦ B (c p), RCLike.re ((Matrix.of K).submatrix x x).det
          ∂(Measure.pi fun _ ↦ μ) : ℝ) : 𝕜) := by
  -- The terms of the expansion of `∏ⱼ z j ^ N(B j)` in factorial count moments.
  set f : ℕ → Ω → 𝕜 := fun k ω ↦ (k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m,
    (∏ p, (z (c p) - 1)) *
      ((∏ j, ((N ω).count (B j)).toNat.descFactorial #{p | c p = j} : ℕ) : 𝕜) with hf
  have hfm (k : ℕ) : Measurable (f k) :=
    (Finset.measurable_sum _ fun c _ ↦ (((Measurable.of_discrete (f := (Nat.cast : ℕ → 𝕜))).comp
      (h.measurable_prod_descFactorial_count hB c)).const_mul _)).const_mul _
  have hpt (ω : Ω) : ∏ j, z j ^ ((N ω).count (B j)).toNat = ∑' k, f k ω := by
    rw [tsum_eq_sum (s := Finset.range (∑ j, ((N ω).count (B j)).toNat + 1)) fun k hk ↦ ?_]
    · have := sum_range_inv_factorial_mul_sum_prod_mul_prod_descFactorial
        (fun j ↦ ((N ω).count (B j)).toNat) fun j ↦ z j - 1
      simp only [add_sub_cancel] at this
      rw [← this]
      simp [hf, Nat.cast_prod]
    · -- Beyond `∑ⱼ N(B j)`, every product of falling factorials vanishes, by Vandermonde.
      have h0 (c : Fin k → Fin m) :
          ∏ j, ((N ω).count (B j)).toNat.descFactorial #{p | c p = j} = 0 :=
        Finset.sum_eq_zero_iff.1 ((sum_prod_descFactorial_eq_descFactorial_sum _ k).trans
          (Nat.descFactorial_eq_zero_iff_lt.2 (by simpa [Nat.lt_succ_iff] using hk))) c
          (Finset.mem_univ _)
      simp only [hf, h0, Nat.cast_zero, mul_zero, Finset.sum_const_zero]
  have hterm (k : ℕ) : ∫ ω, f k ω ∂P = (k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m,
      (∏ p, (z (c p) - 1)) * ((∫ x in univ.pi fun p ↦ B (c p),
        RCLike.re ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ) : ℝ) : 𝕜) := by
    simp only [hf]
    rw [integral_const_mul, integral_finsetSum _ fun c _ ↦
      (h.integrable_prod_descFactorial_count hK hB hBc hd hfin c).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_const_mul, ← h.integral_prod_descFactorial_count hB hBc hd c,
      ← integral_ofReal]
    simp only [RCLike.ofReal_natCast]
  have habs : ∑' k, ∫⁻ ω, ‖f k ω‖ₑ ∂P ≠ ∞ :=
    h.tsum_lintegral_enorm_ne_top hK hB hBc hd hfin fun j ↦ z j - 1
  rw [show (fun ω ↦ ∏ j, z j ^ ((N ω).count (B j)).toNat) = fun ω ↦ ∑' k, f k ω from
      funext hpt, integral_tsum (fun k ↦ (hfm k).aestronglyMeasurable) habs]
  exact tsum_congr hterm

/-- **The joint generating function of the counts of disjoint windows is a Fredholm
determinant.** For an almost everywhere positive semidefinite kernel, pairwise disjoint bounded
windows `B j` on which the diagonal of `K` has finite integral, and every `z : Fin m → 𝕜`,
`𝔼 ∏ⱼ z j ^ N(B j) = det(I + K M_g)`: Fredholm's series of the kernel `-K(x, y) g(y)` with
respect to `μ` restricted to `W = ⋃ⱼ B j`, where `g = ∑ⱼ (z j - 1) 1_{B j}`. The series keeps the
blocks of `K` between different windows. -/
theorem integral_prod_pow_count_eq_fredholmDet [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) {m : ℕ} {B : Fin m → Set S} (hB : ∀ j, MeasurableSet (B j))
    (hBc : ∀ j, IsCompact (closure (B j))) (hd : Pairwise (Disjoint on B))
    (hfin : ∀ j, ∫⁻ x in B j, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) (z : Fin m → 𝕜) :
    ∫ ω, ∏ j, z j ^ ((N ω).count (B j)).toNat ∂P =
      fredholmDet (fun x y ↦ -(K x y * ∑ j, (B j).indicator (fun _ ↦ z j - 1) y))
        (μ.restrict (⋃ j, B j)) := by
  rw [h.integral_prod_pow_count_eq_tsum hK hB hBc hd hfin z, fredholmDet_def]
  refine tsum_congr fun k ↦ ?_
  -- Each box lies in `Wᵏ`, so integrating its indicator over `Wᵏ` integrates over the box.
  have hpiW : (Measure.pi fun _ : Fin k ↦ μ.restrict (⋃ j, B j)) =
      (Measure.pi fun _ ↦ μ).restrict (univ.pi fun _ ↦ ⋃ j, B j) :=
    (Measure.restrict_pi_pi _ _).symm
  have hbox (c : Fin k → Fin m) : MeasurableSet (univ.pi fun p ↦ B (c p)) :=
    MeasurableSet.univ_pi fun p ↦ hB (c p)
  have hint (c : Fin k → Fin m) : Integrable ((univ.pi fun p ↦ B (c p)).indicator
      fun x ↦ ((Matrix.of K).submatrix x x).det)
        ((Measure.pi fun _ ↦ μ).restrict (univ.pi fun _ : Fin k ↦ ⋃ j, B j)) :=
    ((h.integrableOn_det hK _ fun p ↦ hfin (c p)).integrable_indicator (hbox c)).restrict
  have hval (c : Fin k → Fin m) : ∫ x, (univ.pi fun p ↦ B (c p)).indicator
      (fun x ↦ ((Matrix.of K).submatrix x x).det) x
        ∂(Measure.pi fun _ ↦ μ).restrict (univ.pi fun _ : Fin k ↦ ⋃ j, B j) =
      ((∫ x in univ.pi fun p ↦ B (c p), RCLike.re ((Matrix.of K).submatrix x x).det
        ∂(Measure.pi fun _ ↦ μ) : ℝ) : 𝕜) := by
    rw [integral_indicator (hbox c), Measure.restrict_restrict (hbox c),
      inter_eq_left.2 (pi_mono fun p _ ↦ subset_iUnion B (c p)), h.setIntegral_det_eq_ofReal]
  simp_rw [det_submatrix_neg_mul_sum_indicator K B (fun j ↦ z j - 1), hpiW]
  rw [integral_const_mul, integral_finsetSum _ fun c _ ↦ (hint c).const_mul _]
  simp_rw [integral_const_mul, hval]
  rw [← mul_assoc, div_mul_eq_mul_div, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_div]

/-- **The generating function of a count is a Fredholm determinant.** For an almost everywhere
positive semidefinite kernel whose diagonal has finite integral over a bounded window `W`, and
every `z`, `𝔼 z ^ N(W) = det(I - (1 - z) K)`: Fredholm's series of the kernel `(1 - z) K` with
respect to `μ` restricted to `W`. -/
theorem integral_pow_count_eq_fredholmDet [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W))
    (hfin : ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) (z : 𝕜) :
    ∫ ω, z ^ ((N ω).count W).toNat ∂P =
      fredholmDet (fun x y ↦ (1 - z) * K x y) (μ.restrict W) := by
  have := h.integral_prod_pow_count_eq_fredholmDet hK (B := fun _ : Fin 1 ↦ W) (fun _ ↦ hW)
    (fun _ ↦ hWc) (Subsingleton.pairwise) (fun _ ↦ hfin) fun _ ↦ z
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, iUnion_const] at this
  rw [this]
  refine fredholmDet_congr (ae_restrict_mem hW) fun x _ y hy ↦ ?_
  rw [indicator_of_mem hy]
  ring

/-- **The void probability is a Fredholm determinant.** For an almost everywhere positive
semidefinite kernel whose diagonal has finite integral over a bounded window `W`, the probability
that `W` holds no point is `det(I - K)`: Fredholm's series of `K` with respect to `μ` restricted
to `W`. -/
theorem measureReal_count_eq_zero_eq_fredholmDet [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W))
    (hfin : ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) :
    (P.real {ω | (N ω).count W = 0} : 𝕜) = fredholmDet K (μ.restrict W) := by
  have hmeas : MeasurableSet {ω | (N ω).count W = 0} :=
    measurableSet_eq_fun ((PointMeasure.measurable_count hW).comp h.measurable) measurable_const
  have hzero (ω : Ω) : (0 : 𝕜) ^ ((N ω).count W).toNat =
      {ω | (N ω).count W = 0}.indicator (fun _ ↦ (1 : 𝕜)) ω := by
    simp [Set.indicator_apply, zero_pow_eq, ENat.toNat_eq_zero, ((N ω).count_lt_top hWc).ne]
  have := h.integral_pow_count_eq_fredholmDet hK hW hWc hfin 0
  simp only [sub_zero, one_mul, hzero, integral_indicator_const _ hmeas] at this
  rw [← this, RCLike.real_smul_eq_coe_mul, mul_one]

end IsDeterminantal

end TauCeti
