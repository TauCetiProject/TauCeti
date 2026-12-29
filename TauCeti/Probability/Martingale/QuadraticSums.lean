/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Order.Monotone.Basic
import TauCeti.Probability.Martingale.SecondMoment

/-!
# Second moments of martingale increment sums

Let `M` be a Banach-valued martingale, `B` a continuous bilinear map into an inner product space,
and `v i` heights known at the start of chronologically disjoint intervals `(s i, t i]`. The terms
`B (v i) (M (t i) - M (s i))` are orthogonal, so the second moment of their sum is the sum of
their second moments
(`MeasureTheory.Martingale.integral_norm_sq_sum_bilin_sub_of_pairwise_disjoint`, and
`MeasureTheory.Martingale.integral_norm_sq_sum_bilin_sub` on a grid). If `M` has values in a
Hilbert space, this second moment is at most `‖B‖²` times the sum of the integrals of
`‖v i‖² (‖M (t i)‖² - ‖M (s i)‖²)`
(`MeasureTheory.Martingale.integral_norm_sq_sum_bilin_sub_le_of_pairwise_disjoint`), and equal to
that sum if `‖B e x‖ = ‖e‖ ‖x‖`
(`MeasureTheory.Martingale.integral_norm_sq_sum_bilin_sub_of_norm_eq_mul_of_pairwise_disjoint`).
Without heights, the expected sum of the squared norms of the increments along a grid is the second
moment of the total increment (`MeasureTheory.Martingale.integral_sum_norm_sub_sq`).

For real martingales, `MeasureTheory.Martingale.integral_sq_sum_mul_sub` and
`MeasureTheory.Martingale.integral_sum_sq_sub` are the statements on a grid with squares and
products. Bounded predictable heights give the transform estimate
`MeasureTheory.Martingale.integral_sq_sum_mul_sub_le`.

`MeasureTheory.Martingale.integral_sq_sum_sq_sub_le` bounds the second moment of quadratic
sums by `10 * C²` times the second moment of the total increment, independently of the grid,
using only a deterministic bound `C` on that increment, not on the initial value. On a finite
measure space, `MeasureTheory.Martingale.integral_sq_sum_sq_sub_le_of_isFiniteMeasure`
bounds it by `10 * C⁴` times the total mass.
This estimate establishes uniform integrability of grid families, without constructing a stochastic
integral. The algebraic second-moment expansion reuses
`TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero`.

If the total increment of a Banach-valued martingale is in `L^{2p}`, with `1 ≤ 2p`, the sum of the
squared norms of the increments along a grid is in `Lᵖ`
(`MeasureTheory.Martingale.memLp_sum_norm_sub_sq`); for real martingales this is
`MeasureTheory.Martingale.memLp_sum_sq_sub`. If the measure is finite and the total increments of a
real martingale along a family of grids have a common bound, then the integrals of the products of
the quadratic sums with functions which tend to zero in `L²` tend to zero
(`MeasureTheory.Martingale.tendsto_integral_mul_sum_sq_sub`), as needed for the remainders of Taylor
expansions.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§17–18.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition,
  Chapter IV, §1.
-/

public section

open MeasureTheory Finset
open scoped ENNReal Topology

namespace MeasureTheory.Martingale

variable {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ι mΩ}

section Bilinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {κ : Type*} {I : Finset κ} {s t : κ → ι} {τ : ℕ → ι} {n : ℕ}

/-- **Discrete martingale isometry for a bilinear pairing.** For a Banach-valued martingale `M`,
heights `v i` known at time `s i`, a continuous bilinear map `B` into an inner product space and
chronologically disjoint intervals `(s i, t i]`, the terms `B (v i) (M (t i) - M (s i))` are
orthogonal if they are square integrable, so the second moment of their sum is the sum of their
second moments. -/
theorem integral_norm_sq_sum_bilin_sub_of_pairwise_disjoint [NormedSpace ℝ F] [CompleteSpace F]
    {M : ι → Ω → F} (hM : Martingale M ℱ P) (B : E →L[ℝ] F →L[ℝ] G) {v : κ → Ω → E}
    (hst : ∀ i ∈ I, s i ≤ t i)
    (hdisj : (I : Set κ).Pairwise fun i j ↦ t i ≤ s j ∨ t j ≤ s i)
    (hv : ∀ i ∈ I, AEStronglyMeasurable[ℱ (s i)] (v i) P)
    (hZ : ∀ i ∈ I, MemLp (fun ω ↦ B (v i ω) (M (t i) ω - M (s i) ω)) 2 P) :
    ∫ ω, ‖∑ i ∈ I, B (v i ω) (M (t i) ω - M (s i) ω)‖ ^ 2 ∂P =
      ∑ i ∈ I, ∫ ω, ‖B (v i ω) (M (t i) ω - M (s i) ω)‖ ^ 2 ∂P := by
  let Z (i : κ) (ω : Ω) := B (v i ω) (M (t i) ω - M (s i) ω)
  have hoff (i j : κ) (hi : i ∈ I) (hj : j ∈ I) (hij : t i ≤ s j) :
      ∫ ω, inner ℝ (Z i ω) (Z j ω) ∂P = 0 := by
    by_cases hσ : SigmaFinite (P.trim (ℱ.le (s j)))
    · -- the height `x ↦ ⟪Z i, B (v j) x⟫` is known at time `s j`
      have hZi : AEStronglyMeasurable[ℱ (s j)] (Z i) P :=
        B.continuous₂.comp_aestronglyMeasurable₂ ((hv i hi).mono (ℱ.mono ((hst i hi).trans hij)))
          (((hM.stronglyMeasurable (t i)).mono (ℱ.mono hij)).sub
            ((hM.stronglyMeasurable (s i)).mono
              (ℱ.mono ((hst i hi).trans hij)))).aestronglyMeasurable
      have hφ : AEStronglyMeasurable[ℱ (s j)] (fun ω ↦ (innerSL ℝ (Z i ω)).comp (B (v j ω))) P :=
        (ContinuousLinearMap.compL ℝ F G ℝ).continuous₂.comp_aestronglyMeasurable₂
          ((innerSL ℝ).continuous.comp_aestronglyMeasurable hZi)
          (B.continuous.comp_aestronglyMeasurable (hv j hj))
      simpa [Z, inner_sub_left] using
        hM.integral_bilin_sub_eq_zero (.id ℝ (F →L[ℝ] ℝ)) (hst j hj) hφ
    · have ht : ¬SigmaFinite (P.trim (ℱ.le (t i))) := fun _ ↦
        hσ (sigmaFiniteTrim_mono (ℱ.le (s j)) (ℱ.mono hij))
      have hs : ¬SigmaFinite (P.trim (ℱ.le (s i))) := fun _ ↦
        ht (sigmaFiniteTrim_mono (ℱ.le (t i)) (ℱ.mono (hst i hi)))
      apply integral_eq_zero_of_ae
      filter_upwards [hM.ae_eq_zero_of_not_sigmaFinite ht, hM.ae_eq_zero_of_not_sigmaFinite hs]
        with ω htω hsω
      simp only [Pi.zero_apply] at htω hsω
      simp [Z, htω, hsω]
  refine TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
    (fun i hi j hj ↦ (hZ i hi).integrable_inner (hZ j hj)) fun i hi j hj hij ↦ ?_
  rcases hdisj hi hj hij with h | h
  · exact hoff i j hi hj h
  · simpa only [real_inner_comm] using hoff j i hj hi h

/-- On a nondecreasing finite grid, the second moment of the sum of the square-integrable terms
`B (v i) (M (τ (i + 1)) - M (τ i))`, with heights `v i` known at time `τ i`, is the sum of their
second moments. -/
theorem integral_norm_sq_sum_bilin_sub [NormedSpace ℝ F] [CompleteSpace F]
    {M : ι → Ω → F} (hM : Martingale M ℱ P) (B : E →L[ℝ] F →L[ℝ] G) {v : ℕ → Ω → E}
    (hτ : MonotoneOn τ (Set.Iic n)) (hv : ∀ i < n, AEStronglyMeasurable[ℱ (τ i)] (v i) P)
    (hZ : ∀ i < n, MemLp (fun ω ↦ B (v i ω) (M (τ (i + 1)) ω - M (τ i) ω)) 2 P) :
    ∫ ω, ‖∑ i ∈ range n, B (v i ω) (M (τ (i + 1)) ω - M (τ i) ω)‖ ^ 2 ∂P =
      ∑ i ∈ range n, ∫ ω, ‖B (v i ω) (M (τ (i + 1)) ω - M (τ i) ω)‖ ^ 2 ∂P := by
  apply hM.integral_norm_sq_sum_bilin_sub_of_pairwise_disjoint B
    (fun i hi ↦ hτ (mem_range.mp hi).le (mem_range.mp hi) (Nat.le_succ i))
    (hv := fun i hi ↦ hv i (mem_range.mp hi)) (hZ := fun i hi ↦ hZ i (mem_range.mp hi))
  simpa only [coe_range] using hτ.pairwise_succ_le_or_succ_le

/-- **Orthogonality of the increments of a Hilbert-valued martingale.** Along a nondecreasing
finite grid, the expected sum of the squared norms of the increments is the second moment of the
total increment. Only this total increment needs to be square integrable. -/
theorem integral_sum_norm_sub_sq [CompleteSpace G] {M : ι → Ω → G} (hM : Martingale M ℱ P)
    (hτ : MonotoneOn τ (Set.Iic n)) (h₂ : MemLp (M (τ n) - M (τ 0)) 2 P) :
    ∫ ω, ∑ i ∈ range n, ‖M (τ (i + 1)) ω - M (τ i) ω‖ ^ 2 ∂P =
      ∫ ω, ‖M (τ n) ω - M (τ 0) ω‖ ^ 2 ∂P := by
  have hΔ (i : ℕ) (hi : i < n) := hM.memLp_sub_of_monotoneOn hτ (by norm_num) h₂ hi
  rw [integral_finsetSum _ fun i hi ↦ by
    simpa only [Pi.sub_apply] using (hΔ i (mem_range.mp hi)).norm.integrable_sq]
  have h := hM.integral_norm_sq_sum_bilin_sub (.lsmul ℝ ℝ) hτ
    (v := fun _ _ ↦ 1) (fun _ _ ↦ aestronglyMeasurable_const)
    (fun i hi ↦ by simpa [Pi.sub_def] using hΔ i hi)
  simp only [ContinuousLinearMap.lsmul_apply, one_smul] at h
  have htel (ω : Ω) : ∑ i ∈ range n, (M (τ (i + 1)) ω - M (τ i) ω) = M (τ n) ω - M (τ 0) ω :=
    sum_range_sub (fun i ↦ M (τ i) ω) n
  simpa only [htel] using h.symm

/-- If the total increment of a Banach-valued martingale along a nondecreasing finite grid is in
`L^q`, where `1 ≤ q` and `q = 2 * p`, then the sum of the squared norms of its increments along the
grid is in `Lᵖ`. No assumption on the initial value is needed. -/
theorem memLp_sum_norm_sub_sq [NormedSpace ℝ F] [CompleteSpace F] {M : ι → Ω → F}
    (hM : Martingale M ℱ P) (hτ : MonotoneOn τ (Set.Iic n)) {p q : ℝ≥0∞}
    [ENNReal.HolderTriple q q p] (hq : 1 ≤ q) (h : MemLp (M (τ n) - M (τ 0)) q P) :
    MemLp (fun ω ↦ ∑ i ∈ range n, ‖M (τ (i + 1)) ω - M (τ i) ω‖ ^ 2) p P := by
  refine memLp_finsetSum _ fun i hi ↦ ?_
  have hΔ := (hM.memLp_sub_of_monotoneOn hτ hq h (mem_range.1 hi)).norm
  simpa only [sq, Pi.mul_def, Pi.sub_apply] using hΔ.mul (r := p) hΔ

variable [InnerProductSpace ℝ F] [CompleteSpace F] {M : ι → Ω → F}

/-- A bounded height `v` known at time `i`, paired with the increment of `M` over `(i, j]`, is
square integrable when `M j` is. -/
private theorem memLp_bilin_sub (hM : Martingale M ℱ P) (B : E →L[ℝ] F →L[ℝ] G) {i j : ι}
    (hij : i ≤ j) (hj : MemLp (M j) 2 P) {v : Ω → E} (hv : AEStronglyMeasurable[ℱ i] v P)
    {C : ℝ} (hC : ∀ᵐ ω ∂P, ‖v ω‖ ≤ C) :
    MemLp (fun ω ↦ B (v ω) (M j ω - M i ω)) 2 P :=
  B.memLp_of_bilin 2 (memLp_top_of_bound (hv.mono (ℱ.le _)) C hC)
    (hj.sub (hM.memLp_of_le hij one_le_two hj))

omit [NormedSpace ℝ E] in
/-- The weighted squared norm of a martingale increment, for a weight `‖v‖ ^ 2` known at the
start of the interval, in terms of the increment of `‖M‖ ^ 2`. -/
private theorem integral_norm_sq_mul_norm_sub_sq (hM : Martingale M ℱ P) {i j : ι} (hij : i ≤ j)
    (hj : MemLp (M j) 2 P) {v : Ω → E} (hv : AEStronglyMeasurable[ℱ i] v P) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, ‖v ω‖ ≤ C) :
    ∫ ω, ‖v ω‖ ^ 2 * ‖M j ω - M i ω‖ ^ 2 ∂P =
      ∫ ω, ‖v ω‖ ^ 2 * (‖M j ω‖ ^ 2 - ‖M i ω‖ ^ 2) ∂P := by
  refine hM.integral_mul_norm_sub_sq hij hj
    ((continuous_norm.pow 2).comp_aestronglyMeasurable hv) (C := C ^ 2) ?_
  filter_upwards [hC] with ω hω
  rw [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) hω 2

/-- **Second moment of an elementary integral against a Hilbert-valued martingale.** Let `M` be a
martingale that is square integrable at the end of finitely many chronologically disjoint
intervals `(s i, t i]`, with bounded heights `v i` known at time `s i`. Then
`E‖∑ B (v i) (M (t i) - M (s i))‖² ≤ ‖B‖² ∑ E[‖v i‖² (‖M (t i)‖² - ‖M (s i)‖²)]`. -/
theorem integral_norm_sq_sum_bilin_sub_le_of_pairwise_disjoint (hM : Martingale M ℱ P)
    (B : E →L[ℝ] F →L[ℝ] G) {v : κ → Ω → E} (hst : ∀ i ∈ I, s i ≤ t i)
    (hdisj : (I : Set κ).Pairwise fun i j ↦ t i ≤ s j ∨ t j ≤ s i)
    (h₂ : ∀ i ∈ I, MemLp (M (t i)) 2 P)
    (hv : ∀ i ∈ I, AEStronglyMeasurable[ℱ (s i)] (v i) P) {C : ℝ}
    (hC : ∀ i ∈ I, ∀ᵐ ω ∂P, ‖v i ω‖ ≤ C) :
    ∫ ω, ‖∑ i ∈ I, B (v i ω) (M (t i) ω - M (s i) ω)‖ ^ 2 ∂P ≤
      ‖B‖ ^ 2 * ∑ i ∈ I, ∫ ω, ‖v i ω‖ ^ 2 * (‖M (t i) ω‖ ^ 2 - ‖M (s i) ω‖ ^ 2) ∂P := by
  have hZ (i : κ) (hi : i ∈ I) :=
    hM.memLp_bilin_sub B (hst i hi) (h₂ i hi) (hv i hi) (hC i hi)
  rw [hM.integral_norm_sq_sum_bilin_sub_of_pairwise_disjoint B hst hdisj hv hZ, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← hM.integral_norm_sq_mul_norm_sub_sq (hst i hi) (h₂ i hi) (hv i hi) (hC i hi),
    ← integral_const_mul]
  have hint : Integrable (fun ω ↦ ‖v i ω‖ ^ 2 * ‖M (t i) ω - M (s i) ω‖ ^ 2) P := by
    simpa only [ContinuousLinearMap.lsmul_apply, norm_smul, norm_norm, mul_pow]
      using (hM.memLp_bilin_sub (ContinuousLinearMap.lsmul ℝ ℝ) (hst i hi) (h₂ i hi)
        (continuous_norm.comp_aestronglyMeasurable (hv i hi))
        (by simpa only [Function.comp_apply, norm_norm] using hC i hi)).norm.integrable_sq
  refine integral_mono (hZ i hi).norm.integrable_sq (hint.const_mul _) fun ω ↦ ?_
  rw [← mul_pow, ← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm₂ _ _) 2

/-- **Isometry of the elementary integral against a Hilbert-valued martingale.** If the pairing
satisfies `‖B e x‖ = ‖e‖ ‖x‖`, as for real integrands, then for a martingale `M` that is square
integrable at the end of finitely many chronologically disjoint intervals `(s i, t i]`, and bounded
heights `v i` known at time `s i`,
`E‖∑ B (v i) (M (t i) - M (s i))‖² = ∑ E[‖v i‖² (‖M (t i)‖² - ‖M (s i)‖²)]`. -/
theorem integral_norm_sq_sum_bilin_sub_of_norm_eq_mul_of_pairwise_disjoint (hM : Martingale M ℱ P)
    {B : E →L[ℝ] F →L[ℝ] G} (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖) {v : κ → Ω → E}
    (hst : ∀ i ∈ I, s i ≤ t i)
    (hdisj : (I : Set κ).Pairwise fun i j ↦ t i ≤ s j ∨ t j ≤ s i)
    (h₂ : ∀ i ∈ I, MemLp (M (t i)) 2 P)
    (hv : ∀ i ∈ I, AEStronglyMeasurable[ℱ (s i)] (v i) P) {C : ℝ}
    (hC : ∀ i ∈ I, ∀ᵐ ω ∂P, ‖v i ω‖ ≤ C) :
    ∫ ω, ‖∑ i ∈ I, B (v i ω) (M (t i) ω - M (s i) ω)‖ ^ 2 ∂P =
      ∑ i ∈ I, ∫ ω, ‖v i ω‖ ^ 2 * (‖M (t i) ω‖ ^ 2 - ‖M (s i) ω‖ ^ 2) ∂P := by
  rw [hM.integral_norm_sq_sum_bilin_sub_of_pairwise_disjoint B hst hdisj hv fun i hi ↦
    hM.memLp_bilin_sub B (hst i hi) (h₂ i hi) (hv i hi) (hC i hi)]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [hB, mul_pow]
  exact hM.integral_norm_sq_mul_norm_sub_sq (hst i hi) (h₂ i hi) (hv i hi) (hC i hi)

end Bilinear

variable {M : ι → Ω → ℝ}

variable {τ : ℕ → ι} {n : ℕ} {a : ℕ → Ω → ℝ}

/-- On a nondecreasing finite grid, the second moment of the sum of square-integrable
predictably weighted martingale increments equals the sum of their second moments.
Heights need not be bounded. -/
theorem integral_sq_sum_mul_sub (hM : Martingale M ℱ P)
    (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ i < n, AEStronglyMeasurable[ℱ (τ i)] (a i) P)
    (hZ : ∀ i < n, MemLp (fun ω ↦ a i ω * (M (τ (i + 1)) ω - M (τ i) ω)) 2 P) :
    ∫ ω, (∑ i ∈ range n, a i ω * (M (τ (i + 1)) ω - M (τ i) ω)) ^ 2 ∂P =
      ∑ i ∈ range n, ∫ ω, (a i ω * (M (τ (i + 1)) ω - M (τ i) ω)) ^ 2 ∂P := by
  simpa only [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, sq_abs] using
    hM.integral_norm_sq_sum_bilin_sub (.mul ℝ ℝ) hτ ha hZ

/-- The expected sum of squared martingale increments equals the second moment of the
total increment. Only this increment needs to be square-integrable; empty grids and
repeated dates are allowed. -/
theorem integral_sum_sq_sub (hM : Martingale M ℱ P)
    (hτ : MonotoneOn τ (Set.Iic n)) (h₂ : MemLp (M (τ n) - M (τ 0)) 2 P) :
    ∫ ω, ∑ i ∈ range n, (M (τ (i + 1)) ω - M (τ i) ω) ^ 2 ∂P =
      ∫ ω, (M (τ n) ω - M (τ 0) ω) ^ 2 ∂P := by
  simpa only [Real.norm_eq_abs, sq_abs] using hM.integral_sum_norm_sub_sq hτ h₂

-- Keep the integrability witness alongside the estimate so the quadratic-sum proof can use
-- both without re-establishing square integrability of the weighted increments.
private theorem integrable_sq_sum_mul_sub_and_le (hM : Martingale M ℱ P)
    (hτ : MonotoneOn τ (Set.Iic n)) (h₂ : MemLp (M (τ n) - M (τ 0)) 2 P)
    (ha : ∀ i < n, AEStronglyMeasurable[ℱ (τ i)] (a i) P) {C : ℝ}
    (hb : ∀ i < n, ∀ᵐ ω ∂P, |a i ω| ≤ C) :
    Integrable (fun ω ↦ (∑ i ∈ range n, a i ω * (M (τ (i + 1)) ω - M (τ i) ω)) ^ 2) P ∧
      (∫ ω, (∑ i ∈ range n, a i ω * (M (τ (i + 1)) ω - M (τ i) ω)) ^ 2 ∂P) ≤
        C ^ 2 * ∫ ω, (M (τ n) ω - M (τ 0) ω) ^ 2 ∂P := by
  let Δ (i : ℕ) (ω : Ω) := M (τ (i + 1)) ω - M (τ i) ω
  have hΔ (i : ℕ) (hi : i < n) : MemLp (Δ i) 2 P :=
    hM.memLp_sub_of_monotoneOn hτ (by norm_num) h₂ hi
  have hZ (i : ℕ) (hi : i < n) : MemLp (fun ω ↦ a i ω * Δ i ω) 2 P :=
    (memLp_top_of_bound ((ha i hi).mono (ℱ.le _)) C
      (by simpa only [Real.norm_eq_abs] using hb i hi)).mul (hΔ i hi)
  refine ⟨(memLp_finsetSum _ fun i hi ↦ hZ i (mem_range.mp hi)).integrable_sq, ?_⟩
  rw [hM.integral_sq_sum_mul_sub hτ ha hZ]
  calc
    _ ≤ ∑ i ∈ range n, C ^ 2 * ∫ ω, Δ i ω ^ 2 ∂P := by
      apply sum_le_sum
      intro i hi
      rw [← integral_const_mul]
      apply integral_mono_ae (hZ i (mem_range.mp hi)).integrable_sq
        ((hΔ i (mem_range.mp hi)).integrable_sq.const_mul _)
      filter_upwards [hb i (mem_range.mp hi)] with ω hω
      rw [mul_pow]
      have hs : a i ω ^ 2 ≤ C ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2
      exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ = _ := by
      rw [← mul_sum, ← integral_finsetSum _ fun i hi ↦ (hΔ i (mem_range.mp hi)).integrable_sq]
      exact congrArg (C ^ 2 * ·) (hM.integral_sum_sq_sub hτ h₂)

/-- Bounded a.e. predictable heights bound the second moment of a martingale transform by
`C²` times the second moment of the total increment. Only this increment needs to be
square-integrable. -/
theorem integral_sq_sum_mul_sub_le (hM : Martingale M ℱ P)
    (hτ : MonotoneOn τ (Set.Iic n)) (h₂ : MemLp (M (τ n) - M (τ 0)) 2 P)
    (ha : ∀ i < n, AEStronglyMeasurable[ℱ (τ i)] (a i) P) {C : ℝ}
    (hb : ∀ i < n, ∀ᵐ ω ∂P, |a i ω| ≤ C) :
    ∫ ω, (∑ i ∈ range n, a i ω * (M (τ (i + 1)) ω - M (τ i) ω)) ^ 2 ∂P ≤
      C ^ 2 * ∫ ω, (M (τ n) ω - M (τ 0) ω) ^ 2 ∂P :=
  (hM.integrable_sq_sum_mul_sub_and_le hτ h₂ ha hb).2

/-- On a finite measure space, bounds `C` on the predictable heights and `B` on the total
martingale increment bound the transform's second moment by `C² * B²` times the total mass. -/
theorem integral_sq_sum_mul_sub_le_of_bound [IsFiniteMeasure P] (hM : Martingale M ℱ P)
    (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ i < n, AEStronglyMeasurable[ℱ (τ i)] (a i) P) {B C : ℝ}
    (hB : ∀ᵐ ω ∂P, |M (τ n) ω - M (τ 0) ω| ≤ B)
    (hC : ∀ i < n, ∀ᵐ ω ∂P, |a i ω| ≤ C) :
    ∫ ω, (∑ i ∈ range n, a i ω * (M (τ (i + 1)) ω - M (τ i) ω)) ^ 2 ∂P ≤
      C ^ 2 * (B ^ 2 * P.real Set.univ) := by
  have h₂ : MemLp (M (τ n) - M (τ 0)) 2 P := MemLp.of_bound
    ((hM.integrable _).sub (hM.integrable _)).aestronglyMeasurable B
    (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using hB)
  apply (hM.integral_sq_sum_mul_sub_le hτ h₂ ha hC).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
  simpa only [Real.norm_eq_abs, sq_abs] using TauCeti.integral_norm_sq_le_of_ae_bound
    (f := fun ω ↦ M (τ n) ω - M (τ 0) ω)
    (by simpa only [Real.norm_eq_abs] using hB)

/-- If a martingale's total grid increment is bounded by `C`, the second moment of its
quadratic sum is at most `10 * C²` times the second moment of that increment, independently
of the grid. The numerical constant is not asserted to be sharp. -/
theorem integral_sq_sum_sq_sub_le (hM : Martingale M ℱ P)
    (hτ : MonotoneOn τ (Set.Iic n)) {C : ℝ}
    (hb : ∀ᵐ ω ∂P, |M (τ n) ω - M (τ 0) ω| ≤ C) :
    ∫ ω, (∑ i ∈ range n, (M (τ (i + 1)) ω - M (τ i) ω) ^ 2) ^ 2 ∂P ≤
      10 * C ^ 2 * ∫ ω, (M (τ n) ω - M (τ 0) ω) ^ 2 ∂P := by
  let a (i : ℕ) (ω : Ω) := M (τ i) ω - M (τ 0) ω
  have ha (i : ℕ) (hi : i ≤ n) : StronglyMeasurable[ℱ (τ i)] (a i) :=
    (hM.stronglyMeasurable _).sub
      ((hM.stronglyMeasurable _).mono (ℱ.mono (hτ (by simp) hi (Nat.zero_le i))))
  have hb' (i : ℕ) (hi : i ≤ n) : ∀ᵐ ω ∂P, |a i ω| ≤ C := by
    simpa only [Real.norm_eq_abs] using hM.ae_norm_sub_le_of_le
      (hτ (by simp) hi (Nat.zero_le i)) (hτ hi (by simp) hi) hb
  have hint := (hM.integrable (τ n)).sub (hM.integrable (τ 0))
  have h₂ : MemLp (a n) 2 P :=
    (memLp_two_iff_integrable_sq hint.aestronglyMeasurable).2 (by
      simpa only [pow_two] using hint.bdd_mul hint.aestronglyMeasurable
        (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using hb))
  let J (ω : Ω) := ∑ i ∈ range n, a i ω * (M (τ (i + 1)) ω - M (τ i) ω)
  obtain ⟨hJi, hJ⟩ := hM.integrable_sq_sum_mul_sub_and_le hτ h₂
    (fun i hi ↦ (ha i hi.le).aestronglyMeasurable) (fun i hi ↦ hb' i hi.le)
  have hpoint : ∀ᵐ ω ∂P,
      (∑ i ∈ range n, (M (τ (i + 1)) ω - M (τ i) ω) ^ 2) ^ 2 ≤
        2 * C ^ 2 * a n ω ^ 2 + 8 * J ω ^ 2 := by
    filter_upwards [hb' n le_rfl] with ω hω
    have hid : ∑ i ∈ range n, (M (τ (i + 1)) ω - M (τ i) ω) ^ 2 =
        a n ω ^ 2 - 2 * J ω := by
      simpa [a, J] using sum_range_sq_sub_eq (fun i ↦ a i ω) n
    rw [hid]
    have hs : a n ω ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (a n ω)),
      sq_nonneg (a n ω ^ 2 + 2 * J ω)]
  calc
    _ ≤ ∫ ω, 2 * C ^ 2 * a n ω ^ 2 + 8 * J ω ^ 2 ∂P := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((h₂.integrable_sq.const_mul _).add (hJi.const_mul _)) hpoint
    _ = 2 * C ^ 2 * ∫ ω, a n ω ^ 2 ∂P + 8 * ∫ ω, J ω ^ 2 ∂P := by
      rw [integral_add (h₂.integrable_sq.const_mul _) (hJi.const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ 10 * C ^ 2 * ∫ ω, a n ω ^ 2 ∂P := by linarith

/-- On a finite measure space, the quadratic sum of a martingale whose total grid increment
is bounded by `C` has second moment at most `10 * C⁴` times the total mass, independently of
the grid. Families sharing an increment bound can use this estimate to establish uniform
integrability. -/
theorem integral_sq_sum_sq_sub_le_of_isFiniteMeasure [IsFiniteMeasure P] (hM : Martingale M ℱ P)
    (hτ : MonotoneOn τ (Set.Iic n)) {C : ℝ}
    (hb : ∀ᵐ ω ∂P, |M (τ n) ω - M (τ 0) ω| ≤ C) :
    ∫ ω, (∑ i ∈ range n, (M (τ (i + 1)) ω - M (τ i) ω) ^ 2) ^ 2 ∂P ≤
      10 * C ^ 4 * P.real Set.univ := by
  have hbound : ∫ ω, (M (τ n) ω - M (τ 0) ω) ^ 2 ∂P ≤ C ^ 2 * P.real Set.univ := by
    simpa only [Real.norm_eq_abs, sq_abs] using TauCeti.integral_norm_sq_le_of_ae_bound
      (f := fun ω ↦ M (τ n) ω - M (τ 0) ω)
      (by simpa only [Real.norm_eq_abs] using hb)
  calc
    _ ≤ 10 * C ^ 2 * (C ^ 2 * P.real Set.univ) :=
      (hM.integral_sq_sum_sq_sub_le hτ hb).trans
        (mul_le_mul_of_nonneg_left hbound (by positivity))
    _ = _ := by ring

/-- If the total increment of a real martingale along a nondecreasing finite grid is in `L^q`, where
`1 ≤ q` and `q = 2 * p`, then its quadratic sum along the grid is in `Lᵖ`. No assumption on the
initial value is needed. -/
theorem memLp_sum_sq_sub (hM : Martingale M ℱ P) (hτ : MonotoneOn τ (Set.Iic n)) {p q : ℝ≥0∞}
    [ENNReal.HolderTriple q q p] (hq : 1 ≤ q) (h : MemLp (M (τ n) - M (τ 0)) q P) :
    MemLp (fun ω ↦ ∑ i ∈ range n, (M (τ (i + 1)) ω - M (τ i) ω) ^ 2) p P := by
  simpa only [Real.norm_eq_abs, sq_abs] using hM.memLp_sum_norm_sub_sq hτ hq h

/-- On a finite measure space, let the total increments of a martingale along nondecreasing finite
grids `τ k` have a common bound. If the functions `f k` tend to zero in `L²`, then the integrals of
the products of `f k` with the quadratic sum along `τ k` tend to zero. -/
theorem tendsto_integral_mul_sum_sq_sub [IsFiniteMeasure P] {κ : Type*} {l : Filter κ}
    (hM : Martingale M ℱ P) {τ : κ → ℕ → ι} {n : κ → ℕ}
    (hτ : ∀ᶠ k in l, MonotoneOn (τ k) (Set.Iic (n k))) {C : ℝ}
    (hb : ∀ᶠ k in l, ∀ᵐ ω ∂P, |M (τ k (n k)) ω - M (τ k 0) ω| ≤ C) {f : κ → Ω → ℝ}
    (hf : ∀ᶠ k in l, MemLp (f k) 2 P)
    (hf0 : Filter.Tendsto (fun k ↦ ∫ ω, f k ω ^ 2 ∂P) l (𝓝 0)) :
    Filter.Tendsto (fun k ↦ ∫ ω, f k ω *
      ∑ i ∈ range (n k), (M (τ k (i + 1)) ω - M (τ k i) ω) ^ 2 ∂P) l (𝓝 0) :=
  TauCeti.tendsto_integral_mul_of_integral_sq_le hf
    (hτ.mp (hb.mono fun _ h1 h2 ↦ (hM.memLp_sum_sq_sub (p := ∞) h2 le_top (memLp_top_of_bound
      ((hM.integrable _).sub (hM.integrable _)).aestronglyMeasurable C h1)).mono_exponent le_top))
    hf0 (hτ.mp (hb.mono fun _ h1 h2 ↦ hM.integral_sq_sum_sq_sub_le_of_isFiniteMeasure h2 h1))

end MeasureTheory.Martingale
