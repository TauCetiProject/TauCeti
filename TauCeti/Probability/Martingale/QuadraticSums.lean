/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Order.LeftStep
public import TauCeti.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Algebra.Order.BigOperators.Sum.Spacings
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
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

Let `X` and `Y` be Banach-valued martingales that are in `Lᵖ` and `L^q` at the end of a grid, for
Hölder conjugate exponents `p` and `q`. The integral of the sum of the pairings of their increments
along the grid, over an event known at its start, is that of the increment of `B X Y`
(`MeasureTheory.Martingale.setIntegral_sum_bilin_sub_sub`). As a process in time, the increment of
`B X Y` along the grid minus this sum is a martingale, if time is linearly ordered
(`MeasureTheory.Martingale.martingale_bilin_min_sub_sum`).

For real martingales, `MeasureTheory.Martingale.integral_sq_sum_mul_sub` and
`MeasureTheory.Martingale.integral_sum_sq_sub` are the statements on a grid with squares and
products. Bounded predictable heights give the transform estimates
`MeasureTheory.Martingale.integral_norm_sq_sum_bilin_sub_le` for Hilbert-valued martingales, in
`L²` seminorms `MeasureTheory.Martingale.eLpNorm_sum_bilin_sub_le`, and
`MeasureTheory.Martingale.integral_sq_sum_mul_sub_le` for real ones. For a Banach-valued martingale
whose total increment is in `L^q`, with `1 ≤ q`, the transform by heights in `Lᵖ` is in `Lʳ` if
`1 / p + 1 / q = 1 / r` (`MeasureTheory.Martingale.memLp_sum_bilin_sub`); for bounded heights,
`r = q`. If the heights are bounded by one random variable `g`, which need not be known at the start
of the intervals, then the second moment of the sum of the `B (v i) (M (t i) - M (s i))` is at most
`‖B‖²` times the integral of `g²` times the sum of the squared norms of the increments
(`MeasureTheory.Martingale.integral_norm_sq_sum_bilin_sub_le_integral_sq_mul_sum`).

`MeasureTheory.Martingale.integral_sq_sum_norm_sub_sq_le` bounds the second moment of quadratic
sums by `10 * C²` times the second moment of the total increment, independently of the grid,
using only a deterministic bound `C` on that increment, not on the initial value. On a finite
measure space, `MeasureTheory.Martingale.integral_sq_sum_norm_sub_sq_le_of_isFiniteMeasure`
bounds it by `10 * C⁴` times the total mass. For real martingales these are
`MeasureTheory.Martingale.integral_sq_sum_sq_sub_le` and
`MeasureTheory.Martingale.integral_sq_sum_sq_sub_le_of_isFiniteMeasure`.
These estimates give the uniform integrability of grid families, without constructing a stochastic
integral; see `MeasureTheory.Martingale.uniformIntegrable_sum_norm_sub_sq`. The algebraic
second-moment expansion reuses
`TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero`.

If the total increment of a Banach-valued martingale is in `L^{2p}`, with `1 ≤ 2p`, the sum of the
squared norms of the increments along a grid is in `Lᵖ`
(`MeasureTheory.Martingale.memLp_sum_norm_sub_sq`); for real martingales this is
`MeasureTheory.Martingale.memLp_sum_sq_sub`. If the measure is finite and the total increments of a
real martingale along a family of grids have a common bound, then the integrals of the products of
the quadratic sums with functions which tend to zero in `L²` tend to zero
(`MeasureTheory.Martingale.tendsto_integral_mul_sum_sq_sub`), as needed for the remainders of Taylor
expansions.

The integrability and the second-moment bound of quadratic sums are also stated for the partition of
`[⊥, t]` cut out by a finite set of times
(`MeasureTheory.Martingale.memLp_sum_norm_sub_leftStep_sq` and
`MeasureTheory.Martingale.integral_sq_sum_norm_sub_leftStep_sq_le`).

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§17–18.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition,
  Chapter IV, §1.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal Topology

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

/-- **Heights bounded by a random variable.** Let `M` be a Banach-valued martingale, `(s i, t i]`
chronologically disjoint intervals, and `v i` heights known at time `s i`, all bounded in norm by
one random variable `g`. The second moment of the sum of the `B (v i) (M (t i) - M (s i))` is at
most `‖B‖²` times the integral of `g²` times the sum of the squared norms of the increments, if this
integral is finite. The bound `g` need not be known at the times `s i`. -/
theorem integral_norm_sq_sum_bilin_sub_le_integral_sq_mul_sum [NormedSpace ℝ F] [CompleteSpace F]
    {M : ι → Ω → F} (hM : Martingale M ℱ P) (B : E →L[ℝ] F →L[ℝ] G) {v : κ → Ω → E}
    (hst : ∀ i ∈ I, s i ≤ t i)
    (hdisj : (I : Set κ).Pairwise fun i j ↦ t i ≤ s j ∨ t j ≤ s i)
    (hv : ∀ i ∈ I, AEStronglyMeasurable[ℱ (s i)] (v i) P) {g : Ω → ℝ}
    (hg : ∀ i ∈ I, ∀ᵐ ω ∂P, ‖v i ω‖ ≤ g ω)
    (hint : Integrable (fun ω ↦ g ω ^ 2 * ∑ i ∈ I, ‖M (t i) ω - M (s i) ω‖ ^ 2) P) :
    ∫ ω, ‖∑ i ∈ I, B (v i ω) (M (t i) ω - M (s i) ω)‖ ^ 2 ∂P ≤
      ‖B‖ ^ 2 * ∫ ω, g ω ^ 2 * ∑ i ∈ I, ‖M (t i) ω - M (s i) ω‖ ^ 2 ∂P := by
  have hle : ∀ᵐ ω ∂P, ∀ i ∈ I, ‖B (v i ω) (M (t i) ω - M (s i) ω)‖ ^ 2 ≤
      ‖B‖ ^ 2 * (g ω ^ 2 * ‖M (t i) ω - M (s i) ω‖ ^ 2) := by
    filter_upwards [(Filter.eventually_all_finset I).2 hg] with ω hω i hi
    rw [← mul_pow, ← mul_pow, ← mul_assoc]
    refine pow_le_pow_left₀ (norm_nonneg _) ((B.le_opNorm₂ _ _).trans ?_) 2
    gcongr
    exact hω i hi
  have hsum : ∀ᵐ ω ∂P, ∑ i ∈ I, ‖B (v i ω) (M (t i) ω - M (s i) ω)‖ ^ 2 ≤
      ‖B‖ ^ 2 * (g ω ^ 2 * ∑ i ∈ I, ‖M (t i) ω - M (s i) ω‖ ^ 2) := by
    filter_upwards [hle] with ω hω
    simpa only [mul_sum] using sum_le_sum hω
  have hZ (i : κ) (hi : i ∈ I) :
      MemLp (fun ω ↦ B (v i ω) (M (t i) ω - M (s i) ω)) 2 P := by
    have hm : AEStronglyMeasurable (fun ω ↦ B (v i ω) (M (t i) ω - M (s i) ω)) P :=
      B.continuous₂.comp_aestronglyMeasurable₂ ((hv i hi).mono (ℱ.le _))
        ((hM.integrable _).sub (hM.integrable _)).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hm).2 <|
      (hint.const_mul (‖B‖ ^ 2)).mono' (hm.norm.pow 2) ?_
    filter_upwards [hsum] with ω hω
    rw [norm_pow, norm_norm]
    exact (single_le_sum (f := fun i ↦ ‖B (v i ω) (M (t i) ω - M (s i) ω)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hi).trans hω
  have hZi (i : κ) (hi : i ∈ I) := (hZ i hi).norm.integrable_sq
  rw [hM.integral_norm_sq_sum_bilin_sub_of_pairwise_disjoint B hst hdisj hv hZ,
    ← integral_finsetSum _ hZi, ← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum _ hZi) (hint.const_mul _) hsum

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

/-- **The sum of the pairings of the increments of two martingales.** Let `X` and `Y` be martingales
that are in `L^p` and `L^q` at the end of a nondecreasing finite grid, for Hölder conjugate
exponents `p` and `q`. On an event known at the start of the grid, the integral of the sum of the
pairings of their increments is the integral of the increment of `B X Y` along the grid. -/
theorem setIntegral_sum_bilin_sub_sub {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {X : ι → Ω → E} {Y : ι → Ω → F} {p q : ℝ≥0∞}
    [p.HolderConjugate q] (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (B : E →L[ℝ] F →L[ℝ] G) (hτ : MonotoneOn τ (Set.Iic n)) (hXn : MemLp (X (τ n)) p P)
    (hYn : MemLp (Y (τ n)) q P) {A : Set Ω} (hA : MeasurableSet[ℱ (τ 0)] A) :
    ∫ ω in A, ∑ i ∈ range n,
        B (X (τ (i + 1)) ω - X (τ i) ω) (Y (τ (i + 1)) ω - Y (τ i) ω) ∂P =
      ∫ ω in A, (B (X (τ n) ω) (Y (τ n) ω) - B (X (τ 0) ω) (Y (τ 0) ω)) ∂P := by
  have hle {i : ℕ} (hi : i ≤ n) : τ i ≤ τ n := hτ (Set.mem_Iic.2 hi) Set.self_mem_Iic hi
  have hXi {i : ℕ} (hi : i ≤ n) : MemLp (X (τ i)) p P :=
    hX.memLp_of_le (hle hi) (ENNReal.HolderConjugate.one_le p q) hXn
  have hYi {i : ℕ} (hi : i ≤ n) : MemLp (Y (τ i)) q P :=
    hY.memLp_of_le (hle hi) (ENNReal.HolderConjugate.one_le q p) hYn
  have hint {U : Ω → E} {V : Ω → F} (hU : MemLp U p P) (hV : MemLp V q P) :
      IntegrableOn (fun ω ↦ B (U ω) (V ω)) A P :=
    (memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hU hV)).integrableOn
  have htel (ω : Ω) := (sum_range_sub (fun i ↦ B (X (τ i) ω) (Y (τ i) ω)) n).symm
  simp_rw [htel]
  have hΔ (i : ℕ) (hi : i < n) : IntegrableOn (fun ω ↦
      B (X (τ (i + 1)) ω - X (τ i) ω) (Y (τ (i + 1)) ω - Y (τ i) ω)) A P :=
    hint ((hXi hi).sub (hXi hi.le)) ((hYi hi).sub (hYi hi.le))
  have hΔ' (i : ℕ) (hi : i < n) : IntegrableOn (fun ω ↦
      B (X (τ (i + 1)) ω) (Y (τ (i + 1)) ω) - B (X (τ i) ω) (Y (τ i) ω)) A P :=
    (hint (hXi hi) (hYi hi)).sub (hint (hXi hi.le) (hYi hi.le))
  rw [integral_finsetSum _ fun i hi ↦ hΔ i (mem_range.1 hi),
    integral_finsetSum _ fun i hi ↦ hΔ' i (mem_range.1 hi)]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.1 hi
  exact hX.setIntegral_bilin_sub_sub hY B (hτ hi.le hi i.le_succ) (hXi hi) (hYi hi)
    (ℱ.mono (hτ (Set.mem_Iic.2 n.zero_le) hi.le i.zero_le) A hA)

/-- **The covariation sums along a grid compensate the product.** Let `X` and `Y` be martingales
that are in `L^p` and `L^q` at the end of a nondecreasing finite grid, for Hölder conjugate
exponents `p` and `q`. The increment of `B X Y` along the grid up to time `t`, minus the sum of the
pairings of the increments of `X` and `Y` along the grid up to time `t`, is a martingale. The
filtration need not be σ-finite. -/
theorem martingale_bilin_min_sub_sum {ι E F G : Type*} [LinearOrder ι] {ℱ : Filtration ι mΩ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {X : ι → Ω → E} {Y : ι → Ω → F} {p q : ℝ≥0∞}
    [p.HolderConjugate q] (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P) (B : E →L[ℝ] F →L[ℝ] G)
    {τ : ℕ → ι} (hτ : MonotoneOn τ (Set.Iic n)) (hXn : MemLp (X (τ n)) p P)
    (hYn : MemLp (Y (τ n)) q P) :
    Martingale (fun t ω ↦ B (X (min (τ n) t) ω) (Y (min (τ n) t) ω) -
      B (X (min (τ 0) t) ω) (Y (min (τ 0) t) ω) -
        ∑ i ∈ range n, B (X (min (τ (i + 1)) t) ω - X (min (τ i) t) ω)
          (Y (min (τ (i + 1)) t) ω - Y (min (τ i) t) ω)) ℱ P := by
  have hle {i : ℕ} (hi : i ≤ n) : τ i ≤ τ n := hτ (Set.mem_Iic.2 hi) Set.self_mem_Iic hi
  have hXs {s : ι} (hs : s ≤ τ n) : MemLp (X s) p P :=
    hX.memLp_of_le hs (ENNReal.HolderConjugate.one_le p q) hXn
  have hYs {s : ι} (hs : s ≤ τ n) : MemLp (Y s) q P :=
    hY.memLp_of_le hs (ENNReal.HolderConjugate.one_le q p) hYn
  have hsum : Martingale (∑ i ∈ range n,
      ((fun t ω ↦ B (X (τ i) ω) (Y (min (τ (i + 1)) t) ω - Y (min (τ i) t) ω)) +
        fun t ω ↦ B.flip (Y (τ i) ω) (X (min (τ (i + 1)) t) ω - X (min (τ i) t) ω))) ℱ P := by
    refine sum_induction _ (fun f ↦ Martingale f ℱ P) (fun _ _ ↦ Martingale.add)
      (martingale_zero G ℱ P) fun i hi ↦ ?_
    have hi := mem_range.1 hi
    have hstep : τ i ≤ τ (i + 1) := hτ (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hi) i.le_succ
    exact (hY.bilin_min_sub_min B hstep (hX.stronglyMeasurable _) <|
        memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hXs (hle hi.le))
          ((hYs (hle hi)).sub (hYs (hle hi.le))))).add
      (hX.bilin_min_sub_min B.flip hstep (hY.stronglyMeasurable _) <|
        memLp_one_iff_integrable.1 (B.flip.memLp_of_bilin 1 (hYs (hle hi.le))
          ((hXs (hle hi)).sub (hXs (hle hi.le)))))
  convert hsum using 1
  ext t ω
  rw [← sum_range_sub (fun i ↦ B (X (min (τ i) t) ω) (Y (min (τ i) t) ω)), ← sum_sub_distrib,
    Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.1 hi
  rcases le_total t (τ i) with ht | ht
  · have ht' : t ≤ τ (i + 1) :=
      ht.trans (hτ (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hi) i.le_succ)
    simp [min_eq_right ht, min_eq_right ht']
  · simp only [min_eq_left ht, Pi.add_apply, ContinuousLinearMap.flip_apply, map_sub,
      _root_.sub_apply]
    abel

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

/-- If the increment `M t - M ⊥` of a Banach-valued martingale is in `L^q`, where `1 ≤ q` and
`q = 2 * p`, then the sum of the squared norms of its increments along the partition of `[⊥, t]` cut
out by a finite set of times is in `Lᵖ`. -/
theorem memLp_sum_norm_sub_leftStep_sq {ι : Type*} [LinearOrder ι] [OrderBot ι]
    {ℱ : Filtration ι mΩ} [NormedSpace ℝ F] [CompleteSpace F] {M : ι → Ω → F}
    (hM : Martingale M ℱ P) (D : Finset ι) {t : ι} {p q : ℝ≥0∞} [ENNReal.HolderTriple q q p]
    (hq : 1 ≤ q) (h : MemLp (M t - M ⊥) q P) :
    MemLp (fun ω ↦ ∑ d ∈ insert t (D.filter (· < t)), ‖M d ω - M (D.leftStep d) ω‖ ^ 2) p P := by
  obtain ⟨n, u, hu, h0, hn, hsum⟩ := D.exists_strictMonoOn_sum_leftStep_eq_sum_range (M := ℝ) t
  have hω (ω : Ω) := hsum (fun a b ↦ ‖M b ω - M a ω‖ ^ 2) (by simp)
  simp only [hω]
  exact hM.memLp_sum_norm_sub_sq hu.monotoneOn hq (by rwa [h0, hn])

/-- Let `p`, `q` and `r` be exponents with `1 / p + 1 / q = 1 / r` and `1 ≤ q`. If the total
increment of a Banach-valued martingale `M` along a nondecreasing finite grid is in `L^q` and the
heights `v i` are in `Lᵖ`, then the sum of the pairings `B (v i) (M (τ (i + 1)) - M (τ i))` is in
`Lʳ`. For bounded heights, `p = ∞` and `r = q`. The heights need not be known at time `τ i`. -/
theorem memLp_sum_bilin_sub {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℝ F]
    [CompleteSpace F] {M : ι → Ω → F} (hM : Martingale M ℱ P) (B : E →L[ℝ] F →L[ℝ] G)
    {v : ℕ → Ω → E} (hτ : MonotoneOn τ (Set.Iic n)) {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hq : 1 ≤ q) (h : MemLp (M (τ n) - M (τ 0)) q P) (hv : ∀ i < n, MemLp (v i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ range n, B (v i ω) (M (τ (i + 1)) ω - M (τ i) ω)) r P :=
  memLp_finsetSum _ fun i hi ↦ B.memLp_of_bilin r (hv i (mem_range.1 hi))
    (hM.memLp_sub_of_monotoneOn hτ hq h (mem_range.1 hi))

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

/-- Heights `v i` known at time `τ i` and bounded by `C` bound the second moment of the sum of the
pairings `B (v i) (M (τ (i + 1)) - M (τ i))` by `(‖B‖ C)²` times the second moment of the total
increment of the Hilbert-valued martingale `M`. Only this increment needs to be square
integrable. -/
theorem integral_norm_sq_sum_bilin_sub_le (hM : Martingale M ℱ P)
    (B : E →L[ℝ] F →L[ℝ] G) {v : ℕ → Ω → E} (hτ : MonotoneOn τ (Set.Iic n))
    (h₂ : MemLp (M (τ n) - M (τ 0)) 2 P)
    (hv : ∀ i < n, AEStronglyMeasurable[ℱ (τ i)] (v i) P) {C : ℝ}
    (hC : ∀ i < n, ∀ᵐ ω ∂P, ‖v i ω‖ ≤ C) :
    ∫ ω, ‖∑ i ∈ range n, B (v i ω) (M (τ (i + 1)) ω - M (τ i) ω)‖ ^ 2 ∂P ≤
      (‖B‖ * C) ^ 2 * ∫ ω, ‖M (τ n) ω - M (τ 0) ω‖ ^ 2 ∂P := by
  have hΔ (i : ℕ) (hi : i < n) : MemLp (fun ω ↦ M (τ (i + 1)) ω - M (τ i) ω) 2 P :=
    hM.memLp_sub_of_monotoneOn hτ one_le_two h₂ hi
  have hZ (i : ℕ) (hi : i < n) :
      MemLp (fun ω ↦ B (v i ω) (M (τ (i + 1)) ω - M (τ i) ω)) 2 P :=
    B.memLp_of_bilin 2 (memLp_top_of_bound ((hv i hi).mono (ℱ.le _)) C (hC i hi)) (hΔ i hi)
  rw [hM.integral_norm_sq_sum_bilin_sub B hτ hv hZ, ← hM.integral_sum_norm_sub_sq hτ h₂,
    integral_finsetSum _ fun i hi ↦ (hΔ i (mem_range.mp hi)).norm.integrable_sq, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  have hi := mem_range.mp hi
  rw [← integral_const_mul]
  refine integral_mono_ae (hZ i hi).norm.integrable_sq
    ((hΔ i hi).norm.integrable_sq.const_mul _) ?_
  filter_upwards [hC i hi] with ω hω
  rw [← mul_pow]
  gcongr
  exact (B.le_opNorm₂ _ _).trans (by gcongr)

/-- The `L²` seminorm of the transform of a Hilbert-valued martingale along a grid, by heights
known at the start of each step and bounded by `c`, is at most `‖B‖ c` times that of the total
increment. This is `MeasureTheory.Martingale.integral_norm_sq_sum_bilin_sub_le` in seminorms. -/
theorem eLpNorm_sum_bilin_sub_le (hM : Martingale M ℱ P)
    (B : E →L[ℝ] F →L[ℝ] G) {v : ℕ → Ω → E} (hτ : MonotoneOn τ (Set.Iic n))
    (h₂ : MemLp (M (τ n) - M (τ 0)) 2 P)
    (hv : ∀ i < n, AEStronglyMeasurable[ℱ (τ i)] (v i) P) {c : ℝ≥0}
    (hc : ∀ i < n, ∀ᵐ ω ∂P, ‖v i ω‖ ≤ c) :
    eLpNorm (fun ω ↦ ∑ i ∈ range n, B (v i ω) (M (τ (i + 1)) ω - M (τ i) ω)) 2 P ≤
      ‖B‖ₑ * c * eLpNorm (M (τ n) - M (τ 0)) 2 P := by
  have hS : MemLp (fun ω ↦ ∑ i ∈ range n, B (v i ω) (M (τ (i + 1)) ω - M (τ i) ω)) 2 P :=
    hM.memLp_sum_bilin_sub B hτ (p := ∞) one_le_two h₂ fun i hi ↦
      memLp_top_of_bound ((hv i hi).mono (ℱ.le _)) c (hc i hi)
  refine (hS.eLpNorm_two_le_ofReal_mul_sqrt (M := ‖B‖ * c) (by positivity)
    (hM.integral_norm_sq_sum_bilin_sub_le B hτ h₂ hv hc)).trans_eq ?_
  rw [h₂.eLpNorm_two_eq_ofReal_sqrt_integral, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (norm_nonneg B), ofReal_norm, ENNReal.ofReal_coe_nnreal]
  simp only [Pi.sub_apply]

/-- If the total grid increment of a Hilbert-valued martingale is bounded by `C`, the second moment
of the sum of the squared norms of its increments is at most `10 * C²` times the second moment of
the total increment, independently of the grid. The numerical constant is not asserted to be
sharp. -/
theorem integral_sq_sum_norm_sub_sq_le (hM : Martingale M ℱ P) (hτ : MonotoneOn τ (Set.Iic n))
    {C : ℝ} (hb : ∀ᵐ ω ∂P, ‖M (τ n) ω - M (τ 0) ω‖ ≤ C) :
    ∫ ω, (∑ i ∈ range n, ‖M (τ (i + 1)) ω - M (τ i) ω‖ ^ 2) ^ 2 ∂P ≤
      10 * C ^ 2 * ∫ ω, ‖M (τ n) ω - M (τ 0) ω‖ ^ 2 ∂P := by
  let a (i : ℕ) (ω : Ω) := M (τ i) ω - M (τ 0) ω
  have ha (i : ℕ) (hi : i ≤ n) : StronglyMeasurable[ℱ (τ i)] (a i) :=
    (hM.stronglyMeasurable _).sub
      ((hM.stronglyMeasurable _).mono (ℱ.mono (hτ (by simp) hi (Nat.zero_le i))))
  have hb' (i : ℕ) (hi : i ≤ n) : ∀ᵐ ω ∂P, ‖a i ω‖ ≤ C :=
    hM.ae_norm_sub_le_of_le (hτ (by simp) hi (Nat.zero_le i)) (hτ hi (by simp) hi) hb
  have hint := (hM.integrable (τ n)).sub (hM.integrable (τ 0))
  have h₂ : MemLp (a n) 2 P :=
    (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).2 (by
      simpa only [pow_two] using hint.norm.bdd_mul hint.aestronglyMeasurable.norm
        (by simpa only [Pi.sub_apply, norm_norm] using hb))
  let J (ω : Ω) := ∑ i ∈ range n, inner ℝ (a i ω) (M (τ (i + 1)) ω - M (τ i) ω)
  have hJi : Integrable (fun ω ↦ J ω ^ 2) P :=
    (hM.memLp_sum_bilin_sub (innerSL ℝ) hτ one_le_two h₂ fun i hi ↦ memLp_top_of_bound
      ((ha i hi.le).mono (ℱ.le _)).aestronglyMeasurable C (hb' i hi.le)).integrable_sq
  have hJ := hM.integral_norm_sq_sum_bilin_sub_le (innerSL ℝ) hτ h₂
    (fun i hi ↦ (ha i hi.le).aestronglyMeasurable) (fun i hi ↦ hb' i hi.le)
  simp only [innerSL_real_apply_apply, Real.norm_eq_abs, sq_abs] at hJ
  have hJ : ∫ ω, J ω ^ 2 ∂P ≤ C ^ 2 * ∫ ω, ‖a n ω‖ ^ 2 ∂P := by
    refine hJ.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _))
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg C)
      (pow_le_one₀ (norm_nonneg (innerSL ℝ (E := F))) (norm_innerSL_le ℝ))
  have hpoint : ∀ᵐ ω ∂P, (∑ i ∈ range n, ‖M (τ (i + 1)) ω - M (τ i) ω‖ ^ 2) ^ 2 ≤
      2 * C ^ 2 * ‖a n ω‖ ^ 2 + 8 * J ω ^ 2 := by
    filter_upwards [hb' n le_rfl] with ω hω
    have hid : ∑ i ∈ range n, ‖M (τ (i + 1)) ω - M (τ i) ω‖ ^ 2 = ‖a n ω‖ ^ 2 - 2 * J ω := by
      simpa [a, J] using TauCeti.sum_range_norm_sub_sq_eq (𝕜 := ℝ) (fun i ↦ a i ω) n
    rw [hid]
    have hs : ‖a n ω‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖a n ω‖),
      sq_nonneg (‖a n ω‖ ^ 2 + 2 * J ω)]
  have hni := h₂.norm.integrable_sq
  calc
    _ ≤ ∫ ω, 2 * C ^ 2 * ‖a n ω‖ ^ 2 + 8 * J ω ^ 2 ∂P := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hni.const_mul _).add (hJi.const_mul _)) hpoint
    _ = 2 * C ^ 2 * ∫ ω, ‖a n ω‖ ^ 2 ∂P + 8 * ∫ ω, J ω ^ 2 ∂P := by
      rw [integral_add (hni.const_mul _) (hJi.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ 10 * C ^ 2 * ∫ ω, ‖a n ω‖ ^ 2 ∂P := by linarith

/-- If the increment `M t - M ⊥` of a Hilbert-valued martingale is bounded by `C`, the second moment
of the sum of the squared norms of its increments along the partition of `[⊥, t]` cut out by a
finite set of times is at most `10 * C²` times the second moment of `M t - M ⊥`, independently of
the finite set. -/
theorem integral_sq_sum_norm_sub_leftStep_sq_le {ι : Type*} [LinearOrder ι] [OrderBot ι]
    {ℱ : Filtration ι mΩ} {M : ι → Ω → F} (hM : Martingale M ℱ P) (D : Finset ι) {t : ι} {C : ℝ}
    (hb : ∀ᵐ ω ∂P, ‖M t ω - M ⊥ ω‖ ≤ C) :
    ∫ ω, (∑ d ∈ insert t (D.filter (· < t)), ‖M d ω - M (D.leftStep d) ω‖ ^ 2) ^ 2 ∂P ≤
      10 * C ^ 2 * ∫ ω, ‖M t ω - M ⊥ ω‖ ^ 2 ∂P := by
  obtain ⟨n, u, hu, h0, hn, hsum⟩ := D.exists_strictMonoOn_sum_leftStep_eq_sum_range (M := ℝ) t
  have hω (ω : Ω) := hsum (fun a b ↦ ‖M b ω - M a ω‖ ^ 2) (by simp)
  simp only [hω]
  simpa only [h0, hn] using
    hM.integral_sq_sum_norm_sub_sq_le hu.monotoneOn (C := C) (by simpa only [h0, hn] using hb)

/-- On a finite measure space, the sum of the squared norms of the increments of a Hilbert-valued
martingale whose total grid increment is bounded by `C` has second moment at most `10 * C⁴` times
the total mass, independently of the grid. -/
theorem integral_sq_sum_norm_sub_sq_le_of_isFiniteMeasure [IsFiniteMeasure P]
    (hM : Martingale M ℱ P) (hτ : MonotoneOn τ (Set.Iic n)) {C : ℝ}
    (hb : ∀ᵐ ω ∂P, ‖M (τ n) ω - M (τ 0) ω‖ ≤ C) :
    ∫ ω, (∑ i ∈ range n, ‖M (τ (i + 1)) ω - M (τ i) ω‖ ^ 2) ^ 2 ∂P ≤
      10 * C ^ 4 * P.real Set.univ := by
  calc
    _ ≤ 10 * C ^ 2 * (C ^ 2 * P.real Set.univ) :=
      (hM.integral_sq_sum_norm_sub_sq_le hτ hb).trans
        (mul_le_mul_of_nonneg_left (TauCeti.integral_norm_sq_le_of_ae_bound hb) (by positivity))
    _ = _ := by ring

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

/-- Bounded a.e. predictable heights bound the second moment of a martingale transform by
`C²` times the second moment of the total increment. Only this increment needs to be
square-integrable. -/
theorem integral_sq_sum_mul_sub_le (hM : Martingale M ℱ P)
    (hτ : MonotoneOn τ (Set.Iic n)) (h₂ : MemLp (M (τ n) - M (τ 0)) 2 P)
    (ha : ∀ i < n, AEStronglyMeasurable[ℱ (τ i)] (a i) P) {C : ℝ}
    (hb : ∀ i < n, ∀ᵐ ω ∂P, |a i ω| ≤ C) :
    ∫ ω, (∑ i ∈ range n, a i ω * (M (τ (i + 1)) ω - M (τ i) ω)) ^ 2 ∂P ≤
      C ^ 2 * ∫ ω, (M (τ n) ω - M (τ 0) ω) ^ 2 ∂P := by
  simpa only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.opNorm_mul, one_mul,
    Real.norm_eq_abs, sq_abs] using
    hM.integral_norm_sq_sum_bilin_sub_le (.mul ℝ ℝ) hτ h₂ ha hb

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
  simpa only [Real.norm_eq_abs, sq_abs] using hM.integral_sq_sum_norm_sub_sq_le hτ hb

/-- On a finite measure space, the quadratic sum of a martingale whose total grid increment
is bounded by `C` has second moment at most `10 * C⁴` times the total mass, independently of
the grid. Families sharing an increment bound can use this estimate to establish uniform
integrability. -/
theorem integral_sq_sum_sq_sub_le_of_isFiniteMeasure [IsFiniteMeasure P] (hM : Martingale M ℱ P)
    (hτ : MonotoneOn τ (Set.Iic n)) {C : ℝ}
    (hb : ∀ᵐ ω ∂P, |M (τ n) ω - M (τ 0) ω| ≤ C) :
    ∫ ω, (∑ i ∈ range n, (M (τ (i + 1)) ω - M (τ i) ω) ^ 2) ^ 2 ∂P ≤
      10 * C ^ 4 * P.real Set.univ := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    hM.integral_sq_sum_norm_sub_sq_le_of_isFiniteMeasure hτ hb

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
