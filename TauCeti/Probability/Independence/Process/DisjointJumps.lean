/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.MeasureTheory.Integral.Bochner.CenteredProduct
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ProbCharDual
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.Cadlag.GridSum

/-!
# Independence of a pure-jump process from a process without common jumps

Let `Y` and `J` be processes on `ℝ≥0`, started at `0`, whose pair `(Y, J)` has independent
increments and take values in separable real Banach spaces. In general this says nothing about the
dependence between `Y` and `J`. If however `Y` is càdlàg and continuous in probability, `J` moves
only by jumps, finitely many up to any time and counted by an integrable process, and `Y` and `J`
never jump at the same time, then the paths of `Y` and `J` are independent
(`ProbabilityTheory.HasIndepIncrements.indepFun_of_disjoint_jumps`). This is what makes the large
jumps of a Lévy process independent of the rest of the process. Neither stationarity of the
increments nor a Lévy–Khintchine formula is needed.

The jumps of `J` are recorded by a process `C`, for instance the number of jumps of `J` up to time
`t`: it is càdlàg, integrable and nondecreasing, and it grows by at least `1` over every interval
over which `J` changes. The absence of common jumps is then stated for `Y` and `C`.

## The proof

By independence of the increments of the pair, it is enough that the increments of `Y` and `J` over
one interval `[a, b]` are independent
(`ProbabilityTheory.HasIndepIncrements.indepFun_of_indepFun_sub`), that is, that their joint
characteristic function is a product. Cut `[a, b]` into `n` equal cells, and let `e_i` and `g_i` be
the characters `exp (i u (ΔY))` and `exp (i v (ΔJ))`, for continuous linear forms `u` and `v`, of
the increments over the `i`-th cell. The joint characteristic function is `∏ i, E[e_i g_i]` and the
product of the two is `∏ i, E[e_i] E[g_i]`, so they differ by at most

`E ∑ i, ‖e_i - 1‖ ‖g_i - 1‖ + ∑ i, E‖e_i - 1‖ E‖g_i - 1‖`.

As `n → ∞`, the first sum tends to `0` on almost every path, since its limit is a sum over the
common jumps of `Y` and `C`, of which there are none (`IsCadlag.tendsto_sum_grid`); it is dominated
by a multiple of `C b - C a`. In the second sum, the factors `E‖e_i - 1‖` are uniformly small by
continuity in probability, and the factors `E‖g_i - 1‖` add up to at most a multiple of
`E[C b - C a]`.

## Main results

* `ProbabilityTheory.HasIndepIncrements.indepFun_of_disjoint_jumps`: if the pair `(Y, J)` has
  independent increments, `Y` is càdlàg and continuous in probability, and `J` moves only by jumps
  counted by an integrable càdlàg process `C` that has no jump time in common with `Y`, then the
  paths of `Y` and `J` are independent.

## References

* J. L. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités,
  Lecture Notes in Mathematics 307, Springer, 1973; translated with notes by P. Ouwehand as
  *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, Theorem 2.1.
* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, Theorem 9.9.
-/

public section

open BoundedContinuousFunction Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
  {Y : ℝ≥0 → Ω → E} {J : ℝ≥0 → Ω → F} {C : ℝ≥0 → Ω → ℝ}

/-- A continuous function of the increment of the counting process `C`: it vanishes at the
increments at most `1 / 2` and is `1` at the increments at least `1`. -/
private noncomputable def cutoff (c : ℝ) : ℝ := max 0 (min 1 (2 * c - 1))

private theorem cutoff_nonneg (c : ℝ) : 0 ≤ cutoff c := le_max_left _ _

private theorem cutoff_le {c : ℝ} (hc : 0 ≤ c) : cutoff c ≤ c := by
  unfold cutoff
  grind

private theorem cutoff_eq_one {c : ℝ} (hc : 1 ≤ c) : cutoff c = 1 := by
  unfold cutoff
  grind

private theorem cutoff_eq_zero {c : ℝ} (hc : c ≤ 1 / 2) : cutoff c = 0 := by
  unfold cutoff
  grind

private theorem continuous_cutoff : Continuous cutoff := by
  unfold cutoff
  fun_prop

/-- The grid points `a + i (b - a) / n` of `[a, b]`. -/
private noncomputable def gridPoint (a b : ℝ≥0) (n i : ℕ) : ℝ≥0 := a + i * ((b - a) / n)

private theorem monotone_gridPoint (a b : ℝ≥0) (n : ℕ) : Monotone (gridPoint a b n) :=
  fun i j hij ↦ by unfold gridPoint; gcongr

private theorem gridPoint_zero (a b : ℝ≥0) (n : ℕ) : gridPoint a b n 0 = a := by
  simp [gridPoint]

private theorem gridPoint_self {a b : ℝ≥0} (hab : a ≤ b) {n : ℕ} (hn : n ≠ 0) :
    gridPoint a b n n = b := by
  have : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  rw [gridPoint, mul_div_cancel₀ _ this, add_tsub_cancel_of_le hab]

private theorem dist_gridPoint_succ (a b : ℝ≥0) (n i : ℕ) :
    dist (gridPoint a b n i) (gridPoint a b n (i + 1)) = ((b - a : ℝ≥0) : ℝ) / n := by
  rw [NNReal.dist_eq, gridPoint, gridPoint, abs_sub_comm]
  push_cast
  rw [add_sub_add_left_eq_sub, ← sub_mul, add_sub_cancel_left, one_mul,
    abs_of_nonneg (by positivity)]

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- Along a càdlàg path of `(Y, C)` without common jumps, the sums of the products of
`‖exp (i u (ΔY)) - 1‖` with the cutoff of `ΔC` over the cells of the uniform grids of `[a, b]`
tend to `0`. -/
private theorem tendsto_sum_norm_mul_cutoff {y : ℝ≥0 → E} {c : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hc : IsCadlag c) (hdisj : ∀ s, leftLim y s = y s ∨ leftLim c s = c s)
    (u : StrongDual ℝ E) {a b : ℝ≥0} (hab : a ≤ b) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
      ‖probCharDual u (y (gridPoint a b n (i + 1)) - y (gridPoint a b n i)) - 1‖ *
        cutoff (c (gridPoint a b n (i + 1)) - c (gridPoint a b n i))) atTop (𝓝 0) := by
  have hx : IsCadlag fun t ↦ (y t, c t) := hy.continuous_comp₂ hc (φ := Prod.mk) (by fun_prop)
  let f : E × ℝ → ℝ := fun p ↦ ‖probCharDual u p.1 - 1‖ * cutoff p.2
  have hf : Continuous f :=
    (((probCharDual u).continuous.comp continuous_fst).sub continuous_const).norm.mul
      (continuous_cutoff.comp continuous_snd)
  have hf0 (p : E × ℝ) (hp : ‖p‖ < 1 / 2) : f p = 0 := by
    have : p.2 ≤ 1 / 2 := (le_abs_self _).trans ((norm_snd_le p).trans hp.le)
    simp [f, cutoff_eq_zero this]
  have h := hx.tendsto_sum_grid hf one_half_pos hf0 hab
  rw [finsum_mem_congr (g := fun _ ↦ 0) rfl fun s _ ↦ ?_, finsum_mem_zero] at h
  · simpa [gridPoint] using h
  · rw [hy.leftLim_continuous_comp₂ hc (φ := Prod.mk) (by fun_prop)]
    rcases hdisj s with h | h
    · simp [f, h, probCharDual_apply_zero]
    · simp [f, h, cutoff_eq_zero (c := 0) (by norm_num)]

/-- The hypotheses on the counting process `C` in a common form: almost surely it is
nondecreasing, and it grows by at least `1` over every interval over which `J` changes. -/
private def Counts (J : ℝ≥0 → Ω → F) (C : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ s t, s ≤ t → C s ω ≤ C t ω ∧ (J s ω ≠ J t ω → C s ω + 1 ≤ C t ω)

omit [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
private theorem norm_probCharDual_sub_one_le_cutoff (v : StrongDual ℝ F) {x y : F} {c d : ℝ}
    (h : x ≠ y → c + 1 ≤ d) : ‖probCharDual v (y - x) - 1‖ ≤ 2 * cutoff (d - c) := by
  by_cases hxy : x = y
  · simpa [hxy, probCharDual_apply_zero] using cutoff_nonneg (d - c)
  · rw [cutoff_eq_one (by linarith [h hxy]), mul_one]
    exact norm_probCharDual_apply_sub_one_le v _

/-- The expected sums of the products `‖exp (i u (ΔY)) - 1‖ ‖exp (i v (ΔJ)) - 1‖` over the cells
of the uniform grids of `[a, b]` tend to `0`. -/
private theorem tendsto_sum_integral_norm_mul_norm [IsProbabilityMeasure P]
    (hY : ∀ t, Measurable (Y t)) (hJ : ∀ t, Measurable (J t))
    (hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) (hCcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ C t ω)
    (hCint : ∀ t, Integrable (C t) P) (hCJ : Counts J C P)
    (hdisj : ∀ᵐ ω ∂P, ∀ s, leftLim (fun t ↦ Y t ω) s = Y s ω ∨ leftLim (fun t ↦ C t ω) s = C s ω)
    (u : StrongDual ℝ E) (v : StrongDual ℝ F) {a b : ℝ≥0} (hab : a ≤ b) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
      ∫ ω, ‖probCharDual u (Y (gridPoint a b n (i + 1)) ω - Y (gridPoint a b n i) ω) - 1‖ *
        ‖probCharDual v (J (gridPoint a b n (i + 1)) ω - J (gridPoint a b n i) ω) - 1‖ ∂P)
      atTop (𝓝 0) := by
  have hmY (s t : ℝ≥0) := (integrable_norm_probCharDual_comp_sub_one (P := P) u
    ((hY t).sub (hY s)).aemeasurable).aestronglyMeasurable
  have hmJ (s t : ℝ≥0) := (integrable_norm_probCharDual_comp_sub_one (P := P) v
    ((hJ t).sub (hJ s)).aemeasurable).aestronglyMeasurable
  have hint (s t : ℝ≥0) : Integrable (fun ω ↦ ‖probCharDual u (Y t ω - Y s ω) - 1‖ *
      ‖probCharDual v (J t ω - J s ω) - 1‖) P :=
    .of_bound ((hmY s t).mul (hmJ s t)) (2 * 2) (.of_forall fun ω ↦ by
      rw [norm_mul, norm_norm, norm_norm]
      gcongr <;> exact norm_probCharDual_apply_sub_one_le _ _)
  simp only [← integral_finsetSum _ fun i _ ↦ hint (gridPoint a b _ i) (gridPoint a b _ (i + 1))]
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * 2 * (C b ω - C a ω))
    (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hmY _ _).mul (hmJ _ _))
    (((hCint b).sub (hCint a)).const_mul _) (fun n ↦ ?_) ?_
  · -- The sum over the cells is dominated by the increment of `C`.
    filter_upwards [hCJ] with ω hω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using (hω a b hab).1
    have hsum := Finset.sum_range_sub (fun i ↦ C (gridPoint a b n i) ω) n
    rw [gridPoint_self hab hn, gridPoint_zero] at hsum
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨h₁, h₂⟩ := hω _ _ (monotone_gridPoint a b n i.le_succ)
    rw [mul_assoc]
    gcongr
    · exact norm_probCharDual_apply_sub_one_le _ _
    · exact (norm_probCharDual_sub_one_le_cutoff v h₂).trans
        (by gcongr; exact cutoff_le (sub_nonneg.2 h₁))
  · filter_upwards [hYcad, hCcad, hCJ, hdisj] with ω h₁ h₂ h₃ h₄
    refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (fun n ↦ ?_)
      (by simpa using (tendsto_sum_norm_mul_cutoff h₁ h₂ h₄ u hab).const_mul 2)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_left_comm]
    gcongr
    exact norm_probCharDual_sub_one_le_cutoff v (h₃ _ _ (monotone_gridPoint a b n i.le_succ)).2

/-- The sums over the cells of the uniform grids of `[a, b]` of the products of the expectations
`E ‖exp (i u (ΔY)) - 1‖` and `E ‖exp (i v (ΔJ)) - 1‖` tend to `0`. -/
private theorem tendsto_sum_integral_norm_mul_integral_norm [IsProbabilityMeasure P]
    (hY : ∀ t, Measurable (Y t)) (hJ : ∀ t, Measurable (J t))
    (hYc : ∀ t, TendstoInMeasure P Y (𝓝 t) (Y t))
    (hCint : ∀ t, Integrable (C t) P) (hCJ : Counts J C P)
    (u : StrongDual ℝ E) (v : StrongDual ℝ F) {a b : ℝ≥0} (hab : a ≤ b) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
      (∫ ω, ‖probCharDual u (Y (gridPoint a b n (i + 1)) ω - Y (gridPoint a b n i) ω) - 1‖ ∂P) *
        ∫ ω, ‖probCharDual v (J (gridPoint a b n (i + 1)) ω - J (gridPoint a b n i) ω) - 1‖ ∂P)
      atTop (𝓝 0) := by
  -- The second factors are bounded by the expected increments of `C`, which telescope.
  have hJC (s t : ℝ≥0) (hst : s ≤ t) :
      ∫ ω, ‖probCharDual v (J t ω - J s ω) - 1‖ ∂P ≤ 2 * (∫ ω, C t ω ∂P - ∫ ω, C s ω ∂P) := by
    rw [← integral_sub (hCint t) (hCint s), ← integral_const_mul]
    refine integral_mono_ae
      (integrable_norm_probCharDual_comp_sub_one v ((hJ t).sub (hJ s)).aemeasurable)
      (((hCint t).sub (hCint s)).const_mul 2) ?_
    filter_upwards [hCJ] with ω hω
    exact (norm_probCharDual_sub_one_le_cutoff v (hω s t hst).2).trans
      (by gcongr; exact cutoff_le (sub_nonneg.2 (hω s t hst).1))
  set K : ℝ := 2 * (∫ ω, C b ω ∂P - ∫ ω, C a ω ∂P)
  have hK : 0 ≤ K := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hJC a b hab)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := isCompact_Icc.exists_pos_integral_norm_probCharDual_sub_one_lt (K := Icc 0 b)
    (fun t ↦ (hY t).aemeasurable) (fun t _ η hη ↦ (hYc t η hη).mono_left nhdsWithin_le_nhds) u
    (show 0 < ε / (K + 1) by positivity)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat ((b - a : ℝ≥0) : ℝ)).eventually
    (gt_mem_nhds hδ), eventually_ne_atTop 0] with n hn hn0
  have hle (i : ℕ) (hi : i ≤ n) : gridPoint a b n i ≤ b :=
    (monotone_gridPoint a b n hi).trans_eq (gridPoint_self hab hn0)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (integral_nonneg fun _ ↦ norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))]
  calc _ ≤ ∑ i ∈ Finset.range n, ε / (K + 1) * (2 * (∫ ω, C (gridPoint a b n (i + 1)) ω ∂P -
        ∫ ω, C (gridPoint a b n i) ω ∂P)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi := Finset.mem_range.1 hi
        gcongr
        · exact (h _ ⟨zero_le, hle i hi.le⟩ _ ⟨zero_le, hle _ hi⟩ (by rwa [dist_gridPoint_succ])).le
        · exact hJC _ _ (monotone_gridPoint a b n i.le_succ)
    _ = ε / (K + 1) * K := by
        rw [← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_range_sub (fun i ↦ ∫ ω, C (gridPoint a b n i) ω ∂P), gridPoint_self hab hn0,
          gridPoint_zero]
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- The joint characteristic function of the increments of `Y` and `J` over `[a, b]` is the product
of the characteristic functions. -/
private theorem integral_probCharDual_mul (hYJ : HasIndepIncrements (fun t ω ↦ (Y t ω, J t ω)) P)
    (hY : ∀ t, Measurable (Y t)) (hJ : ∀ t, Measurable (J t))
    (hYc : ∀ t, TendstoInMeasure P Y (𝓝 t) (Y t))
    (hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) (hCcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ C t ω)
    (hCint : ∀ t, Integrable (C t) P) (hCJ : Counts J C P)
    (hdisj : ∀ᵐ ω ∂P, ∀ s, leftLim (fun t ↦ Y t ω) s = Y s ω ∨ leftLim (fun t ↦ C t ω) s = C s ω)
    (u : StrongDual ℝ E) (v : StrongDual ℝ F) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ ω, probCharDual u (Y b ω - Y a ω) * probCharDual v (J b ω - J a ω) ∂P =
      (∫ ω, probCharDual u (Y b ω - Y a ω) ∂P) * ∫ ω, probCharDual v (J b ω - J a ω) ∂P := by
  have := hYJ.isProbabilityMeasure
  have hiY (s t : ℝ≥0) := integrable_probCharDual_comp (P := P) u ((hY t).sub (hY s)).aemeasurable
  have hiJ (s t : ℝ≥0) := integrable_probCharDual_comp (P := P) v ((hJ t).sub (hJ s)).aemeasurable
  have hiYJ (s t : ℝ≥0) : Integrable (fun ω ↦ probCharDual u (Y t ω - Y s ω) *
      probCharDual v (J t ω - J s ω)) P :=
    .of_bound ((hiY s t).aestronglyMeasurable.mul (hiJ s t).aestronglyMeasurable) 1
      (.of_forall fun _ ↦ by simp)
  refine eq_of_norm_sub_le_zero (le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using (tendsto_sum_integral_norm_mul_norm hY hJ hYcad hCcad hCint hCJ hdisj u v
      hab).add (tendsto_sum_integral_norm_mul_integral_norm hY hJ hYc hCint hCJ u v hab)) ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  -- Over each cell of the grid the three expectations multiply, by independence of the increments.
  have hind := hYJ.nat (monotone_gridPoint a b n)
  have hprod {φ : E × F → ℂ} (hφ : Measurable φ)
      (hφ1 : ∀ i, Integrable (fun ω ↦ φ (Y (gridPoint a b n (i + 1)) ω - Y (gridPoint a b n i) ω,
        J (gridPoint a b n (i + 1)) ω - J (gridPoint a b n i) ω)) P) :
      ∫ ω, ∏ i ∈ Finset.range n, φ (Y (gridPoint a b n (i + 1)) ω - Y (gridPoint a b n i) ω,
        J (gridPoint a b n (i + 1)) ω - J (gridPoint a b n i) ω) ∂P =
      ∏ i ∈ Finset.range n, ∫ ω, φ (Y (gridPoint a b n (i + 1)) ω - Y (gridPoint a b n i) ω,
        J (gridPoint a b n (i + 1)) ω - J (gridPoint a b n i) ω) ∂P := by
    simp only [← Fin.prod_univ_eq_prod_range (n := n)]
    exact ((hind.comp (fun _ ↦ φ) fun _ ↦ hφ).precomp
      Fin.val_injective).integral_fun_prod_eq_prod_integral fun i ↦ (hφ1 i).aestronglyMeasurable
  have hu : Measurable fun p : E × F ↦ probCharDual u p.1 :=
    (probCharDual u).continuous.measurable.comp measurable_fst
  have hv : Measurable fun p : E × F ↦ probCharDual v p.2 :=
    (probCharDual v).continuous.measurable.comp measurable_snd
  have e₁ := hprod (φ := fun p ↦ probCharDual u p.1 * probCharDual v p.2)
    (hu.mul hv) fun i ↦ hiYJ _ _
  have e₂ := hprod hu fun i ↦ hiY _ _
  have e₃ := hprod hv fun i ↦ hiJ _ _
  simp only [Finset.prod_mul_distrib] at e₁
  have hYab (ω : Ω) := prod_range_probCharDual_apply_sub u (fun i ↦ Y (gridPoint a b n i) ω) n
  have hJab (ω : Ω) := prod_range_probCharDual_apply_sub v (fun i ↦ J (gridPoint a b n i) ω) n
  simp only [gridPoint_self hab hn, gridPoint_zero] at hYab hJab
  simp only [hYab, hJab] at e₁ e₂ e₃
  rw [e₁, e₂, e₃, ← Finset.prod_mul_distrib, ← Finset.sum_add_distrib]
  have hle {Z : Ω → ℂ} (hZ : ∀ ω, ‖Z ω‖ ≤ 1) : ‖∫ ω, Z ω ∂P‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (.of_forall hZ)
  refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub _ (fun i _ ↦ hle fun ω ↦ ?_)
    fun i _ ↦ ?_).trans (Finset.sum_le_sum fun i _ ↦
      (hiY _ _).norm_integral_mul_sub_mul_integral_le (hiJ _ _) (hiYJ _ _) 1 1)
  · rw [norm_mul, norm_probCharDual_apply, norm_probCharDual_apply, one_mul]
  · rw [norm_mul, ← one_mul (1 : ℝ)]
    exact mul_le_mul (hle fun _ ↦ (norm_probCharDual_apply u _).le)
      (hle fun _ ↦ (norm_probCharDual_apply v _).le) (norm_nonneg _) zero_le_one

/-- **A pure-jump process is independent of a stochastically continuous process without common
jumps**, when the pair has independent increments. Let `Y` and `J` start at `0` and have jointly
independent increments, with `Y` càdlàg and continuous in probability.
Let `C` be a càdlàg process with integrable values that is nondecreasing, and that grows by at least
`1` over every interval over which `J` changes, such as the number of jumps of a process `J` which
moves only by jumps. If almost surely `Y` and `C` have no common jump time, then the paths of `Y`
and `J` are independent. -/
theorem HasIndepIncrements.indepFun_of_disjoint_jumps [CompleteSpace E] [CompleteSpace F]
    (hYJ : HasIndepIncrements (fun t ω ↦ (Y t ω, J t ω)) P)
    (hY : ∀ t, Measurable (Y t)) (hJ : ∀ t, Measurable (J t))
    (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (hJ0 : ∀ᵐ ω ∂P, J 0 ω = 0)
    (hYc : ∀ t, TendstoInMeasure P Y (𝓝 t) (Y t))
    (hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) (hCcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ C t ω)
    (hCint : ∀ t, Integrable (C t) P)
    (hCJ : ∀ᵐ ω ∂P, ∀ s t, s ≤ t → C s ω ≤ C t ω ∧ (J s ω ≠ J t ω → C s ω + 1 ≤ C t ω))
    (hdisj : ∀ᵐ ω ∂P, ∀ s,
      leftLim (fun t ↦ Y t ω) s = Y s ω ∨ leftLim (fun t ↦ C t ω) s = C s ω) :
    IndepFun (fun ω t ↦ Y t ω) (fun ω t ↦ J t ω) P := by
  have := hYJ.isProbabilityMeasure
  refine hYJ.indepFun_of_indepFun_sub hY hJ hY0 hJ0 fun a b hab ↦ ?_
  have hYm := (hY b).sub (hY a)
  have hJm := (hJ b).sub (hJ a)
  refine (indepFun_iff_charFunDual_prod hYm.aemeasurable hJm.aemeasurable).2 fun L ↦ ?_
  have h := integral_probCharDual_mul hYJ hY hJ hYc hYcad hCcad hCint hCJ hdisj
    (L.comp (.inl ℝ E F)) (L.comp (.inr ℝ E F)) hab
  simp only [charFunDual]
  rw [integral_map hYm.aemeasurable (probCharDual _).continuous.aestronglyMeasurable,
    integral_map hJm.aemeasurable (probCharDual _).continuous.aestronglyMeasurable,
    integral_map (by fun_prop) (probCharDual _).continuous.aestronglyMeasurable]
  refine Eq.trans ?_ h
  congr 1 with ω
  rw [probCharDual_apply, ← L.comp_inl_add_comp_inr]
  simp only [probCharDual_apply, Pi.sub_apply, Complex.ofReal_add, add_mul, Complex.exp_add]

end ProbabilityTheory
