/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.Analysis.Calculus.ContDiff.Scaling
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Compactly supported approximation of smooth Sobolev functions

A smooth function whose classical derivatives through order `k` belong to `Lᵖ` can be
approximated by smooth compactly supported functions, simultaneously in the `Lᵖ` seminorm
of every derivative through order `k`, for every finite `p`. The domain is a finite-dimensional
real normed space, the codomain is a real normed space, and the measure is arbitrary.

The approximations are `χ ((n + 1)⁻¹ • x) • f x`, with a fixed smooth compactly supported
cutoff `χ` equal to one near zero. The Leibniz estimate gives an integrable envelope consisting
of a finite sum of norms of derivatives of `f`. At each point the approximation eventually
agrees with `f` on a neighborhood, so all its derivatives eventually agree there as well.
This is the cutoff step used after smoothing in whole-space Sobolev density arguments.
The approximation holds for functions of finite smoothness `m ≥ k`, with approximants of the same
smoothness. For `Cᵐ` functions, `1 ≤ m`, with value and derivative in `Lᵖ`, the approximants
converge together with their derivatives
(`TauCeti.exists_contDiff_hasCompactSupport_tendsto_eLpNorm_sub_fderiv_sub`). For a sequence of
smooth functions with all derivatives in `Lᵖ`, a diagonal choice of cutoffs gives smooth compactly
supported `u k` that approach the `k`-th function in every derivative
(`TauCeti.exists_seq_contDiff_hasCompactSupport_tendsto_eLpNorm_iteratedFDeriv_sub`). For `C¹`
integrable functions it gives compactly supported `C¹` approximants
converging in `L¹`, with `L¹` norms of the derivatives bounded by `‖Du‖₁`
plus a sequence tending to zero
(`TauCeti.exists_contDiff_hasCompactSupport_tendsto_eLpNorm_fderiv`). An open-set form
(`TauCeti.tendsto_eLpNorm_iteratedFDeriv_cutoff_sub_of_isOpen`) proves convergence in
`Lᵖ(μ.restrict U)` when `f` is only `Cᵏ` on an open set `U ⊆ E`.
The statements here concern classical derivatives; no identification with a bundled weak
Sobolev space is asserted.

## References

L. C. Evans, *Partial Differential Equations*, §5.3.1. The derivative estimate uses Mathlib's
`norm_iteratedFDeriv_smul_le` and `iteratedFDeriv_comp_const_smul`.

The expanding-cutoff construction and the compactly supported bump's derivative bounds are
adapted from `SchwartzMap.tendsto_smulLeftCLM_comp_inv_smul_atTop` in
`TauCeti/Analysis/Distribution/SchwartzSpace/Cutoff.lean`. Its positive-order derivative scaling
estimate is shared via `TauCeti.norm_iteratedFDeriv_comp_inv_smul_sub_const_le`.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory
open scoped ContDiff ENNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On an open set `U`, the `k`-th derivative of `(χ (n⁻¹ • ·) - 1) • f` for `1 ≤ n` is bounded
pointwise by the Leibniz sum in the derivatives of `f` and bounds `B i` on `χ`. -/
private theorem norm_iteratedFDeriv_cutoff_sub_le_of_isOpen {U : Set E} (hU : IsOpen U)
    {χ : E → ℝ} {f : E → F} {k : ℕ} (hχ : ContDiff ℝ k χ) {B : ℕ → ℝ}
    (hB : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B i) (hf : ContDiffOn ℝ k f U)
    {n : ℝ} (hn : 1 ≤ n) {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ k (fun y ↦ (χ (n⁻¹ • y) - 1) • f y) x‖ ≤
      ‖∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (1 + B i) * ‖iteratedFDeriv ℝ (k - i) f x‖‖ := by
  rw [← iteratedFDerivWithin_of_isOpen k hU hx]
  refine (norm_iteratedFDerivWithin_smul_le
    (((hχ.comp (contDiff_const_smul _)).sub contDiff_const).contDiffOn) hf
    hU.uniqueDiffOn hx le_rfl).trans ?_
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (le_abs_self _)
  rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (k - i) hU hx]
  have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hd := norm_iteratedFDeriv_comp_inv_smul_sub_const_le_add_norm (hB i hi') hn 1 x
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by simpa [add_comm] using hd)
      (Nat.cast_nonneg _)) (norm_nonneg _)

/-- Expanding cutoffs approximate the `k`-th classical derivative of a function that is `Cᵏ` on an
open set `U` in `Lᵖ(μ.restrict U)`. The scale `r` may tend to infinity along any filter. Only the
derivatives up to the requested order need to belong to `Lᵖ(μ.restrict U)`. -/
theorem tendsto_eLpNorm_iteratedFDeriv_cutoff_sub_of_isOpen
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : Measure E} {U : Set E} (hU : IsOpen U) {p : ENNReal} (hp : p ≠ ⊤)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop)
    {χ : E → ℝ} {f : E → F} {k : ℕ} (hχ : ContDiff ℝ k χ)
    (hχ1 : χ =ᶠ[𝓝 0] 1) {B : ℕ → ℝ}
    (hB : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B i)
    (hf : ContDiffOn ℝ k f U)
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) p (μ.restrict U)) :
    Tendsto (fun n ↦ eLpNorm
      (iteratedFDeriv ℝ k (fun x ↦ χ ((r n)⁻¹ • x) • f x) -
        iteratedFDeriv ℝ k f) p (μ.restrict U)) l (𝓝 0) := by
  suffices h : Tendsto (fun R : ℝ ↦ eLpNorm
      (iteratedFDeriv ℝ k (fun x ↦ χ (R⁻¹ • x) • f x) -
        iteratedFDeriv ℝ k f) p (μ.restrict U)) atTop (𝓝 0) from h.comp hr
  let error (n : ℝ) : E → F := fun x ↦ (χ (n⁻¹ • x) - 1) • f x
  have hsmooth (n : ℝ) : ContDiffOn ℝ k (error n) U :=
    (((hχ.comp (contDiff_const_smul _)).sub contDiff_const).contDiffOn).smul hf
  have herr (n : ℝ) {x : E} (hx : x ∈ U) :
      iteratedFDeriv ℝ k (error n) x =
        iteratedFDeriv ℝ k (fun y ↦ χ (n⁻¹ • y) • f y) x - iteratedFDeriv ℝ k f x := by
    have hfx : ContDiffAt ℝ k f x := hf.contDiffAt (hU.mem_nhds hx)
    simp only [error, sub_smul, one_smul]
    exact fun_iteratedFDeriv_sub_apply
      (((hχ.comp (contDiff_const_smul _)).contDiffAt).smul hfx) hfx
  have hbmem : MemLp (fun x ↦ ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (1 + B i) * ‖iteratedFDeriv ℝ (k - i) f x‖) p (μ.restrict U) :=
    memLp_finsetSum _ fun i _ ↦
      (hmem (k - i) (Nat.sub_le _ _)).norm.const_smul ((k.choose i : ℝ) * (1 + B i))
  -- The expanding region where the cutoff is one gives eventual local agreement.
  have hlim (x : E) : ∀ᶠ n in atTop, iteratedFDeriv ℝ k (error n) x = 0 := by
    have ht : Tendsto (fun n : ℝ ↦ n⁻¹ • x) atTop (𝓝 0) := by
      simpa only [zero_smul] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const x
    filter_upwards [ht.eventually (eventually_eventually_nhds.2 hχ1)] with n hn
    have heq : error n =ᶠ[𝓝 x] 0 := by
      filter_upwards [(continuous_const_smul (n⁻¹ : ℝ)).continuousAt.eventually hn] with y hy
      simp only [error, hy, Pi.one_apply, sub_self, zero_smul, Pi.zero_apply]
    simpa only [iteratedFDeriv_zero, Pi.zero_apply] using
      (heq.iteratedFDeriv ℝ k).eq_of_nhds
  -- Dominated convergence on `U` applies to the full derivative error, including order zero.
  have ht := tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) (g := 0) hp
    (Eventually.of_forall fun n ↦
      (ContinuousOn.continuousOn_iteratedFDeriv (hsmooth n) hU le_rfl).aestronglyMeasurable
        hU.measurableSet)
    hbmem
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      simpa only [ofReal_norm, Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul] using
        ENNReal.ofReal_le_ofReal (norm_iteratedFDeriv_cutoff_sub_le_of_isOpen hU hχ hB hf hn hx))
    (Eventually.of_forall fun x ↦ (tendsto_congr' (hlim x)).mpr tendsto_const_nhds)
  refine ht.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, herr n hx]

/-- Expanding cutoffs approximate the `k`-th classical derivative of a `Cᵏ` function in `Lᵖ`.
The scale `r` may tend to infinity along any filter. Only the derivatives up to the requested
order need to be integrable; the measure need not be translation invariant. -/
theorem tendsto_eLpNorm_iteratedFDeriv_cutoff_sub
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : Measure E} {p : ENNReal} (hp : p ≠ ⊤)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop)
    {χ : E → ℝ} {f : E → F} {k : ℕ} (hχ : ContDiff ℝ k χ)
    (hχ1 : χ =ᶠ[𝓝 0] 1) {B : ℕ → ℝ}
    (hB : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B i)
    (hf : ContDiff ℝ k f) (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) p μ) :
    Tendsto (fun n ↦ eLpNorm
      (iteratedFDeriv ℝ k (fun x ↦ χ ((r n)⁻¹ • x) • f x) -
        iteratedFDeriv ℝ k f) p μ) l (𝓝 0) := by
  simpa only [Measure.restrict_univ] using
    tendsto_eLpNorm_iteratedFDeriv_cutoff_sub_of_isOpen isOpen_univ hp hr hχ hχ1 hB hf.contDiffOn
      (by simpa only [Measure.restrict_univ] using hmem)

/-- Multiplication by a `Cᵏ` scalar function with bounded derivatives preserves `Lᵖ`
integrability of the `k`-th classical derivative, provided every derivative of the second
factor through order `k` belongs to `Lᵖ`. -/
theorem memLp_iteratedFDeriv_smul_of_bounded
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : Measure E} {p : ENNReal} {χ : E → ℝ} {f : E → F} {k : ℕ}
    (hχ : ContDiff ℝ k χ) {B : ℕ → ℝ}
    (hB : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B i)
    (hf : ContDiff ℝ k f) (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) p μ) :
    MemLp (iteratedFDeriv ℝ k (fun x ↦ χ x • f x)) p μ := by
  have hbmem : MemLp (fun x ↦ ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * B i * ‖iteratedFDeriv ℝ (k - i) f x‖) p μ := by
    apply memLp_finsetSum
    intro i _
    exact (hmem (k - i) (Nat.sub_le _ _)).norm.const_smul ((k.choose i : ℝ) * B i)
  refine hbmem.mono' ((hχ.smul hf).continuous_iteratedFDeriv le_rfl
    |>.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  exact (norm_iteratedFDeriv_smul_le hχ hf x le_rfl).trans
    (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x)
        (Nat.cast_nonneg _)) (norm_nonneg _))

/-- A `Cᵐ` function with `Lᵖ` classical derivatives through order `k ≤ m` admits `Cᵐ`
compactly supported approximations bounded in norm by `‖f x‖`, converging pointwise to `f`, and
converging in the `Lᵖ` seminorm of every derivative through order `k`. The same approximation
sequence works for all orders through `k`. -/
theorem exists_contDiff_hasCompactSupport_approximation_norm_le
    [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {p : ENNReal} (hp : p ≠ ⊤)
    {m : ℕ∞} {f : E → F} (hf : ContDiff ℝ m f) (k : ℕ) (hk : (k : ℕ∞) ≤ m)
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) p μ) :
    ∃ g : ℕ → E → F,
      (∀ n, ContDiff ℝ m (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ n x, ‖g n x‖ ≤ ‖f x‖) ∧
      (∀ n i, i ≤ k → MemLp (iteratedFDeriv ℝ i (g n)) p μ) ∧
      (∀ i ≤ k, Tendsto (fun n ↦
        eLpNorm (iteratedFDeriv ℝ i (g n) - iteratedFDeriv ℝ i f) p μ) atTop (𝓝 0)) ∧
      ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbdd (i : ℕ) : ∃ B, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B :=
    (χ.contDiff.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (χ.hasCompactSupport.iteratedFDeriv i)
  choose B hB using hbdd
  have hscaled (n i : ℕ) (x : E) :
      ‖iteratedFDeriv ℝ i (fun y ↦ χ (((n : ℝ) + 1)⁻¹ • y)) x‖ ≤ B i := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [iteratedFDeriv_comp_const_smul _ (χ.contDiff.of_le (mod_cast le_top)),
      norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg hn.le]
    have hpow : (((n : ℝ) + 1)⁻¹) ^ i ≤ 1 :=
      pow_le_one₀ (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    simpa only [one_mul] using mul_le_mul hpow (hB i _) (norm_nonneg _) zero_le_one
  have hfk (i : ℕ) (hi : i ≤ k) : ContDiff ℝ i f :=
    hf.of_le (by exact_mod_cast (Nat.cast_le.2 hi).trans hk)
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ ↦ by linarith) tendsto_natCast_atTop_atTop
  refine ⟨fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x) • f x, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(χ.contDiff.comp (contDiff_const_smul _)).smul hf,
      (χ.hasCompactSupport.comp_smul (by positivity : ((n : ℝ) + 1)⁻¹ ≠ 0)).smul_right⟩
  · intro n x
    rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  · intro n i hi
    exact memLp_iteratedFDeriv_smul_of_bounded
      ((χ.contDiff.comp (contDiff_const_smul _)).of_le (mod_cast le_top))
      (fun j _ x ↦ hscaled n j x) (hfk i hi)
      (fun j hj ↦ hmem j (hj.trans hi))
  · intro i hi
    exact tendsto_eLpNorm_iteratedFDeriv_cutoff_sub hp hr
      (χ.contDiff.of_le (mod_cast le_top)) χ.eventuallyEq_one
      (fun j _ x ↦ hB j x) (hfk i hi)
      (fun j hj ↦ hmem j (hj.trans hi))
  · intro x
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_smul] using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hr).smul_const x
    refine (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [ht.eventually χ.eventuallyEq_one] with n hn
    simp only [hn, Pi.one_apply, one_smul]

/-- **Diagonal cutoffs of a sequence of smooth functions.** If every `f k` is smooth with all its
classical derivatives in `Lᵖ`, `p < ∞`, then there are smooth compactly supported `u k` such that
`D^i (u k) - D^i (f k) → 0` in `Lᵖ` for every order `i`. -/
theorem exists_seq_contDiff_hasCompactSupport_tendsto_eLpNorm_iteratedFDeriv_sub
    [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {p : ENNReal} (hp : p ≠ ⊤) {f : ℕ → E → F} (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (hmem : ∀ k i, MemLp (iteratedFDeriv ℝ i (f k)) p μ) :
    ∃ u : ℕ → E → F, (∀ k, ContDiff ℝ ∞ (u k) ∧ HasCompactSupport (u k)) ∧
      ∀ i, Tendsto (fun k ↦
        eLpNorm (iteratedFDeriv ℝ i (u k) - iteratedFDeriv ℝ i (f k)) p μ) atTop (𝓝 0) := by
  -- Cut off `f k` to accuracy `1 / k` in every derivative of order at most `k`.
  have hcut (k : ℕ) : ∃ w : E → F, (ContDiff ℝ ∞ w ∧ HasCompactSupport w) ∧ ∀ i ≤ k,
      eLpNorm (iteratedFDeriv ℝ i w - iteratedFDeriv ℝ i (f k)) p μ < (k : ENNReal)⁻¹ := by
    obtain ⟨h, hh, -, -, hlim, -⟩ := exists_contDiff_hasCompactSupport_approximation_norm_le hp
      (hf k) k (by exact_mod_cast le_top) fun i _ ↦ hmem k i
    obtain ⟨r, hr⟩ := ((Finset.range (k + 1)).eventually_all.2 fun i hi ↦
      (hlim i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).eventually
        (gt_mem_nhds (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)))).exists
    exact ⟨h r, hh r, fun i hi ↦ hr i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))⟩
  choose u hu hclose using hcut
  exact ⟨u, hu, fun i ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (.of_forall fun _ ↦ zero_le)
    (eventually_atTop.2 ⟨i, fun k hk ↦ (hclose k i hk).le⟩)⟩

/-- A `Cᵐ` function `f`, `1 ≤ m`, such that `f` and its derivative lie in `Lᵖ` admits `Cᵐ`
compactly supported approximations `g n` with `g n → f` and `fderiv ℝ (g n) → fderiv ℝ f` in the
`Lᵖ` seminorm. -/
theorem exists_contDiff_hasCompactSupport_tendsto_eLpNorm_sub_fderiv_sub
    [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {p : ENNReal} (hp : p ≠ ⊤)
    {m : ℕ∞} {f : E → F} (hf : ContDiff ℝ m f) (hm : 1 ≤ m)
    (hfp : MemLp f p μ) (hdf : MemLp (fderiv ℝ f) p μ) :
    ∃ g : ℕ → E → F, (∀ n, ContDiff ℝ m (g n) ∧ HasCompactSupport (g n)) ∧
      Tendsto (fun n ↦ eLpNorm (g n - f) p μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fderiv ℝ (g n) - fderiv ℝ f) p μ) atTop (𝓝 0) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hm)
  have hmem := memLp_iteratedFDeriv_le_one (𝕜 := ℝ) hfp hdf
  obtain ⟨g, hg, -, -, hlim, -⟩ := exists_contDiff_hasCompactSupport_approximation_norm_le hp hf 1
    (by exact_mod_cast hm) hmem
  have hg1 (n : ℕ) : ContDiff ℝ 1 (g n) := (hg n).1.of_le (by exact_mod_cast hm)
  refine ⟨g, hg, (hlim 0 zero_le_one).congr fun n ↦ ?_, (hlim 1 le_rfl).congr fun n ↦ ?_⟩
  · refine eLpNorm_congr_norm_ae
      (((hg1 n).continuous_iteratedFDeriv (by simp)).sub
        (hf1.continuous_iteratedFDeriv (by simp))).aestronglyMeasurable
      ((hg1 n).continuous.sub hf1.continuous).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simp only [iteratedFDeriv_zero_eq_comp, Pi.sub_apply, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]
  · refine eLpNorm_congr_norm_ae
      (((hg1 n).continuous_iteratedFDeriv le_rfl).sub
        (hf1.continuous_iteratedFDeriv le_rfl)).aestronglyMeasurable
      (((hg1 n).continuous_fderiv one_ne_zero).sub
        (hf1.continuous_fderiv one_ne_zero)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Pi.sub_apply, ← iteratedFDeriv_sub_apply (hg1 n).contDiffAt hf1.contDiffAt,
      norm_iteratedFDeriv_one, Pi.sub_apply, fderiv_sub ((hg1 n).differentiable one_ne_zero x)
      (hf1.differentiable one_ne_zero x)]

/-- A `C¹` integrable function has compactly supported `C¹` approximations `g n` that converge to
it in `L¹`, with `L¹` norms of the derivatives at most `‖Du‖₁ + ε n` for a sequence `ε n → 0`. Here
`‖Du‖₁` may be infinite. -/
theorem exists_contDiff_hasCompactSupport_tendsto_eLpNorm_fderiv
    [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    {u : E → F} (hu : ContDiff ℝ 1 u) (hi : Integrable u μ) :
    ∃ (g : ℕ → E → F) (ε : ℕ → ℝ≥0∞), (∀ n, ContDiff ℝ 1 (g n)) ∧
      (∀ n, HasCompactSupport (g n)) ∧ Tendsto (fun n => eLpNorm (g n - u) 1 μ) atTop (𝓝 0) ∧
      Tendsto ε atTop (𝓝 0) ∧
      ∀ n, eLpNorm (fderiv ℝ (g n)) 1 μ ≤ eLpNorm (fderiv ℝ u) 1 μ + ε n := by
  rcases eq_or_ne (eLpNorm (fderiv ℝ u) 1 μ) ⊤ with htop | htop
  · -- The bound on the derivatives holds trivially.
    obtain ⟨g, hg, -, -, hlim, -⟩ := exists_contDiff_hasCompactSupport_approximation_norm_le
      (μ := μ) ENNReal.one_ne_top hu 0 (by simp) fun i hi0 ↦ by
        rw [Nat.le_zero.1 hi0]
        exact (memLp_one_iff_integrable.2 hi).congr_norm
          (hu.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
          (.of_forall fun x ↦ (norm_iteratedFDeriv_zero).symm)
    refine ⟨g, 0, fun n ↦ (hg n).1, fun n ↦ (hg n).2, (hlim 0 le_rfl).congr fun n ↦ ?_,
      tendsto_const_nhds, by simp [htop]⟩
    refine eLpNorm_congr_norm_ae
      (((hg n).1.continuous_iteratedFDeriv (by simp)).sub
        (hu.continuous_iteratedFDeriv (by simp))).aestronglyMeasurable
      ((hg n).1.continuous.sub hu.continuous).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simp only [iteratedFDeriv_zero_eq_comp, Pi.sub_apply, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]
  obtain ⟨g, hg, hval, hlim⟩ := exists_contDiff_hasCompactSupport_tendsto_eLpNorm_sub_fderiv_sub
    (μ := μ) ENNReal.one_ne_top hu le_rfl (memLp_one_iff_integrable.2 hi)
    ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 htop.lt_top)
  refine ⟨g, _, fun n => (hg n).1, fun n => (hg n).2, hval, hlim, fun n => ?_⟩
  rw [add_comm]
  simpa using eLpNorm_add_le (μ := μ)
    (f := fderiv ℝ (g n) - fderiv ℝ u) (g := fderiv ℝ u) le_rfl

end TauCeti
