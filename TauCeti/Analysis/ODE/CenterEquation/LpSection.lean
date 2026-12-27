/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.CenterEquation.WeightedSpace
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.MeasureTheory.Function.Lp.BoundedFactor
import TauCeti.MeasureTheory.Function.Lp.Exhaustion

/-!
# Sections of the weighted target space of a degenerate end

The weighted target space `L_u` of a degenerate end (`TauCeti.DegenerateEndWeight.weightedLp`) is
the completion of the compactly supported smooth sections `η : ℝ → E` in the norm

`‖η‖_{L_u} = ‖σ^{1/2} η‖_{L^q} + ‖σ P η‖_{L^q}`,

realized as the closure of the embedded test functions in a sum of two copies of `L^q(ℝ, E)`. The
sections that an affine chart at a degenerate end sends into `L_u`, such as the residual of a
reference germ and the nonlinear remainder of the section, are neither smooth nor compactly
supported. This file shows that, for `q < ∞` and `E` complete, `L_u` is the whole weighted space:
every section `η` with `σ^{1/2} η` and `σ P η` in `L^q` defines an element of `L_u`
(`TauCeti.DegenerateEndWeight.mem_weightedLp_of_ae_eq`,
`TauCeti.DegenerateEndWeight.ofMemLp`), whose norm is the weighted expression above
(`TauCeti.DegenerateEndWeight.norm_ofMemLp`), and every element of `L_u` arises this way
(`TauCeti.DegenerateEndWeight.exists_eq_ofMemLp`).

The proof approximates in two steps. A section vanishing outside a compact interval `[-a, a]` lies
in `L^q`, since `σ^{-1/2}` is bounded there, so test functions supported in `(-a - 1, a + 1)`
approximate it in `L^q` (`TestFunction.exists_seq_tendsto_eLpNorm_sub`); since `σ^{1/2}`
and `σ P` are bounded on `[-a - 1, a + 1]`, they approximate it in `L_u` too
(`MeasureTheory.eLpNorm_apply_sub_apply_le_mul_eLpNorm_restrict`). A general section is
the `L_u`-limit of its truncations to `[-n, n]`
(`TauCeti.tendsto_eLpNorm_indicator_closedBall_sub`).

## Main definitions

* `TauCeti.DegenerateEndWeight.ofMemLp`: a section with `σ^{1/2} η` and `σ P η` in `L^q`, as an
  element of `L_u`.

## Main results

* `TauCeti.DegenerateEndWeight.mem_weightedLp_of_ae_eq`: a pair of classes of the weighted
  components of a section lies in `L_u`.
* `TauCeti.DegenerateEndWeight.exists_eq_ofMemLp`: conversely, every element of `L_u` is
  `TauCeti.DegenerateEndWeight.ofMemLp` of a section.
* `TauCeti.DegenerateEndWeight.coeFn_weightedLp_apply_one`: the second component of an element of
  `L_u` is `σ P σ^{-1/2}` of the first.
* `TauCeti.DegenerateEndWeight.ext_apply_zero`: an element of `L_u` is determined by its first
  component.
* `TauCeti.DegenerateEndWeight.ofMemLp_congr_ae`, `TauCeti.DegenerateEndWeight.ofMemLp_zero`,
  `TauCeti.DegenerateEndWeight.ofMemLp_add`, `TauCeti.DegenerateEndWeight.ofMemLp_sub`,
  `TauCeti.DegenerateEndWeight.ofMemLp_smul`: `ofMemLp` only depends on the almost everywhere
  class of the section, and is linear.
* `TauCeti.DegenerateEndWeight.norm_ofMemLp`, `TauCeti.DegenerateEndWeight.norm_ofMemLp_sub`: the
  norm of `L_u` on such sections and their differences.
* `TauCeti.DegenerateEndWeight.ofMemLp_eq_toWeightedLp`: on test functions, `ofMemLp` is the
  inclusion `TauCeti.DegenerateEndWeight.toWeightedLp`.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace Distributions Set
open scoped ENNReal Topology

namespace TauCeti

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : DegenerateEndWeight E)
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- The test functions on the line. -/
local notation:max "𝓓ℝ" => 𝓓((⊤ : Opens ℝ), E)

/-- The section `σ P η` is almost everywhere strongly measurable when `η` is. -/
theorem aestronglyMeasurable_weight_smul_proj {η : ℝ → E}
    (hη : AEStronglyMeasurable η volume) :
    AEStronglyMeasurable (fun s ↦ w.weight s • w.proj s (η s)) volume :=
  w.contDiff_weight.continuous.aestronglyMeasurable.smul <| by
    simpa using (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
      w.contDiff_proj.continuous.aestronglyMeasurable hη

/-- A section whose weighted component `σ^{1/2} η` is almost everywhere strongly measurable is
itself almost everywhere strongly measurable, since `σ^{-1/2}` is continuous. -/
theorem aestronglyMeasurable_of_sqrt_weight_smul {η : ℝ → E}
    (hη : AEStronglyMeasurable (fun s ↦ √(w.weight s) • η s) volume) :
    AEStronglyMeasurable η volume := by
  refine ((w.contDiff_sqrt_weight.continuous.inv₀ fun s ↦
    (w.sqrt_weight_pos s).ne').aestronglyMeasurable.smul hη).congr (ae_of_all _ fun s ↦ ?_)
  simp [smul_smul, inv_mul_cancel₀ (w.sqrt_weight_pos s).ne']

omit [Fact (1 ≤ q)] in
/-- A section vanishing outside `[-a, a]` with `σ^{1/2} η` in `L^q` lies in `L^q`, since
`σ^{-1/2}` is bounded on `[-a, a]`. -/
private theorem memLp_of_sqrt_weight_smul {η : ℝ → E} {a : ℝ} (hηa : ∀ s ∉ Icc (-a) a, η s = 0)
    (hg : MemLp (fun s ↦ √(w.weight s) • η s) q volume) : MemLp η q volume := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn
    (w.contDiff_sqrt_weight.continuous.inv₀ fun s ↦ (w.sqrt_weight_pos s).ne').continuousOn
  refine hg.of_le_mul (c := |C|) (w.aestronglyMeasurable_of_sqrt_weight_smul
    hg.aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
  by_cases hs : s ∈ Icc (-a) a
  · calc ‖η s‖ = ‖(√(w.weight s))⁻¹ • (√(w.weight s) • η s)‖ := by
          rw [smul_smul, inv_mul_cancel₀ (w.sqrt_weight_pos s).ne', one_smul]
      _ ≤ |C| * ‖√(w.weight s) • η s‖ := by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right ((hC s hs).trans (le_abs_self C)) (norm_nonneg _)
  · rw [hηa s hs, norm_zero]
    positivity

/-- **Sections of bounded support.** If `η` vanishes outside `[-a, a]`, the pair of classes of its
weighted components `σ^{1/2} η` and `σ P η` lies in `L_u`: test functions supported in
`(-a - 1, a + 1)` approximate `η` in `L^q`, and the weights are bounded on `[-a - 1, a + 1]`. -/
private theorem mem_weightedLp_of_ae_eq_of_eq_zero [CompleteSpace E] (hq : q ≠ ⊤) {η : ℝ → E}
    {a : ℝ} (hηa : ∀ s ∉ Icc (-a) a, η s = 0)
    {x : PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ))}
    (h₀ : x 0 =ᵐ[volume] fun s ↦ √(w.weight s) • η s)
    (h₁ : x 1 =ᵐ[volume] fun s ↦ w.weight s • w.proj s (η s)) :
    x ∈ w.weightedLp q := by
  have hη : MemLp η q volume := w.memLp_of_sqrt_weight_smul q hηa ((Lp.memLp (x 0)).ae_eq h₀)
  -- test functions on `Ω = (-a - 1, a + 1)` approximating `η` in `L^q(Ω)`
  set Ω : Opens ℝ := ⟨Ioo (-a - 1) (a + 1), isOpen_Ioo⟩
  obtain ⟨φ, hφ⟩ := TestFunction.exists_seq_tendsto_eLpNorm_sub (n := ⊤) (Ω := Ω)
    (μ := (volume : Measure ℝ)) hq (MemLp.restrict _ hη)
  let ψ : ℕ → 𝓓ℝ := fun k ↦ TestFunction.monoCLM ℝ (φ k)
  have hψ (k : ℕ) : ⇑(ψ k) = φ k := by simp [ψ, TestFunction.monoCLM_apply]
  have hφη (k : ℕ) (s : ℝ) (hs : s ∉ Ioo (-a - 1) (a + 1)) : φ k s = η s := by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hs ((φ k).tsupport_subset h),
      hηa s fun h ↦ hs (Icc_subset_Ioo (by linarith) (by linarith) h)]
  -- the weights are bounded on `[-a - 1, a + 1]`, so the error in `L^q(Ω)` controls `L_u`
  have hb {T : ℝ → E →L[ℝ] E} (hT : Continuous T) : ∃ C : ℝ, ∀ k,
      eLpNorm (fun s ↦ T s (φ k s) - T s (η s)) q volume ≤
        ENNReal.ofReal C * eLpNorm (⇑(φ k) - η) q (volume.restrict Ω) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -a - 1) (b := a + 1)).exists_bound_of_continuousOn
      hT.continuousOn
    exact ⟨C, fun k ↦ eLpNorm_apply_sub_apply_le_mul_eLpNorm_restrict hT.aestronglyMeasurable
      (φ k).continuous.aestronglyMeasurable hη.aestronglyMeasurable (hφη k)
      fun s hs ↦ hC s (Ioo_subset_Icc_self hs)⟩
  obtain ⟨C₀, hC₀⟩ := hb (T := fun s ↦ √(w.weight s) • ContinuousLinearMap.id ℝ E)
    (w.contDiff_sqrt_weight.continuous.smul continuous_const)
  obtain ⟨C₁, hC₁⟩ := hb (T := fun s ↦ w.weight s • w.proj s)
    (w.contDiff_weight.continuous.smul w.contDiff_proj.continuous)
  have hlim (C : ℝ) : Tendsto (fun k ↦ (ENNReal.ofReal C *
      eLpNorm (⇑(φ k) - η) q (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hφ (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  -- the embeddings of the test functions converge to `x`
  refine (w.mem_weightedLp_iff q).2 <| mem_closure_of_tendsto (b := (atTop : Filter ℕ))
    (f := fun k ↦ w.weightedLpEmbedding q (ψ k)) ?_ (Eventually.of_forall fun k ↦ mem_range_self _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun k ↦
      (ENNReal.ofReal C₀ * eLpNorm (⇑(φ k) - η) q (volume.restrict Ω)).toReal +
        (ENNReal.ofReal C₁ * eLpNorm (⇑(φ k) - η) q (volume.restrict Ω)).toReal)
    (fun k ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using (hlim C₀).add (hlim C₁))
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
    weightedLpEmbedding_apply_zero, weightedLpEmbedding_apply_one,
    TestFunction.norm_ambientToLp_sub_of_ae_eq (.of_eq (w.coe_sqrtWeightSMul (ψ k))) h₀,
    TestFunction.norm_ambientToLp_sub_of_ae_eq (.of_eq (funext fun s ↦ by
      rw [weightSMul_apply, projApply_apply])) h₁, hψ]
  have hfin : eLpNorm (⇑(φ k) - η) q (volume.restrict Ω) ≠ ⊤ :=
    ((((φ k).continuous.memLp_of_hasCompactSupport (φ k).hasCompactSupport).restrict _).sub
      (MemLp.restrict _ hη)).eLpNorm_ne_top
  refine add_le_add (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) ?_)
    (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) ?_)
  · simpa only [Pi.sub_def, smul_apply, ContinuousLinearMap.id_apply] using hC₀ k
  · simpa only [Pi.sub_def, smul_apply] using hC₁ k

variable {q} in
/-- **The second component of an element of `L_u` is determined by the first.** For `x = (x₀, x₁)`
in `L_u`, `x₁ = σ P (σ^{-1/2} x₀)` almost everywhere. Along a subsequence, both components of the
embedded test functions converging to `x` converge almost everywhere, so `σ P` of the limit
`σ^{-1/2} x₀` of the test functions is `x₁`. -/
theorem coeFn_weightedLp_apply_one (x : w.weightedLp q) :
    (x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 1 =ᵐ[volume] fun s ↦
      w.weight s • w.proj s ((√(w.weight s))⁻¹ •
        (x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s) := by
  obtain ⟨x, hx⟩ := x
  -- test functions `φ k` whose embeddings converge to `x`
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 ((w.mem_weightedLp_iff q).1 hx)
  choose φ hφ using hy
  have hc (i : Fin 2) : Tendsto (fun k ↦ y k i) atTop (𝓝 (x i)) :=
    ((PiLp.continuous_apply 1 _ i).tendsto x).comp hyx
  -- a subsequence along which both components converge almost everywhere
  obtain ⟨n₀, hn₀, hae₀⟩ := (tendstoInMeasure_of_tendsto_Lp (hc 0)).exists_seq_tendsto_ae
  obtain ⟨n₁, hn₁, hae₁⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((hc 1).comp hn₀.tendsto_atTop)).exists_seq_tendsto_ae
  have hrep : ∀ᵐ s ∂volume, ∀ k, (y k 0 : ℝ → E) s = √(w.weight s) • φ k s ∧
      (y k 1 : ℝ → E) s = w.weight s • w.proj s (φ k s) := by
    refine ae_all_iff.2 fun k ↦ ?_
    rw [← hφ k, weightedLpEmbedding_apply_zero, weightedLpEmbedding_apply_one]
    filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
        (w.sqrtWeightSMul (φ k)),
      TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
        (w.weightSMul (w.projApply (φ k)))] with s hs₀ hs₁
    exact ⟨hs₀.trans (w.sqrtWeightSMul_apply _ s), by rw [hs₁, weightSMul_apply, projApply_apply]⟩
  -- the limit of the second components is `σ P (σ^{-1/2} x₀)`
  filter_upwards [hrep, hae₀, hae₁] with s hs hs₀ hs₁
  have hφs : Tendsto (fun k ↦ φ (n₀ (n₁ k)) s) atTop
      (𝓝 ((√(w.weight s))⁻¹ • (x 0 : ℝ → E) s)) := by
    refine ((hs₀.comp hn₁.tendsto_atTop).const_smul (√(w.weight s))⁻¹).congr fun k ↦ ?_
    simp [(hs (n₀ (n₁ k))).1, smul_smul, inv_mul_cancel₀ (w.sqrt_weight_pos s).ne']
  refine tendsto_nhds_unique hs₁ ((((w.proj s).continuous.const_smul (w.weight s)).tendsto
    _).comp hφs |>.congr fun k ↦ ?_)
  exact ((hs (n₀ (n₁ k))).2).symm

variable {q} in
/-- **An element of `L_u` is determined by its first component**, the class of `σ^{1/2} η`, since
the weight is positive. -/
theorem ext_apply_zero {x y : w.weightedLp q}
    (h : (x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 =
      (y : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0) : x = y := by
  refine Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨h, Lp.ext ?_⟩))
  refine (w.coeFn_weightedLp_apply_one x).trans ?_
  rw [h]
  exact (w.coeFn_weightedLp_apply_one y).symm

variable [CompleteSpace E]

/-- **`L_u` is the weighted `L^q` space.** Let `E` be complete and `q < ∞`. If `x = (x₀, x₁)` is a
pair of classes in `L^q` of the weighted components `σ^{1/2} η` and `σ P η` of a section `η`, then
`x` lies in `L_u`: it is the limit of the embeddings of test functions. -/
theorem mem_weightedLp_of_ae_eq (hq : q ≠ ⊤) {η : ℝ → E}
    {x : PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ))}
    (h₀ : x 0 =ᵐ[volume] fun s ↦ √(w.weight s) • η s)
    (h₁ : x 1 =ᵐ[volume] fun s ↦ w.weight s • w.proj s (η s)) :
    x ∈ w.weightedLp q := by
  have hg₀ : MemLp (fun s ↦ √(w.weight s) • η s) q volume := (Lp.memLp (x 0)).ae_eq h₀
  have hg₁ : MemLp (fun s ↦ w.weight s • w.proj s (η s)) q volume := (Lp.memLp (x 1)).ae_eq h₁
  -- the truncations `1_{[-n, n]} η` lie in `L_u`, as sections of bounded support
  set K : ℕ → Set ℝ := fun n ↦ Metric.closedBall 0 n
  have hm₀ (n : ℕ) := MemLp.indicator (s := K n) measurableSet_closedBall.nullMeasurableSet hg₀
  have hm₁ (n : ℕ) := MemLp.indicator (s := K n) measurableSet_closedBall.nullMeasurableSet hg₁
  set y : ℕ → PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) := fun n ↦
    WithLp.toLp 1 ![(hm₀ n).toLp _, (hm₁ n).toLp _]
  have hy (n : ℕ) : y n ∈ w.weightedLp q := by
    refine w.mem_weightedLp_of_ae_eq_of_eq_zero q hq (η := (K n).indicator η) (a := n)
      (fun s hs ↦ indicator_of_notMem (by simpa [K, Real.closedBall_eq_Icc] using hs) η)
      ((hm₀ n).coeFn_toLp.trans (.of_eq ?_))
      ((hm₁ n).coeFn_toLp.trans (.of_eq ?_)) <;>
    · ext s
      by_cases hs : s ∈ K n <;> simp [hs]
  -- the truncations converge to `x`, by dominated convergence
  have hto {f : ℝ → E} (hf : MemLp f q volume) := (ENNReal.tendsto_toReal
    ENNReal.zero_ne_top).comp (tendsto_eLpNorm_indicator_closedBall_sub hq hf 0)
  refine (w.isClosed_weightedLp q).mem_of_tendsto (b := atTop) (f := y) ?_
    (Eventually.of_forall hy)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ((hto hg₀).add (hto hg₁)).congr' (Eventually.of_forall fun n ↦ ?_) |>.trans_eq (by simp)
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply]
  simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← dist_eq_norm, Lp.dist_def, eLpNorm_congr_ae ((hm₀ n).coeFn_toLp.sub h₀), ← dist_eq_norm,
    Lp.dist_def, eLpNorm_congr_ae ((hm₁ n).coeFn_toLp.sub h₁)]
  rfl

/-- **A section of `L_u`.** For `q < ∞` and `E` complete, a section `η` whose weighted components
`σ^{1/2} η` and `σ P η` lie in `L^q`, as an element of `L_u`
(`TauCeti.DegenerateEndWeight.mem_weightedLp_of_ae_eq`). -/
def ofMemLp (hq : q ≠ ⊤) {η : ℝ → E} (h₀ : MemLp (fun s ↦ √(w.weight s) • η s) q volume)
    (h₁ : MemLp (fun s ↦ w.weight s • w.proj s (η s)) q volume) : w.weightedLp q :=
  ⟨WithLp.toLp 1 ![h₀.toLp _, h₁.toLp _],
    w.mem_weightedLp_of_ae_eq q hq h₀.coeFn_toLp h₁.coeFn_toLp⟩

variable {q}

/-- The first component of `TauCeti.DegenerateEndWeight.ofMemLp` is the class of `σ^{1/2} η`. -/
@[simp]
theorem ofMemLp_apply_zero (hq : q ≠ ⊤) {η : ℝ → E}
    (h₀ : MemLp (fun s ↦ √(w.weight s) • η s) q volume)
    (h₁ : MemLp (fun s ↦ w.weight s • w.proj s (η s)) q volume) :
    (w.ofMemLp q hq h₀ h₁ : PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ))) 0 =
      h₀.toLp _ :=
  (rfl)

/-- The second component of `TauCeti.DegenerateEndWeight.ofMemLp` is the class of `σ P η`. -/
@[simp]
theorem ofMemLp_apply_one (hq : q ≠ ⊤) {η : ℝ → E}
    (h₀ : MemLp (fun s ↦ √(w.weight s) • η s) q volume)
    (h₁ : MemLp (fun s ↦ w.weight s • w.proj s (η s)) q volume) :
    (w.ofMemLp q hq h₀ h₁ : PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ))) 1 =
      h₁.toLp _ :=
  (rfl)

/-- **The norm of a section of `L_u`.** The norm of `η` in `L_u` is
`‖σ^{1/2} η‖_{L^q} + ‖σ P η‖_{L^q}`. -/
theorem norm_ofMemLp (hq : q ≠ ⊤) {η : ℝ → E}
    (h₀ : MemLp (fun s ↦ √(w.weight s) • η s) q volume)
    (h₁ : MemLp (fun s ↦ w.weight s • w.proj s (η s)) q volume) :
    ‖w.ofMemLp q hq h₀ h₁‖ =
      (eLpNorm (fun s ↦ √(w.weight s) • η s) q volume).toReal +
        (eLpNorm (fun s ↦ w.weight s • w.proj s (η s)) q volume).toReal := by
  rw [← Submodule.norm_coe, PiLp.norm_eq_of_L1, Fin.sum_univ_two, ofMemLp_apply_zero,
    ofMemLp_apply_one, Lp.norm_toLp, Lp.norm_toLp]

/-- Sections that agree almost everywhere define the same element of `L_u`. -/
theorem ofMemLp_congr_ae (hq : q ≠ ⊤) {η η' : ℝ → E}
    (h₀ : MemLp (fun s ↦ √(w.weight s) • η s) q volume)
    (h₁ : MemLp (fun s ↦ w.weight s • w.proj s (η s)) q volume)
    (h₀' : MemLp (fun s ↦ √(w.weight s) • η' s) q volume)
    (h₁' : MemLp (fun s ↦ w.weight s • w.proj s (η' s)) q volume) (h : η =ᵐ[volume] η') :
    w.ofMemLp q hq h₀ h₁ = w.ofMemLp q hq h₀' h₁' := by
  refine Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
    simp only [ofMemLp_apply_zero, ofMemLp_apply_one]
  · exact MemLp.toLp_congr _ _ (h.mono fun s hs ↦ by simp only [hs])
  · exact MemLp.toLp_congr _ _ (h.mono fun s hs ↦ by simp only [hs])

/-- The zero section is the zero of `L_u`. -/
@[simp]
theorem ofMemLp_zero (hq : q ≠ ⊤) (h₀ : MemLp (fun s ↦ √(w.weight s) • (0 : ℝ → E) s) q volume)
    (h₁ : MemLp (fun s ↦ w.weight s • w.proj s ((0 : ℝ → E) s)) q volume) :
    w.ofMemLp q hq h₀ h₁ = 0 := by
  refine Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
    simp only [ofMemLp_apply_zero, ofMemLp_apply_one, ZeroMemClass.coe_zero, PiLp.zero_apply]
  · exact (MemLp.toLp_congr _ MemLp.zero (.of_eq (funext fun s ↦ by simp))).trans
      (MemLp.toLp_zero _)
  · exact (MemLp.toLp_congr _ MemLp.zero (.of_eq (funext fun s ↦ by simp))).trans
      (MemLp.toLp_zero _)

/-- `TauCeti.DegenerateEndWeight.ofMemLp` is additive. -/
theorem ofMemLp_add (hq : q ≠ ⊤) {η η' : ℝ → E}
    (h₀ : MemLp (fun s ↦ √(w.weight s) • η s) q volume)
    (h₁ : MemLp (fun s ↦ w.weight s • w.proj s (η s)) q volume)
    (h₀' : MemLp (fun s ↦ √(w.weight s) • η' s) q volume)
    (h₁' : MemLp (fun s ↦ w.weight s • w.proj s (η' s)) q volume) :
    w.ofMemLp q hq h₀ h₁ + w.ofMemLp q hq h₀' h₁' =
      w.ofMemLp q hq (η := η + η')
        ((h₀.add h₀').ae_eq (.of_eq (funext fun s ↦ (smul_add _ _ _).symm)))
        ((h₁.add h₁').ae_eq (.of_eq (funext fun s ↦ by
          simp only [Pi.add_apply, map_add, smul_add]))) := by
  refine Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
    simp only [Submodule.coe_add, PiLp.add_apply, ofMemLp_apply_zero, ofMemLp_apply_one]
  · exact (MemLp.toLp_add _ _).symm.trans (MemLp.toLp_congr _ _ (.of_eq (funext fun s ↦ by
      simp only [Pi.add_apply, smul_add])))
  · exact (MemLp.toLp_add _ _).symm.trans (MemLp.toLp_congr _ _ (.of_eq (funext fun s ↦ by
      simp only [Pi.add_apply, map_add, smul_add])))

/-- `TauCeti.DegenerateEndWeight.ofMemLp` commutes with subtraction. -/
theorem ofMemLp_sub (hq : q ≠ ⊤) {η η' : ℝ → E}
    (h₀ : MemLp (fun s ↦ √(w.weight s) • η s) q volume)
    (h₁ : MemLp (fun s ↦ w.weight s • w.proj s (η s)) q volume)
    (h₀' : MemLp (fun s ↦ √(w.weight s) • η' s) q volume)
    (h₁' : MemLp (fun s ↦ w.weight s • w.proj s (η' s)) q volume) :
    w.ofMemLp q hq h₀ h₁ - w.ofMemLp q hq h₀' h₁' =
      w.ofMemLp q hq (η := η - η')
        ((h₀.sub h₀').ae_eq (.of_eq (funext fun s ↦ (smul_sub _ _ _).symm)))
        ((h₁.sub h₁').ae_eq (.of_eq (funext fun s ↦ by
          simp only [Pi.sub_apply, map_sub, smul_sub]))) := by
  refine Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
    simp only [Submodule.coe_sub, PiLp.sub_apply, ofMemLp_apply_zero, ofMemLp_apply_one]
  · exact (MemLp.toLp_sub _ _).symm.trans (MemLp.toLp_congr _ _ (.of_eq (funext fun s ↦ by
      simp only [Pi.sub_apply, smul_sub])))
  · exact (MemLp.toLp_sub _ _).symm.trans (MemLp.toLp_congr _ _ (.of_eq (funext fun s ↦ by
      simp only [Pi.sub_apply, map_sub, smul_sub])))

/-- `TauCeti.DegenerateEndWeight.ofMemLp` commutes with real scalar multiplication. -/
theorem ofMemLp_smul (hq : q ≠ ⊤) (c : ℝ) {η : ℝ → E}
    (h₀ : MemLp (fun s ↦ √(w.weight s) • η s) q volume)
    (h₁ : MemLp (fun s ↦ w.weight s • w.proj s (η s)) q volume) :
    c • w.ofMemLp q hq h₀ h₁ =
      w.ofMemLp q hq (η := c • η) ((h₀.const_smul c).ae_eq
        (.of_eq (funext fun s ↦ smul_comm c _ _)))
        ((h₁.const_smul c).ae_eq (.of_eq (funext fun s ↦ by
          simp only [Pi.smul_apply, map_smul, smul_comm c]))) := by
  refine Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
    simp only [Submodule.coe_smul, PiLp.smul_apply, ofMemLp_apply_zero, ofMemLp_apply_one]
  · exact (MemLp.toLp_const_smul _ _).symm.trans (MemLp.toLp_congr _ _ (.of_eq (funext fun s ↦ by
      simp only [Pi.smul_apply, smul_comm c])))
  · exact (MemLp.toLp_const_smul _ _).symm.trans (MemLp.toLp_congr _ _ (.of_eq (funext fun s ↦ by
      simp only [Pi.smul_apply, map_smul, smul_comm c])))

/-- **The distance between two sections of `L_u`.** The norm of the difference of `η` and `η'` in
`L_u` is `‖σ^{1/2} (η - η')‖_{L^q} + ‖σ P (η - η')‖_{L^q}`. -/
theorem norm_ofMemLp_sub (hq : q ≠ ⊤) {η η' : ℝ → E}
    (h₀ : MemLp (fun s ↦ √(w.weight s) • η s) q volume)
    (h₁ : MemLp (fun s ↦ w.weight s • w.proj s (η s)) q volume)
    (h₀' : MemLp (fun s ↦ √(w.weight s) • η' s) q volume)
    (h₁' : MemLp (fun s ↦ w.weight s • w.proj s (η' s)) q volume) :
    ‖w.ofMemLp q hq h₀ h₁ - w.ofMemLp q hq h₀' h₁'‖ =
      (eLpNorm (fun s ↦ √(w.weight s) • (η s - η' s)) q volume).toReal +
        (eLpNorm (fun s ↦ w.weight s • w.proj s (η s - η' s)) q volume).toReal := by
  rw [ofMemLp_sub, norm_ofMemLp]
  rfl

/-- **Every element of `L_u` is a section.** For `q < ∞` and `E` complete, every element `x` of
`L_u` is `TauCeti.DegenerateEndWeight.ofMemLp` of a section `η`, the converse of
`TauCeti.DegenerateEndWeight.mem_weightedLp_of_ae_eq`: the section is `η = σ^{-1/2} x₀`, by
`TauCeti.DegenerateEndWeight.coeFn_weightedLp_apply_one`. -/
theorem exists_eq_ofMemLp (hq : q ≠ ⊤) (x : w.weightedLp q) :
    ∃ (η : ℝ → E) (h₀ : MemLp (fun s ↦ √(w.weight s) • η s) q volume)
      (h₁ : MemLp (fun s ↦ w.weight s • w.proj s (η s)) q volume), x = w.ofMemLp q hq h₀ h₁ := by
  obtain ⟨x, hx⟩ := x
  set η : ℝ → E := fun s ↦ (√(w.weight s))⁻¹ • (x 0 : ℝ → E) s
  have hx₁ : x 1 =ᵐ[volume] fun s ↦ w.weight s • w.proj s (η s) :=
    w.coeFn_weightedLp_apply_one ⟨x, hx⟩
  have hη₀ : (fun s ↦ √(w.weight s) • η s) = x 0 := funext fun s ↦ by
    simp [η, smul_smul, mul_inv_cancel₀ (w.sqrt_weight_pos s).ne']
  have hm₀ : MemLp (fun s ↦ √(w.weight s) • η s) q volume := by
    rw [hη₀]
    exact Lp.memLp _
  have hm₁ : MemLp (fun s ↦ w.weight s • w.proj s (η s)) q volume := (Lp.memLp (x 1)).ae_eq hx₁
  refine ⟨η, hm₀, hm₁, Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨Lp.ext ?_, Lp.ext ?_⟩))⟩
  · exact (EventuallyEq.of_eq hη₀.symm).trans hm₀.coeFn_toLp.symm
  · exact hx₁.trans hm₁.coeFn_toLp.symm

/-- **Test functions as sections of `L_u`.** For a test function `η`, the element
`TauCeti.DegenerateEndWeight.ofMemLp` of `L_u` is its inclusion
`TauCeti.DegenerateEndWeight.toWeightedLp`. -/
theorem ofMemLp_eq_toWeightedLp (hq : q ≠ ⊤) (η : 𝓓ℝ)
    (h₀ : MemLp (fun s ↦ √(w.weight s) • η s) q volume)
    (h₁ : MemLp (fun s ↦ w.weight s • w.proj s (η s)) q volume) :
    w.ofMemLp q hq h₀ h₁ = w.toWeightedLp q η := by
  refine Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · refine Lp.ext (h₀.coeFn_toLp.trans ?_)
    rw [coe_toWeightedLp, weightedLpEmbedding_apply_zero, ← w.coe_sqrtWeightSMul]
    exact (TestFunction.coeFn_ambientToLp _).symm
  · refine Lp.ext (h₁.coeFn_toLp.trans ?_)
    rw [coe_toWeightedLp, weightedLpEmbedding_apply_one]
    refine EventuallyEq.trans ?_ (TestFunction.coeFn_ambientToLp _).symm
    exact .of_eq (funext fun s ↦ by rw [weightSMul_apply, projApply_apply])

end DegenerateEndWeight

end TauCeti
