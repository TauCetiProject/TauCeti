/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.CenterEquation.WeightedSpace
import TauCeti.Analysis.Distribution.TestFunction.Lp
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
(`TauCeti.DegenerateEndWeight.norm_ofMemLp`).

The proof approximates in two steps. A section vanishing outside a compact interval `[-a, a]` lies
in `L^q`, since `σ^{-1/2}` is bounded there, so test functions supported in `(-a - 1, a + 1)`
approximate it in `L^q` (`TestFunction.exists_seq_tendsto_eLpNorm_sub`); since `σ^{1/2}`
and `σ P` are bounded on `[-a - 1, a + 1]`, they approximate it in `L_u` too. A general section is
the `L_u`-limit of its truncations to `[-n, n]`
(`TauCeti.tendsto_eLpNorm_indicator_closedBall_sub`).

## Main definitions

* `TauCeti.DegenerateEndWeight.ofMemLp`: a section with `σ^{1/2} η` and `σ P η` in `L^q`, as an
  element of `L_u`.

## Main results

* `TauCeti.DegenerateEndWeight.mem_weightedLp_of_ae_eq`: a pair of classes of the weighted
  components of a section lies in `L_u`.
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

omit [NormedSpace ℝ E] in
/-- The distance in `L^q` between two classes is the `L^q` norm of the difference of any of their
representatives. -/
private theorem norm_Lp_sub_of_ae_eq {f g : Lp E q (volume : Measure ℝ)} {F G : ℝ → E}
    (hf : f =ᵐ[volume] F) (hg : g =ᵐ[volume] G) : ‖f - g‖ = (eLpNorm (F - G) q volume).toReal := by
  rw [← dist_eq_norm, Lp.dist_def, eLpNorm_congr_ae (hf.sub hg)]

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

omit [Fact (1 ≤ q)] in
/-- Multiplication by a continuous family of operators `T` is bounded on the sections that differ
only on a bounded interval `(a, b)`: the `L^q` norm of `T f - T g` is at most a constant times the
`L^q((a, b))` norm of `f - g`. -/
private theorem exists_eLpNorm_apply_sub_apply_le {T : ℝ → E →L[ℝ] E} (hT : Continuous T)
    (a b : ℝ) : ∃ C : ℝ, ∀ f g : ℝ → E, AEStronglyMeasurable f volume →
      AEStronglyMeasurable g volume → (∀ s ∉ Ioo a b, f s = g s) →
      eLpNorm (fun s ↦ T s (f s) - T s (g s)) q volume ≤
        ENNReal.ofReal C * eLpNorm (f - g) q (volume.restrict (Ioo a b)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hT.continuousOn
  refine ⟨C, fun f g hf hg hfg ↦ ?_⟩
  have hm : AEStronglyMeasurable (fun s ↦ T s (f s) - T s (g s)) volume := by
    simpa using (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
      hT.aestronglyMeasurable (hf.sub hg)
  rw [← eLpNorm_restrict_eq_of_support_subset hm fun s hs ↦ by_contra fun h ↦ hs (by
    simp [hfg s h])]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.restrict
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_) q
  rw [← map_sub]
  exact ((T s).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC s (Ioo_subset_Icc_self hs)) (norm_nonneg _))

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
  let ψ : ℕ → 𝓓ℝ := fun k ↦ ⟨φ k, (φ k).contDiff, (φ k).hasCompactSupport, by simp⟩
  have hφη (k : ℕ) (s : ℝ) (hs : s ∉ Ioo (-a - 1) (a + 1)) : φ k s = η s := by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hs ((φ k).tsupport_subset h),
      hηa s fun h ↦ hs (Icc_subset_Ioo (by linarith) (by linarith) h)]
  -- the errors of the weighted components are controlled by the error in `L^q(Ω)`
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_apply_sub_apply_le q
    (w.contDiff_sqrt_weight.continuous.smul continuous_const (g := fun _ ↦
      ContinuousLinearMap.id ℝ E)) (-a - 1) (a + 1)
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_apply_sub_apply_le q
    (w.contDiff_weight.continuous.smul w.contDiff_proj.continuous) (-a - 1) (a + 1)
  have hlim (C : ℝ) : Tendsto (fun k ↦ (ENNReal.ofReal C *
      eLpNorm (⇑(φ k) - η) q (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hφ (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  -- the embeddings of the test functions converge to `x`
  rw [mem_weightedLp_iff]
  refine mem_closure_of_tendsto (b := (atTop : Filter ℕ))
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
      rw [weightSMul_apply, projApply_apply])) h₁]
  have hfin : eLpNorm (⇑(φ k) - η) q (volume.restrict Ω) ≠ ⊤ :=
    ((((φ k).continuous.memLp_of_hasCompactSupport (φ k).hasCompactSupport).restrict _).sub
      (MemLp.restrict _ hη)).eLpNorm_ne_top
  have hφm := (φ k).continuous.aestronglyMeasurable (μ := volume)
  refine add_le_add (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) ?_)
    (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) ?_)
  · simpa [ψ, Ω, Pi.sub_def] using hC₀ _ _ hφm hη.aestronglyMeasurable (hφη k)
  · simpa [ψ, Ω, Pi.sub_def] using hC₁ _ _ hφm hη.aestronglyMeasurable (hφη k)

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
  rw [norm_Lp_sub_of_ae_eq q (hm₀ n).coeFn_toLp h₀, norm_Lp_sub_of_ae_eq q (hm₁ n).coeFn_toLp h₁]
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
  rw [← Submodule.norm_coe, Submodule.coe_sub, PiLp.norm_eq_of_L1, Fin.sum_univ_two,
    PiLp.sub_apply, PiLp.sub_apply, ofMemLp_apply_zero, ofMemLp_apply_one, ofMemLp_apply_zero,
    ofMemLp_apply_one, norm_Lp_sub_of_ae_eq q h₀.coeFn_toLp h₀'.coeFn_toLp,
    norm_Lp_sub_of_ae_eq q h₁.coeFn_toLp h₁'.coeFn_toLp]
  congr 3 <;> ext s <;> simp [smul_sub]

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
