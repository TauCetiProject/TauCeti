/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.ODE.CenterEquation.SobolevSection
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Deriv.Const
import TauCeti.Analysis.InnerProductSpace.Projection.Asymptotics
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Asymptotics

/-!
# Smooth sections of the weighted space of a degenerate end

The weighted space `W_u` of a degenerate end (`TauCeti.DegenerateEndWeight.weightedSobolev`) is the
completion of the compactly supported smooth sections in the norm

`‖ξ‖_{W_u} = ‖σ^{1/2} ξ‖_{L^q} + ‖(σ^{1/2} ξ)'‖_{L^q} + ‖σ (P ξ)'‖_{L^q}`,

realized as the closure of the embedded test functions in a sum of three copies of `L^q(ℝ, E)`.
The tangent data that an affine chart around a reference germ has to absorb, such as translation
variations and the differences between reference germs, are smooth sections that are not
compactly supported. This file shows when such a section defines an element of `W_u`.

* **Truncation.** Let `f` be smooth, with `σ^{1/2} f`, `(σ^{1/2} f)'` and `σ (P f)'` in `L^q`,
  and with `(1 + |s|)⁻¹ σ P f` in `L^q`, for `q < ∞`. Then the triple of these three classes lies in
  `W_u` (`TauCeti.DegenerateEndWeight.mem_weightedSobolev_of_ae_eq`,
  `TauCeti.DegenerateEndWeight.exists_mem_weightedSobolev_ae_eq`). The approximating test functions
  are the truncations `ρ_n f` by cutoffs `ρ_n` equal to one on `[-(n + 1), n + 1]` with
  `|ρ_n'| ≤ C (1 + |s|)⁻¹`. Differentiating, `σ (P (ρ_n f))' = ρ_n σ (P f)' + ρ_n' σ P f`, so the
  last condition is what makes the error term `ρ_n' σ P f` tend to zero; for `(σ^{1/2} f)'` the
  error term `ρ_n' σ^{1/2} f` is already controlled by `σ^{1/2} f`.
* **Sections of translation order at a degenerate tail.** For the tail weight and the longitudinal
  projections of a trajectory whose velocity `v` satisfies the fold estimates `s⁻² = O(‖v‖)` and
  `v' = O(s⁻³)` (`TauCeti.DegenerateEndWeight.ofVelocity`), every smooth section vanishing on a
  left half-line with `f = O(s⁻²)` and `f' = O(s⁻³)` at `+∞` defines an element of `W_u`
  (`TauCeti.DegenerateEndWeight.exists_mem_weightedSobolev_ofVelocity`). These are the decay
  rates of the translation variation `u_s` of the trajectory, and of a change of origin of a
  polynomial reference germ. Since `σ = O(s²)`, `σ^{1/2} = O(s)`, `(σ^{1/2})' = O(1)` and
  `σ ‖P'‖ = O(s)`, all four functions of the truncation criterion are `O(s⁻¹)` at `+∞`. Only the
  weight data near `+∞` matter
  (`TauCeti.DegenerateEndWeight.exists_mem_weightedSobolev_of_eventuallyEq_atTop`).

## Main results

* `TauCeti.DegenerateEndWeight.mem_weightedSobolev_of_ae_eq`: a triple of classes of the weighted
  components of a smooth section lies in `W_u`.
* `TauCeti.DegenerateEndWeight.exists_mem_weightedSobolev_ae_eq`: the same, constructing the triple.
* `TauCeti.DegenerateEndWeight.exists_mem_weightedSobolev_of_eventuallyEq_atTop`,
  `TauCeti.DegenerateEndWeight.exists_mem_weightedSobolev_ofVelocity`: smooth sections vanishing on
  a left half-line and decaying like the translation variation at a degenerate tail lie in `W_u`.
* `TauCeti.DegenerateEndWeight.exists_evalCLM_eq_of_forall_eventuallyEq`: a smooth section lies in
  `W_u` as soon as its truncations to the two ends of the line do.
* `TauCeti.DegenerateEndWeight.exists_evalCLM_eq_ofVelocity`: smooth sections with that decay at
  `+∞`, and of order `O(s⁻¹)` with their derivative at `-∞`, are the sections of elements of `W_u`.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
-/

public section

noncomputable section

open Filter Asymptotics MeasureTheory TopologicalSpace Distributions LineDeriv Set
open scoped ENNReal ContDiff Topology

namespace TauCeti

/-! ### Truncation of smooth sections -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace DegenerateEndWeight

/-- The test functions on the line. -/
local notation:max "𝓓ℝ" => 𝓓((⊤ : Opens ℝ), E)

variable (w : DegenerateEndWeight E) (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **The weighted components of a truncation.** For a test function `φ = ρ f`, the three
components `σ^{1/2} φ`, `(σ^{1/2} φ)'` and `σ (P φ)'` of its embedding into `W_u` are
`ρ σ^{1/2} f`, `ρ (σ^{1/2} f)' + ρ' σ^{1/2} f` and `ρ σ (P f)' + ρ' σ P f`. -/
private lemma coe_weightedSobolevEmbedding_smul {ρ : ℝ → ℝ} {f : ℝ → E} (hρ : Differentiable ℝ ρ)
    (hf : ContDiff ℝ ∞ f) {φ : 𝓓ℝ} (hφ : ⇑φ = fun s ↦ ρ s • f s) :
    ⇑(w.sqrtWeightSMul φ) = (fun s ↦ ρ s • (√(w.weight s) • f s)) ∧
    ⇑(lineDerivOpCLM ℝ 𝓓ℝ (1 : ℝ) (w.sqrtWeightSMul φ)) = (fun s ↦
      ρ s • deriv (fun s ↦ √(w.weight s) • f s) s + deriv ρ s • (√(w.weight s) • f s)) ∧
    ⇑(w.weightSMul (lineDerivOpCLM ℝ 𝓓ℝ (1 : ℝ) (w.projApply φ))) = fun s ↦
      ρ s • (w.weight s • deriv (fun s ↦ w.proj s (f s)) s) +
        deriv ρ s • (w.weight s • w.proj s (f s)) := by
  have hg : Differentiable ℝ fun s ↦ √(w.weight s) • f s :=
    (w.contDiff_sqrt_weight.smul hf).differentiable (by simp)
  have hPf : Differentiable ℝ fun s ↦ w.proj s (f s) :=
    (w.contDiff_proj.clm_apply hf).differentiable (by simp)
  have h₀ : ⇑(w.sqrtWeightSMul φ) = fun s ↦ ρ s • (√(w.weight s) • f s) := by
    ext s
    simp only [coe_sqrtWeightSMul, hφ, smul_comm (√(w.weight s)) (ρ s)]
  refine ⟨h₀, ?_, ?_⟩
  · ext s
    rw [lineDerivOpCLM_apply, TestFunction.lineDerivOp_one_apply_eq_deriv, h₀]
    exact ((hρ s).hasDerivAt.smul (hg s).hasDerivAt).deriv
  · ext s
    rw [weightSMul_apply, lineDerivOpCLM_apply, TestFunction.lineDerivOp_one_apply_eq_deriv,
      coe_projApply]
    have : (fun s ↦ w.proj s (φ s)) = fun s ↦ ρ s • w.proj s (f s) := by
      ext s
      simp only [hφ, map_smul]
    rw [this, show deriv (fun s ↦ ρ s • w.proj s (f s)) s = _ from
      ((hρ s).hasDerivAt.smul (hPf s).hasDerivAt).deriv]
    simp only [smul_add, smul_comm (w.weight s) (ρ s), smul_comm (w.weight s) (deriv ρ s)]

/-- **Smooth sections of `W_u`.** Let `f` be a smooth section, `q < ∞`, and let
`x = (x₀, x₁, x₂)` be classes in `L^q` of the three weighted components `σ^{1/2} f`,
`(σ^{1/2} f)'` and `σ (P f)'` of `f`. If moreover `(1 + |s|)⁻¹ σ P f` lies in `L^q`, then `x`
lies in `W_u`: it is the limit of the embeddings of the truncations of `f`. -/
theorem mem_weightedSobolev_of_ae_eq (hq : q ≠ ⊤) {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (hPf : MemLp (fun s ↦ (1 + |s|)⁻¹ • w.weight s • w.proj s (f s)) q volume)
    {x : PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ))}
    (h₀ : x 0 =ᵐ[volume] fun s ↦ √(w.weight s) • f s)
    (h₁ : x 1 =ᵐ[volume] deriv fun s ↦ √(w.weight s) • f s)
    (h₂ : x 2 =ᵐ[volume] fun s ↦ w.weight s • deriv (fun s ↦ w.proj s (f s)) s) :
    x ∈ w.weightedSobolev q := by
  obtain ⟨C, ρ, hρc, hρs, hρ, hρ', hlim⟩ := exists_expanding_cutoff_abs_deriv_le
  -- the truncations `ρ n f` are test functions
  let φ : ℕ → 𝓓ℝ := fun n ↦ ⟨fun s ↦ ρ n s • f s, (hρc n).smul hf, (hρs n).smul_right, by simp⟩
  have hφ (n : ℕ) := w.coe_weightedSobolevEmbedding_smul ((hρc n).differentiable (by simp)) hf
    (φ := φ n) rfl
  -- each component of their embeddings tends to the corresponding component of `x`
  have hg : MemLp (fun s ↦ √(w.weight s) • f s) q volume := (Lp.memLp (x 0)).ae_eq h₀
  have hgk : MemLp (fun s ↦ (1 + |s|)⁻¹ • √(w.weight s) • f s) q volume :=
    hg.of_le (((continuous_const.add continuous_abs).inv₀ fun s ↦
      (show (0 : ℝ) < 1 + |s| by positivity).ne').aestronglyMeasurable.smul
        hg.aestronglyMeasurable) (ae_of_all _ fun s ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by
        linarith [abs_nonneg s])))
  have hρm (n : ℕ) := (hρc n).continuous.aestronglyMeasurable (μ := volume)
  have hρ'm (n : ℕ) := ((hρc n).continuous_deriv (by simp)).aestronglyMeasurable (μ := volume)
  have hto (F : ℕ → ℝ≥0∞) (hF : Tendsto F atTop (𝓝 0)) :
      Tendsto (fun n ↦ (F n).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hF
  have key₀ := hto _ (tendsto_eLpNorm_smul_sub_of_ae_tendsto_one hq hg
    (Eventually.of_forall fun n ↦ (hρc n).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun s ↦ (Real.norm_eq_abs _).trans_le (hρ n s))
    (ae_of_all _ fun s ↦ tendsto_const_nhds.congr' ((hlim s).mono fun n hn ↦ hn.1.symm)))
  have key₁ := hto _ (tendsto_eLpNorm_cutoff_smul_add_sub hq hρm hρ'm hρ hρ' hlim
    ((Lp.memLp (x 1)).ae_eq h₁) hgk)
  have key₂ := hto _ (tendsto_eLpNorm_cutoff_smul_add_sub hq hρm hρ'm hρ hρ' hlim
    ((Lp.memLp (x 2)).ae_eq h₂) hPf)
  rw [mem_weightedSobolev_iff]
  refine mem_closure_of_tendsto (b := (atTop : Filter ℕ))
    (f := fun n ↦ w.weightedSobolevEmbedding q (φ n)) ?_
    (Eventually.of_forall fun n ↦ mem_range_self _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [PiLp.norm_eq_of_L1, PiLp.sub_apply, Fin.sum_univ_three,
    weightedSobolevEmbedding_apply_zero, weightedSobolevEmbedding_apply_one,
    weightedSobolevEmbedding_apply_two]
  refine ((key₀.add key₁).add key₂).congr' (Eventually.of_forall fun n ↦ ?_) |>.trans_eq
    (by simp)
  rw [TestFunction.norm_ambientToLp_sub_of_ae_eq (.of_eq (hφ n).1) h₀,
    TestFunction.norm_ambientToLp_sub_of_ae_eq (.of_eq (hφ n).2.1) h₁,
    TestFunction.norm_ambientToLp_sub_of_ae_eq (.of_eq (hφ n).2.2) h₂]

/-- **Smooth sections of `W_u`, constructed.** Let `f` be a smooth section and `q < ∞`. If the
weighted components `σ^{1/2} f`, `(σ^{1/2} f)'` and `σ (P f)'` of `f`, and `(1 + |s|)⁻¹ σ P f`, lie
in `L^q`, then there is an element of `W_u` whose three components are the classes of the weighted
components of `f`. -/
theorem exists_mem_weightedSobolev_ae_eq (hq : q ≠ ⊤) {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (h₀ : MemLp (fun s ↦ √(w.weight s) • f s) q volume)
    (h₁ : MemLp (deriv fun s ↦ √(w.weight s) • f s) q volume)
    (h₂ : MemLp (fun s ↦ w.weight s • deriv (fun s ↦ w.proj s (f s)) s) q volume)
    (hPf : MemLp (fun s ↦ (1 + |s|)⁻¹ • w.weight s • w.proj s (f s)) q volume) :
    ∃ x ∈ w.weightedSobolev q, x 0 =ᵐ[volume] (fun s ↦ √(w.weight s) • f s) ∧
      x 1 =ᵐ[volume] (deriv fun s ↦ √(w.weight s) • f s) ∧
      x 2 =ᵐ[volume] fun s ↦ w.weight s • deriv (fun s ↦ w.proj s (f s)) s := by
  set x : PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) :=
    WithLp.toLp 1 ![h₀.toLp _, h₁.toLp _, h₂.toLp _]
  have hx₀ : x 0 =ᵐ[volume] fun s ↦ √(w.weight s) • f s := h₀.coeFn_toLp
  have hx₁ : x 1 =ᵐ[volume] deriv fun s ↦ √(w.weight s) • f s := h₁.coeFn_toLp
  have hx₂ : x 2 =ᵐ[volume] fun s ↦ w.weight s • deriv (fun s ↦ w.proj s (f s)) s :=
    h₂.coeFn_toLp
  exact ⟨x, w.mem_weightedSobolev_of_ae_eq q hq hf hPf hx₀ hx₁ hx₂, hx₀, hx₁, hx₂⟩

/-- **Membership in `W_u` is decided at the two ends separately.** Let `f` be a smooth section.
Suppose that every smooth `g` that vanishes on `(-∞, 0)` and agrees with `f` near `+∞` is the
section of an element of `W_u`, and so is every smooth `g` that vanishes on `(1, ∞)` and agrees with
`f` near `-∞`. Then `f` is the section of an element of `W_u`. -/
theorem exists_evalCLM_eq_of_forall_eventuallyEq [CompleteSpace E] {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f)
    (htop : ∀ g : ℝ → E, ContDiff ℝ ∞ g → (∀ s < 0, g s = 0) → g =ᶠ[atTop] f →
      ∃ x : w.weightedSobolev q, ∀ s, w.evalCLM q s x = g s)
    (hbot : ∀ g : ℝ → E, ContDiff ℝ ∞ g → (∀ s > 1, g s = 0) → g =ᶠ[atBot] f →
      ∃ x : w.weightedSobolev q, ∀ s, w.evalCLM q s x = g s) :
    ∃ x : w.weightedSobolev q, ∀ s, w.evalCLM q s x = f s := by
  -- split `f` into a part living near `+∞` and one living near `-∞`
  have hψ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨x, hx⟩ := htop (fun s ↦ Real.smoothTransition s • f s) (hψ.smul hf)
    (fun s hs ↦ by simp [Real.smoothTransition.zero_of_nonpos hs.le])
    ((eventually_ge_atTop 1).mono fun s hs ↦ by simp [Real.smoothTransition.one_of_one_le hs])
  obtain ⟨y, hy⟩ := hbot (fun s ↦ (1 - Real.smoothTransition s) • f s)
    ((contDiff_const.sub hψ).smul hf)
    (fun s hs ↦ by simp [Real.smoothTransition.one_of_one_le (le_of_lt hs)])
    ((eventually_le_atBot 0).mono fun s hs ↦ by simp [Real.smoothTransition.zero_of_nonpos hs])
  exact ⟨x + y, fun s ↦ by rw [map_add, hx, hy, ← add_smul, add_sub_cancel, one_smul]⟩

end DegenerateEndWeight

/-! ### Sections of translation order at a degenerate tail -/

section Decay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v f : ℝ → E} {c a : ℝ}

/-- Under the fold estimate `s⁻² = O(‖v‖)`, `‖Π_L f‖ ≤ ‖f‖` and `σ = O(s²)` give
`(1 + |s|)⁻¹ σ Π_L f = O(s⁻¹)` for `f = O(s⁻²)`. -/
private lemma isBigO_inv_smul_tailWeight_smul_starProjection
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfO : f =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) :
    (fun s ↦ (1 + |s|)⁻¹ • tailWeight v c a s • (ℝ ∙ v s).starProjection (f s)) =O[atTop]
      fun s ↦ s⁻¹ := by
  have hinv : (fun s : ℝ ↦ (1 + |s|)⁻¹) =O[atTop] fun s ↦ s⁻¹ :=
    IsBigO.of_bound 1 ((eventually_gt_atTop 0).mono fun s hs ↦ by
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ hs (by linarith [le_abs_self s]))
  have hPfO : (fun s ↦ (ℝ ∙ v s).starProjection (f s)) =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹ :=
    (isBigO_starProjection_apply (fun s ↦ ℝ ∙ v s) _).trans hfO
  refine (hinv.smul ((isBigO_tailWeight hfold).smul hPfO)).trans_eventuallyEq
    ((eventually_gt_atTop 0).mono fun s hs ↦ ?_)
  simp only [smul_eq_mul]
  rw [mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'), mul_one]

/-- Under the fold estimates, `(σ^{1/2} f)' = (σ^{1/2})' f + σ^{1/2} f' = O(s⁻¹)` for
`f = O(s⁻²)` and `f' = O(s⁻³)`. -/
private lemma isBigO_deriv_sqrt_tailWeight_smul (hv : ∀ᶠ s in atTop, DifferentiableAt ℝ v s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hf : Differentiable ℝ f)
    (hfO : f =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) (hf'O : deriv f =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (deriv fun s ↦ √(tailWeight v c a s) • f s) =O[atTop] fun s ↦ s⁻¹ := by
  have hv' : ∀ᶠ s in atTop, HasDerivAt v (deriv v s) s := hv.mono fun s hs ↦ hs.hasDerivAt
  have hderiv : (deriv fun s ↦ √(tailWeight v c a s) • f s) =ᶠ[atTop] fun s ↦
      deriv (fun s ↦ √(tailWeight v c a s)) s • f s + √(tailWeight v c a s) • deriv f s := by
    filter_upwards [eventually_hasDerivAt_sqrt_tailWeight (c := c) (a := a) hv'
      (eventually_ne_zero_of_inv_sq_isBigO hfold)] with s hs
    rw [show deriv (fun s ↦ √(tailWeight v c a s) • f s) s = _ from
      (hs.differentiableAt.hasDerivAt.smul (hf s).hasDerivAt).deriv, add_comm]
  refine hderiv.trans_isBigO (IsBigO.add (((isBigO_deriv_sqrt_tailWeight hv' hfold hfold').smul
    hfO).trans ?_) (((isBigO_sqrt_tailWeight hfold).smul hf'O).trans ?_))
  · simpa only [pow_zero, one_mul, one_smul] using
      isBigO_pow_mul_inv_pow_atTop (show 0 < 2 by norm_num)
  · simpa only [pow_one, smul_eq_mul] using isBigO_pow_mul_inv_pow_atTop (show 1 < 3 by norm_num)

/-- Under the fold estimates, `σ (Π_L f)' = (σ Π_L') f + σ Π_L f' = O(s⁻¹)` for `f = O(s⁻²)` and
`f' = O(s⁻³)`, since `σ ‖Π_L'‖ = O(s)` and `σ = O(s²)`. -/
private lemma isBigO_tailWeight_smul_deriv_starProjection
    (hv : ∀ᶠ s in atTop, DifferentiableAt ℝ v s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hf : Differentiable ℝ f)
    (hfO : f =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) (hf'O : deriv f =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ tailWeight v c a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (f s)) s) =O[atTop]
      fun s ↦ s⁻¹ := by
  have hP' : (fun s ↦ tailWeight v c a s • starProjectionSpanSingletonFDeriv (v s) (deriv v s))
      =O[atTop] fun s ↦ s :=
    (isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv hfold hfold').congr'
      (tailWeight_eventuallyEq_atTop.mono fun s hs ↦ by dsimp only; rw [hs]) EventuallyEq.rfl
  have hPfO : (fun s ↦ (ℝ ∙ v s).starProjection (deriv f s)) =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹ :=
    (isBigO_starProjection_apply (fun s ↦ ℝ ∙ v s) _).trans hf'O
  have hderiv : (fun s ↦
      tailWeight v c a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (f s)) s) =ᶠ[atTop] fun s ↦
      (tailWeight v c a s • starProjectionSpanSingletonFDeriv (v s) (deriv v s)) (f s) +
        tailWeight v c a s • (ℝ ∙ v s).starProjection (deriv f s) := by
    filter_upwards [hv, eventually_ne_zero_of_inv_sq_isBigO hfold] with s hs hs0
    rw [(hs.hasDerivAt.starProjection_span_singleton_apply hs0 (hf s).hasDerivAt).deriv, smul_add,
      smul_apply]
  refine hderiv.trans_isBigO (IsBigO.add ((hP'.clm_apply hfO).trans ?_)
    (((isBigO_tailWeight hfold).smul hPfO).trans ?_))
  · simpa only [pow_one] using isBigO_pow_mul_inv_pow_atTop (show 1 < 2 by norm_num)
  · simpa only [smul_eq_mul] using isBigO_pow_mul_inv_pow_atTop (show 2 < 3 by norm_num)

end Decay

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℝ → E} {c a : ℝ}
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **Sections of translation order at a degenerate end lie in `W_u`.** Let the velocity `v` of a
trajectory be differentiable near `+∞`, with the fold estimates `s⁻² = O(‖v s‖)` and `v' = O(s⁻³)`
there, and let `w` be weight data that near `+∞` has the weight `‖v‖⁻¹` and the longitudinal
projections onto the lines `ℝ ∙ v s`. Let `f` be a smooth section vanishing on `(-∞, b)` with
`f = O(s⁻²)` and `f' = O(s⁻³)` at `+∞`, the decay of the translation variation `u_s`. Then, for
`1 < q < ∞`, there is an element of `W_u` whose components are the classes of `σ^{1/2} f`,
`(σ^{1/2} f)'` and `σ (P f)'`. -/
theorem exists_mem_weightedSobolev_of_eventuallyEq_atTop (hq : 1 < q) (hq' : q ≠ ⊤)
    (w : DegenerateEndWeight E) (hw : w.weight =ᶠ[atTop] fun s ↦ ‖v s‖⁻¹)
    (hwP : w.proj =ᶠ[atTop] fun s ↦ (ℝ ∙ v s).starProjection)
    (hv : ∀ᶠ s in atTop, DifferentiableAt ℝ v s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    {b : ℝ} (hfb : ∀ s < b, f s = 0) (hfO : f =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hf'O : deriv f =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ x ∈ w.weightedSobolev q, x 0 =ᵐ[volume] (fun s ↦ √(w.weight s) • f s) ∧
      x 1 =ᵐ[volume] (deriv fun s ↦ √(w.weight s) • f s) ∧
      x 2 =ᵐ[volume] fun s ↦ w.weight s • deriv (fun s ↦ w.proj s (f s)) s := by
  have hσ := w.contDiff_weight.continuous
  have hPf : ContDiff ℝ ∞ fun s ↦ w.proj s (f s) := w.contDiff_proj.clm_apply hf
  have hg : ContDiff ℝ ∞ fun s ↦ √(w.weight s) • f s := w.contDiff_sqrt_weight.smul hf
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  -- near `+∞` the weight data are those of the tail weight `tailWeight v 1 0`
  have hwt : w.weight =ᶠ[atTop] tailWeight v 1 0 := hw.trans tailWeight_eventuallyEq_atTop.symm
  have hsqrt : (fun s ↦ √(w.weight s) • f s) =ᶠ[atTop] fun s ↦ √(tailWeight v 1 0 s) • f s :=
    hwt.mono fun s hs ↦ by dsimp only; rw [hs]
  have hproj : (fun s ↦ w.proj s (f s)) =ᶠ[atTop] fun s ↦ (ℝ ∙ v s).starProjection (f s) :=
    hwP.mono fun s hs ↦ by dsimp only; rw [hs]
  -- the four weighted components of `f` are continuous, vanish on `(-∞, b)` and are `O(s⁻¹)`
  have hmem {g : ℝ → E} (hg : Continuous g) (hgb : ∀ s < b, g s = 0)
      (hgO : g =O[atTop] fun s : ℝ ↦ s⁻¹) : MemLp g q volume :=
    hg.continuousOn.memLp_of_forall_lt_eq_zero_of_isBigO_inv hgb hgO hq hq'
  refine w.exists_mem_weightedSobolev_ae_eq q hq' hf
    (hmem hg.continuous (fun s hs ↦ by simp [hfb s hs]) (hsqrt.trans_isBigO ?_))
    (hmem (hg.continuous_deriv (by simp)) (fun s hs ↦
      deriv_eq_zero_of_forall_lt_eq (c := 0) (fun r hr ↦ by simp [hfb r hr]) hs)
      (hsqrt.deriv_atTop.trans_isBigO
        (isBigO_deriv_sqrt_tailWeight_smul hv hfold hfold' hfd hfO hf'O)))
    (hmem (hσ.smul (hPf.continuous_deriv (by simp))) (fun s hs ↦ by
      rw [deriv_eq_zero_of_forall_lt_eq (c := 0) (fun r hr ↦ by simp [hfb r hr]) hs, smul_zero])
      ((hwt.smul hproj.deriv_atTop).trans_isBigO
        (isBigO_tailWeight_smul_deriv_starProjection hv hfold hfold' hfd hfO hf'O)))
    (hmem (((by fun_prop : Continuous fun s : ℝ ↦ 1 + |s|).inv₀
      fun s ↦ (show (0 : ℝ) < 1 + |s| by positivity).ne').smul (hσ.smul hPf.continuous))
      (fun s hs ↦ by simp [hfb s hs])
      ((EventuallyEq.rfl.smul (hwt.smul hproj)).trans_isBigO
        (isBigO_inv_smul_tailWeight_smul_starProjection hfold hfO)))
  exact ((isBigO_sqrt_tailWeight hfold).smul hfO).trans (by
    simpa only [pow_one, smul_eq_mul] using
      isBigO_pow_mul_inv_pow_atTop (show 1 < 2 by norm_num))

/-- **Sections of translation order at a degenerate tail lie in `W_u`.** Let the velocity `v` of
a trajectory be smooth and never vanish, with the fold estimates `s⁻² = O(‖v s‖)` and
`v' = O(s⁻³)` at `+∞`, and take its tail weight `σ` and longitudinal projections `Π_L`
(`TauCeti.DegenerateEndWeight.ofVelocity`). Let `f` be a smooth section vanishing on `(-∞, b)`
with `f = O(s⁻²)` and `f' = O(s⁻³)` at `+∞`, the decay of the translation variation `u_s`. Then,
for `1 < q < ∞`, there is an element of `W_u` whose components are the classes of `σ^{1/2} f`,
`(σ^{1/2} f)'` and `σ (Π_L f)'`. -/
theorem exists_mem_weightedSobolev_ofVelocity (hq : 1 < q) (hq' : q ≠ ⊤) (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    {b : ℝ} (hfb : ∀ s < b, f s = 0) (hfO : f =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hf'O : deriv f =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ x ∈ (ofVelocity v c a hv hne hc).weightedSobolev q,
      x 0 =ᵐ[volume] (fun s ↦ √(tailWeight v c a s) • f s) ∧
      x 1 =ᵐ[volume] (deriv fun s ↦ √(tailWeight v c a s) • f s) ∧
      x 2 =ᵐ[volume] fun s ↦
        tailWeight v c a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (f s)) s := by
  simpa only [ofVelocity_weight, ofVelocity_proj] using
    exists_mem_weightedSobolev_of_eventuallyEq_atTop q hq hq' (ofVelocity v c a hv hne hc)
      (by simpa using tailWeight_eventuallyEq_atTop)
      (.of_forall fun s ↦ ofVelocity_proj hv hne hc s)
      (.of_forall (hv.differentiable (by simp))) hfold hfold' hf hfb hfO hf'O

omit [Fact (1 ≤ q)] in
/-- Where the tail weight `σ` is constant, a section that is `O(s⁻¹)` with its derivative at `-∞`
and vanishes on a right half-line has `σ^{1/2} f` and `(σ^{1/2} f)'` in `L^q`. -/
private theorem memLp_sqrt_tailWeight_smul_of_isBigO_atBot (hq : 1 < q) (hq' : q ≠ ⊤)
    (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c) {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    {b : ℝ} (hfb : ∀ s > b, f s = 0) (hfO : f =O[atBot] fun s : ℝ ↦ s⁻¹)
    (hf'O : deriv f =O[atBot] fun s : ℝ ↦ s⁻¹) :
    MemLp (fun s ↦ √(tailWeight v c a s) • f s) q volume ∧
      MemLp (deriv fun s ↦ √(tailWeight v c a s) • f s) q volume := by
  have hg : ContDiff ℝ ∞ fun s ↦ √(tailWeight v c a s) • f s :=
    ((contDiff_tailWeight hv fun s _ ↦ hne s).sqrt fun s ↦
      (tailWeight_pos hc (fun s _ ↦ hne s) s).ne').smul hf
  have hgeq : ∀ᶠ s in atBot, (fun s ↦ √(tailWeight v c a s) • f s) =ᶠ[𝓝 s] fun s ↦ √c • f s :=
    (eventually_lt_atBot a).mono fun s hs ↦ (eventually_lt_nhds hs).mono fun r hr ↦ by
      dsimp only
      rw [tailWeight_of_le hr.le]
  exact ⟨hg.continuous.continuousOn.memLp_of_forall_gt_eq_zero_of_isBigO_inv (b := b)
      (fun s hs ↦ by simp [hfb s hs])
      ((hfO.const_smul_left √c).congr' (hgeq.mono fun s hs ↦ hs.eq_of_nhds.symm) .rfl) hq hq',
    (hg.continuous_deriv (by simp)).continuousOn.memLp_of_forall_gt_eq_zero_of_isBigO_inv (b := b)
      (fun s hs ↦ deriv_eq_zero_of_forall_le_eq (c := 0)
        (fun r hr ↦ by simp [hfb r (hs.trans_le hr)]) le_rfl)
      ((hf'O.const_smul_left √c).congr' (hgeq.mono fun s hs ↦ by
        rw [hs.deriv_eq, deriv_fun_const_smul _ (hf.differentiable (by simp) s)]; rfl) .rfl) hq hq'⟩

/-- Sections decaying at the nondegenerate end lie in `W_u`: the counterpart of
`TauCeti.DegenerateEndWeight.exists_mem_weightedSobolev_ofVelocity` at `-∞`, where the tail weight
is constant, for a smooth section `f` vanishing on `(b, ∞)`. -/
private theorem exists_mem_weightedSobolev_ofVelocity_of_isBigO_atBot (hq : 1 < q) (hq' : q ≠ ⊤)
    (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c) (hvbot : deriv v =O[atBot] v)
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) {b : ℝ} (hfb : ∀ s > b, f s = 0)
    (hfO : f =O[atBot] fun s : ℝ ↦ s⁻¹) (hf'O : deriv f =O[atBot] fun s : ℝ ↦ s⁻¹) :
    ∃ x ∈ (ofVelocity v c a hv hne hc).weightedSobolev q,
      x 0 =ᵐ[volume] fun s ↦ √(tailWeight v c a s) • f s := by
  have hσ : Continuous (tailWeight v c a) := continuous_tailWeight hv.continuous fun s _ ↦ hne s
  have hPf : ContDiff ℝ ∞ fun s ↦ (ℝ ∙ v s).starProjection (f s) :=
    (hv.starProjection_span_singleton hne).clm_apply hf
  have hweight {g : ℝ → E} (hgO : g =O[atBot] fun s : ℝ ↦ s⁻¹) :
      (fun s ↦ tailWeight v c a s • g s) =O[atBot] fun s : ℝ ↦ s⁻¹ := by
    simpa using (tailWeight_eventuallyEq_atBot.trans_isBigO
      (isBigO_const_const c (one_ne_zero (α := ℝ)) _)).smul hgO
  obtain ⟨h₀, h₁⟩ := memLp_sqrt_tailWeight_smul_of_isBigO_atBot q (a := a) hq hq' hv hne hc hf hfb
    hfO hf'O
  have hPfb : ∀ s > b, deriv (fun s ↦ (ℝ ∙ v s).starProjection (f s)) s = 0 :=
    fun s hs ↦ deriv_eq_zero_of_forall_le_eq (c := 0)
      (fun r hr ↦ by simp [hfb r (hs.trans_le hr)]) le_rfl
  have h₂ : MemLp (fun s ↦
      tailWeight v c a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (f s)) s) q volume :=
    (hσ.smul
      (hPf.continuous_deriv (by simp))).continuousOn.memLp_of_forall_gt_eq_zero_of_isBigO_inv
        (b := b) (fun s hs ↦ by rw [Pi.smul_apply', hPfb s hs, smul_zero])
        (hweight (isBigO_deriv_starProjection_span_singleton
          (.of_forall (hv.differentiable (by simp))) (.of_forall hne) hvbot
          (.of_forall (hf.differentiable (by simp))) hfO hf'O)) hq hq'
  have hinvO : (fun s : ℝ ↦ (1 + |s|)⁻¹) =O[atBot] fun _ ↦ (1 : ℝ) :=
    IsBigO.of_bound 1 (.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one]
      exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg s]))
  have h₃ : MemLp (fun s ↦ (1 + |s|)⁻¹ • tailWeight v c a s • (ℝ ∙ v s).starProjection (f s)) q
      volume :=
    (((by fun_prop : Continuous fun s : ℝ ↦ 1 + |s|).inv₀ fun s ↦
      (show (0 : ℝ) < 1 + |s| by positivity).ne').smul (hσ.smul
        hPf.continuous)).continuousOn.memLp_of_forall_gt_eq_zero_of_isBigO_inv (b := b)
        (fun s hs ↦ by simp [hfb s hs])
        ((hinvO.smul (hweight ((isBigO_starProjection_apply (fun s ↦ ℝ ∙ v s) f).trans
          hfO))).congr_right fun s ↦ one_smul ℝ _) hq hq'
  obtain ⟨x, hx, hx₀, -⟩ := (ofVelocity v c a hv hne hc).exists_mem_weightedSobolev_ae_eq q
    hq' hf (by simpa only [ofVelocity_weight] using h₀) (by simpa only [ofVelocity_weight] using h₁)
    (by simpa only [ofVelocity_weight, ofVelocity_proj] using h₂)
    (by simpa only [ofVelocity_weight, ofVelocity_proj] using h₃)
  exact ⟨x, hx, by simpa only [ofVelocity_weight] using hx₀⟩

/-- **Decaying sections along a trajectory with a degenerate end lie in `W_u`.** Let the velocity
`v` of a trajectory be smooth and never vanish, with the fold estimates `s⁻² = O(‖v s‖)` and
`v' = O(s⁻³)` at `+∞` and with `v' = O(v)` at `-∞`. Then, for `1 < q < ∞`, every smooth `f` with
`f = O(s⁻²)` and `f' = O(s⁻³)` at `+∞`, and with `f` and `f'` of order `O(s⁻¹)` at `-∞`, is the
section of an element of `W_u`. -/
theorem exists_evalCLM_eq_ofVelocity [CompleteSpace E] (hq : 1 < q) (hq' : q ≠ ⊤)
    (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hvbot : deriv v =O[atBot] v)
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (hfO : f =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) (hf'O : deriv f =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hfO' : f =O[atBot] fun s : ℝ ↦ s⁻¹) (hf'O' : deriv f =O[atBot] fun s : ℝ ↦ s⁻¹) :
    ∃ x : (ofVelocity v c a hv hne hc).weightedSobolev q,
      ∀ s, (ofVelocity v c a hv hne hc).evalCLM q s x = f s := by
  refine exists_evalCLM_eq_of_forall_eventuallyEq _ q hf (fun g hg hg0 hgf ↦ ?_)
    fun g hg hg0 hgf ↦ ?_
  · obtain ⟨x, hx, hx₀, -⟩ := exists_mem_weightedSobolev_ofVelocity q (a := a) hq hq' hv hne hc
      hfold hfold' hg hg0 (hfO.congr' hgf.symm .rfl) (hf'O.congr' hgf.deriv_atTop.symm .rfl)
    exact ⟨⟨x, hx⟩, evalCLM_eq_of_ae_eq _ q hg.continuous
      (by simpa only [ofVelocity_weight] using hx₀)⟩
  · obtain ⟨x, hx, hx₀⟩ := exists_mem_weightedSobolev_ofVelocity_of_isBigO_atBot q (a := a) hq hq'
      hv hne hc hvbot hg hg0 (hfO'.congr' hgf.symm .rfl) (hf'O'.congr' hgf.deriv_atBot.symm .rfl)
    exact ⟨⟨x, hx⟩, evalCLM_eq_of_ae_eq _ q hg.continuous
      (by simpa only [ofVelocity_weight] using hx₀)⟩

end DegenerateEndWeight

end TauCeti
