/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Algebra
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Uniform derivative convergence after composition

Uniform derivative convergence remains uniform after composition with a fixed differentiable
map whose derivative is bounded on the set in question. A right inverse gives the identity
as limiting derivative. Uniform convergence of the derivatives also survives multiplication
by a fixed scalar function bounded with bounded derivative on the set, provided the values also
converge uniformly, by the product rule (`TendstoUniformlyOn.fderiv_smul`). No completeness is
required. On an open subset of a locally compact space, multiplication by a fixed `C¹` scalar
function therefore preserves locally uniform convergence of values and derivatives together
(`TendstoLocallyUniformlyOn.smul_and_fderiv_smul_of_contDiffOn`).

## References

* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set Filter
open scoped Topology

/-- A bounded derivative of the inner map preserves uniform convergence of derivatives
under composition, with the limit given by the chain rule. -/
theorem TendstoUniformlyOn.fderiv_comp
    {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {ι : Type*} {l : Filter ι} {K : Set G} {f : E → F} {g : G → E} {fseq : ι → E → F}
    (h : TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k)) (fderiv 𝕜 f) l (g '' K))
    (hg : ∀ x ∈ K, DifferentiableAt 𝕜 g x)
    (hs : ∀ᶠ k in l, ∀ x ∈ K, DifferentiableAt 𝕜 (fseq k) (g x)) {B : ℝ}
    (hB : ∀ x ∈ K, ‖fderiv 𝕜 g x‖ ≤ B) :
    TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k ∘ g))
      (fun x ↦ (fderiv 𝕜 f (g x)).comp (fderiv 𝕜 g x)) l K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hden : 0 < max B 0 + 1 := by positivity
  filter_upwards [hs, Metric.tendstoUniformlyOn_iff.mp h _ (div_pos hε hden)]
    with k hk hsmall x hx
  rw [dist_eq_norm, norm_sub_rev, _root_.fderiv_comp x (hk x hx) (hg x hx),
    ← ContinuousLinearMap.sub_comp]
  have hd : ‖fderiv 𝕜 (fseq k) (g x) - fderiv 𝕜 f (g x)‖ < ε / (max B 0 + 1) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hsmall _ (mem_image_of_mem g hx)
  calc
    _ ≤ ‖fderiv 𝕜 (fseq k) (g x) - fderiv 𝕜 f (g x)‖ * ‖fderiv 𝕜 g x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv 𝕜 (fseq k) (g x) - fderiv 𝕜 f (g x)‖ * (max B 0 + 1) := by
      gcongr
      exact (hB x hx).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
    _ < ε := (lt_div_iff₀ hden).mp hd

/-- If values and derivatives converge uniformly on `K`, then after multiplying by a fixed scalar
function `c`, bounded with bounded derivative on `K`, the derivatives still converge uniformly, to
the derivative of `c • f` given by the product rule. -/
theorem TendstoUniformlyOn.fderiv_smul
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : Type*} {l : Filter ι} {K : Set E} {f : E → F} {fseq : ι → E → F} {c : E → 𝕜}
    (h : TendstoUniformlyOn fseq f l K)
    (hd : TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k)) (fderiv 𝕜 f) l K)
    (hc : ∀ x ∈ K, DifferentiableAt 𝕜 c x) (hf : ∀ x ∈ K, DifferentiableAt 𝕜 f x)
    (hs : ∀ᶠ k in l, ∀ x ∈ K, DifferentiableAt 𝕜 (fseq k) x) {B : ℝ}
    (hB : ∀ x ∈ K, ‖c x‖ ≤ B ∧ ‖fderiv 𝕜 c x‖ ≤ B) :
    TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (fun x ↦ c x • fseq k x))
      (fderiv 𝕜 fun x ↦ c x • f x) l K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hden : 0 < 4 * (max B 0 + 1) := by positivity
  filter_upwards [hs, Metric.tendstoUniformlyOn_iff.mp h _ (div_pos hε hden),
    Metric.tendstoUniformlyOn_iff.mp hd _ (div_pos hε hden)] with k hk hsmall hdsmall x hx
  rw [dist_eq_norm, norm_sub_rev, fderiv_fun_smul (hc x hx) (hk x hx),
    fderiv_fun_smul (hc x hx) (hf x hx)]
  have h₀ : ‖fseq k x - f x‖ < ε / (4 * (max B 0 + 1)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hsmall x hx
  have h₁ : ‖fderiv 𝕜 (fseq k) x - fderiv 𝕜 f x‖ < ε / (4 * (max B 0 + 1)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hdsmall x hx
  have hB' : ‖c x‖ ≤ max B 0 + 1 ∧ ‖fderiv 𝕜 c x‖ ≤ max B 0 + 1 :=
    ⟨(hB x hx).1.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)),
      (hB x hx).2.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))⟩
  -- The difference is `c x • (∂fseq k - ∂f) + ∂c ⊗ (fseq k - f)`.
  have he : c x • fderiv 𝕜 (fseq k) x + (fderiv 𝕜 c x).smulRight (fseq k x) -
      (c x • fderiv 𝕜 f x + (fderiv 𝕜 c x).smulRight (f x)) =
      c x • (fderiv 𝕜 (fseq k) x - fderiv 𝕜 f x) +
        (fderiv 𝕜 c x).smulRight (fseq k x - f x) := by
    ext v
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_sub]
    abel
  set M := max B 0 + 1
  have hM : 0 < M := by positivity
  have h₂ : ‖c x‖ * ‖fderiv 𝕜 (fseq k) x - fderiv 𝕜 f x‖ ≤ M * (ε / (4 * M)) :=
    mul_le_mul hB'.1 h₁.le (norm_nonneg _) hM.le
  have h₃ : ‖fderiv 𝕜 c x‖ * ‖fseq k x - f x‖ ≤ M * (ε / (4 * M)) :=
    mul_le_mul hB'.2 h₀.le (norm_nonneg _) hM.le
  have h₄ : M * (ε / (4 * M)) = ε / 4 := by field_simp
  rw [he]
  calc _ ≤ ‖c x • (fderiv 𝕜 (fseq k) x - fderiv 𝕜 f x)‖ +
        ‖(fderiv 𝕜 c x).smulRight (fseq k x - f x)‖ := norm_add_le _ _
    _ ≤ ‖c x‖ * ‖fderiv 𝕜 (fseq k) x - fderiv 𝕜 f x‖ +
        ‖fderiv 𝕜 c x‖ * ‖fseq k x - f x‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact add_le_add_left
          (norm_smul_le (c x) (fderiv 𝕜 (fseq k) x - fderiv 𝕜 f x)) _
    _ < ε := by linarith [half_lt_self hε, h₂, h₃, h₄]

/-- If differentiable maps and their derivatives converge locally uniformly on an open set `U` of a
locally compact space, then after multiplying by a fixed scalar function `c`, `C¹` on `U`, the
values and the derivatives still converge locally uniformly, to `c • f` and its derivative. -/
theorem TendstoLocallyUniformlyOn.smul_and_fderiv_smul_of_contDiffOn
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : Type*} {l : Filter ι} {U : Set E} {f : E → F} {fseq : ι → E → F} {c : E → 𝕜}
    (h : TendstoLocallyUniformlyOn fseq f l U)
    (hd : TendstoLocallyUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k)) (fderiv 𝕜 f) l U)
    (hU : IsOpen U) (hc : ContDiffOn 𝕜 1 c U) (hf : DifferentiableOn 𝕜 f U)
    (hs : ∀ᶠ k in l, DifferentiableOn 𝕜 (fseq k) U) :
    TendstoLocallyUniformlyOn (fun k x ↦ c x • fseq k x) (fun x ↦ c x • f x) l U ∧
      TendstoLocallyUniformlyOn (fun k ↦ fderiv 𝕜 fun x ↦ c x • fseq k x)
        (fderiv 𝕜 fun x ↦ c x • f x) l U := by
  have hd' {g : E → F} (hg : DifferentiableOn 𝕜 g U) {x : E} (hx : x ∈ U) :
      DifferentiableAt 𝕜 g x :=
    hg.differentiableAt (hU.mem_nhds hx)
  refine ⟨(TauCeti.tendstoLocallyUniformly_const c).tendstoLocallyUniformlyOn.smul₀ h
    hc.continuousOn hf.continuousOn, ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at h hd ⊢
  intro K hKU hK
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (hc.continuousOn.mono hKU)
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn
    ((hc.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  exact (h K hKU hK).fderiv_smul (hd K hKU hK)
    (fun x hx ↦ ((hc.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hKU hx))))
    (fun x hx ↦ hd' hf (hKU hx)) (hs.mono fun k hk x hx ↦ hd' hk (hKU hx)) (B := max B₀ B₁)
    fun x hx ↦ ⟨(hB₀ x hx).trans (le_max_left _ _), (hB₁ x hx).trans (le_max_right _ _)⟩

/-- Composing with a right inverse makes the composite derivatives converge uniformly
to the identity when the derivative of the right inverse is bounded. -/
theorem TendstoUniformlyOn.fderiv_comp_of_rightInverse
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : Type*} {l : Filter ι} {K : Set F} {f : E → F} {g : F → E} {fseq : ι → E → F}
    (h : TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k)) (fderiv 𝕜 f) l (g '' K))
    (hf : ∀ x ∈ K, DifferentiableAt 𝕜 f (g x))
    (hg : ∀ x ∈ K, DifferentiableAt 𝕜 g x)
    (hs : ∀ᶠ k in l, ∀ x ∈ K, DifferentiableAt 𝕜 (fseq k) (g x))
    (hfg : ∀ x ∈ K, f ∘ g =ᶠ[𝓝 x] id) {B : ℝ}
    (hB : ∀ x ∈ K, ‖fderiv 𝕜 g x‖ ≤ B) :
    TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k ∘ g))
      (fun _ ↦ ContinuousLinearMap.id 𝕜 F) l K := by
  refine (h.fderiv_comp hg hs hB).congr_right fun x hx ↦ ?_
  dsimp only
  rw [← _root_.fderiv_comp x (hf x hx) (hg x hx), (hfg x hx).fderiv_eq, fderiv_id]
