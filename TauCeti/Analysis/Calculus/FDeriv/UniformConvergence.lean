/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Uniform derivative convergence after composition

Uniform derivative convergence remains uniform after composition with a fixed differentiable
map whose derivative is bounded on the set in question. A right inverse gives the identity
as limiting derivative. No completeness is required.

Consequently, if maps `w k` converge to `u` in `C¹` locally uniformly on an open set `U`, then
their compositions with a `C¹` map `φ` converge in `C¹` uniformly on every compact set `K` that
`φ` sends into `U`
(`TendstoLocallyUniformlyOn.eventually_forall_norm_comp_sub_add_norm_sub_le`).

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

/-- **`C¹` convergence read in a chart.** If `w k → u` in `C¹` locally uniformly on an open set
`U`, then for a `C¹` map `φ` sending a compact set `K` into `U`, `w k ∘ φ → u ∘ φ` in `C¹`
uniformly on `K`: eventually the values and the derivatives are together within `ε` on `K`. -/
theorem TendstoLocallyUniformlyOn.eventually_forall_norm_comp_sub_add_norm_sub_le
    {𝕜 E F G ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {l : Filter ι} {U : Set F} {w : ι → F → G}
    {u : F → G} (hwu : TendstoLocallyUniformlyOn w u l U)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv 𝕜 (w k)) (fderiv 𝕜 u) l U)
    (hU : IsOpen U) (hu : DifferentiableOn 𝕜 u U) (hw : ∀ k, DifferentiableOn 𝕜 (w k) U)
    {φ : E → F} (hφ : ContDiff 𝕜 1 φ) {K : Set E} (hK : IsCompact K) (hKU : MapsTo φ K U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ x ∈ K, ‖(w k ∘ φ) x - (u ∘ φ) x‖ +
      ‖fderiv 𝕜 (w k ∘ φ) x - fderiv 𝕜 (u ∘ φ) x‖ ≤ ε := by
  have hφK : IsCompact (φ '' K) := hK.image hφ.continuous
  have hd {f : F → G} (hf : DifferentiableOn 𝕜 f U) {x : E} (hx : x ∈ K) :
      DifferentiableAt 𝕜 f (φ x) :=
    hf.differentiableAt (hU.mem_nhds (hKU hx))
  have hdφ (x : E) (_ : x ∈ K) : DifferentiableAt 𝕜 φ x := hφ.differentiable one_ne_zero x
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hφ.continuous_fderiv one_ne_zero).continuousOn
  have hD := ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hφK).1
    (hdwu.mono hKU.image_subset)).fderiv_comp hdφ (.of_forall fun k _ hx ↦ hd (hw k) hx) hM
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hφK).1
        (hwu.mono hKU.image_subset)) (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.1 hD (ε / 2) (half_pos hε)] with k h₁ h₂ x hx
  have hA := h₁ _ (mem_image_of_mem φ hx)
  have hB := h₂ x hx
  rw [dist_comm, dist_eq_norm] at hA hB
  rw [← fderiv_comp x (hd hu hx) (hdφ x hx)] at hB
  rw [Function.comp_apply, Function.comp_apply]
  linarith
