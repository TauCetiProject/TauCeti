/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Divergence
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.Probability.Malliavin.ChainRule
import TauCeti.Probability.Malliavin.Derivative.ProductRule

/-!
# Product rules for the divergence

Let `W` be an isonormal Gaussian process on a real Hilbert space `H`. The divergence `δ` is the
adjoint of the Malliavin derivative `D`. For `F ∈ 𝔻^{1,2}` and `u` in the domain of `δ`, if `F u`
and `F δ(u) − ⟪DF, u⟫` are square integrable, the latter expression is a divergence of `F u`.
The Wiener integral `W h` is a divergence of the constant process `h`, and
`F W h − ⟪DF, h⟫` is a divergence of `F h`. When `gaussianL2 W P = ⊤`, divergences are
unique, so these expressions equal `δ(F u)`, `δ(h)` and `δ(F h)`, respectively.

## Main results

* `TauCeti.IsIsonormal.isDivergence_smul` and `TauCeti.IsIsonormal.isDivergence_smul_const`
  give the divergence relation for the products.
* `TauCeti.IsIsonormal.divergence_smul` and `TauCeti.IsIsonormal.divergence_smul_const`
  give the formulas for `δ` under the generation hypothesis `gaussianL2 W P = ⊤`.

## Implementation notes

The identities are tested on compactly supported smooth cylinder functionals `G`, which suffices
by `TauCeti.IsIsonormal.isDivergence_of_forall_hasCompactSupport`. The product rule
`TauCeti.mk_mem_malliavinGraph_mul` applies to `G` and to the truncation `F χₘ(F)`, for
smooth cutoffs `χₘ` that tend to `1`, and the truncation is removed by dominated convergence.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006,
  Propositions 1.3.3–1.3.4, p. 39.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Proposition 2.5.4, p. 34.
* G. Da Prato, *Introduction to Stochastic Analysis and Malliavin Calculus*, Edizioni della
  Normale, 2014, Proposition 3.15, p. 34.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

/-! ### The truncated duality identity -/

/-- The truncation `F χ(F)` of `F ∈ 𝔻^{1,2}`, for a bounded `C¹` function `χ` with `t χ'(t)`
bounded, lies in the graph of the Malliavin derivative with derivative `(t χ(t))'(F) DF`. -/
private theorem exists_mem_malliavinGraph_mul_cutoff [IsFiniteMeasure P] {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {C : ℝ}
    (hχ1 : ∀ t, |χ t| ≤ 1) (hχd : ∀ t, |t * deriv χ t| ≤ C) :
    ∃ (Φ : Lp ℝ 2 P) (DΦ : Lp H 2 P), Φ =ᵐ[P] (fun ω ↦ F ω * χ (F ω)) ∧
      DΦ =ᵐ[P] (fun ω ↦ deriv (fun s : ℝ ↦ s * χ s) (F ω) • malliavinDeriv W P F ω) ∧
      (Φ, DΦ) ∈ malliavinGraph W P := by
  have hφ1 : ContDiff ℝ 1 (fun t : ℝ ↦ t * χ t) := contDiff_id.mul hχ
  have hφb (t : ℝ) : |deriv (fun s : ℝ ↦ s * χ s) t| ≤ 1 + C := by
    have hd : HasDerivAt (fun s : ℝ ↦ s * χ s) (1 * χ t + t * deriv χ t) t :=
      (hasDerivAt_id t).mul ((hχ.differentiable (by simp)) t).hasDerivAt
    rw [hd.deriv, one_mul]
    exact (abs_add_le _ _).trans (add_le_add (hχ1 t) (hχd t))
  have hχm : AEStronglyMeasurable (fun ω ↦ χ (F ω)) P :=
    hχ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)
  have hFχ : MemLp (fun ω ↦ F ω * χ (F ω)) 2 P := (Lp.memLp F).mul (memLp_top_of_bound hχm 1
    (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hχ1 (F ω)))
  have hDφm : AEStronglyMeasurable (fun ω ↦ deriv (fun s : ℝ ↦ s * χ s) (F ω)) P :=
    (hφ1.continuous_deriv le_rfl).comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)
  have hDFχ : MemLp (fun ω ↦ deriv (fun s : ℝ ↦ s * χ s) (F ω) • malliavinDeriv W P F ω)
      2 P := (memLp_top_of_bound hDφm (1 + C)
        (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hφb (F ω))).smul (Lp.memLp _)
  exact ⟨_, _, hFχ.coeFn_toLp, hDFχ.coeFn_toLp, mk_mem_malliavinGraph_comp_real
    (mk_malliavinDeriv_mem_malliavinGraph hF) hφ1 hφb hFχ.coeFn_toLp hDFχ.coeFn_toLp⟩

/-- The duality identity tested on the product of a truncated `F` and a compactly supported
smooth cylinder. -/
private theorem integral_cutoff_identity [CompleteSpace H] (hW : IsIsonormal W P)
    {F V : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) {u : Lp H 2 P} (hV : IsDivergence W P u V)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {C : ℝ}
    (hχ1 : ∀ t, |χ t| ≤ 1) (hχd : ∀ t, |t * deriv χ t| ≤ C)
    {n : ℕ} {k : Fin n → H} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    {G : Lp ℝ 2 P} {DG : Lp H 2 P} (hG : G =ᵐ[P] fun ω ↦ f (wVec W k ω))
    (hDG : DG =ᵐ[P] cylinderGrad W k f) :
    ∫ ω, (F ω * χ (F ω)) * ⟪DG ω, u ω⟫ ∂P =
      ∫ ω, χ (F ω) * (G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫)) -
        (F ω * deriv χ (F ω)) * (G ω * ⟪malliavinDeriv W P F ω, u ω⟫) ∂P := by
  have := hW.isProbabilityMeasure
  -- The truncated product `F χ(F) G` lies in the graph.
  obtain ⟨Φ, DΦ, hΦ, hDΦ, hΦg⟩ := exists_mem_malliavinGraph_mul_cutoff hF hχ hχ1 hχd
  obtain ⟨CG, hCG⟩ := exists_ae_bound_of_ae_eq_comp_wVec hf.continuous hfc hG
  obtain ⟨CD, hCD⟩ := exists_ae_bound_of_ae_eq_cylinderGrad (hf.of_le (by simp)) hfc hDG
  have hGt := memLp_top_of_bound (Lp.aestronglyMeasurable G) CG hCG
  have hDGt := memLp_top_of_bound (Lp.aestronglyMeasurable DG) CD hCD
  have hGg : (G, DG) ∈ malliavinGraph W P := smoothGraph_subset_malliavinGraph
    (mem_smoothGraph_iff.2 ⟨n, k, f, hfc.hasTemperateGrowth (by simpa using hf), hG, hDG⟩)
  have hT : MemLp (fun ω ↦ Φ ω * G ω) 2 P := (Lp.memLp Φ).mul hGt
  have hDT := (Lp.memLp Φ).smul_add_smul (Lp.memLp DΦ) hGt hDGt
  have hgraph := mk_mem_malliavinGraph_mul hΦg hGg ((Lp.memLp Φ).smul hDGt)
    (hGt.smul (Lp.memLp DΦ)) hT.coeFn_toLp hDT.coeFn_toLp
  -- Test the divergence `V` of `u` on it and expand both sides.
  have hdual := isDivergence_iff.1 hV _
    (mem_sobolev12_iff_exists_mem_malliavinGraph.2 ⟨_, hgraph⟩)
  rw [hW.malliavinDeriv_eq_of_mem_malliavinGraph hgraph,
    L2.inner_eq_integral_mul (Filter.EventuallyEq.refl _ _), L2.inner_def] at hdual
  have hTae : (fun ω ↦ hT.toLp _ ω * V ω) =ᵐ[P] fun ω ↦ (F ω * χ (F ω)) * G ω * V ω := by
    filter_upwards [hT.coeFn_toLp, hΦ] with ω h1 h2
    rw [h1, h2]
  have he2 : ∫ ω, ⟪hDT.toLp _ ω, u ω⟫ ∂P =
      ∫ ω, (F ω * χ (F ω)) * ⟪DG ω, u ω⟫ +
        deriv (fun s : ℝ ↦ s * χ s) (F ω) * (G ω * ⟪malliavinDeriv W P F ω, u ω⟫) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hDT.coeFn_toLp, hΦ, hDΦ] with ω h1 h2 h3
    rw [h1, h2, h3, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
    ring
  -- Split the integrals and rearrange.
  have i1 := ((Lp.memLp (hT.toLp _)).integrable_mul (Lp.memLp V)).congr hTae
  have i2 : Integrable (fun ω ↦ (F ω * χ (F ω)) * ⟪DG ω, u ω⟫) P := by
    refine (MemLp.integrable_inner ((Lp.memLp Φ).smul hDGt) (Lp.memLp u)).congr ?_
    filter_upwards [hΦ] with ω hω
    simp only [Pi.smul_apply', hω, real_inner_smul_left]
  have i3 : Integrable (fun ω ↦ deriv (fun s : ℝ ↦ s * χ s) (F ω) *
      (G ω * ⟪malliavinDeriv W P F ω, u ω⟫)) P := by
    refine ((MemLp.integrable_inner (Lp.memLp DΦ) (Lp.memLp u)).bdd_mul
      (Lp.aestronglyMeasurable G) hCG).congr ?_
    filter_upwards [hDΦ] with ω hω
    rw [hω, real_inner_smul_left]
    ring
  rw [integral_congr_ae hTae, he2, integral_add i2 i3] at hdual
  have hsplit (ω : Ω) : χ (F ω) * (G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫)) -
      (F ω * deriv χ (F ω)) * (G ω * ⟪malliavinDeriv W P F ω, u ω⟫) =
      (F ω * χ (F ω)) * G ω * V ω -
        deriv (fun s : ℝ ↦ s * χ s) (F ω) * (G ω * ⟪malliavinDeriv W P F ω, u ω⟫) := by
    have hd : HasDerivAt (fun s : ℝ ↦ s * χ s) (1 * χ (F ω) + F ω * deriv χ (F ω)) (F ω) :=
      (hasDerivAt_id (F ω)).mul ((hχ.differentiable (by simp)) (F ω)).hasDerivAt
    rw [hd.deriv]
    ring
  rw [integral_congr_ae (.of_forall hsplit), integral_sub i1 i3]
  linarith

/-! ### Removing the truncation -/

/-- The left side of the truncated duality identity converges as the cutoffs expand. -/
private theorem tendsto_integral_mul_cutoff_inner {F : Lp ℝ 2 P} {u DG : Lp H 2 P}
    (hFu : MemLp (fun ω ↦ F ω • u ω) 2 P) {χ : ℕ → ℝ → ℝ} (hχ : ∀ m, Continuous (χ m))
    (hχ1 : ∀ m t, |χ m t| ≤ 1) (hχlim : ∀ t, ∀ᶠ m in atTop, χ m t = 1) :
    Tendsto (fun m ↦ ∫ ω, (F ω * χ m (F ω)) * ⟪DG ω, u ω⟫ ∂P) atTop
      (𝓝 (∫ ω, ⟪DG ω, F ω • u ω⟫ ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖⟪DG ω, F ω • u ω⟫‖)
    (fun m ↦ ?_) (MemLp.integrable_inner (Lp.memLp DG) hFu).norm (fun m ↦ ?_) ?_
  · exact ((Lp.aestronglyMeasurable F).mul ((hχ m).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable F))).mul
      ((Lp.aestronglyMeasurable DG).inner (Lp.aestronglyMeasurable u))
  · refine .of_forall fun ω ↦ ?_
    rw [real_inner_smul_right]
    simp only [norm_mul, Real.norm_eq_abs]
    calc |F ω| * |χ m (F ω)| * |⟪DG ω, u ω⟫|
        ≤ |F ω| * 1 * |⟪DG ω, u ω⟫| := by
          gcongr
          exact hχ1 m (F ω)
      _ = |F ω| * |⟪DG ω, u ω⟫| := by ring
  · refine .of_forall fun ω ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [hχlim (F ω)] with m hm
    rw [hm, mul_one, real_inner_smul_right]

/-- The right side of the truncated duality identity converges as the cutoffs expand. -/
private theorem tendsto_integral_cutoff_sub [IsFiniteMeasure P] {F V G : Lp ℝ 2 P}
    {u : Lp H 2 P} (hR : MemLp (fun ω ↦ F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫) 2 P)
    {CG : ℝ} (hCG : ∀ᵐ ω ∂P, ‖G ω‖ ≤ CG) {χ : ℕ → ℝ → ℝ} (hχ : ∀ m, ContDiff ℝ 1 (χ m))
    {C : ℝ} (hχ1 : ∀ m t, |χ m t| ≤ 1) (hχd : ∀ m t, |t * deriv (χ m) t| ≤ C)
    (hχlim : ∀ t, ∀ᶠ m in atTop, χ m t = 1 ∧ deriv (χ m) t = 0) :
    Tendsto (fun m ↦ ∫ ω, χ m (F ω) * (G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫)) -
        (F ω * deriv (χ m) (F ω)) * (G ω * ⟪malliavinDeriv W P F ω, u ω⟫) ∂P) atTop
      (𝓝 (∫ ω, G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫) ∂P)) := by
  have hRI : Integrable (fun ω ↦ G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫)) P :=
    (hR.integrable one_le_two).bdd_mul (Lp.aestronglyMeasurable G) hCG
  have hDI : Integrable (fun ω ↦ G ω * ⟪malliavinDeriv W P F ω, u ω⟫) P :=
    (MemLp.integrable_inner (Lp.memLp _) (Lp.memLp u)).bdd_mul (Lp.aestronglyMeasurable G) hCG
  refine tendsto_integral_of_dominated_convergence
    (fun ω ↦ ‖G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫)‖ +
      C * ‖G ω * ⟪malliavinDeriv W P F ω, u ω⟫‖)
    (fun m ↦ ?_) (hRI.norm.add (hDI.norm.const_mul C)) (fun m ↦ ?_) ?_
  · exact (((hχ m).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)).mul
      hRI.aestronglyMeasurable).sub (((Lp.aestronglyMeasurable F).mul
        (((hχ m).continuous_deriv le_rfl).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable F))).mul hDI.aestronglyMeasurable)
  · refine .of_forall fun ω ↦ (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (by simpa only [Real.norm_eq_abs] using hχ1 m (F ω))
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [Real.norm_eq_abs] using hχd m (F ω)) (norm_nonneg _)
  · refine .of_forall fun ω ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [hχlim (F ω)] with m hm
    rw [hm.1, hm.2]
    ring

/-! ### The product rule for the divergence -/

/-- **Factoring a scalar out of a divergence.** Let `W` be an isonormal process on a complete
inner product space, `F ∈ 𝔻^{1,2}` and `V` a divergence of `u`. If `F u` and
`F V − ⟪DF, u⟫` are square integrable, then `F V − ⟪DF, u⟫` is a divergence of `F u`. -/
theorem IsIsonormal.isDivergence_smul [CompleteSpace H] (hW : IsIsonormal W P)
    {F V : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) {u : Lp H 2 P} (hV : IsDivergence W P u V)
    (hFu : MemLp (fun ω ↦ F ω • u ω) 2 P)
    (hR : MemLp (fun ω ↦ F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫) 2 P) :
    IsDivergence W P (toL2 P fun ω ↦ F ω • u ω)
      (toL2 P fun ω ↦ F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫) := by
  have := hW.isProbabilityMeasure
  -- It suffices to test against compactly supported smooth cylinders `G`.
  refine hW.isDivergence_of_forall_hasCompactSupport dense_univ
    fun x n k f _ hf hfc hG hDG ↦ ?_
  obtain ⟨G, DG⟩ := x
  dsimp only at hG hDG ⊢
  rw [L2.inner_eq_integral_mul (Filter.EventuallyEq.refl _ _), L2.inner_def]
  -- Truncate `F` by expanding cutoffs `χ m` and pass to the limit on both sides.
  obtain ⟨C, χ, hχ, _, hχ1, hχd, hχlim⟩ := exists_expanding_cutoff_abs_deriv_le
  obtain ⟨CG, hCG⟩ := exists_ae_bound_of_ae_eq_comp_wVec hf.continuous hfc hG
  have hχ' (m : ℕ) : ContDiff ℝ 1 (χ m) := (hχ m).of_le (by simp)
  have herr (m : ℕ) (t : ℝ) := abs_mul_le_of_abs_le_mul_inv (hχd m t)
  have heq := tendsto_nhds_unique (tendsto_integral_cutoff_sub hR hCG hχ' hχ1 herr hχlim)
    ((tendsto_integral_mul_cutoff_inner hFu (fun m ↦ (hχ m).continuous) hχ1
      fun t ↦ (hχlim t).mono fun _ h ↦ h.1).congr fun m ↦
        integral_cutoff_identity hW hF hV (hχ' m) (hχ1 m) (herr m) hf hfc hG hDG)
  calc ∫ ω, G ω * toL2 P (fun ω ↦ F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫) ω ∂P
      = ∫ ω, G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hR.coeFn_toL2] with ω hω
        rw [hω]
    _ = ∫ ω, ⟪DG ω, F ω • u ω⟫ ∂P := heq
    _ = ∫ ω, ⟪DG ω, toL2 P (fun ω ↦ F ω • u ω) ω⟫ ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hFu.coeFn_toL2] with ω hω
        rw [hω]

/-- **Factoring a scalar out of the divergence.** Let `W` be an isonormal process on a complete
inner product space that generates the σ-algebra up to null sets. For `F ∈ 𝔻^{1,2}` and `u` in
the domain of the divergence, if `F u` and `F δ(u) − ⟪DF, u⟫` are square integrable, then `F u`
is in the domain and `δ(F u) = F δ(u) − ⟪DF, u⟫`. -/
theorem IsIsonormal.divergence_smul [CompleteSpace H] (hW : IsIsonormal W P)
    (hgen : gaussianL2 W P = ⊤) {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P)
    {u : Lp H 2 P} (hu : u ∈ divergenceDom W P)
    (hFu : MemLp (fun ω ↦ F ω • u ω) 2 P)
    (hr : MemLp (fun ω ↦ F ω * divergence W P u ω - ⟪malliavinDeriv W P F ω, u ω⟫) 2 P) :
    toL2 P (fun ω ↦ F ω • u ω) ∈ divergenceDom W P ∧
      divergence W P (toL2 P fun ω ↦ F ω • u ω) =
        toL2 P fun ω ↦ F ω * divergence W P u ω - ⟪malliavinDeriv W P F ω, u ω⟫ := by
  have h := hW.isDivergence_smul hF (isDivergence_divergence hu) hFu hr
  exact ⟨h.mem_divergenceDom, hW.divergence_eq_of_isDivergence hgen h⟩

/-! ### The divergence in a deterministic direction -/

/-- **The divergence in a deterministic direction.** For an isonormal process on a complete inner
product space and `F ∈ 𝔻^{1,2}`, `F W h − ⟪DF, h⟫` is square integrable and is a divergence of
`F h`. -/
theorem IsIsonormal.isDivergence_smul_const [CompleteSpace H] (hW : IsIsonormal W P)
    {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) (h : H) :
    MemLp (fun ω ↦ F ω * W h ω - ⟪malliavinDeriv W P F ω, h⟫) 2 P ∧
      IsDivergence W P (toL2 P fun ω ↦ F ω • h)
        (toL2 P fun ω ↦ F ω * W h ω - ⟪malliavinDeriv W P F ω, h⟫) := by
  have := hW.isProbabilityMeasure
  have hWh := hW.memLp_two h
  have hR : MemLp (fun ω ↦ F ω * W h ω - ⟪malliavinDeriv W P F ω, h⟫) 2 P :=
    (hW.memLp_mul_eval hF h).sub ((Lp.memLp (malliavinDeriv W P F)).inner_const h)
  have hFu : MemLp (fun ω ↦ F ω • (toL2 P (fun _ : Ω ↦ h)) ω) 2 P := by
    refine (Lp.memLp F).smul (memLp_top_of_bound (Lp.aestronglyMeasurable _) ‖h‖ ?_)
    filter_upwards [(memLp_const h : MemLp (fun _ : Ω ↦ h) 2 P).coeFn_toL2] with ω hω
    rw [hω]
  have hR'ae : (fun ω ↦ F ω * toL2 P (W h) ω -
      ⟪malliavinDeriv W P F ω, toL2 P (fun _ : Ω ↦ h) ω⟫) =ᵐ[P]
      fun ω ↦ F ω * W h ω - ⟪malliavinDeriv W P F ω, h⟫ := by
    filter_upwards [hWh.coeFn_toL2,
      (memLp_const h : MemLp (fun _ : Ω ↦ h) 2 P).coeFn_toL2] with ω h1 h2
    rw [h1, h2]
  have hR' := hR.ae_eq hR'ae.symm
  have hd := hW.isDivergence_smul hF (hW.isDivergence_const h) hFu hR'
  have hFuae : (fun ω ↦ F ω • (toL2 P (fun _ : Ω ↦ h)) ω) =ᵐ[P]
      fun ω ↦ F ω • h := by
    filter_upwards [(memLp_const h : MemLp (fun _ : Ω ↦ h) 2 P).coeFn_toL2] with ω hω
    rw [hω]
  rw [toL2_congr_ae hFuae, toL2_congr_ae hR'ae] at hd
  exact ⟨hR, hd⟩

/-- **The divergence in a deterministic direction.** Let `W` be an isonormal process on a complete
inner product space that generates the σ-algebra up to null sets. For `F ∈ 𝔻^{1,2}` and `h ∈ H`,
`F W h − ⟪DF, h⟫` is square integrable, `F h` is in the domain of the divergence and
`δ(F h) = F W h − ⟪DF, h⟫`. -/
theorem IsIsonormal.divergence_smul_const [CompleteSpace H] (hW : IsIsonormal W P)
    (hgen : gaussianL2 W P = ⊤) {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) (h : H) :
    MemLp (fun ω ↦ F ω * W h ω - ⟪malliavinDeriv W P F ω, h⟫) 2 P ∧
      toL2 P (fun ω ↦ F ω • h) ∈ divergenceDom W P ∧
      divergence W P (toL2 P fun ω ↦ F ω • h) =
        toL2 P fun ω ↦ F ω * W h ω - ⟪malliavinDeriv W P F ω, h⟫ := by
  obtain ⟨hR, hd⟩ := hW.isDivergence_smul_const hF h
  exact ⟨hR, hd.mem_divergenceDom, hW.divergence_eq_of_isDivergence hgen hd⟩

end TauCeti
