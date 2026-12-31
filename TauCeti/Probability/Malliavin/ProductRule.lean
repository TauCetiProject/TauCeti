/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Derivative.Core
public import TauCeti.Probability.Malliavin.Divergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.Probability.Malliavin.ChainRule
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Product rules for the Malliavin derivative and the divergence

Let `W` be an isonormal Gaussian process on a real Hilbert space `H`. If `F ∈ 𝔻^{1,2}` and `G` is a
compactly supported smooth cylinder functional, then `FG ∈ 𝔻^{1,2}` and `D(FG) = F DG + G DF`.
The same identity holds on the smooth graph with no compact-support hypothesis, since smooth
cylinder functionals have moments of every order.

The divergence `δ` is the adjoint of `D`. For `F ∈ 𝔻^{1,2}` and `u` in the domain of `δ`, if `F u`
and `F δ(u) − ⟪DF, u⟫` are square integrable then `F u` lies in the domain and
`δ(F u) = F δ(u) − ⟪DF, u⟫`. The constant process `h` is in the domain with `δ(h) = W h`, and
`F W h` is square integrable, so `δ(F h) = F W h − ⟪DF, h⟫`.

## Main results

* `TauCeti.mk_mem_smoothGraph_mul`: the product rule on the smooth graph.
* `TauCeti.mk_mem_malliavinGraph_mul_cylinder` and
  `TauCeti.IsIsonormal.malliavinDeriv_mul_cylinder`: the product rule against a compactly supported
  smooth cylinder functional.
* `TauCeti.IsIsonormal.memLp_mul_eval`: `F W h` is square integrable for `F ∈ 𝔻^{1,2}`.
* `TauCeti.IsIsonormal.isDivergence_smul` and `TauCeti.IsIsonormal.divergence_smul`: factoring a
  scalar out of a divergence.
* `TauCeti.IsIsonormal.isDivergence_smul_const` and
  `TauCeti.IsIsonormal.divergence_smul_const`: `δ(F h) = F W h − ⟪DF, h⟫`.

## Implementation notes

The product rule on the closed graph is a limit: approximate `F` in the graph by smooth cylinder
functionals. Boundedness of the test function and of its gradient upgrades `L²` convergence of the
approximants to `L²` convergence of the products. The divergence identities are tested on
compactly supported smooth cylinder functionals, which form a core of `D`. Square integrability of
`F W h` is proved first on smooth cylinders, by the Gaussian integration-by-parts identity
`E[F² (W h)²] = ‖h‖² E[F²] + 2 E[F W h ⟪DF, h⟫]`, and then passes to the limit by Fatou's lemma.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006,
  Exercise 1.2.12, p. 36, and Propositions 1.3.3–1.3.4, p. 39.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Exercise 2.3.10, p. 32, and Proposition 2.5.4, p. 34.
* G. Da Prato, *Introduction to Stochastic Analysis and Malliavin Calculus*, Edizioni della
  Normale, 2014, Proposition 3.15, p. 34.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

/-! ### The product rule on the smooth graph -/

/-- The product of two pairs of the smooth graph lies in the smooth graph, with the product rule
for the gradients. -/
theorem mk_mem_smoothGraph_mul {x y : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ smoothGraph W P)
    (hy : y ∈ smoothGraph W P) {FG : Lp ℝ 2 P} {D : Lp H 2 P}
    (hFG : FG =ᵐ[P] fun ω ↦ x.1 ω * y.1 ω)
    (hD : D =ᵐ[P] fun ω ↦ x.1 ω • y.2 ω + y.1 ω • x.2 ω) :
    (FG, D) ∈ smoothGraph W P := by
  have hxy : ∀ i : Fin 2, ![x, y] i ∈ smoothGraph W P := by
    intro i
    fin_cases i <;> simp [hx, hy]
  obtain ⟨N, K, g, hg, h₁, h₂⟩ :=
    exists_common_cylinder_of_mem_smoothGraph (W := W) hxy
  refine mem_smoothGraph_iff.2 ⟨N, K, fun v ↦ g 0 v * g 1 v, (hg 0).mul (hg 1), ?_, ?_⟩
  · filter_upwards [hFG, h₁ 0, h₁ 1] with ω hω hxω hyω
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxω hyω
    rw [hω, hxω, hyω]
  · filter_upwards [hD, h₁ 0, h₁ 1, h₂ 0, h₂ 1] with ω hω hxω hyω hDx hDy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxω hyω hDx hDy
    have hf : DifferentiableAt ℝ (g 0) (wVec W K ω) :=
      ((hg 0).1.differentiable (by simp)).differentiableAt
    have hg' : DifferentiableAt ℝ (g 1) (wVec W K ω) :=
      ((hg 1).1.differentiable (by simp)).differentiableAt
    rw [hω, cylinderGrad_mul W K hf hg', hxω, hyω, hDx, hDy]

/-! ### Boundedness of compactly supported cylinders -/

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- A compactly supported continuous profile, evaluated on coordinates, is bounded. -/
private theorem exists_bound_comp_wVec {n : ℕ} {k : Fin n → H}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ C, ∀ ω, |f (wVec W k ω)| ≤ C := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  exact ⟨C, fun ω ↦ by simpa [Real.norm_eq_abs] using hC (wVec W k ω)⟩

/-- The gradient of a compactly supported `C¹` profile is bounded. -/
private theorem exists_bound_cylinderGrad {n : ℕ} {k : Fin n → H}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∃ C, ∀ ω, ‖cylinderGrad W k f ω‖ ≤ C := by
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hfd.bounded_above_of_compact_support (hfc.fderiv ℝ)
  refine ⟨max C 0 * ∑ i, ‖k i‖, fun ω ↦ (norm_cylinderGrad_le W k f ω).trans ?_⟩
  gcongr
  exact (hC _).trans (le_max_left _ _)

/-- Almost-everywhere bounds for a compactly supported cylinder and its gradient. -/
private theorem ae_bound_cylinder {n : ℕ} {k : Fin n → H}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    {G : Lp ℝ 2 P} {DG : Lp H 2 P} (hG : G =ᵐ[P] fun ω ↦ f (wVec W k ω))
    (hDG : DG =ᵐ[P] cylinderGrad W k f) :
    (∃ C, ∀ᵐ ω ∂P, ‖G ω‖ ≤ C) ∧ ∃ C, ∀ᵐ ω ∂P, ‖DG ω‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_comp_wVec (W := W) hf.continuous hfc
  obtain ⟨C', hC'⟩ := exists_bound_cylinderGrad (W := W) (hf.of_le (by simp)) hfc
  refine ⟨⟨C, ?_⟩, ⟨C', ?_⟩⟩
  · filter_upwards [hG] with ω hω
    simpa [hω, Real.norm_eq_abs] using hC ω
  · filter_upwards [hDG] with ω hω
    simpa [hω] using hC' ω

/-! ### The product rule on the closed graph -/

/-- **Product rule on the closed graph.** If `(F, DF)` lies in the graph
of the Malliavin derivative and `G` is a compactly supported smooth cylinder functional, then
`(FG, F DG + G DF)` lies in the graph. -/
theorem mk_mem_malliavinGraph_mul_cylinder
    {x : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ malliavinGraph W P) {n : ℕ} {k : Fin n → H}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    {G : Lp ℝ 2 P} {DG : Lp H 2 P} (hG : G =ᵐ[P] fun ω ↦ f (wVec W k ω))
    (hDG : DG =ᵐ[P] cylinderGrad W k f) {FG : Lp ℝ 2 P} {D : Lp H 2 P}
    (hFG : FG =ᵐ[P] fun ω ↦ x.1 ω * G ω)
    (hD : D =ᵐ[P] fun ω ↦ x.1 ω • DG ω + G ω • x.2 ω) :
    (FG, D) ∈ malliavinGraph W P := by
  have hy : (G, DG) ∈ smoothGraph W P :=
    mem_smoothGraph_iff.2 ⟨n, k, f, hfc.hasTemperateGrowth (by simpa using hf), hG, hDG⟩
  obtain ⟨⟨C, hGb⟩, ⟨C', hDGb⟩⟩ := ae_bound_cylinder hf hfc hG hDG
  have hxcl : x ∈ closure (smoothGraph W P) := by
    rwa [← coe_malliavinGraph]
  obtain ⟨y, hyS, hylim⟩ := mem_closure_iff_seq_limit.1 hxcl
  have hFG' (m : ℕ) : MemLp (fun ω ↦ (y m).1 ω * G ω) 2 P :=
    (Lp.memLp _).mul (memLp_top_of_bound (Lp.aestronglyMeasurable G) C hGb)
  have hD' (m : ℕ) : MemLp (fun ω ↦ (y m).1 ω • DG ω + G ω • (y m).2 ω) 2 P :=
    ((Lp.memLp _).smul (memLp_top_of_bound (Lp.aestronglyMeasurable DG) C' hDGb)).add
      ((memLp_top_of_bound (Lp.aestronglyMeasurable G) C hGb).smul (Lp.memLp _))
  refine isClosed_malliavinGraph.mem_of_tendsto
    (f := fun m ↦ ((hFG' m).toLp _, (hD' m).toLp _)) (b := atTop)
    (Tendsto.prodMk_nhds ?_ ?_) (.of_forall fun m ↦ smoothGraph_subset_malliavinGraph
      (mk_mem_smoothGraph_mul (hyS m) hy (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)))
  · have hFlim : Tendsto (fun m ↦ (y m).1) atTop (𝓝 x.1) :=
      (continuous_fst.tendsto _).comp hylim
    let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    have hGt := memLp_top_of_bound (Lp.aestronglyMeasurable G) C hGb
    have ht : Tendsto (fun m ↦ B.holder 2 (y m).1 (hGt.toLp _)) atTop
        (𝓝 (B.holder 2 x.1 (hGt.toLp _))) :=
      (((B.holderL P 2 ∞ 2).flip (hGt.toLp _)).continuous.tendsto x.1).comp hFlim
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at ht ⊢
    refine ht.congr fun m ↦ eLpNorm_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2) B (y m).1 (hGt.toLp _),
      ContinuousLinearMap.coeFn_holder (r := 2) B x.1 (hGt.toLp _),
      hGt.coeFn_toLp, (hFG' m).coeFn_toLp, hFG] with ω h1 h2 h3 h4 h5
    simp only [Pi.sub_apply, h1, h2, h3, h4, h5]
    rfl
  · have hFlim : Tendsto (fun m ↦ (y m).1) atTop (𝓝 x.1) :=
      (continuous_fst.tendsto _).comp hylim
    have hDlim : Tendsto (fun m ↦ (y m).2) atTop (𝓝 x.2) :=
      (continuous_snd.tendsto _).comp hylim
    let B : ℝ →L[ℝ] H →L[ℝ] H := ContinuousLinearMap.lsmul ℝ ℝ
    have hGt := memLp_top_of_bound (Lp.aestronglyMeasurable G) C hGb
    have hDGt := memLp_top_of_bound (Lp.aestronglyMeasurable DG) C' hDGb
    have h₁ : Tendsto (fun m ↦ B.holder 2 (y m).1 (hDGt.toLp _)) atTop
        (𝓝 (B.holder 2 x.1 (hDGt.toLp _))) :=
      (((B.holderL P 2 ∞ 2).flip (hDGt.toLp _)).continuous.tendsto x.1).comp hFlim
    have h₂ : Tendsto (fun m ↦ B.holder 2 (hGt.toLp _) (y m).2) atTop
        (𝓝 (B.holder 2 (hGt.toLp _) x.2)) :=
      ((B.holderL P ∞ 2 2 (hGt.toLp _)).continuous.tendsto x.2).comp hDlim
    have ht := h₁.add h₂
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at ht ⊢
    refine ht.congr fun m ↦ eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_add (B.holder 2 (y m).1 (hDGt.toLp _))
        (B.holder 2 (hGt.toLp _) (y m).2),
      Lp.coeFn_add (B.holder 2 x.1 (hDGt.toLp _)) (B.holder 2 (hGt.toLp _) x.2),
      ContinuousLinearMap.coeFn_holder (r := 2) B (y m).1 (hDGt.toLp _),
      ContinuousLinearMap.coeFn_holder (r := 2) B x.1 (hDGt.toLp _),
      ContinuousLinearMap.coeFn_holder (r := 2) B (hGt.toLp _) (y m).2,
      ContinuousLinearMap.coeFn_holder (r := 2) B (hGt.toLp _) x.2,
      hGt.coeFn_toLp, hDGt.coeFn_toLp, (hD' m).coeFn_toLp, hD]
      with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    simp only [Pi.sub_apply, h1, h2, Pi.add_apply, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- **Product rule for the Malliavin derivative.** For an isonormal process on a complete inner
product space, if `F ∈ 𝔻^{1,2}` and `G` is a compactly supported smooth cylinder functional, then
`D(FG) = F DG + G DF`. -/
theorem IsIsonormal.malliavinDeriv_mul_cylinder [CompleteSpace H] (hW : IsIsonormal W P)
    {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) {n : ℕ} {k : Fin n → H}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    {G : Lp ℝ 2 P} {DG : Lp H 2 P} (hG : G =ᵐ[P] fun ω ↦ f (wVec W k ω))
    (hDG : DG =ᵐ[P] cylinderGrad W k f) {FG : Lp ℝ 2 P}
    (hFG : FG =ᵐ[P] fun ω ↦ F ω * G ω) :
    malliavinDeriv W P FG =ᵐ[P] fun ω ↦ F ω • DG ω + G ω • malliavinDeriv W P F ω := by
  have := hW.isProbabilityMeasure
  obtain ⟨⟨C, hGb⟩, ⟨C', hDGb⟩⟩ := ae_bound_cylinder hf hfc hG hDG
  have hD : MemLp (fun ω ↦ F ω • DG ω + G ω • malliavinDeriv W P F ω) 2 P :=
    ((Lp.memLp F).smul (memLp_top_of_bound (Lp.aestronglyMeasurable DG) C' hDGb)).add
      ((memLp_top_of_bound (Lp.aestronglyMeasurable G) C hGb).smul
        (Lp.memLp (malliavinDeriv W P F)))
  rw [hW.malliavinDeriv_eq_of_mem_malliavinGraph
    (mk_mem_malliavinGraph_mul_cylinder (mk_malliavinDeriv_mem_malliavinGraph hF) hf hfc hG hDG
      hFG hD.coeFn_toLp)]
  exact hD.coeFn_toLp

/-! ### Square integrability of `F W h` -/

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- The first-order Wiener integral `W h` is the cylinder functional of the coordinate projection
on `ℝ¹`. -/
private theorem eval_eq_proj_wVec (h : H) (ω : Ω) :
    W h ω = EuclideanSpace.proj (0 : Fin 1) (wVec W ![h] ω) := by
  simp [wVec_apply]

/-- The gradient of `W h` is the constant `h`. -/
private theorem cylinderGrad_proj (h : H) (ω : Ω) :
    cylinderGrad W ![h] (EuclideanSpace.proj (0 : Fin 1)) ω = h := by
  rw [cylinderGrad_def, Fin.sum_univ_one, ContinuousLinearMap.fderiv]
  simp [EuclideanSpace.proj]

/-- **Square integrability of `F W h` on compactly supported cylinders.** -/
private theorem memLp_mul_eval_of_hasCompactSupport (hW : IsIsonormal W P) {n : ℕ} {k : Fin n → H}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (h : H) : MemLp (fun ω ↦ f (wVec W k ω) * W h ω) 2 P := by
  obtain ⟨C, hC⟩ := exists_bound_comp_wVec (W := W) hf.continuous hfc
  exact (memLp_top_of_bound
    (hf.continuous.comp_aestronglyMeasurable (hW.measurable_wVec k).aestronglyMeasurable) C
    (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)).mul (hW.memLp_two h)

/-- The Gaussian integration-by-parts identity
`E[F² (W h)²] = ‖h‖² E[F²] + 2 E[F W h ⟪DF, h⟫]` for a compactly supported smooth cylinder. -/
private theorem integral_sq_mul_eval_sq (hW : IsIsonormal W P) {n : ℕ}
    {k : Fin n → H} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (h : H) :
    ∫ ω, (f (wVec W k ω) * W h ω) ^ 2 ∂P =
      ‖h‖ ^ 2 * ∫ ω, f (wVec W k ω) ^ 2 ∂P +
        2 * ∫ ω, f (wVec W k ω) * W h ω * ⟪cylinderGrad W k f ω, h⟫ ∂P := by
  let f2 : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ f v * f v
  have hf2 : ContDiff ℝ (⊤ : ℕ∞) f2 := hf.mul hf
  have hf2c : HasCompactSupport f2 := hfc.mul_right
  have hA := memLp_mul_eval_of_hasCompactSupport (k := k) hW hf hfc h
  have hDF := hW.memLp_cylinderGrad k (hfc.hasTemperateGrowth hf) (p := 2) ENNReal.ofNat_ne_top
  have hint1 :
      Integrable (fun ω ↦ f (wVec W k ω) * W h ω * ⟪cylinderGrad W k f ω, h⟫) P :=
    hA.integrable_mul (hDF.inner_const h)
  have hint2 : Integrable (fun ω ↦ (f (wVec W k ω) * W h ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).1 hA
  have hIBP := hW.integral_mul_inner_cylinderGrad ![h] k
    (EuclideanSpace.proj (0 : Fin 1)).hasTemperateGrowth (hf2c.hasTemperateGrowth hf2) h
  simp only [cylinderGrad_proj, ← eval_eq_proj_wVec, real_inner_self_eq_norm_sq] at hIBP
  have hrhs :
      ∫ ω, -(W h ω * ⟪cylinderGrad W k f2 ω, h⟫) +
        W h ω * f2 (wVec W k ω) * W h ω ∂P =
        -2 * ∫ ω, f (wVec W k ω) * W h ω * ⟪cylinderGrad W k f ω, h⟫ ∂P +
          ∫ ω, (f (wVec W k ω) * W h ω) ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_add (hint1.const_mul _) hint2]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have hd : DifferentiableAt ℝ f (wVec W k ω) :=
      (hf.differentiable (by simp)).differentiableAt
    dsimp only [f2]
    rw [cylinderGrad_mul W k hd hd]
    simp only [inner_add_left, real_inner_smul_left]
    ring
  rw [hrhs, integral_mul_const] at hIBP
  have hsq : (∫ ω, f2 (wVec W k ω) ∂P) = ∫ ω, f (wVec W k ω) ^ 2 ∂P := by
    simp only [f2, pow_two]
  rw [hsq] at hIBP
  linarith

/-! ### Square integrability for an arbitrary element of the Sobolev space -/

/-- For a compactly supported smooth cylinder, the second moment of its product with a Wiener
integral is bounded by the squared Sobolev norms. -/
private theorem integral_sq_mul_eval_sq_le (hW : IsIsonormal W P) {n : ℕ}
    {k : Fin n → H} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (h : H) {G : Lp ℝ 2 P} {DG : Lp H 2 P}
    (hG : G =ᵐ[P] fun ω ↦ f (wVec W k ω)) (hDG : DG =ᵐ[P] cylinderGrad W k f) :
    ∫ ω, (f (wVec W k ω) * W h ω) ^ 2 ∂P ≤
      2 * ‖h‖ ^ 2 * ‖G‖ ^ 2 + 4 * ‖h‖ ^ 2 * ‖DG‖ ^ 2 := by
  have hA := memLp_mul_eval_of_hasCompactSupport (k := k) hW hf hfc h
  have hB : MemLp (fun ω ↦ ⟪DG ω, h⟫) 2 P := (Lp.memLp DG).inner_const h
  have hA2 : Integrable (fun ω ↦ (f (wVec W k ω) * W h ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).1 hA
  have hB2 : Integrable (fun ω ↦ ⟪DG ω, h⟫ ^ 2) P :=
    (memLp_two_iff_integrable_sq hB.aestronglyMeasurable).1 hB
  have hAB : Integrable (fun ω ↦ f (wVec W k ω) * W h ω * ⟪cylinderGrad W k f ω, h⟫) P := by
    refine (hA.integrable_mul hB).congr ?_
    filter_upwards [hDG] with ω hω
    simp only [Pi.mul_apply, hω]
  have hyoung :
      ∫ ω, 2 * (f (wVec W k ω) * W h ω * ⟪cylinderGrad W k f ω, h⟫) ∂P ≤
        ∫ ω, (1 / 2 : ℝ) * (f (wVec W k ω) * W h ω) ^ 2 + 2 * ⟪DG ω, h⟫ ^ 2 ∂P := by
    refine integral_mono_ae (hAB.const_mul 2) ((hA2.const_mul _).add (hB2.const_mul _)) ?_
    filter_upwards [hDG] with ω hω
    simp only [hω]
    nlinarith [sq_nonneg (f (wVec W k ω) * W h ω - 2 * ⟪cylinderGrad W k f ω, h⟫)]
  rw [integral_const_mul, integral_add (hA2.const_mul _) (hB2.const_mul _),
    integral_const_mul, integral_const_mul] at hyoung
  have hBle : ∫ ω, ⟪DG ω, h⟫ ^ 2 ∂P ≤ ‖h‖ ^ 2 * ‖DG‖ ^ 2 := by
    have hn : ‖DG‖ ^ 2 = ∫ ω, ‖DG ω‖ ^ 2 ∂P := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    rw [hn, ← integral_const_mul]
    refine integral_mono hB2 ((Lp.integrable_sq_norm DG).const_mul _) fun ω ↦ ?_
    have h1 := abs_real_inner_le_norm (DG ω) h
    have h2 : |⟪DG ω, h⟫| ^ 2 ≤ (‖DG ω‖ * ‖h‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2
    linarith
  have hid := integral_sq_mul_eval_sq (k := k) hW hf hfc h
  rw [← L2.norm_sq_eq_integral_sq_of_ae_eq hG] at hid
  linarith

/-- **Multiplication by a first-order Wiener integral.** For an isonormal process on a complete
inner product space, `F W h` is square integrable whenever `F ∈ 𝔻^{1,2}`. -/
theorem IsIsonormal.memLp_mul_eval (hW : IsIsonormal W P)
    {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) (h : H) :
    MemLp (fun ω ↦ F ω * W h ω) 2 P := by
  have hx : (F, malliavinDeriv W P F) ∈ malliavinGraph W P :=
    mk_malliavinDeriv_mem_malliavinGraph hF
  have hcl : (F, malliavinDeriv W P F) ∈
      closure {x : Lp ℝ 2 P × Lp H 2 P | ∃ (n : ℕ) (k : Fin n → H)
        (f : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ i, k i ∈ (Set.univ : Set H)) ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
          x.1 =ᵐ[P] (fun ω ↦ f (wVec W k ω)) ∧ x.2 =ᵐ[P] cylinderGrad W k f} := by
    rw [← hW.coe_malliavinGraph_eq_closure_of_dense (K := Set.univ) dense_univ]
    exact hx
  obtain ⟨y, hy, hylim⟩ := mem_closure_iff_seq_limit.1 hcl
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((continuous_fst.tendsto _).comp hylim)).exists_seq_tendsto_ae
  choose n k f _ hf hfc h₁ h₂ using hy
  let K : ℕ → ℝ := fun m ↦ 2 * ‖h‖ ^ 2 * ‖(y m).1‖ ^ 2 + 4 * ‖h‖ ^ 2 * ‖(y m).2‖ ^ 2
  have hKlim : Tendsto K atTop
      (𝓝 (2 * ‖h‖ ^ 2 * ‖F‖ ^ 2 + 4 * ‖h‖ ^ 2 * ‖malliavinDeriv W P F‖ ^ 2)) := by
    have hF' : Tendsto (fun m ↦ (y m).1) atTop (𝓝 F) := (continuous_fst.tendsto _).comp hylim
    have hD' : Tendsto (fun m ↦ (y m).2) atTop (𝓝 (malliavinDeriv W P F)) :=
      (continuous_snd.tendsto _).comp hylim
    exact ((hF'.norm.pow 2).const_mul _).add ((hD'.norm.pow 2).const_mul _)
  obtain ⟨B, hB⟩ := hKlim.bddAbove_range
  -- Integrate the uniform bound and pass to an almost everywhere convergent subsequence by Fatou.
  have hmeas (m : ℕ) := memLp_mul_eval_of_hasCompactSupport (k := k m) hW (hf m) (hfc m) h
  have hae' : ∀ᵐ ω ∂P, Tendsto (fun m ↦ (y (ns m)).1 ω) atTop (𝓝 (F ω)) := hae
  have hbound (m : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (((y (ns m)).1 ω * W h ω) ^ 2) ∂P ≤ ENNReal.ofReal B := by
    have hi := (memLp_two_iff_integrable_sq (hmeas (ns m)).aestronglyMeasurable).1 (hmeas (ns m))
    calc ∫⁻ ω, ENNReal.ofReal (((y (ns m)).1 ω * W h ω) ^ 2) ∂P
        = ∫⁻ ω, ENNReal.ofReal ((f (ns m) (wVec W (k (ns m)) ω) * W h ω) ^ 2) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [h₁ (ns m)] with ω hω
          rw [hω]
      _ = ENNReal.ofReal (∫ ω, (f (ns m) (wVec W (k (ns m)) ω) * W h ω) ^ 2 ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal <|
          (integral_sq_mul_eval_sq_le hW (hf (ns m)) (hfc (ns m)) h (h₁ (ns m))
            (h₂ (ns m))).trans (hB ⟨ns m, rfl⟩)
  have hFm : AEStronglyMeasurable (fun ω ↦ F ω * W h ω) P := by
    have hWm : AEStronglyMeasurable (W h) P := (hW.memLp_two h).aestronglyMeasurable
    exact (Lp.aestronglyMeasurable F).mul hWm
  have hfatou : ∫⁻ ω, ENNReal.ofReal ((F ω * W h ω) ^ 2) ∂P ≤ ENNReal.ofReal B := by
    calc ∫⁻ ω, ENNReal.ofReal ((F ω * W h ω) ^ 2) ∂P
        = ∫⁻ ω, liminf (fun m ↦ ENNReal.ofReal (((y (ns m)).1 ω * W h ω) ^ 2)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae'] with ω hω
          exact ((ENNReal.continuous_ofReal.tendsto _).comp
            ((hω.mul_const (W h ω)).pow 2)).liminf_eq.symm
      _ ≤ liminf (fun m ↦ ∫⁻ ω, ENNReal.ofReal (((y (ns m)).1 ω * W h ω) ^ 2) ∂P) atTop :=
          lintegral_liminf_le' fun m ↦
            (((Lp.aestronglyMeasurable (y (ns m)).1).mul
              (hW.memLp_two h).aestronglyMeasurable).pow 2).aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal B :=
          liminf_le_of_frequently_le' (.of_forall hbound)
  refine (memLp_two_iff_integrable_sq hFm).2 ⟨hFm.pow 2, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).2
    (hfatou.trans_lt ENNReal.ofReal_lt_top)

/-! ### The product rule for the divergence -/

/-- To identify a divergence it suffices to test the duality on compactly supported smooth
cylinder functionals. -/
private theorem isDivergence_of_forall_hasCompactSupport
    (hW : IsIsonormal W P) {u : Lp H 2 P} {R : Lp ℝ 2 P}
    (h : ∀ (n : ℕ) (k : Fin n → H) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ (G : Lp ℝ 2 P) (DG : Lp H 2 P),
        G =ᵐ[P] (fun ω ↦ f (wVec W k ω)) → DG =ᵐ[P] cylinderGrad W k f →
        ∫ ω, G ω * R ω ∂P = ∫ ω, ⟪DG ω, u ω⟫ ∂P) :
    IsDivergence W P u R := by
  refine isDivergence_iff.2 fun F hF ↦ ?_
  have heq : Set.EqOn (fun x : Lp ℝ 2 P × Lp H 2 P ↦ ⟪x.1, R⟫) (fun x ↦ ⟪x.2, u⟫)
      {x : Lp ℝ 2 P × Lp H 2 P | ∃ (n : ℕ) (k : Fin n → H)
        (f : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ i, k i ∈ (Set.univ : Set H)) ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
          x.1 =ᵐ[P] (fun ω ↦ f (wVec W k ω)) ∧ x.2 =ᵐ[P] cylinderGrad W k f} := by
    rintro x ⟨n, k, f, -, hf, hfc, h₁, h₂⟩
    simp only [L2.inner_eq_integral_mul (f := x.1) (d := R) (Filter.EventuallyEq.refl _ _),
      L2.inner_def x.2 u]
    exact h n k f hf hfc x.1 x.2 h₁ h₂
  apply heq.closure (f := fun x : Lp ℝ 2 P × Lp H 2 P ↦ ⟪x.1, R⟫)
    (g := fun x ↦ ⟪x.2, u⟫) (continuous_fst.inner continuous_const)
    (continuous_snd.inner continuous_const) (x := (F, malliavinDeriv W P F))
  rw [← hW.coe_malliavinGraph_eq_closure_of_dense (K := Set.univ) dense_univ]
  exact mk_malliavinDeriv_mem_malliavinGraph hF

/-- The derivative of a truncated identity. -/
private theorem deriv_mul_cutoff {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (t : ℝ) :
    deriv (fun s : ℝ ↦ s * χ s) t = χ t + t * deriv χ t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s * χ s) (1 * χ t + t * deriv χ t) t :=
    (hasDerivAt_id t).mul (hχ t).hasDerivAt
  rw [hd.deriv, one_mul]

/-- The duality identity tested on the product of a truncated `F` and a compactly supported
smooth cylinder. -/
private theorem integral_cutoff_identity [CompleteSpace H] (hW : IsIsonormal W P)
    {F V : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) {u : Lp H 2 P} (hV : IsDivergence W P u V)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {C : ℝ}
    (hχ1 : ∀ t, |χ t| ≤ 1) (hχd : ∀ t, |t * deriv χ t| ≤ C)
    {n : ℕ} {k : Fin n → H} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    {G : Lp ℝ 2 P} {DG : Lp H 2 P} (hG : G =ᵐ[P] fun ω ↦ f (wVec W k ω))
    (hDG : DG =ᵐ[P] cylinderGrad W k f) :
    ∫ ω, (F ω * χ (F ω)) * ⟪DG ω, u ω⟫ ∂P =
      ∫ ω, χ (F ω) * (G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫)) -
        (F ω * deriv χ (F ω)) * (G ω * ⟪malliavinDeriv W P F ω, u ω⟫) ∂P := by
  have := hW.isProbabilityMeasure
  have hφ1 : ContDiff ℝ 1 (fun t : ℝ ↦ t * χ t) := contDiff_id.mul (hχ.of_le (by simp))
  have hder (t : ℝ) : deriv (fun s : ℝ ↦ s * χ s) t = χ t + t * deriv χ t :=
    deriv_mul_cutoff (hχ.differentiable (by simp)) t
  have hφb (t : ℝ) : |deriv (fun s : ℝ ↦ s * χ s) t| ≤ 1 + C := by
    rw [hder]
    exact (abs_add_le _ _).trans (add_le_add (hχ1 t) (hχd t))
  have hχm : AEStronglyMeasurable (fun ω ↦ χ (F ω)) P :=
    hχ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)
  have hχb : ∀ᵐ ω ∂P, ‖χ (F ω)‖ ≤ 1 :=
    .of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hχ1 (F ω)
  have hFχ : MemLp (fun ω ↦ F ω * χ (F ω)) 2 P :=
    (Lp.memLp F).mul (memLp_top_of_bound hχm 1 hχb)
  have hDφm : AEStronglyMeasurable (fun ω ↦ deriv (fun s : ℝ ↦ s * χ s) (F ω)) P :=
    (hφ1.continuous_deriv le_rfl).comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)
  have hDφb : ∀ᵐ ω ∂P, ‖deriv (fun s : ℝ ↦ s * χ s) (F ω)‖ ≤ 1 + C :=
    .of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hφb (F ω)
  have hDFχ : MemLp (fun ω ↦ deriv (fun s : ℝ ↦ s * χ s) (F ω) • malliavinDeriv W P F ω)
      2 P :=
    (memLp_top_of_bound hDφm (1 + C) hDφb).smul (Lp.memLp _)
  have hgraphF : (hFχ.toLp _, hDFχ.toLp _) ∈ malliavinGraph W P :=
    mk_mem_malliavinGraph_comp_real (mk_malliavinDeriv_mem_malliavinGraph hF) hφ1 hφb
      hFχ.coeFn_toLp hDFχ.coeFn_toLp
  obtain ⟨⟨CG, hCG⟩, ⟨CD, hCD⟩⟩ := ae_bound_cylinder (P := P) hf hfc hG hDG
  have hT : MemLp (fun ω ↦ hFχ.toLp _ ω * G ω) 2 P :=
    (Lp.memLp _).mul (memLp_top_of_bound (Lp.aestronglyMeasurable G) CG hCG)
  have hDT : MemLp (fun ω ↦ hFχ.toLp _ ω • DG ω + G ω • hDFχ.toLp _ ω) 2 P :=
    ((Lp.memLp _).smul (memLp_top_of_bound (Lp.aestronglyMeasurable DG) CD hCD)).add
      ((memLp_top_of_bound (Lp.aestronglyMeasurable G) CG hCG).smul (Lp.memLp _))
  have hgraph := mk_mem_malliavinGraph_mul_cylinder hgraphF hf hfc hG hDG
    hT.coeFn_toLp hDT.coeFn_toLp
  -- Test the divergence `V` of `u` on this truncated product.
  have hdual := isDivergence_iff.1 hV _
    (mem_sobolev12_iff_exists_mem_malliavinGraph.2 ⟨_, hgraph⟩)
  rw [hW.malliavinDeriv_eq_of_mem_malliavinGraph hgraph,
    L2.inner_eq_integral_mul (Filter.EventuallyEq.refl _ _),
    L2.inner_def] at hdual
  have he1 : ∫ ω, hT.toLp _ ω * V ω ∂P = ∫ ω, (F ω * χ (F ω)) * G ω * V ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hT.coeFn_toLp, hFχ.coeFn_toLp] with ω h1 h2
    rw [h1, h2]
  have he2 : ∫ ω, ⟪hDT.toLp _ ω, u ω⟫ ∂P =
      ∫ ω, (F ω * χ (F ω)) * ⟪DG ω, u ω⟫ +
        deriv (fun s : ℝ ↦ s * χ s) (F ω) * (G ω * ⟪malliavinDeriv W P F ω, u ω⟫) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hDT.coeFn_toLp, hFχ.coeFn_toLp, hDFχ.coeFn_toLp] with ω h1 h2 h3
    rw [h1, h2, h3, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
    ring
  rw [he1, he2] at hdual
  have i1 : Integrable (fun ω ↦ (F ω * χ (F ω)) * G ω * V ω) P := by
    refine ((Lp.memLp (hT.toLp _)).integrable_mul (Lp.memLp V)).congr ?_
    filter_upwards [hT.coeFn_toLp, hFχ.coeFn_toLp] with ω h1 h2
    simp only [Pi.mul_apply, h1, h2]
  have i2 : Integrable (fun ω ↦ (F ω * χ (F ω)) * ⟪DG ω, u ω⟫) P := by
    -- Boundedness is used through the derivative: `F χ(F) DG` is square integrable.
    have hm : MemLp (fun ω ↦ hFχ.toLp _ ω • DG ω) 2 P :=
      (Lp.memLp _).smul (memLp_top_of_bound (Lp.aestronglyMeasurable DG) CD hCD)
    refine (MemLp.integrable_inner hm (Lp.memLp u)).congr ?_
    filter_upwards [hFχ.coeFn_toLp] with ω hω
    rw [hω, real_inner_smul_left]
  have i3 : Integrable (fun ω ↦ deriv (fun s : ℝ ↦ s * χ s) (F ω) *
      (G ω * ⟪malliavinDeriv W P F ω, u ω⟫)) P :=
    ((MemLp.integrable_inner (Lp.memLp _) (Lp.memLp u)).bdd_mul
      (Lp.aestronglyMeasurable G) hCG).bdd_mul hDφm hDφb
  rw [integral_add i2 i3] at hdual
  have hsplit :
      (fun ω ↦ χ (F ω) * (G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫)) -
        (F ω * deriv χ (F ω)) * (G ω * ⟪malliavinDeriv W P F ω, u ω⟫)) =
      fun ω ↦ (F ω * χ (F ω)) * G ω * V ω -
        deriv (fun s : ℝ ↦ s * χ s) (F ω) * (G ω * ⟪malliavinDeriv W P F ω, u ω⟫) := by
    funext ω
    rw [hder]
    ring
  rw [hsplit, integral_sub i1 i3]
  linarith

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
  refine isDivergence_of_forall_hasCompactSupport hW fun n k f hf hfc G DG hG hDG ↦ ?_
  obtain ⟨C, χ, hχ, _, hχ1, hχd, hχlim⟩ := exists_expanding_cutoff_abs_deriv_le
  obtain ⟨⟨CG, hCG⟩, _⟩ := ae_bound_cylinder (P := P) hf hfc hG hDG
  have herr (m : ℕ) (t : ℝ) : |t * deriv (χ m) t| ≤ C := by
    have hp : 0 < 1 + |t| := by positivity
    calc |t * deriv (χ m) t| = |t| * |deriv (χ m) t| := abs_mul _ _
      _ ≤ (1 + |t|) * |deriv (χ m) t| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (1 + |t|) * (C * (1 + |t|)⁻¹) := mul_le_mul_of_nonneg_left (hχd m t) hp.le
      _ = C := by field_simp
  have hχm (m : ℕ) : AEStronglyMeasurable (fun ω ↦ χ m (F ω)) P :=
    (hχ m).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)
  have hχ'm (m : ℕ) : AEStronglyMeasurable (fun ω ↦ deriv (χ m) (F ω)) P :=
    ((hχ m).continuous_deriv (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)
  -- The two dominant integrable functions.
  have hA : Integrable (fun ω ↦ ⟪DG ω, F ω • u ω⟫) P :=
    MemLp.integrable_inner (Lp.memLp DG) hFu
  have hRI : Integrable (fun ω ↦
      G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫)) P :=
    (hR.integrable one_le_two).bdd_mul (Lp.aestronglyMeasurable G) hCG
  have hDI : Integrable (fun ω ↦ G ω * ⟪malliavinDeriv W P F ω, u ω⟫) P :=
    (MemLp.integrable_inner (Lp.memLp _) (Lp.memLp u)).bdd_mul
      (Lp.aestronglyMeasurable G) hCG
  have hleft : Tendsto (fun m ↦ ∫ ω, (F ω * χ m (F ω)) * ⟪DG ω, u ω⟫ ∂P) atTop
      (𝓝 (∫ ω, ⟪DG ω, F ω • u ω⟫ ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ ‖⟪DG ω, F ω • u ω⟫‖) (fun m ↦ ?_) hA.norm (fun m ↦ ?_) ?_
    · exact ((Lp.aestronglyMeasurable F).mul (hχm m)).mul
        ((Lp.aestronglyMeasurable DG).inner (Lp.aestronglyMeasurable u))
    · refine .of_forall fun ω ↦ ?_
      rw [real_inner_smul_right]
      simp only [norm_mul, Real.norm_eq_abs]
      calc |F ω| * |χ m (F ω)| * |⟪DG ω, u ω⟫|
          ≤ |F ω| * 1 * |⟪DG ω, u ω⟫| := by
            gcongr
            exact hχ1 m (F ω)
        _ = |F ω| * |⟪DG ω, u ω⟫| := by ring
    · refine .of_forall fun ω ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχlim (F ω)] with m hm
      rw [hm.1, mul_one, real_inner_smul_right]
  have hright : Tendsto (fun m ↦ ∫ ω, χ m (F ω) *
        (G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫)) -
        (F ω * deriv (χ m) (F ω)) * (G ω * ⟪malliavinDeriv W P F ω, u ω⟫) ∂P) atTop
      (𝓝 (∫ ω, G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ ‖G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫)‖ +
        C * ‖G ω * ⟪malliavinDeriv W P F ω, u ω⟫‖)
      (fun m ↦ ?_) (hRI.norm.add (hDI.norm.const_mul C)) (fun m ↦ ?_) ?_
    · exact ((hχm m).mul hRI.aestronglyMeasurable).sub
        (((Lp.aestronglyMeasurable F).mul (hχ'm m)).mul hDI.aestronglyMeasurable)
    · refine .of_forall fun ω ↦ (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (by simpa only [Real.norm_eq_abs] using hχ1 m (F ω))
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [Real.norm_eq_abs] using herr m (F ω)) (norm_nonneg _)
    · refine .of_forall fun ω ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχlim (F ω)] with m hm
      rw [hm.1, hm.2]
      ring
  have heq := tendsto_nhds_unique hright
    (hleft.congr fun m ↦ integral_cutoff_identity hW hF hV (hχ m) (hχ1 m) (herr m)
      hf hfc hG hDG)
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
