/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Derivative.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Malliavin.ChainRule
import TauCeti.Probability.Malliavin.Derivative.Core

/-!
# The product rule for the Malliavin derivative

For two Malliavin Sobolev functions whose product and two derivative terms are square
integrable, the product lies in the same Sobolev space and satisfies the Leibniz rule.
For every direction in the underlying inner product space, multiplication by the corresponding
first-order Wiener integral takes Malliavin Sobolev functions to square-integrable functions.

## Main results

* `TauCeti.mk_mem_malliavinGraph_mul`: the product rule on the closed graph.
* `TauCeti.mem_sobolev12_mul`: membership of the product in the Malliavin Sobolev space.
* `TauCeti.exists_mk_mem_malliavinGraph_mul_cylinder`: the graph pair for a product with
  a compactly supported smooth cylinder.
* `TauCeti.IsIsonormal.malliavinDeriv_mul`: the formula for the derivative of the product.
* `TauCeti.IsIsonormal.memLp_mul_eval`: square integrability after multiplication by a
  first-order Wiener integral.

## Implementation notes

Apply the chain rule to products of smoothly truncated coordinates, and use dominated
convergence in both entries of the closed graph. Square integrability of multiplication by
a first-order Wiener integral is first proved on compactly supported smooth cylinders by
Gaussian integration by parts. The estimate passes to an almost everywhere convergent
subsequence.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006,
  Exercise 1.2.12, p. 36.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Exercise 2.3.10, p. 32.
* G. Da Prato, *Introduction to Stochastic Analysis and Malliavin Calculus*, Edizioni della
  Normale, 2014, Proposition 3.15, p. 34.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

/-! ### The product rule on the closed graph -/

/-- Apply the graph chain rule to a product of two compactly supported scalar truncations. -/
private theorem mk_mem_malliavinGraph_mul_comp [IsFiniteMeasure P]
    {x y : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ malliavinGraph W P) (hy : y ∈ malliavinGraph W P)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) {FG : Lp ℝ 2 P}
    {D : Lp H 2 P} (hFG : FG =ᵐ[P] fun ω ↦ ψ (x.1 ω) * ψ (y.1 ω))
    (hD : D =ᵐ[P] fun ω ↦
      (ψ (x.1 ω) * deriv ψ (y.1 ω)) • y.2 ω + (ψ (y.1 ω) * deriv ψ (x.1 ω)) • x.2 ω) :
    (FG, D) ∈ malliavinGraph W P := by
  let π (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  let φ (v : EuclideanSpace ℝ (Fin 2)) := ψ (π 0 v) * ψ (π 1 v)
  have hφ : ContDiff ℝ 1 φ := (hψ.comp (π 0).contDiff).mul (hψ.comp (π 1).contDiff)
  have hd (v : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ φ v = ψ (π 0 v) • (deriv ψ (π 1 v) • π 1) +
        ψ (π 1 v) • (deriv ψ (π 0 v) • π 0) := by
    have h (i : Fin 2) :=
      ((hψ.differentiable one_ne_zero (π i v)).hasDerivAt).comp_hasFDerivAt v (π i).hasFDerivAt
    rw [show φ = (ψ ∘ π 0) * (ψ ∘ π 1) from by funext v; simp [φ, Pi.mul_apply]]
    exact ((h 0).mul (h 1)).fderiv
  obtain ⟨A, hA⟩ := hψ.continuous.bounded_above_of_compact_support hc
  obtain ⟨B, hB⟩ := (hψ.continuous_deriv le_rfl).bounded_above_of_compact_support hc.deriv
  have hterm (s t : ℝ) (i : Fin 2) : ‖ψ s • (deriv ψ t • π i)‖ ≤ A * B := by
    have hπ : ‖π i‖ ≤ 1 := PiLp.norm_proj_le_one i
    simp only [norm_smul]
    exact mul_le_mul (hA s)
      ((mul_le_of_le_one_right (norm_nonneg _) hπ).trans (hB t))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans (hA s))
  have hb (v : EuclideanSpace ℝ (Fin 2)) : ‖fderiv ℝ φ v‖ ≤ A * B + A * B := by
    rw [hd]
    exact (norm_add_le _ _).trans (add_le_add (hterm _ _ _) (hterm _ _ _))
  refine mk_mem_malliavinGraph_comp (x := ![x, y]) (fun i ↦ ?_) hφ hb ?_ ?_
  · fin_cases i
    · exact hx
    · exact hy
  · exact hFG
  · refine hD.trans (.of_forall fun ω ↦ ?_)
    simp [Fin.sum_univ_two, hd, π, add_comm]

/-- Take the graph limit of the products of two expanding smooth truncations. -/
private theorem mk_mem_malliavinGraph_mul_of_cutoffs [IsFiniteMeasure P]
    {x y : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ malliavinGraph W P) (hy : y ∈ malliavinGraph W P)
    (hxy : MemLp (fun ω ↦ x.1 ω • y.2 ω) 2 P)
    {FG : Lp ℝ 2 P} {D : Lp H 2 P} (hFG : FG =ᵐ[P] fun ω ↦ x.1 ω * y.1 ω)
    (hD : D =ᵐ[P] fun ω ↦ x.1 ω • y.2 ω + y.1 ω • x.2 ω)
    {χ : ℕ → ℝ → ℝ} {B : ℝ} (hχ : ∀ n, Continuous (χ n))
    (hc : ∀ n, HasCompactSupport (χ n)) (hχb : ∀ n t, ‖χ n t‖ ≤ 1)
    (hψ : ∀ n, ContDiff ℝ 1 (fun t ↦ t * χ n t))
    (hψb : ∀ n t, ‖deriv (fun s ↦ s * χ n s) t‖ ≤ B)
    (hlim : ∀ t, ∀ᶠ n in atTop, χ n t = 1 ∧ deriv (fun s ↦ s * χ n s) t = 1) :
    (FG, D) ∈ malliavinGraph W P := by
  have hyx : MemLp (fun ω ↦ y.1 ω • x.2 ω) 2 P :=
    ((Lp.memLp D).sub hxy).ae_eq (hD.mono fun ω hω ↦ by simp [Pi.sub_apply, hω])
  let ψ (n : ℕ) (t : ℝ) := t * χ n t
  let f (n : ℕ) (ω : Ω) := (χ n (x.1 ω) * χ n (y.1 ω)) * (x.1 ω * y.1 ω)
  let d (n : ℕ) (ω : Ω) := (χ n (x.1 ω) * deriv (ψ n) (y.1 ω)) • (x.1 ω • y.2 ω) +
    (χ n (y.1 ω) * deriv (ψ n) (x.1 ω)) • (y.1 ω • x.2 ω)
  let M (ω : Ω) := B * (‖x.1 ω • y.2 ω‖ + ‖y.1 ω • x.2 ω‖)
  have hp := (Lp.memLp FG).ae_eq hFG
  have hm : MemLp M 2 P := (hxy.norm.add hyx.norm).const_mul B
  have a n (U : Lp ℝ 2 P) := (hχ n).comp_aestronglyMeasurable (Lp.aestronglyMeasurable U)
  have b n (U : Lp ℝ 2 P) :=
    ((hψ n).continuous_deriv le_rfl).comp_aestronglyMeasurable (Lp.aestronglyMeasurable U)
  have hb (n : ℕ) (s t : ℝ) : ‖χ n s * deriv (ψ n) t‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχb n s)).trans (hψb n t)
  have hfb (n : ℕ) : ∀ᵐ ω ∂P, ‖f n ω‖ ≤ ‖x.1 ω * y.1 ω‖ := .of_forall fun ω ↦ by
    dsimp only [f]
    rw [norm_mul, norm_mul (χ n _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (hχb n _)).trans (hχb n _))
  have hdb (n : ℕ) : ∀ᵐ ω ∂P, ‖d n ω‖ ≤ M ω := .of_forall fun ω ↦ by
    dsimp only [d, M]
    refine (norm_add_le _ _).trans ?_
    rw [mul_add, norm_smul (χ n (x.1 ω) * deriv (ψ n) (y.1 ω)) _,
      norm_smul (χ n (y.1 ω) * deriv (ψ n) (x.1 ω)) _]
    exact add_le_add (mul_le_mul_of_nonneg_right (hb n _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hb n _ _) (norm_nonneg _))
  have hf n : MemLp (f n) 2 P :=
    hp.norm.mono' (((a n x.1).mul (a n y.1)).mul hp.aestronglyMeasurable) (hfb n)
  have hd n : MemLp (d n) 2 P := hm.mono'
    ((((a n x.1).mul (b n y.1)).smul hxy.aestronglyMeasurable).add
      (((a n y.1).mul (b n x.1)).smul hyx.aestronglyMeasurable)) (hdb n)
  have he (ω : Ω) : ∀ᶠ n in atTop,
      f n ω = x.1 ω * y.1 ω ∧ d n ω = x.1 ω • y.2 ω + y.1 ω • x.2 ω := by
    filter_upwards [hlim (x.1 ω), hlim (y.1 ω)] with n ⟨hx, hx'⟩ ⟨hy, hy'⟩
    simp [f, d, ψ, hx, hx', hy, hy']
  refine isClosed_malliavinGraph.mem_of_tendsto (Tendsto.prodMk_nhds
    (tendsto_toLp_of_ae_tendsto_of_norm_le (by simp) hf hFG hfb
      (.of_forall fun ω ↦ tendsto_const_nhds.congr' ((he ω).mono fun _ h ↦ h.1.symm)))
    (tendsto_Lp_of_ae_tendsto_of_norm_le (by simp) (.of_forall fun n ↦ (hd n).coeFn_toLp)
      hD hm (.of_forall hdb)
      (.of_forall fun ω ↦ tendsto_const_nhds.congr' ((he ω).mono fun _ h ↦ h.2.symm))))
    (.of_forall fun n ↦ ?_)
  refine mk_mem_malliavinGraph_mul_comp hx hy (hψ n) (hc n).mul_left ?_ ?_
  · refine (hf n).coeFn_toLp.trans (.of_forall fun ω ↦ ?_)
    dsimp [f, ψ]
    ring
  · refine (hd n).coeFn_toLp.trans (.of_forall fun ω ↦ ?_)
    simp only [d, ψ, ← mul_smul]
    congr 1 <;> congr 1 <;> ring

/-- **Product rule on the graph.** A square-integrable product and its square-integrable
Leibniz sum form a graph pair when the first Leibniz term is square integrable. The other
term is then square integrable by subtraction. -/
theorem mk_mem_malliavinGraph_mul [IsFiniteMeasure P] {x y : Lp ℝ 2 P × Lp H 2 P}
    (hx : x ∈ malliavinGraph W P) (hy : y ∈ malliavinGraph W P)
    (hxy : MemLp (fun ω ↦ x.1 ω • y.2 ω) 2 P)
    {FG : Lp ℝ 2 P} {D : Lp H 2 P} (hFG : FG =ᵐ[P] fun ω ↦ x.1 ω * y.1 ω)
    (hD : D =ᵐ[P] fun ω ↦ x.1 ω • y.2 ω + y.1 ω • x.2 ω) :
    (FG, D) ∈ malliavinGraph W P := by
  obtain ⟨C, χ, hχ, hc, hχb, hχd, hχlim⟩ := exists_expanding_cutoff_abs_deriv_le
  have hd (n : ℕ) (t : ℝ) : deriv (fun s ↦ s * χ n s) t = χ n t + t * deriv (χ n) t := by
    rw [show (fun s ↦ s * χ n s) = id * χ n from by funext s; simp [Pi.mul_apply],
      deriv_mul differentiableAt_id ((hχ n).differentiable (by simp) t), deriv_id, one_mul, id_eq]
  refine mk_mem_malliavinGraph_mul_of_cutoffs hx hy hxy hFG hD (fun n ↦ (hχ n).continuous)
    hc hχb (fun n ↦ contDiff_id.mul ((hχ n).of_le (by simp))) (B := 1 + C) ?_ ?_
  · intro n t
    rw [Real.norm_eq_abs, hd]
    exact (abs_add_le _ _).trans (add_le_add (hχb n t) (abs_mul_le_of_abs_le_mul_inv (hχd n t)))
  · intro t
    exact (hχlim t).mono fun n hn ↦ ⟨hn.1, by rw [hd, hn.1, hn.2, mul_zero, add_zero]⟩

/-- A square-integrable product is in `𝔻^{1,2}` when both factors and both Leibniz terms have
the required integrability. -/
theorem mem_sobolev12_mul [IsFiniteMeasure P] {F G FG : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) (hG : G ∈ sobolev12 W P)
    (h₁ : MemLp (fun ω ↦ F ω • malliavinDeriv W P G ω) 2 P)
    (h₂ : MemLp (fun ω ↦ G ω • malliavinDeriv W P F ω) 2 P)
    (hFG : FG =ᵐ[P] fun ω ↦ F ω * G ω) : FG ∈ sobolev12 W P :=
  mem_sobolev12_iff_exists_mem_malliavinGraph.2 ⟨_, mk_mem_malliavinGraph_mul
    (mk_malliavinDeriv_mem_malliavinGraph hF) (mk_malliavinDeriv_mem_malliavinGraph hG)
    h₁ hFG (h₁.add h₂).coeFn_toLp⟩

/-- The derivative of the product is the sum of the two Leibniz terms. -/
theorem IsIsonormal.malliavinDeriv_mul [CompleteSpace H] (hW : IsIsonormal W P)
    {F G FG : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) (hG : G ∈ sobolev12 W P)
    (h₁ : MemLp (fun ω ↦ F ω • malliavinDeriv W P G ω) 2 P)
    (h₂ : MemLp (fun ω ↦ G ω • malliavinDeriv W P F ω) 2 P)
    (hFG : FG =ᵐ[P] fun ω ↦ F ω * G ω) :
    malliavinDeriv W P FG =ᵐ[P] fun ω ↦
      F ω • malliavinDeriv W P G ω + G ω • malliavinDeriv W P F ω := by
  have := hW.isProbabilityMeasure
  have hD := (h₁.add h₂).coeFn_toLp
  rw [hW.malliavinDeriv_eq_of_mem_malliavinGraph (mk_mem_malliavinGraph_mul
    (mk_malliavinDeriv_mem_malliavinGraph hF) (mk_malliavinDeriv_mem_malliavinGraph hG)
    h₁ hFG hD)]
  exact hD

/-- Multiplication by a compactly supported smooth cylinder produces a graph pair with the
Leibniz derivative. Both entries have square-integrable representatives because the cylinder
and its gradient are bounded. -/
theorem exists_mk_mem_malliavinGraph_mul_cylinder [IsFiniteMeasure P]
    {x : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ malliavinGraph W P)
    {n : ℕ} {k : Fin n → H} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    {G : Lp ℝ 2 P} {DG : Lp H 2 P} (hG : G =ᵐ[P] fun ω ↦ f (wVec W k ω))
    (hDG : DG =ᵐ[P] cylinderGrad W k f) :
    ∃ (FG : Lp ℝ 2 P) (D : Lp H 2 P), FG =ᵐ[P] (fun ω ↦ x.1 ω * G ω) ∧
      D =ᵐ[P] (fun ω ↦ x.1 ω • DG ω + G ω • x.2 ω) ∧ (FG, D) ∈ malliavinGraph W P := by
  obtain ⟨C, hGb⟩ := exists_ae_bound_of_ae_eq_comp_wVec hf.continuous hfc hG
  obtain ⟨C', hDGb⟩ := exists_ae_bound_of_ae_eq_cylinderGrad (hf.of_le (by simp)) hfc hDG
  have hGt := memLp_top_of_bound (Lp.aestronglyMeasurable G) C hGb
  have hDGt := memLp_top_of_bound (Lp.aestronglyMeasurable DG) C' hDGb
  have hGg : (G, DG) ∈ malliavinGraph W P := smoothGraph_subset_malliavinGraph
    (mem_smoothGraph_iff.2 ⟨n, k, f, hfc.hasTemperateGrowth (by simpa using hf), hG, hDG⟩)
  have hFG : MemLp (fun ω ↦ x.1 ω * G ω) 2 P := (Lp.memLp x.1).mul hGt
  have h₁ : MemLp (fun ω ↦ x.1 ω • DG ω) 2 P := (Lp.memLp x.1).smul hDGt
  have h₂ : MemLp (fun ω ↦ G ω • x.2 ω) 2 P := hGt.smul (Lp.memLp x.2)
  have hD := h₁.add h₂
  exact ⟨_, _, hFG.coeFn_toLp, hD.coeFn_toLp,
    mk_mem_malliavinGraph_mul hx hGg h₁ hFG.coeFn_toLp hD.coeFn_toLp⟩

/-! ### Square integrability of `F W h` -/

/-- **Square integrability of `F W h` on compactly supported cylinders.** -/
private theorem memLp_mul_eval_of_hasCompactSupport (hW : IsIsonormal W P)
    {n : ℕ} {k : Fin n → H}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (h : H) : MemLp (fun ω ↦ f (wVec W k ω) * W h ω) 2 P := by
  obtain ⟨C, hC⟩ := exists_bound_comp_wVec W k hf hfc
  exact (memLp_top_of_bound
    (hf.comp_aestronglyMeasurable (hW.measurable_wVec k).aestronglyMeasurable) C
    (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)).mul (hW.memLp_two h)

/-- The Gaussian integration-by-parts identity
`E[F² (W h)²] = ‖h‖² E[F²] + 2 E[F W h ⟪DF, h⟫]`
for a compactly supported smooth cylinder. -/
private theorem integral_sq_mul_eval_sq (hW : IsIsonormal W P) {n : ℕ}
    {k : Fin n → H} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (h : H) :
    ∫ ω, (f (wVec W k ω) * W h ω) ^ 2 ∂P =
      ‖h‖ ^ 2 * ∫ ω, f (wVec W k ω) ^ 2 ∂P +
        2 * ∫ ω, f (wVec W k ω) * W h ω * ⟪cylinderGrad W k f ω, h⟫ ∂P := by
  let f2 : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ f v * f v
  have hf2 : ContDiff ℝ (⊤ : ℕ∞) f2 := hf.mul hf
  have hf2c : HasCompactSupport f2 := hfc.mul_right
  have hA := memLp_mul_eval_of_hasCompactSupport (k := k) hW hf.continuous hfc h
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
  have hA := memLp_mul_eval_of_hasCompactSupport (k := k) hW hf.continuous hfc h
  have hB : MemLp (fun ω ↦ ⟪DG ω, h⟫) 2 P := (Lp.memLp DG).inner_const h
  have hA2 : Integrable (fun ω ↦ (f (wVec W k ω) * W h ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).1 hA
  have hB2 : Integrable (fun ω ↦ ⟪DG ω, h⟫ ^ 2) P :=
    (memLp_two_iff_integrable_sq hB.aestronglyMeasurable).1 hB
  have hAB :
      Integrable (fun ω ↦ f (wVec W k ω) * W h ω * ⟪cylinderGrad W k f ω, h⟫) P := by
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
    have hL : ∫ ω, ⟪DG ω, h⟫ ^ 2 ∂P = ‖(innerSL ℝ h).compLp DG‖ ^ 2 := by
      rw [L2.norm_sq_eq_integral_sq_of_ae_eq ((innerSL ℝ h).coeFn_compLp' DG)]
      simp only [innerSL_apply_apply, real_inner_comm]
    rw [hL, ← innerSL_apply_norm (𝕜 := ℝ) h, ← mul_pow]
    gcongr
    exact (innerSL ℝ h).norm_compLp_le DG
  have hid := integral_sq_mul_eval_sq (k := k) hW hf hfc h
  rw [← L2.norm_sq_eq_integral_sq_of_ae_eq hG] at hid
  linarith

/-- **Multiplication by a first-order Wiener integral.** For an isonormal process `W`, `F W h` is
square integrable whenever `F ∈ 𝔻^{1,2}`. -/
theorem IsIsonormal.memLp_mul_eval (hW : IsIsonormal W P)
    {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) (h : H) :
    MemLp (fun ω ↦ F ω * W h ω) 2 P := by
  -- Approximate `(F, DF)` by compactly supported smooth cylinders.
  have hcl := mk_malliavinDeriv_mem_malliavinGraph hF
  rw [← SetLike.mem_coe, hW.coe_malliavinGraph_eq_closure_of_dense dense_univ] at hcl
  obtain ⟨y, hy, hylim⟩ := mem_closure_iff_seq_limit.1 hcl
  have hF' : Tendsto (fun m ↦ (y m).1) atTop (𝓝 F) := (continuous_fst.tendsto _).comp hylim
  have hD' : Tendsto (fun m ↦ (y m).2) atTop (𝓝 (malliavinDeriv W P F)) :=
    (continuous_snd.tendsto _).comp hylim
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hF').exists_seq_tendsto_ae
  choose n k f _ hf hfc h₁ h₂ using hy
  -- The bound of `integral_sq_mul_eval_sq_le` is uniform along the sequence.
  obtain ⟨B, hB⟩ := (((hF'.norm.pow 2).const_mul (2 * ‖h‖ ^ 2)).add
    ((hD'.norm.pow 2).const_mul (4 * ‖h‖ ^ 2))).bddAbove_range
  have hm (m : ℕ) : MemLp (fun ω ↦ (y m).1 ω * W h ω) 2 P := by
    refine (memLp_mul_eval_of_hasCompactSupport (k := k m) hW (hf m).continuous (hfc m) h).ae_eq ?_
    filter_upwards [h₁ m] with ω hω
    rw [hω]
  have hbound (m : ℕ) : eLpNorm (fun ω ↦ (y m).1 ω * W h ω) 2 P ≤ ENNReal.ofReal √B := by
    rw [(hm m).eLpNorm_two_eq_ofReal_sqrt_integral]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    refine le_trans (le_of_eq (integral_congr_ae ?_))
      ((integral_sq_mul_eval_sq_le hW (hf m) (hfc m) h (h₁ m) (h₂ m)).trans (hB ⟨m, rfl⟩))
    filter_upwards [h₁ m] with ω hω
    rw [Real.norm_eq_abs, sq_abs, hω]
  -- Pass to the limit along the almost everywhere convergent subsequence.
  have hlim : ∀ᵐ ω ∂P,
      Tendsto (fun m ↦ (y (ns m)).1 ω * W h ω) atTop (𝓝 (F ω * W h ω)) := by
    filter_upwards [hae] with ω hω
    exact hω.mul_const _
  exact memLp_of_ae_tendsto_of_eLpNorm_le two_ne_zero ENNReal.ofReal_ne_top
    (.of_forall fun m ↦ hbound (ns m)) (fun m ↦ (hm (ns m)).aestronglyMeasurable) hlim

end TauCeti
