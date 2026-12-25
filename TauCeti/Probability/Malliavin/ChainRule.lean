/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Derivative
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.MeanValue.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence.Smul
import TauCeti.MeasureTheory.Function.Lp.EuclideanComp
import TauCeti.MeasureTheory.Function.Lp.FiniteFamily
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# The chain rule for the Malliavin derivative

Let `W : H → Ω → ℝ` be an isonormal Gaussian process. For `F₁, …, Fₘ` in the Sobolev space
`𝔻^{1,2}` and `φ : ℝᵐ → ℝ` of class `C¹` with bounded derivative, the random variable
`φ(F) = φ(F₁, …, Fₘ)` lies in `𝔻^{1,2}`, and its Malliavin derivative is
`D φ(F) = ∑ᵢ ∂ᵢφ(F) DFᵢ`. This is the rule by which the derivative acts on nonlinear functionals.
Combined with the duality between the derivative and the divergence `δ`, it gives the identities
`E[F f(F)] = E[f′(F) ⟪DF, u⟫]` for test functions `f` when `F = δ(u)` is the divergence of `u`,
which is how Stein's method meets the Malliavin calculus.

## Main results

* `TauCeti.mk_mem_malliavinGraph_comp`: the chain rule on the closed graph: if each `(Fᵢ, Dᵢ)` lies
  in the graph of the Malliavin derivative, so does `(φ(F), ∑ᵢ ∂ᵢφ(F) Dᵢ)`.
* `TauCeti.mem_sobolev12_comp` and `TauCeti.IsIsonormal.malliavinDeriv_comp`: the chain rule,
  `φ(F) ∈ 𝔻^{1,2}` and `D φ(F) = ∑ᵢ ∂ᵢφ(F) DFᵢ`.
* `TauCeti.mk_mem_malliavinGraph_comp_real`: the chain rule on the graph in one variable,
  `(φ(F), φ′(F) D)` for `φ : ℝ → ℝ` of class `C¹` with bounded derivative.

## Implementation notes

The chain rule is proved in three closure steps. For smooth cylinder functionals `Fᵢ` and `φ` of
temperate growth, `φ(F)` is again a smooth cylinder functional, once the `Fᵢ` are written in
common coordinates, and the gradient formula is the classical chain rule
(`TauCeti.mk_mem_smoothGraph_comp`); in particular the graph of the Malliavin derivative is the
closure of the smooth graph (`TauCeti.coe_malliavinGraph`). The square integrability of `φ(F)` and
of `∑ᵢ ∂ᵢφ(F) Dᵢ` is `TauCeti.memLp_comp_toLp_of_norm_fderiv_le` and
`TauCeti.memLp_sum_fderiv_smul`. For general `Fᵢ` in
`𝔻^{1,2}`, approximate each `(Fᵢ, DFᵢ)` by pairs of the smooth graph; along a subsequence the
approximations of `F` converge almost everywhere, and since `φ` is Lipschitz with bounded
continuous derivative, both components converge in `L²` by dominated convergence. Finally a `C¹`
function `φ` with bounded derivative is the pointwise limit, with its derivative, of smooth
compactly supported functions with uniformly bounded derivatives
(`ContDiff.exists_seq_contDiff_hasCompactSupport_tendsto_fderiv`), and dominated convergence
passes to the limit once more. The graph statements need only a finite measure; the derivative is
read off the graph through closability, which needs the isonormal process and a complete `H`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006,
  Proposition 1.2.3, p. 28.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Proposition 2.3.7, p. 31.
* D. Nualart and E. Nualart, *Introduction to Malliavin Calculus*, Cambridge University Press,
  2018, Proposition 3.3.2, p. 54.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

/-! ### Passing to the limit -/

section Limits

variable {m : ℕ}

/-- The coordinates `∑ᵢ M n (eᵢ) • D n i` of bounded random linear forms `M n` that converge almost
everywhere, against `D n i → D₀ i` in `L²`, converge in `L²`: the case of
`TauCeti.tendsto_eLpNorm_sum_smul_sub_smul_of_ae_tendsto` met in the chain rule. -/
private theorem tendsto_eLpNorm_sum_apply_single_smul_sub
    {M : ℕ → Ω → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {M₀ : Ω → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    (hM : ∀ n, AEStronglyMeasurable (M n) P) {C : ℝ} (hMC : ∀ n ω, ‖M n ω‖ ≤ C)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (M₀ ω)))
    {D : ℕ → Fin m → Lp H 2 P} {D₀ : Fin m → Lp H 2 P}
    (hD : ∀ i, Tendsto (fun n ↦ D n i) atTop (𝓝 (D₀ i))) :
    Tendsto (fun n ↦ eLpNorm ((fun ω ↦ ∑ i, M n ω (EuclideanSpace.single i 1) • D n i ω) -
      fun ω ↦ ∑ i, M₀ ω (EuclideanSpace.single i 1) • D₀ i ω) 2 P) atTop (𝓝 0) :=
  tendsto_eLpNorm_sum_smul_sub_smul_of_ae_tendsto Finset.univ one_le_two (by simp)
    (c := fun n i ω ↦ M n ω (EuclideanSpace.single i 1))
    (c₀ := fun i ω ↦ M₀ ω (EuclideanSpace.single i 1)) (f := fun n i ↦ ⇑(D n i))
    (f₀ := fun i ↦ ⇑(D₀ i))
    (fun n i _ ↦ (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp_aestronglyMeasurable (hM n))
    (C := C) (fun n i _ ↦ .of_forall fun ω ↦ ((M n ω).le_opNorm _).trans (by simpa using hMC n ω))
    (fun i _ ↦ hlim.mono fun ω hω ↦
      ((ContinuousLinearMap.apply ℝ ℝ _).continuous.tendsto _).comp hω)
    (fun n i _ ↦ Lp.aestronglyMeasurable _) (fun i _ ↦ Lp.memLp _)
    (fun i _ ↦ (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hD i))

/-- Pairs in the graph of the Malliavin derivative are limits of pairs in the smooth graph whose
first components converge almost everywhere. -/
private theorem exists_seq_mem_smoothGraph_tendsto_ae {x : Fin m → Lp ℝ 2 P × Lp H 2 P}
    (hx : ∀ i, x i ∈ malliavinGraph W P) :
    ∃ y : Fin m → ℕ → Lp ℝ 2 P × Lp H 2 P, (∀ i k, y i k ∈ smoothGraph W P) ∧
      (∀ i, Tendsto (y i) atTop (𝓝 (x i))) ∧
      ∀ᵐ ω ∂P, ∀ i, Tendsto (fun k ↦ (y i k).1 ω) atTop (𝓝 ((x i).1 ω)) := by
  have hx' (i : Fin m) : x i ∈ closure (smoothGraph W P) := by
    rw [← coe_malliavinGraph]
    exact hx i
  choose y hy hlim using fun i ↦ mem_closure_iff_seq_limit.1 (hx' i)
  -- the total error `∑ᵢ |(y i n).1 - (x i).1|` tends to `0` in `L²`
  have he : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∑ i, ‖(y i n).1 ω - (x i).1 ω‖) 2 P) atTop
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_finsetSum (s := Finset.univ) fun i _ ↦
        (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((continuous_fst.tendsto _).comp (hlim i)))
      (fun _ ↦ zero_le) fun n ↦ eLpNorm_sum_norm_le Finset.univ
        (f := fun i ↦ ⇑(y i n).1 - ⇑(x i).1)
        fun i _ ↦ (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
  -- along a subsequence it tends to `0` almost everywhere
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (g := 0)
    (f := fun n ω ↦ ∑ i, ‖(y i n).1 ω - (x i).1 ω‖) two_ne_zero
    (by simpa only [sub_zero] using he)).exists_seq_tendsto_ae
  refine ⟨fun i k ↦ y i (ns k), fun i k ↦ hy i _, fun i ↦ (hlim i).comp hns.tendsto_atTop, ?_⟩
  filter_upwards [hae] with ω hω i
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) (by simpa using hω))
  exact Finset.single_le_sum (f := fun j ↦ ‖(y j (ns k)).1 ω - (x j).1 ω‖)
    (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- The chain rule on the graph of the Malliavin derivative for a smooth `φ` of temperate growth
with bounded derivative: approximate each `x i` by pairs in the smooth graph and pass to an almost
everywhere convergent subsequence. -/
private theorem mk_mem_malliavinGraph_comp_of_hasTemperateGrowth [IsFiniteMeasure P]
    {x : Fin m → Lp ℝ 2 P × Lp H 2 P} (hx : ∀ i, x i ∈ malliavinGraph W P)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : φ.HasTemperateGrowth) {C : ℝ}
    (hC : ∀ v, ‖fderiv ℝ φ v‖ ≤ C) {G : Lp ℝ 2 P} {D : Lp H 2 P}
    (hG : G =ᵐ[P] fun ω ↦ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω))
    (hD : D =ᵐ[P] fun ω ↦ ∑ i, fderiv ℝ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω)
      (EuclideanSpace.single i 1) • (x i).2 ω) :
    (G, D) ∈ malliavinGraph W P := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hφd : Differentiable ℝ φ := hφ1.differentiable one_ne_zero
  have hlip : LipschitzWith C.toNNReal φ := lipschitzWith_of_norm_fderiv_le hφd hC
  obtain ⟨y, hy, hlim, hae⟩ := exists_seq_mem_smoothGraph_tendsto_ae hx
  have hG' (k : ℕ) := memLp_comp_toLp_of_norm_fderiv_le (fun i ↦ Lp.memLp (y i k).1) hφd hC
  have hD' (k : ℕ) := memLp_sum_fderiv_smul (fun i ↦ Lp.aestronglyMeasurable (y i k).1)
    (fun i ↦ Lp.memLp (y i k).2) hC
  refine isClosed_malliavinGraph.mem_of_tendsto (f := fun k ↦ ((hG' k).toLp, (hD' k).toLp))
    (b := atTop) (Tendsto.prodMk_nhds ?_ ?_) (.of_forall fun k ↦ smoothGraph_subset_malliavinGraph
      (mk_mem_smoothGraph_comp (fun i ↦ hy i k) hφ (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)))
  · -- the values converge in `L²` since `φ` is Lipschitz
    have h₁ (i : Fin m) : Tendsto (fun k ↦ eLpNorm (⇑(y i k).1 - ⇑(x i).1) 2 P) atTop (𝓝 0) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((continuous_fst.tendsto _).comp (hlim i))
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (ENNReal.Tendsto.const_mul (tendsto_finsetSum Finset.univ fun i _ ↦ h₁ i)
        (Or.inr ENNReal.coe_ne_top) : Tendsto _ _ (𝓝 ((C.toNNReal : ℝ≥0∞) * ∑ i : Fin m, 0))))
      (fun _ ↦ zero_le) fun k ↦ ?_
    rw [eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub hG)]
    exact hlip.eLpNorm_comp_toLp_sub_le one_le_two (fun i ↦ Lp.aestronglyMeasurable _)
      (fun i ↦ Lp.aestronglyMeasurable _)
  · -- the derivatives converge in `L²` by dominated convergence
    have hvec : ∀ᵐ ω ∂P, Tendsto (fun k ↦ (WithLp.toLp 2 fun i ↦ (y i k).1 ω :
        EuclideanSpace ℝ (Fin m))) atTop (𝓝 (WithLp.toLp 2 fun i ↦ (x i).1 ω)) := by
      filter_upwards [hae] with ω hω
      exact ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 hω)
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (tendsto_eLpNorm_sum_apply_single_smul_sub (D := fun k i ↦ (y i k).2)
      (D₀ := fun i ↦ (x i).2) (M := fun k ω ↦ fderiv ℝ φ (WithLp.toLp 2 fun i ↦ (y i k).1 ω))
      (M₀ := fun ω ↦ fderiv ℝ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω))
      (fun k ↦ (hφ1.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable
        (AEStronglyMeasurable.of_eval_piLp fun i ↦ Lp.aestronglyMeasurable _))
      (fun _ _ ↦ hC _) ?_
      fun i ↦ (continuous_snd.tendsto _).comp (hlim i)).congr' ?_
    · filter_upwards [hvec] with ω hω
      exact ((hφ1.continuous_fderiv one_ne_zero).tendsto _).comp hω
    · exact .of_forall fun k ↦ eLpNorm_congr_ae (((MemLp.coeFn_toLp _).sub hD).symm)

/-- **The chain rule on the graph of the Malliavin derivative.** On a finite measure space, let
`(Fᵢ, Dᵢ)`, `i < m`, lie in the graph of the Malliavin derivative and let `φ : ℝᵐ → ℝ` be `C¹` with
bounded derivative. Then `(φ(F), ∑ᵢ ∂ᵢφ(F) Dᵢ)` lies in the graph. -/
theorem mk_mem_malliavinGraph_comp [IsFiniteMeasure P] {x : Fin m → Lp ℝ 2 P × Lp H 2 P}
    (hx : ∀ i, x i ∈ malliavinGraph W P) {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {C : ℝ} (hC : ∀ v, ‖fderiv ℝ φ v‖ ≤ C) {G : Lp ℝ 2 P}
    {D : Lp H 2 P} (hG : G =ᵐ[P] fun ω ↦ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω))
    (hD : D =ᵐ[P] fun ω ↦ ∑ i, fderiv ℝ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω)
      (EuclideanSpace.single i 1) • (x i).2 ω) :
    (G, D) ∈ malliavinGraph W P := by
  obtain ⟨ψ, C', hψ, hψle, hψC, hψlim⟩ :=
    hφ.exists_seq_contDiff_hasCompactSupport_tendsto_fderiv hC
  have hψ1 (n : ℕ) : ContDiff ℝ 1 (ψ n) := (hψ n).1.of_le (by simp)
  have hmeas : AEStronglyMeasurable (fun ω ↦ (WithLp.toLp 2 fun i ↦ (x i).1 ω :
      EuclideanSpace ℝ (Fin m))) P :=
    AEStronglyMeasurable.of_eval_piLp fun i ↦ Lp.aestronglyMeasurable _
  have hG' (n : ℕ) := memLp_comp_toLp_of_norm_fderiv_le (fun i ↦ Lp.memLp (x i).1)
    ((hψ1 n).differentiable one_ne_zero) (hψC n)
  have hD' (n : ℕ) := memLp_sum_fderiv_smul (fun i ↦ Lp.aestronglyMeasurable (x i).1)
    (fun i ↦ Lp.memLp (x i).2) (hψC n)
  refine isClosed_malliavinGraph.mem_of_tendsto (f := fun n ↦ ((hG' n).toLp, (hD' n).toLp))
    (b := atTop) (Tendsto.prodMk_nhds ?_ ?_) (.of_forall fun n ↦
      mk_mem_malliavinGraph_comp_of_hasTemperateGrowth hx ((hψ n).2.hasTemperateGrowth (hψ n).1)
        (hψC n) (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _))
  · -- the values converge by dominated convergence, with the bound `2 (‖φ(F)‖ + 1)`
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (l := atTop) (q := 2) (by simp)
      (f := fun n ω ↦ ψ n (WithLp.toLp 2 fun i ↦ (x i).1 ω))
      (g := fun ω ↦ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω))
      (.of_forall fun n ↦ (hψ1 n).continuous.comp_aestronglyMeasurable hmeas)
      (((memLp_comp_toLp_of_norm_fderiv_le (fun i ↦ Lp.memLp (x i).1)
        (hφ.differentiable one_ne_zero) hC).norm.add (memLp_const 1)).const_mul 2) (C := 1)
      (.of_forall fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ (hψlim _).1)).congr'
        (.of_forall fun n ↦ eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub hG).symm)
    have h : ‖ψ n (WithLp.toLp 2 fun i ↦ (x i).1 ω) - φ (WithLp.toLp 2 fun i ↦ (x i).1 ω)‖ ≤
        ‖2 * (‖φ (WithLp.toLp 2 fun i ↦ (x i).1 ω)‖ + 1)‖ := by
      refine le_trans ?_ (Real.le_norm_self _)
      linarith [norm_sub_le (ψ n (WithLp.toLp 2 fun i ↦ (x i).1 ω))
        (φ (WithLp.toLp 2 fun i ↦ (x i).1 ω)), hψle n (WithLp.toLp 2 fun i ↦ (x i).1 ω)]
    simpa using eNorm_le_iff_norm_le.2 h
  · -- the derivatives converge by dominated convergence
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (tendsto_eLpNorm_sum_apply_single_smul_sub (D := fun _ i ↦ (x i).2)
      (D₀ := fun i ↦ (x i).2)
      (M := fun n ω ↦ fderiv ℝ (ψ n) (WithLp.toLp 2 fun i ↦ (x i).1 ω))
      (M₀ := fun ω ↦ fderiv ℝ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω))
      (fun n ↦ ((hψ1 n).continuous_fderiv one_ne_zero).comp_aestronglyMeasurable hmeas)
      (fun _ _ ↦ hψC _ _) (.of_forall fun ω ↦ (hψlim _).2) fun i ↦ tendsto_const_nhds).congr'
        (.of_forall fun n ↦ eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub hD).symm)

end Limits

/-! ### The chain rule -/

variable {m : ℕ}

/-- **The chain rule, membership.** On a finite measure space, for `F₁, …, Fₘ ∈ 𝔻^{1,2}` and
`φ : ℝᵐ → ℝ` of class `C¹` with bounded derivative, `φ(F₁, …, Fₘ) ∈ 𝔻^{1,2}`. -/
theorem mem_sobolev12_comp [IsFiniteMeasure P] {F : Fin m → Lp ℝ 2 P}
    (hF : ∀ i, F i ∈ sobolev12 W P) {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {C : ℝ} (hC : ∀ v, ‖fderiv ℝ φ v‖ ≤ C) {G : Lp ℝ 2 P}
    (hG : G =ᵐ[P] fun ω ↦ φ (WithLp.toLp 2 fun i ↦ F i ω)) : G ∈ sobolev12 W P :=
  mem_sobolev12_iff_exists_mem_malliavinGraph.2 ⟨_, mk_mem_malliavinGraph_comp
    (x := fun i ↦ (F i, malliavinDeriv W P (F i)))
    (fun i ↦ mk_malliavinDeriv_mem_malliavinGraph (hF i)) hφ hC hG
    (memLp_sum_fderiv_smul (fun i ↦ Lp.aestronglyMeasurable (F i))
      (fun i ↦ Lp.memLp (malliavinDeriv W P (F i))) hC (p := 2)).coeFn_toLp⟩

/-- **The chain rule for the Malliavin derivative.** For an isonormal process on a complete `H`,
`F₁, …, Fₘ ∈ 𝔻^{1,2}` and `φ : ℝᵐ → ℝ` of class `C¹` with bounded derivative,
`D φ(F₁, …, Fₘ) = ∑ᵢ ∂ᵢφ(F₁, …, Fₘ) DFᵢ`. -/
theorem IsIsonormal.malliavinDeriv_comp [CompleteSpace H] (hW : IsIsonormal W P)
    {F : Fin m → Lp ℝ 2 P} (hF : ∀ i, F i ∈ sobolev12 W P) {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {C : ℝ} (hC : ∀ v, ‖fderiv ℝ φ v‖ ≤ C) {G : Lp ℝ 2 P}
    (hG : G =ᵐ[P] fun ω ↦ φ (WithLp.toLp 2 fun i ↦ F i ω)) :
    malliavinDeriv W P G =ᵐ[P] fun ω ↦ ∑ i, fderiv ℝ φ (WithLp.toLp 2 fun i ↦ F i ω)
      (EuclideanSpace.single i 1) • malliavinDeriv W P (F i) ω := by
  have := hW.isProbabilityMeasure
  have hD := memLp_sum_fderiv_smul (fun i ↦ Lp.aestronglyMeasurable (F i))
    (fun i ↦ Lp.memLp (malliavinDeriv W P (F i))) hC (p := 2)
  rw [hW.malliavinDeriv_eq_of_mem_malliavinGraph (mk_mem_malliavinGraph_comp
    (x := fun i ↦ (F i, malliavinDeriv W P (F i)))
    (fun i ↦ mk_malliavinDeriv_mem_malliavinGraph (hF i)) hφ hC hG hD.coeFn_toLp)]
  exact hD.coeFn_toLp

/-- **The chain rule on the graph, in one variable.** On a finite measure space, let `(F, D)` lie
in the graph of the Malliavin derivative and let `φ : ℝ → ℝ` be `C¹` with `|φ'| ≤ C`. Then
`(φ(F), φ'(F) D)` lies in the graph. This is `TauCeti.mk_mem_malliavinGraph_comp` for `m = 1`. -/
theorem mk_mem_malliavinGraph_comp_real [IsFiniteMeasure P] {x : Lp ℝ 2 P × Lp H 2 P}
    (hx : x ∈ malliavinGraph W P) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {C : ℝ}
    (hC : ∀ t, |deriv φ t| ≤ C) {G : Lp ℝ 2 P} {D : Lp H 2 P}
    (hG : G =ᵐ[P] fun ω ↦ φ (x.1 ω)) (hD : D =ᵐ[P] fun ω ↦ deriv φ (x.1 ω) • x.2 ω) :
    (G, D) ∈ malliavinGraph W P := by
  -- `φ` read on the single coordinate of `ℝ¹`.
  set π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfd (v : EuclideanSpace ℝ (Fin 1)) : fderiv ℝ (φ ∘ π) v = deriv φ (v 0) • π :=
    ((hφ.differentiable one_ne_zero (π v)).hasDerivAt.comp_hasFDerivAt v π.hasFDerivAt).fderiv
  refine mk_mem_malliavinGraph_comp (x := fun _ : Fin 1 ↦ x) (fun _ ↦ hx) (φ := φ ∘ π)
    (hφ.comp π.contDiff) (C := C) (fun v ↦ ?_) (hG.trans (.of_forall fun ω ↦ ?_))
    (hD.trans (.of_forall fun ω ↦ ?_))
  · rw [hfd]
    refine ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans (hC (v 0))) fun w ↦ ?_
    change ‖deriv φ (v 0) * w 0‖ ≤ C * ‖w‖
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hC _) (PiLp.norm_apply_le w 0) (norm_nonneg _)
      ((abs_nonneg _).trans (hC 0))
  · simp [π]
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hfd]
    simp [π]

end TauCeti
