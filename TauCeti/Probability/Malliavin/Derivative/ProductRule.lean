/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Derivative.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
import TauCeti.Probability.Malliavin.Derivative.Core

/-!
# The product rule for the Malliavin derivative

Let `W` be an isonormal Gaussian process on a real inner product space `H`. If `F ∈ 𝔻^{1,2}` and
`G` is a compactly supported smooth cylinder functional, then `FG ∈ 𝔻^{1,2}` and
`D(FG) = F DG + G DF`. For every `h ∈ H` the product `F W h` is square integrable.

## Main results

* `TauCeti.mk_mem_malliavinGraph_mul_cylinder` and
  `TauCeti.IsIsonormal.malliavinDeriv_mul_cylinder`: the product rule against a compactly supported
  smooth cylinder functional.
* `TauCeti.IsIsonormal.memLp_mul_eval`: `F W h` is square integrable for `F ∈ 𝔻^{1,2}`.
* `TauCeti.memLp_smul_add_smul_of_ae_bound`: square integrability of `F DG + G DF` for bounded
  `G` and `DG`.

## Implementation notes

The product rule on the closed graph is a limit: approximate `F` in the graph by smooth cylinder
functionals, for which `TauCeti.mk_mem_smoothGraph_mul` applies. Boundedness of the test function
and of its gradient upgrades `L²` convergence of the approximants to `L²` convergence of the
products. Square integrability of `F W h` is proved first on compactly supported smooth cylinders,
by the Gaussian integration-by-parts identity `E[F² (W h)²] = ‖h‖² E[F²] + 2 E[F W h ⟪DF, h⟫]`,
and then passes to the limit along an almost everywhere convergent subsequence.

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

section Bounded

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- The product-rule expression `F DG + G DF` is square integrable when `F` and `DF` are square
integrable and `G` and `DG` are almost everywhere bounded. -/
theorem memLp_smul_add_smul_of_ae_bound (F : Lp ℝ 2 P) (DF : Lp H 2 P) {G : Lp ℝ 2 P}
    {DG : Lp H 2 P} {C C' : ℝ} (hG : ∀ᵐ ω ∂P, ‖G ω‖ ≤ C) (hDG : ∀ᵐ ω ∂P, ‖DG ω‖ ≤ C') :
    MemLp (fun ω ↦ F ω • DG ω + G ω • DF ω) 2 P :=
  ((Lp.memLp F).smul (memLp_top_of_bound (Lp.aestronglyMeasurable DG) C' hDG)).add
    ((memLp_top_of_bound (Lp.aestronglyMeasurable G) C hG).smul (Lp.memLp DF))

end Bounded

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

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
  obtain ⟨C, hGb⟩ := exists_ae_bound_of_ae_eq_comp_wVec hf.continuous hfc hG
  obtain ⟨C', hDGb⟩ := exists_ae_bound_of_ae_eq_cylinderGrad (hf.of_le (by simp)) hfc hDG
  have hGt := memLp_top_of_bound (Lp.aestronglyMeasurable G) C hGb
  have hDGt := memLp_top_of_bound (Lp.aestronglyMeasurable DG) C' hDGb
  -- Approximate `x` by pairs of the smooth graph, on which the product rule holds.
  obtain ⟨y, hyS, hylim⟩ := mem_closure_iff_seq_limit.1
    (by rwa [← coe_malliavinGraph] : x ∈ closure (smoothGraph W P))
  have hFlim : Tendsto (fun m ↦ (y m).1) atTop (𝓝 x.1) := (continuous_fst.tendsto _).comp hylim
  have hDlim : Tendsto (fun m ↦ (y m).2) atTop (𝓝 x.2) := (continuous_snd.tendsto _).comp hylim
  have hFG' (m : ℕ) : MemLp (fun ω ↦ (y m).1 ω * G ω) 2 P := (Lp.memLp _).mul hGt
  have hD' (m : ℕ) := memLp_smul_add_smul_of_ae_bound (y m).1 (y m).2 hGb hDGb
  refine isClosed_malliavinGraph.mem_of_tendsto
    (f := fun m ↦ ((hFG' m).toLp _, (hD' m).toLp _)) (b := atTop)
    (Tendsto.prodMk_nhds ?_ ?_) (.of_forall fun m ↦ smoothGraph_subset_malliavinGraph
      (mk_mem_smoothGraph_mul (hyS m) hy (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)))
  -- Multiplication by the bounded `G` and `DG` is continuous on `L²`.
  · let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    have ht : Tendsto (fun m ↦ B.holder 2 (y m).1 (hGt.toLp _)) atTop
        (𝓝 (B.holder 2 x.1 (hGt.toLp _))) :=
      (((B.holderL P 2 ∞ 2).flip (hGt.toLp _)).continuous.tendsto x.1).comp hFlim
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at ht ⊢
    refine ht.congr fun m ↦ eLpNorm_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2) B (y m).1 (hGt.toLp _),
      ContinuousLinearMap.coeFn_holder (r := 2) B x.1 (hGt.toLp _),
      hGt.coeFn_toLp, (hFG' m).coeFn_toLp, hFG] with ω h1 h2 h3 h4 h5
    simp only [Pi.sub_apply, h1, h2, h3, h4, h5, B, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  · let B : ℝ →L[ℝ] H →L[ℝ] H := ContinuousLinearMap.lsmul ℝ ℝ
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
    simp only [Pi.sub_apply, h1, h2, Pi.add_apply, h3, h4, h5, h6, h7, h8, h9, h10, B,
      ContinuousLinearMap.lsmul_apply]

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
  obtain ⟨C, hGb⟩ := exists_ae_bound_of_ae_eq_comp_wVec hf.continuous hfc hG
  obtain ⟨C', hDGb⟩ := exists_ae_bound_of_ae_eq_cylinderGrad (hf.of_le (by simp)) hfc hDG
  have hD := memLp_smul_add_smul_of_ae_bound F (malliavinDeriv W P F) hGb hDGb
  rw [hW.malliavinDeriv_eq_of_mem_malliavinGraph
    (mk_mem_malliavinGraph_mul_cylinder (mk_malliavinDeriv_mem_malliavinGraph hF) hf hfc hG hDG
      hFG hD.coeFn_toLp)]
  exact hD.coeFn_toLp

/-! ### Square integrability of `F W h` -/

/-- **Square integrability of `F W h` on compactly supported cylinders.** -/
private theorem memLp_mul_eval_of_hasCompactSupport (hW : IsIsonormal W P) {n : ℕ} {k : Fin n → H}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (h : H) : MemLp (fun ω ↦ f (wVec W k ω) * W h ω) 2 P := by
  obtain ⟨C, hC⟩ := exists_bound_comp_wVec W k hf hfc
  exact (memLp_top_of_bound
    (hf.comp_aestronglyMeasurable (hW.measurable_wVec k).aestronglyMeasurable) C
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
    have hsq : ‖(hm m).toLp _‖ ^ 2 ≤ B := by
      rw [L2.norm_sq_eq_integral_sq_of_ae_eq (hm m).coeFn_toLp]
      refine le_trans (le_of_eq (integral_congr_ae ?_))
        ((integral_sq_mul_eval_sq_le hW (hf m) (hfc m) h (h₁ m) (h₂ m)).trans (hB ⟨m, rfl⟩))
      filter_upwards [h₁ m] with ω hω
      rw [hω]
    rw [← eLpNorm_congr_ae (hm m).coeFn_toLp,
      ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top ((hm m).toLp _)), ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (Real.abs_le_sqrt hsq))
  have hFm : AEStronglyMeasurable (fun ω ↦ F ω * W h ω) P :=
    (Lp.aestronglyMeasurable F).mul (hW.memLp_two h).aestronglyMeasurable
  -- Pass to the limit along the almost everywhere convergent subsequence.
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun m ↦ (y (ns m)).1 ω * W h ω) atTop (𝓝 (F ω * W h ω)) := by
    filter_upwards [hae] with ω hω
    exact hω.mul_const _
  have hle : eLpNorm (fun ω ↦ F ω * W h ω) 2 P ≤ ENNReal.ofReal √B :=
    Lp.eLpNorm_le_of_ae_tendsto (f := fun m ω ↦ (y (ns m)).1 ω * W h ω)
      (.of_forall fun m ↦ hbound (ns m)) (fun m ↦ (hm (ns m)).aestronglyMeasurable) hFm hlim
  have hlt : eLpNorm (fun ω ↦ F ω * W h ω) 2 P < ∞ := hle.trans_lt ENNReal.ofReal_lt_top
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hlt

end TauCeti
