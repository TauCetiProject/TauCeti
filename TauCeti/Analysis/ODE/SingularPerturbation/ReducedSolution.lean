/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.SingularPerturbation.CriticalManifold
public import TauCeti.Analysis.ODE.SingularPerturbation.InvariantGraph
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Compact
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential.UniformDecay
import TauCeti.Analysis.ODE.ContinuousDependence
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.ODE.Propagator.Perturbation
import TauCeti.Analysis.ODE.SingularPerturbation.SlowlyVarying
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Slow–fast solutions near a solution of the reduced problem

Consider the slow–fast system `x' = f (x, y, ε)`, `ε y' = g (x, y, ε)` near a critical manifold
`y = h x`, `g (x, h x, 0) = 0`, whose fast Jacobians `∂_y g (x, h x, 0)` are exponentially stable.
Let `x₀` solve the reduced equation `x₀' = f (x₀, h x₀, 0)` on a compact interval `[a, b]`.
`TauCeti.exists_forall_mem_closedBall_exists_isIntegralCurveOn_slowFastField_dist_le` shows that,
for small `ε`, the solution which starts near `(x₀ s, h (x₀ s))` at some time `s ∈ [a, b]` exists
up to time `b` and stays near `(x₀ t, h (x₀ t))`. How near it has to start does not depend on `s` or
on `ε`. So the solution may be started at a time depending on `ε`, such as the end of an initial
layer.

## Proof

By a continuation argument
(`exists_isIntegralCurveOn_mem_ball_of_forall_mem_closedBall`) it suffices to show that a solution
which stays in a closed tube of small radius `r` around `(x₀, h ∘ x₀)` stays in the open tube.

* The deviation `w = y - h x` from the critical manifold satisfies `ε w' = B t w + (remainder)`,
  where `B t` is the fast Jacobian at `x₀ t`. Under `C¹` hypotheses `B` is only continuous in `t`.
  It is replaced by a uniformly close Lipschitz family of operators, which is still exponentially
  stable, with the same constants for all approximations. The estimate for slowly varying systems
  (`TauCeti.norm_le_of_slowlyVarying`) then bounds `w` by its initial value, `ε`, and an
  arbitrarily small multiple of `r`.
* Grönwall's inequality bounds the deviation `x - x₀` by its initial value, `ε` and the bound
  on `w`.

## References

* F. Verhulst, *Methods and Applications of Singular Perturbations*, Texts in Applied Mathematics
  50, Springer, 2005, §8.2.
* R. E. O'Malley, Jr., *Singular Perturbation Methods for Ordinary Differential Equations*,
  Applied Mathematical Sciences 89, Springer, 1991, §2D, pp. 46–55.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E × F × ℝ → E} {g : E × F × ℝ → F} {h : E → F} {x₀ : ℝ → E} {U : Set E} {a b : ℝ}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Adjoining `ε ∈ [0, δ]` to a point of a closed ball of radius `δ` gives a point of the closed
ball of radius `δ` around the centre with `0` adjoined. -/
private theorem prodMk_mem_closedBall_zero {p q : E × F} {ε δ : ℝ} (hp : p ∈ closedBall q δ)
    (hε : ε ∈ Icc 0 δ) : (p.1, p.2, ε) ∈ closedBall (q.1, q.2, (0 : ℝ)) δ := by
  rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hp
  rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq, Real.dist_0_eq_abs, abs_of_nonneg hε.1]
  exact max_le hp.1 (max_le hp.2 hε.2)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Near the graph of `h` over a continuous curve `x₀`, the deviations of the fast variable from
`h (x₀ t)` and of the slow field from its value there are controlled by the deviation of the slow
variable from `x₀ t`, the distance to the graph in the fast variable, and `ε`. -/
private theorem exists_norm_slow_sub_le (hf : LocallyLipschitz f)
    (hh : ∀ t ∈ Icc a b, ∃ L : ℝ≥0, ∃ W ∈ 𝓝 (x₀ t), LipschitzOnWith L h W)
    (hx₀ : ContinuousOn x₀ (Icc a b)) :
    ∃ L ≥ (0 : ℝ), ∃ R > (0 : ℝ), ∀ t ∈ Icc a b, ∀ p ∈ closedBall (x₀ t, h (x₀ t)) R,
      ∀ ε ∈ Icc 0 R,
        ‖p.2 - h (x₀ t)‖ ≤ ‖p.2 - h p.1‖ + L * ‖p.1 - x₀ t‖ ∧
        ‖f (p.1, p.2, ε) - f (x₀ t, h (x₀ t), 0)‖ ≤
          L * ‖p.1 - x₀ t‖ + L * (‖p.2 - h p.1‖ + ε) := by
  have hhc : ContinuousOn (fun t ↦ h (x₀ t)) (Icc a b) := fun t ht ↦ by
    obtain ⟨L, W, hW, hL⟩ := hh t ht
    exact (hL.continuousOn.continuousAt hW).comp_continuousWithinAt (hx₀ t ht)
  obtain ⟨Lh, δh, hδh, hLh⟩ := (isCompact_Icc.image_of_continuousOn
    hx₀).exists_lipschitzOnWith_cthickening (by rintro _ ⟨t, ht, rfl⟩; exact hh t ht)
  obtain ⟨Lf, δf, hδf, hLf⟩ := (isCompact_Icc.image_of_continuousOn (hx₀.prodMk (hhc.prodMk
    (continuousOn_const (c := (0 : ℝ)))))).exists_lipschitzOnWith_cthickening (fun q _ ↦ hf q)
  refine ⟨Lh + Lf * (1 + Lh), by positivity, min δh δf, lt_min hδh hδf,
    fun t ht p hp ε hε ↦ ?_⟩
  have hball : (p.1, p.2, ε) ∈ closedBall (x₀ t, h (x₀ t), (0 : ℝ)) δf :=
    closedBall_subset_closedBall (min_le_right _ _) (prodMk_mem_closedBall_zero hp hε)
  rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hp
  have hmem := mem_image_of_mem x₀ ht
  have hmem' := mem_image_of_mem (fun t ↦ (x₀ t, h (x₀ t), (0 : ℝ))) ht
  have hy : ‖p.2 - h (x₀ t)‖ ≤ ‖p.2 - h p.1‖ + Lh * ‖p.1 - x₀ t‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (h p.1) _).trans (add_le_add_right ?_ _)
    simpa only [dist_eq_norm] using hLh.dist_le_mul p.1 (closedBall_subset_cthickening hmem _
      (hp.1.trans (min_le_left _ _))) _ (self_subset_cthickening _ hmem)
  have h1 : 0 ≤ Lh * ‖p.1 - x₀ t‖ := by positivity
  have h2 : 0 ≤ ‖p.1 - x₀ t‖ := norm_nonneg _
  have h3 : 0 ≤ ‖p.2 - h p.1‖ := norm_nonneg _
  have hdist : dist (p.1, p.2, ε) (x₀ t, h (x₀ t), 0) ≤
      (1 + Lh) * ‖p.1 - x₀ t‖ + (‖p.2 - h p.1‖ + ε) := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, Real.dist_0_eq_abs,
      abs_of_nonneg hε.1]
    exact max_le (by dsimp only; linarith [hε.1]) (max_le (by dsimp only; linarith [hε.1])
      (by linarith))
  have hfl := (hLf.dist_le_mul _ (closedBall_subset_cthickening hmem' _ hball) _
    (self_subset_cthickening _ hmem')).trans (mul_le_mul_of_nonneg_left hdist Lf.coe_nonneg)
  rw [dist_eq_norm] at hfl
  have h4 : 0 ≤ (Lf : ℝ) * (1 + Lh) * ‖p.1 - x₀ t‖ := by positivity
  have h5 : 0 ≤ (Lh : ℝ) * (1 + Lf) * (‖p.2 - h p.1‖ + ε) :=
    mul_nonneg (by positivity) (add_nonneg h3 hε.1)
  exact ⟨by linarith, by linarith⟩

/-- As long as a slow–fast solution stays near the reduced solution, its distance to the reduced
solution is controlled by the initial distance and by its distance to the critical graph. -/
private theorem exists_dist_le_of_norm_sub_graph_le (hf : LocallyLipschitz f)
    (hh : ∀ t ∈ Icc a b, ∃ L : ℝ≥0, ∃ W ∈ 𝓝 (x₀ t), LipschitzOnWith L h W)
    (hx₀ : IsIntegralCurveOn x₀ (fun _ x ↦ f (x, h x, 0)) (Icc a b)) :
    ∃ Λ > (0 : ℝ), ∃ R > (0 : ℝ), ∀ ε ∈ Icc 0 R, ∀ s ∈ Icc a b, ∀ c ∈ Icc s b,
      ∀ γ : ℝ → E × F, IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc s c) →
        (∀ t ∈ Icc s c, γ t ∈ closedBall (x₀ t, h (x₀ t)) R) →
        ∀ β, (∀ t ∈ Icc s c, ‖(γ t).2 - h (γ t).1‖ ≤ β) →
          ∀ t ∈ Icc s c, dist (γ t) (x₀ t, h (x₀ t)) ≤
            Λ * (dist (γ s) (x₀ s, h (x₀ s)) + β + ε) := by
  obtain ⟨L, hL, R, hR, hbound⟩ := exists_norm_slow_sub_le hf hh hx₀.continuousOn
  set ℓ := |b - a|
  have hℓ : 0 ≤ ℓ := abs_nonneg _
  refine ⟨(1 + L) * ((1 + L * ℓ) * Real.exp (L * ℓ)) + 1, by positivity, R, hR,
    fun ε hε s hs c hc γ hγ hball β hβ t ht ↦ ?_⟩
  have hsub : Icc s c ⊆ Icc a b := Icc_subset_Icc hs.1 hc.2
  have hβ0 : 0 ≤ β + ε := add_nonneg ((norm_nonneg _).trans (hβ t ht)) hε.1
  have hd0 : ‖(γ s).1 - x₀ s‖ ≤ dist (γ s) (x₀ s, h (x₀ s)) := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have hts : |t - s| ≤ ℓ :=
    abs_le_abs_of_nonneg (sub_nonneg.mpr ht.1) (by linarith [hs.1, ht.2, hc.2])
  have hu := (norm_le_gronwallBound_of_norm_derivWithin_le (f := fun t ↦ (γ t).1 - x₀ t)
    (left_mem_Icc.mpr hc.1) (fun t ht ↦ (hγ.hasDerivWithinAt_fst_slowFastField ht).sub
      ((hx₀ t (hsub ht)).mono hsub)) hd0
    (fun t ht ↦ ((hbound t (hsub ht) _ (hball t ht) ε hε).2.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left (hβ t ht) ε) hL) _)))
    t ht).trans (gronwallBound_le_mul_exp_add_mul_exp dist_nonneg hL (by positivity) hts)
  have hy := (hbound t (hsub ht) _ (hball t ht) ε hε).1.trans (add_le_add_left (hβ t ht) _)
  have hd : dist (γ t) (x₀ t, h (x₀ t)) ≤ (1 + L) * ‖(γ t).1 - x₀ t‖ + β := by
    have := norm_nonneg ((γ t).1 - x₀ t)
    have := mul_nonneg hL this
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_le (by linarith [(norm_nonneg _).trans (hβ t ht)]) (by linarith)
  have hd1 : 0 ≤ dist (γ s) (x₀ s, h (x₀ s)) := dist_nonneg
  calc dist (γ t) (x₀ t, h (x₀ t))
      ≤ (1 + L) * (((1 + L * ℓ) * (dist (γ s) (x₀ s, h (x₀ s)) + (β + ε))) *
          Real.exp (L * ℓ)) + β := by
        refine hd.trans ?_
        gcongr
        refine hu.trans ?_
        rw [← add_mul]
        gcongr
        linarith [mul_nonneg (mul_nonneg hL hℓ) hd1]
    _ ≤ _ := by linarith [hε.1]

/-- Exponential decay of the frozen coefficients controls the distance of the fast variable to a
graph, once the fast equation is written as a slowly varying linear equation with a remainder. -/
private theorem norm_sub_graph_le [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {γ : ℝ → E × F}
    {s c ε μ C ρ : ℝ} {q : ℝ≥0} (hf : Continuous f) (hg : Continuous g) (hU : IsOpen U)
    (hh : ContDiffOn ℝ 1 h U) (hε : 0 < ε) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hA : ∀ t ∈ Icc s c, ∀ σ, 0 ≤ σ →
      ‖NormedSpace.exp (σ • A t)‖ ≤ C * Real.exp (-2 * μ * σ))
    (hq : LipschitzOnWith q A (Icc s c))
    (hsmall : ε * C * q ≤ μ ^ 2 / 2)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc s c))
    (hγU : ∀ t ∈ Icc s c, (γ t).1 ∈ U)
    (hρ : ∀ t ∈ Icc s c, ‖g ((γ t).1, (γ t).2, ε) - A t ((γ t).2 - h (γ t).1) -
      ε • fderiv ℝ h (γ t).1 (f ((γ t).1, (γ t).2, ε))‖ ≤ ρ) :
    ∀ t ∈ Icc s c, ‖(γ t).2 - h (γ t).1‖ ≤ 2 * C * ‖(γ s).2 - h (γ s).1‖ + 2 * C * ρ / μ := by
  intro t ht
  have hγc : ContinuousOn γ (Icc s c) := hγ.continuousOn
  have hhd (t : ℝ) (ht : t ∈ Icc s c) : DifferentiableAt ℝ h (γ t).1 :=
    (hh.contDiffAt (hU.mem_nhds (hγU t ht))).differentiableAt one_ne_zero
  have hhc : ContinuousOn (fun t ↦ h (γ t).1) (Icc s c) :=
    hh.continuousOn.comp hγc.fst hγU
  have hh'c : ContinuousOn (fun t ↦ fderiv ℝ h (γ t).1) (Icc s c) :=
    (hh.continuousOn_fderiv_of_isOpen hU le_rfl).comp hγc.fst hγU
  have hpc : ContinuousOn (fun t ↦ ((γ t).1, (γ t).2, ε)) (Icc s c) :=
    hγc.fst.prodMk (hγc.snd.prodMk continuousOn_const)
  have hmain := norm_le_of_slowlyVarying (z := fun t ↦ (γ t).2 - h (γ t).1)
    (r := fun t ↦ g ((γ t).1, (γ t).2, ε) - A t ((γ t).2 - h (γ t).1) -
      ε • fderiv ℝ h (γ t).1 (f ((γ t).1, (γ t).2, ε))) hμ hε hA
    (fun t ht t' ht' ↦ hq.norm_sub_le ht ht') hsmall
    (((hg.comp_continuousOn hpc).sub (hq.continuousOn.clm_apply (hγc.snd.sub hhc))).sub
      ((hh'c.clm_apply (hf.comp_continuousOn hpc)).const_smul ε)) hρ
    (fun t ht ↦ ?_) s (left_mem_Icc.mpr (ht.1.trans ht.2)) t ht
  · refine hmain.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) _)
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sub_nonneg.mpr ht.1)) hε.le
  · refine ((hγ.hasDerivWithinAt_snd_slowFastField ht).sub
      ((hhd t ht).hasFDerivAt.comp_hasDerivWithinAt t
        (hγ.hasDerivWithinAt_fst_slowFastField ht))).congr_deriv ?_
    rw [show A t ((γ t).2 - h (γ t).1) + (g ((γ t).1, (γ t).2, ε) - A t ((γ t).2 - h (γ t).1) -
      ε • fderiv ℝ h (γ t).1 (f ((γ t).1, (γ t).2, ε))) = g ((γ t).1, (γ t).2, ε) -
      ε • fderiv ℝ h (γ t).1 (f ((γ t).1, (γ t).2, ε)) by abel, smul_sub,
      inv_smul_smul₀ hε.ne']

/-- Comparison of the fast field with the fast Jacobian at a point where the derivative of `g`
approximates `g`. -/
private theorem norm_fast_sub_le_of_approximatesLinearOn {x u : E} {v : F} {ε : ℝ} {c : ℝ≥0}
    {S : Set (E × F × ℝ)} (hg : DifferentiableAt ℝ g (x, h x, 0))
    (happ : ApproximatesLinearOn g (fderiv ℝ g (x, h x, 0)) S c) (hε : 0 ≤ ε)
    (h₁ : (u, v, ε) ∈ S) (h₂ : (u, h u, 0) ∈ S) (hroot : g (u, h u, 0) = 0) :
    ‖g (u, v, ε) - fastJacobian g h x (v - h u)‖ ≤
      c * (‖v - h u‖ + ε) + ‖fderiv ℝ g (x, h x, 0)‖ * ε := by
  have hsplit : ((u, v, ε) - (u, h u, 0) : E × F × ℝ) = (0, v - h u, 0) + (0, 0, ε) := by
    simp
  have hJ : fastJacobian g h x (v - h u) = fderiv ℝ g (x, h x, 0) (0, v - h u, 0) := by
    simp [fastJacobian_eq_fderiv_comp hg]
  have h1 := happ _ h₁ _ h₂
  have hn₁ : ‖((0, 0, ε) : E × F × ℝ)‖ = ε := by simp [Prod.norm_def, abs_of_nonneg hε, hε]
  have hn₂ : ‖((0, v - h u, 0) : E × F × ℝ)‖ = ‖v - h u‖ := by simp [Prod.norm_def]
  rw [hroot, sub_zero, hsplit, map_add, ← hJ] at h1
  calc ‖g (u, v, ε) - fastJacobian g h x (v - h u)‖
      ≤ ‖g (u, v, ε) - (fastJacobian g h x (v - h u) + fderiv ℝ g (x, h x, 0) (0, 0, ε))‖ +
          ‖fderiv ℝ g (x, h x, 0) (0, 0, ε)‖ := by
        rw [← sub_sub]; exact norm_le_norm_sub_add _ _
    _ ≤ c * (‖v - h u‖ + ε) + ‖fderiv ℝ g (x, h x, 0)‖ * ε := by
        refine add_le_add (h1.trans ?_) ?_
        · gcongr
          exact (norm_add_le _ _).trans_eq (by rw [hn₁, hn₂])
        · exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hn₁])

/-- Near the reduced solution, the fast field is the fast Jacobian applied to the displacement
from the critical graph, up to a small multiple of the displacement and a multiple of `ε`. -/
private theorem exists_norm_fast_sub_le
    (hg : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 g (x₀ t, h (x₀ t), 0)) (hU : IsOpen U)
    (hroot : ∀ x ∈ U, g (x, h x, 0) = 0)
    (hh : ∀ t ∈ Icc a b, ∃ L : ℝ≥0, ∃ W ∈ 𝓝 (x₀ t), LipschitzOnWith L h W)
    (hx₀ : ContinuousOn x₀ (Icc a b)) (hhc : ContinuousOn (fun t ↦ h (x₀ t)) (Icc a b))
    (hx₀U : ∀ t ∈ Icc a b, x₀ t ∈ U) :
    ∃ G ≥ (0 : ℝ), ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ t ∈ Icc a b,
      ∀ p ∈ closedBall (x₀ t, h (x₀ t)) R, p.1 ∈ U ∧ ∀ ε ∈ Icc 0 R,
        ‖g (p.1, p.2, ε) - fastJacobian g h (x₀ t) (p.2 - h p.1)‖ ≤
          η * ‖p.2 - h p.1‖ + G * ε := by
  have hK := isCompact_Icc.image_of_continuousOn hx₀
  have hQ : IsCompact ((fun t ↦ (x₀ t, h (x₀ t), (0 : ℝ))) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn (hx₀.prodMk (hhc.prodMk continuousOn_const))
  have hg' : ContinuousOn (fderiv ℝ g) ((fun t ↦ (x₀ t, h (x₀ t), (0 : ℝ))) '' Icc a b) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ((hg t ht).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨G, hG⟩ := hQ.exists_bound_of_continuousOn hg'
  obtain ⟨L, δh, hδh, hL⟩ := hK.exists_lipschitzOnWith_cthickening
    (by rintro _ ⟨t, ht, rfl⟩; exact hh t ht)
  obtain ⟨δU, hδU, hsubU⟩ := hK.exists_cthickening_subset_open hU (image_subset_iff.mpr hx₀U)
  refine ⟨1 + |G|, by positivity, fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ, happ⟩ := hQ.exists_approximatesLinearOn_ball
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact (hg t ht).hasStrictFDerivAt ((hg t ht).differentiableAt one_ne_zero).hasFDerivAt
        one_ne_zero)
    (c := min 1 η.toNNReal) (lt_min one_pos (Real.toNNReal_pos.mpr hη))
  refine ⟨min (min δU δh) (δ / (2 * (1 + L))), by positivity, fun t ht p hp ↦ ?_⟩
  have hmem := mem_image_of_mem x₀ ht
  have hmem' := mem_image_of_mem (fun t ↦ (x₀ t, h (x₀ t), (0 : ℝ))) ht
  have hp₀ := closedBall_subset_closedBall (min_le_right _ _) hp
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, le_min_iff, le_min_iff] at hp
  have hU' : p.1 ∈ U := hsubU (closedBall_subset_cthickening hmem _ hp.1.1.1)
  have hL1 : 0 < 1 + (L : ℝ) := by positivity
  have hδ' : δ / (2 * (1 + L)) < δ := (div_lt_self hδ (by linarith [L.coe_nonneg]))
  have hlip : dist (h p.1) (h (x₀ t)) < δ := by
    refine (hL.dist_le_mul _ (closedBall_subset_cthickening hmem _ hp.1.1.2) _
      (self_subset_cthickening _ hmem)).trans_lt ?_
    calc (L : ℝ) * dist p.1 (x₀ t) ≤ (1 + L) * (δ / (2 * (1 + L))) := by
          gcongr
          · linarith
          · exact hp.1.2
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  refine ⟨hU', fun ε hε ↦ ?_⟩
  refine (norm_fast_sub_le_of_approximatesLinearOn ((hg t ht).differentiableAt one_ne_zero)
    (happ _ hmem') hε.1 ?_ ?_ (hroot _ hU')).trans ?_
  · exact closedBall_subset_ball hδ'
      (prodMk_mem_closedBall_zero hp₀ ⟨hε.1, hε.2.trans (min_le_right _ _)⟩)
  · rw [mem_ball, Prod.dist_eq, Prod.dist_eq, dist_self]
    exact max_lt (hp.1.2.trans_lt hδ') (max_lt hlip hδ)
  · have hc1 : ((min 1 η.toNNReal : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_left _ _
    have hcη : ((min 1 η.toNNReal : ℝ≥0) : ℝ) ≤ η :=
      (NNReal.coe_le_coe.mpr (min_le_right _ _)).trans_eq (Real.coe_toNNReal η hη.le)
    have hG' := (hG _ hmem').trans (le_abs_self G)
    have := mul_le_mul_of_nonneg_right hcη (norm_nonneg (p.2 - h p.1))
    have := mul_le_mul_of_nonneg_right hc1 hε.1
    have := mul_le_mul_of_nonneg_right hG' hε.1
    linarith

/-- Near the reduced solution, the graph moves at bounded speed along the slow field, and the
distance to the graph in the fast variable is at most a multiple of the distance to the reduced
solution. -/
private theorem exists_norm_fderiv_graph_le (hf : LocallyLipschitz f)
    (hh : ∀ t ∈ Icc a b, ∃ L : ℝ≥0, ∃ W ∈ 𝓝 (x₀ t), LipschitzOnWith L h W)
    (hx₀ : ContinuousOn x₀ (Icc a b)) (hhc : ContinuousOn (fun t ↦ h (x₀ t)) (Icc a b)) :
    ∃ N ≥ (0 : ℝ), ∃ R > (0 : ℝ), ∀ t ∈ Icc a b, ∀ p ∈ closedBall (x₀ t, h (x₀ t)) R,
      ‖p.2 - h p.1‖ ≤ N * dist p (x₀ t, h (x₀ t)) ∧
      ∀ ε ∈ Icc 0 R, ‖fderiv ℝ h p.1 (f (p.1, p.2, ε))‖ ≤ N := by
  have hK := isCompact_Icc.image_of_continuousOn hx₀
  have hQ : IsCompact ((fun t ↦ (x₀ t, h (x₀ t), (0 : ℝ))) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn (hx₀.prodMk (hhc.prodMk continuousOn_const))
  obtain ⟨L, δh, hδh, hL⟩ := hK.exists_lipschitzOnWith_cthickening
    (by rintro _ ⟨t, ht, rfl⟩; exact hh t ht)
  obtain ⟨Lf, δf, hδf, hLf⟩ := hQ.exists_lipschitzOnWith_cthickening (fun q _ ↦ hf q)
  obtain ⟨M₀, hM₀⟩ := hQ.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨M, hMdef⟩ : ∃ M, M = |M₀| + Lf * δf := ⟨_, rfl⟩
  have hM : 0 ≤ M := by rw [hMdef]; positivity
  refine ⟨1 + L + L * M, by positivity, min (δh / 2) δf, by positivity, fun t ht p hp ↦ ?_⟩
  have hmem := mem_image_of_mem x₀ ht
  have hp' := hp
  rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hp
  have hball : p.1 ∈ ball (x₀ t) δh :=
    mem_ball.mpr ((hp.1.trans (min_le_left _ _)).trans_lt (half_lt_self hδh))
  have hsub := closedBall_subset_cthickening hmem δh
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · have h1 := hL.dist_le_mul _ (hsub (ball_subset_closedBall hball)) _
      (self_subset_cthickening _ hmem)
    have h2 : dist p.1 (x₀ t) ≤ dist p (x₀ t, h (x₀ t)) := le_max_left _ _
    have h3 : dist p.2 (h (x₀ t)) ≤ dist p (x₀ t, h (x₀ t)) := le_max_right _ _
    rw [← dist_eq_norm]
    calc dist p.2 (h p.1) ≤ dist p.2 (h (x₀ t)) + dist (h p.1) (h (x₀ t)) :=
          dist_triangle_right _ _ _
      _ ≤ dist p (x₀ t, h (x₀ t)) + L * dist p (x₀ t, h (x₀ t)) :=
          add_le_add h3 (h1.trans (by gcongr))
      _ ≤ _ := by
          have := mul_nonneg (mul_nonneg L.coe_nonneg hM) (dist_nonneg (x := p)
            (y := (x₀ t, h (x₀ t))))
          linarith
  · have h1 : ‖fderiv ℝ h p.1‖ ≤ L := norm_fderiv_le_of_lipschitzOn ℝ
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hball) (ball_subset_closedBall.trans hsub)) hL
    have hmem' := mem_image_of_mem (fun t ↦ (x₀ t, h (x₀ t), (0 : ℝ))) ht
    have hball' := closedBall_subset_closedBall (min_le_right _ _)
      (prodMk_mem_closedBall_zero hp' hε)
    have h2 : ‖f (p.1, p.2, ε)‖ ≤ M := by
      have hlip := hLf.dist_le_mul _ (closedBall_subset_cthickening hmem' _ hball') _
        (self_subset_cthickening _ hmem')
      rw [dist_eq_norm] at hlip
      rw [hMdef]
      exact (norm_le_insert' _ _).trans (add_le_add ((hM₀ _ hmem').trans (le_abs_self _))
        (hlip.trans (mul_le_mul_of_nonneg_left hball' Lf.coe_nonneg)))
    calc _ ≤ L * M := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ ≤ _ := by linarith [L.coe_nonneg]

/-- A continuous curve of exponentially stable operators on a compact interval is uniformly close
to Lipschitz curves of operators which are exponentially stable with common constants. -/
private theorem exists_norm_exp_smul_le_and_lipschitz [CompleteSpace F] {B : ℝ → F →L[ℝ] F}
    (hB : ContinuousOn B (Icc a b))
    (hstab : ∀ t ∈ Icc a b, Tendsto (fun σ : ℝ ↦ NormedSpace.exp (σ • B t)) atTop (𝓝 0)) :
    ∃ C > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ η > (0 : ℝ), ∃ A : ℝ → F →L[ℝ] F, ∃ q : ℝ≥0,
      LipschitzOnWith q A (Icc a b) ∧ (∀ t ∈ Icc a b, ‖A t - B t‖ ≤ η) ∧
      ∀ t ∈ Icc a b, ∀ σ, 0 ≤ σ → ‖NormedSpace.exp (σ • A t)‖ ≤ C * Real.exp (-2 * μ * σ) := by
  obtain ⟨C, γ, hC, hγ, hdecay⟩ := isCompact_Icc.exists_norm_exp_smul_le hB hstab
  refine ⟨C, hC, γ / 4, by positivity, fun η hη ↦ ?_⟩
  obtain ⟨A, q, hq, hAB⟩ := hB.exists_lipschitzOnWith_norm_sub_le_Icc
    (lt_min hη (by positivity : 0 < γ / (2 * C)))
  refine ⟨A, q, hq, fun t ht ↦ (hAB t ht).trans (min_le_left _ _), fun t ht σ hσ ↦ ?_⟩
  have h := norm_exp_add_le (D := A t - B t) (fun σ hσ ↦ hdecay t ht σ hσ) hσ
  rw [add_sub_cancel] at h
  have hD : C * ‖A t - B t‖ ≤ γ / 2 :=
    calc C * ‖A t - B t‖ ≤ C * (γ / (2 * C)) := by
          gcongr; exact (hAB t ht).trans (min_le_right _ _)
      _ = γ / 2 := by field_simp
  refine h.trans ?_
  gcongr
  linarith

/-- The remainder of the fast equation after replacing the fast Jacobian by a nearby operator. -/
private theorem norm_sub_sub_smul_le {A B : F →L[ℝ] F} {y w d : F} {κ m G N ε : ℝ}
    (hy : ‖y - B w‖ ≤ κ * ‖w‖ + G * ε) (hAB : ‖A - B‖ ≤ κ) (hw : ‖w‖ ≤ m) (hd : ‖d‖ ≤ N)
    (hε : 0 ≤ ε) : ‖y - A w - ε • d‖ ≤ κ * (2 * m) + (G + N) * ε := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans hAB
  have h1 : ‖(A - B) w‖ ≤ κ * m := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have h2 : ‖ε • d‖ ≤ ε * N := by rw [norm_smul, Real.norm_of_nonneg hε]; gcongr
  have h3 : κ * ‖w‖ ≤ κ * m := by gcongr
  calc ‖y - A w - ε • d‖ = ‖(y - B w) - (A - B) w - ε • d‖ := by
        rw [sub_apply]; congr 1; abel
    _ ≤ ‖y - B w‖ + ‖(A - B) w‖ + ‖ε • d‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ κ * (2 * m) + (G + N) * ε := by linarith

/-- As long as a slow–fast solution stays within `r` of the reduced solution, its distance to the
critical graph is controlled by the initial distance, a small multiple of `r`, and `ε`. -/
private theorem exists_norm_sub_graph_le [CompleteSpace F] (hf : LocallyLipschitz f)
    (hg : Continuous g) (hU : IsOpen U)
    (hgU : ∀ x ∈ U, ContDiffAt ℝ 1 g (x, h x, 0)) (hh : ContDiffOn ℝ 1 h U)
    (hroot : ∀ x ∈ U, g (x, h x, 0) = 0)
    (hstab : ∀ x ∈ U, Tendsto (fun σ : ℝ ↦ NormedSpace.exp (σ • fastJacobian g h x)) atTop (𝓝 0))
    (hx₀ : ContinuousOn x₀ (Icc a b)) (hx₀U : ∀ t ∈ Icc a b, x₀ t ∈ U) :
    ∃ Λ > (0 : ℝ), ∀ κ > (0 : ℝ), ∃ R > (0 : ℝ), ∀ r ∈ Icc 0 R, ∀ ε ∈ Ioc 0 R,
      ∀ s ∈ Icc a b, ∀ c ∈ Icc s b, ∀ γ : ℝ → E × F,
        IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc s c) →
        (∀ t ∈ Icc s c, γ t ∈ closedBall (x₀ t, h (x₀ t)) r) →
          ∀ t ∈ Icc s c, ‖(γ t).2 - h (γ t).1‖ ≤
            Λ * (dist (γ s) (x₀ s, h (x₀ s)) + κ * r + ε) := by
  have hhL (t : ℝ) (ht : t ∈ Icc a b) : ∃ L : ℝ≥0, ∃ W ∈ 𝓝 (x₀ t), LipschitzOnWith L h W :=
    (hh.contDiffAt (hU.mem_nhds (hx₀U t ht))).exists_lipschitzOnWith
  have hhc : ContinuousOn (fun t ↦ h (x₀ t)) (Icc a b) := hh.continuousOn.comp hx₀ hx₀U
  obtain ⟨C, hC, μ, hμ, hcoef⟩ := exists_norm_exp_smul_le_and_lipschitz
    (B := fun t ↦ fastJacobian g h (x₀ t))
    ((continuousOn_fastJacobian hgU hh.continuousOn).comp hx₀ hx₀U)
    (fun t ht ↦ hstab _ (hx₀U t ht))
  obtain ⟨N, hN, R₁, hR₁, hgraph⟩ := exists_norm_fderiv_graph_le hf hhL hx₀ hhc
  obtain ⟨G, hG, hfast⟩ :=
    exists_norm_fast_sub_le (fun t ht ↦ hgU _ (hx₀U t ht)) hU hroot hhL hx₀ hhc hx₀U
  refine ⟨2 * C * N + 2 * C / μ * (2 * N + (G + N)) + 1, by positivity, fun κ hκ ↦ ?_⟩
  obtain ⟨A, q, hq, hAB, hA⟩ := hcoef κ hκ
  obtain ⟨R₂, hR₂, hfast⟩ := hfast κ hκ
  refine ⟨min (min R₁ R₂) (μ ^ 2 / (2 * (C * q + 1))), by positivity,
    fun r hr ε hε s hs c hc γ hγ hball t ht ↦ ?_⟩
  simp only [mem_Icc, mem_Ioc, le_min_iff] at hr hε
  have hsub : Icc s c ⊆ Icc a b := Icc_subset_Icc hs.1 hc.2
  have hgr (t : ℝ) (ht : t ∈ Icc s c) :=
    hgraph t (hsub ht) (γ t) (closedBall_subset_closedBall hr.2.1.1 (hball t ht))
  have hfa (t : ℝ) (ht : t ∈ Icc s c) :=
    hfast t (hsub ht) (γ t) (closedBall_subset_closedBall hr.2.1.2 (hball t ht))
  have hsmall : ε * C * q ≤ μ ^ 2 / 2 :=
    calc ε * C * q ≤ μ ^ 2 / (2 * (C * q + 1)) * (C * q + 1) := by
          rw [mul_assoc]
          exact mul_le_mul hε.2.2 (by linarith) (by positivity) (by positivity)
      _ = μ ^ 2 / 2 := by field_simp
  have hw := norm_sub_graph_le (ρ := κ * (2 * (N * r)) + (G + N) * ε) hf.continuous hg hU hh hε.1
    hμ hC.le (fun t ht ↦ hA t (hsub ht)) (hq.mono hsub) hsmall hγ
    (fun t ht ↦ (hfa t ht).1) (fun t ht ↦ norm_sub_sub_smul_le
      ((hfa t ht).2 ε ⟨hε.1.le, hε.2.1.2⟩) (hAB t (hsub ht))
      ((hgr t ht).1.trans (mul_le_mul_of_nonneg_left (hball t ht) hN))
      ((hgr t ht).2 ε ⟨hε.1.le, hε.2.1.1⟩) hε.1.le) t ht
  have hs' := (hgr s (left_mem_Icc.mpr hc.1)).1
  set d := dist (γ s) (x₀ s, h (x₀ s))
  have hd : 0 ≤ d := dist_nonneg
  have hr0 : 0 ≤ κ * r := mul_nonneg hκ.le hr.1
  calc _ ≤ 2 * C * (N * d) + 2 * C / μ * (κ * (2 * (N * r)) + (G + N) * ε) :=
        hw.trans (add_le_add (by gcongr) (by rw [mul_div_right_comm]))
    _ = 2 * C * N * d + 2 * C / μ * (2 * N) * (κ * r) + 2 * C / μ * (G + N) * ε := by ring
    _ ≤ (2 * C * N + 2 * C / μ * (2 * N + (G + N)) + 1) * d +
          (2 * C * N + 2 * C / μ * (2 * N + (G + N)) + 1) * (κ * r) +
          (2 * C * N + 2 * C / μ * (2 * N + (G + N)) + 1) * ε := by
        have h1 : 0 ≤ 2 * C * N := by positivity
        have h2 : 0 ≤ 2 * C / μ * (2 * N) := by positivity
        have h3 : 0 ≤ 2 * C / μ * (G + N) := by positivity
        refine add_le_add (add_le_add ?_ ?_) ?_ <;>
          exact mul_le_mul_of_nonneg_right (by linarith) (by first | exact hε.1.le | assumption)
    _ = _ := by ring

omit [NormedSpace ℝ E] in
/-- Near a continuous curve, the slow–fast field is Lipschitz on a tube whose radius does not
depend on `ε`; only the Lipschitz constant does. -/
private theorem exists_lipschitzOnWith_slowFastField_tube (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) {p : ℝ → E × F}
    (hp : ContinuousOn p (Icc a b)) :
    ∃ δ > (0 : ℝ), ∀ ε ∈ Icc 0 δ, ∃ K : ℝ≥0, ∃ S : Set (E × F),
      LipschitzOnWith K (slowFastField f g ε) S ∧ ∀ t ∈ Icc a b, closedBall (p t) δ ⊆ S := by
  have hQ : IsCompact ((fun t ↦ ((p t).1, (p t).2, (0 : ℝ))) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn (hp.fst.prodMk (hp.snd.prodMk continuousOn_const))
  obtain ⟨L₁, δ₁, hδ₁, hL₁⟩ := hQ.exists_lipschitzOnWith_cthickening (fun q _ ↦ hf q)
  obtain ⟨L₂, δ₂, hδ₂, hL₂⟩ := hQ.exists_lipschitzOnWith_cthickening (fun q _ ↦ hg q)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε ↦ ?_⟩
  let i (q : E × F) : E × F × ℝ := (q.1, q.2, ε)
  have hi : LipschitzWith 1 i := by
    simpa [i] using LipschitzWith.prod_fst.prodMk (LipschitzWith.prod_snd.prodMk
      (LipschitzWith.const ε))
  have hS {δ : ℝ} (hδ : min δ₁ δ₂ ≤ δ) {t : ℝ} (ht : t ∈ Icc a b) {q : E × F}
      (hq : q ∈ closedBall (p t) (min δ₁ δ₂)) :
      i q ∈ cthickening δ ((fun t ↦ ((p t).1, (p t).2, (0 : ℝ))) '' Icc a b) :=
    closedBall_subset_cthickening (mem_image_of_mem (fun t ↦ ((p t).1, (p t).2, (0 : ℝ))) ht) _
      (closedBall_subset_closedBall hδ (prodMk_mem_closedBall_zero hq hε))
  have hK := ((hL₁.comp hi.lipschitzOnWith (mapsTo_preimage i _)).mono inter_subset_left).prodMk
    ((lipschitzWith_smul ε⁻¹).comp_lipschitzOnWith
      ((hL₂.comp hi.lipschitzOnWith (mapsTo_preimage i _)).mono inter_subset_right))
  rw [funext (slowFastField_def f g ε)]
  exact ⟨_, _, hK, fun t ht q hq ↦ ⟨hS (min_le_left _ _) ht hq, hS (min_le_right _ _) ht hq⟩⟩

/-- The a priori estimate in the tube of radius `R` around the reduced solution: a slow–fast
solution which starts close enough to its axis and stays in the closed tube is in the open tube at
the final time. -/
private theorem exists_mem_ball_of_forall_mem_closedBall [CompleteSpace F]
    (hf : LocallyLipschitz f) (hg : Continuous g) (hU : IsOpen U)
    (hgU : ∀ x ∈ U, ContDiffAt ℝ 1 g (x, h x, 0)) (hh : ContDiffOn ℝ 1 h U)
    (hroot : ∀ x ∈ U, g (x, h x, 0) = 0)
    (hstab : ∀ x ∈ U, Tendsto (fun σ : ℝ ↦ NormedSpace.exp (σ • fastJacobian g h x)) atTop (𝓝 0))
    (hx₀ : IsIntegralCurveOn x₀ (fun _ x ↦ f (x, h x, 0)) (Icc a b))
    (hx₀U : ∀ t ∈ Icc a b, x₀ t ∈ U) :
    ∃ R₀ > (0 : ℝ), ∀ R ∈ Ioc 0 R₀, ∃ r ∈ Ioc 0 R, ∀ ε ∈ Ioo 0 r, ∀ s ∈ Icc a b, ∀ c ∈ Icc s b,
      ∀ γ : ℝ → E × F, IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc s c) →
        dist (γ s) (x₀ s, h (x₀ s)) ≤ r →
        (∀ t ∈ Icc s c, γ t ∈ closedBall (x₀ t, h (x₀ t)) R) →
        γ c ∈ ball (x₀ c, h (x₀ c)) R := by
  obtain ⟨Λ₁, hΛ₁, R₁, hR₁, hslow⟩ := exists_dist_le_of_norm_sub_graph_le (g := g) hf
    (fun t ht ↦ (hh.contDiffAt (hU.mem_nhds (hx₀U t ht))).exists_lipschitzOnWith) hx₀
  obtain ⟨Λ₂, hΛ₂, hfast⟩ :=
    exists_norm_sub_graph_le hf hg hU hgU hh hroot hstab hx₀.continuousOn hx₀U
  obtain ⟨R₂, hR₂, hfast⟩ := hfast (1 / (4 * (Λ₁ * Λ₂))) (by positivity)
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, fun R ⟨hR, hRR⟩ ↦ ?_⟩
  obtain ⟨hRR₁, hRR₂⟩ := le_min_iff.mp hRR
  refine ⟨min R (R / (4 * (Λ₁ * (1 + Λ₂)))), ⟨by positivity, min_le_left _ _⟩,
    fun ε hε s hs c hc γ hγ hz hball ↦ ?_⟩
  have hεR : ε ≤ R := hε.2.le.trans (min_le_left _ _)
  have hw := hfast R ⟨hR.le, hRR₂⟩ ε ⟨hε.1, hεR.trans hRR₂⟩ s hs c hc γ hγ hball
  have hzr := hz.trans (min_le_right _ _)
  have hεr := hε.2.le.trans (min_le_right _ _)
  calc _ ≤ _ := hslow ε ⟨hε.1.le, hεR.trans hRR₁⟩ s hs c hc γ hγ
        (fun t ht ↦ closedBall_subset_closedBall hRR₁ (hball t ht)) _ hw c (right_mem_Icc.mpr hc.1)
    _ ≤ Λ₁ * (R / (4 * (Λ₁ * (1 + Λ₂))) + Λ₂ * (R / (4 * (Λ₁ * (1 + Λ₂))) +
          1 / (4 * (Λ₁ * Λ₂)) * R + R / (4 * (Λ₁ * (1 + Λ₂)))) +
          R / (4 * (Λ₁ * (1 + Λ₂)))) := by gcongr
    _ = 3 / 4 * R := by field_simp; ring
    _ < R := by linarith

/-- **Slow–fast solutions follow the reduced solution.** Let `f` and `g` be locally Lipschitz, and
let `y = h x` be a critical manifold over an open set `U`, with `h` continuous on `U`, along which
`g` is `C¹` and whose fast Jacobians are exponentially stable. Let `x₀` solve the reduced equation
`x₀' = f (x₀, h x₀, 0)` on `[a, b]` inside `U`. For every `ρ > 0` there is `r > 0` such that the
following holds for all sufficiently small `ε > 0`. From every time `s ∈ [a, b]` and every initial
value within `r` of `(x₀ s, h (x₀ s))` there is a solution of `x' = f`, `ε y' = g` on `[s, b]`,
which stays within `ρ` of `(x₀ t, h (x₀ t))`. The radius `r` and the range of `ε` do not depend on
`s`. -/
theorem exists_forall_mem_closedBall_exists_isIntegralCurveOn_slowFastField_dist_le
    [CompleteSpace E] [CompleteSpace F] (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hU : IsOpen U) (hgU : ∀ x ∈ U, ContDiffAt ℝ 1 g (x, h x, 0)) (hh : ContinuousOn h U)
    (hroot : ∀ x ∈ U, g (x, h x, 0) = 0)
    (hstab : ∀ x ∈ U, Tendsto (fun σ : ℝ ↦ NormedSpace.exp (σ • fastJacobian g h x)) atTop (𝓝 0))
    (hx₀ : IsIntegralCurveOn x₀ (fun _ x ↦ f (x, h x, 0)) (Icc a b))
    (hx₀U : ∀ t ∈ Icc a b, x₀ t ∈ U) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc a b,
      ∀ z ∈ closedBall (x₀ s, h (x₀ s)) r, ∃ γ : ℝ → E × F, γ s = z ∧
        IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc s b) ∧
        ∀ t ∈ Icc s b, dist (γ t) (x₀ t, h (x₀ t)) ≤ ρ := by
  have hh1 := contDiffOn_of_tendsto_exp_smul_fastJacobian hgU hh hroot hstab
  have hx₀c : ContinuousOn x₀ (Icc a b) := hx₀.continuousOn
  have hp : ContinuousOn (fun t ↦ (x₀ t, h (x₀ t))) (Icc a b) :=
    hx₀c.prodMk (hh.comp hx₀c hx₀U)
  obtain ⟨R₀, hR₀, htube⟩ :=
    exists_mem_ball_of_forall_mem_closedBall hf hg.continuous hU hgU hh1 hroot hstab hx₀ hx₀U
  obtain ⟨δ, hδ, hlip⟩ := exists_lipschitzOnWith_slowFastField_tube hf hg hp
  have hRδ : min (min R₀ δ) ρ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨r, ⟨hr, hrR⟩, htube⟩ := htube (min (min R₀ δ) ρ)
    ⟨by positivity, (min_le_left _ _).trans (min_le_left _ _)⟩
  refine ⟨r, hr, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε s hs z hz
  obtain ⟨K, S, hK, hS⟩ := hlip ε ⟨hε.1.le, hε.2.le.trans (hrR.trans hRδ)⟩
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  obtain ⟨γ, hγs, hγ, hγR⟩ := exists_isIntegralCurveOn_mem_ball_of_forall_mem_closedBall hs.2
    (hp.mono hsub) hK (fun t ht ↦ (closedBall_subset_closedBall hRδ).trans (hS t (hsub ht)))
    (closedBall_subset_closedBall hrR hz)
    (fun c hc γ hγs hγ ↦ htube ε hε s hs c hc γ hγ (hγs ▸ hz))
  exact ⟨γ, hγs, hγ, fun t ht ↦ (hγR t ht).le.trans (min_le_right _ _)⟩

end TauCeti
