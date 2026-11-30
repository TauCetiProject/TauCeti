/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.PDE.DirichletProblem.ContinuousDependence
import TauCeti.Analysis.PDE.EnergyForm.Poincare
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.Topology.MetricSpace.Holder

/-!
# Approximating Dirichlet problems

Let `U` be an open set inside a ball of `ℝ^{n+1}` and let `u ∈ H¹(U)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div F` against `H¹₀(U)`, with `a` measurable and uniformly elliptic. If the
coefficients `aₖ` are uniformly elliptic with the constants of `a` and converge to `a` almost
everywhere, and `Fₖ → F` in `L²(U)`, then the Dirichlet problems `-∂ᵢ(aₖⁱʲ ∂ⱼuₖ) = -div Fₖ` in `U`,
`uₖ - u ∈ H¹₀(U)`, have solutions with `uₖ → u` in `H¹(U)`
(`TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_tendsto`): by continuous
dependence on the coefficients and on the data.

Data for such problems come from mollification: a field `G ∈ Lᵖ`, `2 ≤ p < ∞`, on a ball, or on an
open subset `D` of a ball, cut off outside it and mollified, gives fields `Gₖ` that are Hölder on
the ball, have `Lᵖ` norms at most that of `G` and converge to `G` in `L²`
(`TauCeti.PDE.exists_holderOnWith_eLpNorm_le_tendsto_eLpNorm_sub` and
`TauCeti.PDE.exists_holderOnWith_eLpNorm_le_tendsto_toLp`).

These approximations reduce the `W^{1,p}` regularity theorems for divergence-form equations, in
the interior and up to a flat boundary portion, to problems with smooth coefficients and data.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal Convolution Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
  instSeminormedAddCommGroupW1p instNormedSpaceW1p

variable {lam Lam : ℝ} {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- The energy integrand of a uniformly elliptic field, with no lower-order terms, is essentially
bounded on every set. -/
private theorem memLp_energyIntegrand_of_uniformlyEllipticOn (ha : AEStronglyMeasurable a volume)
    (hell : UniformlyEllipticOn univ a lam Lam) (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    MemLp (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤ (volume.restrict U) :=
  (memLp_energyIntegrand_of_bounds (mu := volume) (Omega := ⊤) (b := 0) (c := 0)
    hell.upper_nonneg ha.restrict aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x _ η ξ => hell.upper_bound (mem_univ x) η ξ)
    (fun _ _ => (by simp : ‖(0 : EuclideanSpace ℝ (Fin (n + 1)))‖ ≤ 0))
    (fun _ _ => (by simp : ‖(0 : ℝ)‖ ≤ 0))).mono_measure
      (Measure.restrict_mono (subset_univ _) le_rfl)

/-- On an open set inside a ball, the energy forms of all uniformly elliptic fields with the
constants `λ, Λ` are coercive on `H¹₀` with one constant. -/
private theorem exists_pos_forall_mul_norm_sq_le_energyFormH1 (hlam : 0 < lam)
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {z : EuclideanSpace ℝ (Fin (n + 1))} {ρ : ℝ}
    (hU : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z ρ) :
    ∃ C, 0 < C ∧ ∀ {b : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      UniformlyEllipticOn univ b lam Lam → AEStronglyMeasurable b volume →
      ∀ w : W1p0 volume U 2,
        C * ‖w‖ ^ 2 ≤ energyFormH1 b 0 0 (w : W1p volume U 2) (w : W1p volume U 2) := by
  refine ⟨(lam ^ 2 - 0 ^ 2 * (2 * ρ) ^ 2) / (2 * lam * ((2 * ρ) ^ 2 + 1)),
    div_pos (by rw [zero_pow two_ne_zero, zero_mul, sub_zero]; positivity) (by positivity),
    fun {b} hell hb w => ?_⟩
  rw [← Submodule.norm_coe w]
  exact (hell.mono_set (subset_univ _)).mul_norm_sq_le_energyFormH1_self_of_subset_ball
    (beta := 0) (gamma := 0) hb.restrict aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => le_rfl) hU
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 w.property)

/-- The Dirichlet problem `-∂ᵢ(bⁱʲ ∂ⱼw) = ℓ` in `U`, `w - g ∈ H¹₀(U)`, for a uniformly elliptic
field `b` on an open set `U` inside a ball, has exactly one weak solution. -/
private theorem existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {z : EuclideanSpace ℝ (Fin (n + 1))} {ρ : ℝ}
    (hU : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z ρ)
    {b : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hb : AEStronglyMeasurable b volume) (hell : UniformlyEllipticOn univ b lam Lam)
    (ℓ : StrongDual ℝ (W1p0 volume U 2)) (g : W1p volume U 2) :
    ∃! w : W1p volume U 2, w - g ∈ w1p0Submodule volume U 2 ∧
      ∀ v : W1p0 volume U 2, energyFormH1 b 0 0 w (v : W1p volume U 2) = ℓ v :=
  UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
    (hell.mono_set (subset_univ _)) hb.restrict aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _ _ => (by simp : ‖(0 : EuclideanSpace ℝ (Fin (n + 1)))‖ ≤ 0))
    (fun _ _ => (by simp : ‖(0 : ℝ)‖ ≤ 0)) (fun _ _ => le_rfl) hU (by simpa using hell.pos) ℓ g

/-- Two solutions of `-∂ᵢ(bⁱʲ ∂ⱼw) = -div F` with the same coefficients and the same boundary
values, for data `F` and `F'`, differ in `H¹` by at most `‖F - F'‖_{L²} / C`, where `C` is a
coercivity constant of the energy form on `H¹₀`. -/
private theorem norm_sub_le_of_forall_energyFormH1_eq_inner
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {b : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hb : AEStronglyMeasurable b volume) (hell : UniformlyEllipticOn univ b lam Lam) {C : ℝ}
    (hC : 0 < C) (hlower : ∀ w : W1p0 volume U 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 b 0 0 (w : W1p volume U 2) (w : W1p volume U 2))
    {F F' : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {w w' : W1p volume U 2} (hsub : w - w' ∈ w1p0Submodule volume U 2)
    (hw : ∀ v : W1p0 volume U 2, energyFormH1 b 0 0 w (v : W1p volume U 2) =
      ⟪F, W1p.gradient (v : W1p volume U 2)⟫_ℝ)
    (hw' : ∀ v : W1p0 volume U 2, energyFormH1 b 0 0 w' (v : W1p volume U 2) =
      ⟪F', W1p.gradient (v : W1p volume U 2)⟫_ℝ) :
    ‖w - w'‖ ≤ ‖F - F'‖ / C := by
  have hℓ (F : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))) (v : W1p0 volume U 2) :
      (-divergenceForcing F) v = ⟪F, W1p.gradient (v : W1p volume U 2)⟫_ℝ := by
    simp
  have hnorm : ‖-divergenceForcing F - -divergenceForcing F'‖ ≤ ‖F - F'‖ := by
    have : -divergenceForcing F - -divergenceForcing F' = divergenceForcing (F' - F) := by
      ext v
      simp [inner_sub_left]
    rw [this]
    exact (norm_divergenceForcing_le _).trans_eq (norm_sub_rev _ _)
  have h := norm_sub_le_of_sub_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq
    (memLp_energyIntegrand_of_uniformlyEllipticOn hb hell _) hC hlower (h := 0) le_rfl
    (fun v => by simp) le_rfl
    (fun v => le_of_eq (by rw [zero_mul, abs_eq_zero, sub_eq_zero])) (by rwa [sub_zero])
    (fun v => (hw v).trans (hℓ F v).symm) (fun v => (hw' v).trans (hℓ F' v).symm)
  rw [norm_zero, zero_add, add_zero, add_zero] at h
  exact h.trans (div_le_div_of_nonneg_right hnorm hC.le)

/-- **Approximation of a weak solution.** On an open set inside a ball, let `u` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div F` against `H¹₀`, and let `uₖ` solve the equations with coefficients `aₖ`
and data `Fₖ`, with the boundary values of `u`. If the `aₖ` are uniformly elliptic with the
constants of `a` and converge to `a` almost everywhere, and `Fₖ → F` in `L²`, then `uₖ → u` in
`H¹`. The solutions `wₖ` with coefficients `aₖ` and datum `F` converge to `u` by continuous
dependence on the coefficients, and `uₖ - wₖ` is controlled by `Fₖ - F`. -/
private theorem tendsto_of_forall_energyFormH1_eq_inner
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {z : EuclideanSpace ℝ (Fin (n + 1))} {ρ : ℝ}
    (hU : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z ρ)
    (hell : UniformlyEllipticOn univ a lam Lam) (ha : AEStronglyMeasurable a volume)
    {ak : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hellk : ∀ k, UniformlyEllipticOn univ (ak k) lam Lam)
    (hak : ∀ k, AEStronglyMeasurable (ak k) volume)
    (hlim : ∀ᵐ x, Tendsto (fun k => ak k x) atTop (𝓝 (a x)))
    {F : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {Fk : ℕ → Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hF : Tendsto Fk atTop (𝓝 F)) {u : W1p volume U 2}
    (hu : ∀ v : W1p0 volume U 2, energyFormH1 a 0 0 u (v : W1p volume U 2) =
      ⟪F, W1p.gradient (v : W1p volume U 2)⟫_ℝ)
    {uk : ℕ → W1p volume U 2} (hsub : ∀ k, uk k - u ∈ w1p0Submodule volume U 2)
    (huk : ∀ k, ∀ v : W1p0 volume U 2, energyFormH1 (ak k) 0 0 (uk k) (v : W1p volume U 2) =
      ⟪Fk k, W1p.gradient (v : W1p volume U 2)⟫_ℝ) :
    Tendsto uk atTop (𝓝 u) := by
  obtain ⟨C, hC, hlower⟩ := exists_pos_forall_mul_norm_sq_le_energyFormH1 (Lam := Lam) hell.pos hU
  -- The solutions `wₖ` with coefficients `aₖ`, the datum `F` and the boundary values of `u`.
  choose w hw _ using fun k =>
    existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball hU (hak k) (hellk k)
      (-divergenceForcing F) u
  have hw_lim : Tendsto w atTop (𝓝 u) :=
    tendsto_of_forall_energyFormH1_eq_of_tendsto_ae
      (memLp_energyIntegrand_of_uniformlyEllipticOn ha hell _)
      (fun k => memLp_energyIntegrand_of_uniformlyEllipticOn (hak k) (hellk k) _) hC
      (fun k => hlower (hellk k) (hak k)) (fun k => (hak k).restrict)
      (fun k => ae_of_all _ fun x η ξ => abs_dotProduct_sub_mulVec_le
        (hell.upper_bound (mem_univ x)) ((hellk k).upper_bound (mem_univ x)) η ξ)
      (ae_restrict_of_ae hlim) (fun v => (hu v).trans (by simp)) (fun k => (hw k).2)
      (fun k => (hw k).1)
  -- `uₖ - wₖ` is controlled by the data: `‖uₖ - wₖ‖ ≤ ‖Fₖ - F‖ / C`.
  have hdiff (k : ℕ) : ‖uk k - w k‖ ≤ ‖Fk k - F‖ / C := by
    have hmem := (w1p0Submodule volume U 2).toSubmodule.sub_mem
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 (hsub k))
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 (hw k).1)
    rw [sub_sub_sub_cancel_right, ClosedSubmodule.mem_toSubmodule_iff] at hmem
    exact norm_sub_le_of_forall_energyFormH1_eq_inner (hak k) (hellk k) hC
      (hlower (hellk k) (hak k)) hmem (huk k) fun v => ((hw k).2 v).trans (by simp)
  have hsmall : Tendsto (fun k => uk k - w k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hdiff ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hF).div_const C
  simpa using hw_lim.add hsmall

/-- **Approximating problems with the boundary values of a solution.** On an open set `U` inside a
ball, let `u ∈ H¹(U)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div F` against `H¹₀(U)`, let `aₖ → a` almost everywhere
be uniformly elliptic with the constants of `a`, and let `Fₖ → F` in `L²(U)`. Then the problems
`-∂ᵢ(aₖⁱʲ ∂ⱼuₖ) = -div Fₖ` in `U`, `uₖ - u ∈ H¹₀(U)`, have solutions, and `uₖ → u` in `H¹(U)`. -/
theorem exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_tendsto
    (ha : AEStronglyMeasurable a volume) (hell : UniformlyEllipticOn univ a lam Lam)
    {ak : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hellk : ∀ k, UniformlyEllipticOn univ (ak k) lam Lam)
    (hak : ∀ k, AEStronglyMeasurable (ak k) volume)
    (hlim : ∀ᵐ x, Tendsto (fun k => ak k x) atTop (𝓝 (a x)))
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {z : EuclideanSpace ℝ (Fin (n + 1))} {ρ : ℝ}
    (hU : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z ρ)
    {F : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {Fk : ℕ → Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hF : Tendsto Fk atTop (𝓝 F)) {u : W1p volume U 2}
    (hu : ∀ v : W1p0 volume U 2, energyFormH1 a 0 0 u (v : W1p volume U 2) =
      ⟪F, W1p.gradient (v : W1p volume U 2)⟫_ℝ) :
    ∃ uk : ℕ → W1p volume U 2, (∀ k, uk k - u ∈ w1p0Submodule volume U 2) ∧
      (∀ k, ∀ v : W1p0 volume U 2, energyFormH1 (ak k) 0 0 (uk k) (v : W1p volume U 2) =
        ⟪Fk k, W1p.gradient (v : W1p volume U 2)⟫_ℝ) ∧
      Tendsto uk atTop (𝓝 u) := by
  choose uk huk _ using fun k =>
    existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball hU (hak k) (hellk k)
      (-divergenceForcing (Fk k)) u
  have hukeq (k : ℕ) (v : W1p0 volume U 2) :
      energyFormH1 (ak k) 0 0 (uk k) (v : W1p volume U 2) =
        ⟪Fk k, W1p.gradient (v : W1p volume U 2)⟫_ℝ :=
    ((huk k).2 v).trans (by simp)
  exact ⟨uk, fun k => (huk k).1, hukeq,
    tendsto_of_forall_energyFormH1_eq_inner hU hell ha hellk hak hlim hF hu (fun k => (huk k).1)
      hukeq⟩

/-- **Mollified data.** A field `G ∈ Lᵖ(B(x₀, R))`, `2 ≤ p < ∞`, cut off outside the ball and
mollified, gives fields `Gₖ ∈ L²`, Hölder on the ball, with `‖Gₖ‖_{Lᵖ} ≤ ‖G‖_{Lᵖ(B(x₀, R))}` and
`Gₖ → G` in `L²(B(x₀, R))`. -/
theorem exists_holderOnWith_eLpNorm_le_tendsto_eLpNorm_sub {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p) (hp_top : p ≠ ⊤) {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : MemLp G p (volume.restrict (ball x₀ R))) :
    ∃ Gk : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      (∀ k, ∃ K, HolderOnWith K 2⁻¹ (Gk k) (ball x₀ R)) ∧
      (∀ k, eLpNorm (Gk k) p volume ≤ eLpNorm G p (volume.restrict (ball x₀ R))) ∧
      (∀ k, MemLp (Gk k) 2 volume) ∧
      Tendsto (fun k => eLpNorm (Gk k - G) 2 (volume.restrict (ball x₀ R))) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set Gt := (ball x₀ R).indicator G
  have hGtp : MemLp Gt p volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hG
  have hGt2 : MemLp Gt 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 (hG.mono_exponent hp)
  set φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
    fun k => ContDiffBump.shrinking one_pos k
  refine ⟨fun k => (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] Gt, fun k => ?_,
    fun k => (eLpNorm_normed_convolution_le hp_top (φ k) hGtp).trans_eq
      (eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet),
    fun k => (eLpNorm_normed_convolution_le ENNReal.ofNat_ne_top (φ k) hGt2).trans_lt hGt2, ?_⟩
  · -- The mollifications are smooth, hence Hölder on the ball.
    have hsmooth : ContDiff ℝ 1 ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] Gt) :=
      (φ k).contDiff_normed_convolution (hGt2.locallyIntegrable one_le_two)
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_holderOnWith_of_isCompact
      (hsmooth.locallyLipschitz.locallyLipschitzOn (s := univ)) (α := 2⁻¹) (by norm_num)
      (isCompact_closedBall x₀ R) (subset_univ _)
    exact ⟨K, hK.mono ball_subset_closedBall⟩
  -- On the ball, `Gₖ - G = Gₖ - Gt`, and `Gₖ → Gt` in `L²`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hGt2) (fun _ => zero_le) fun k => ?_
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  simp only [Pi.sub_apply, Gt, φ, indicator_of_mem hx]

/-- **Mollified data on a subset of a ball.** A field `G ∈ Lᵖ(D)`, `2 ≤ p < ∞`, on an open set `D`
inside a ball, cut off outside `D` and mollified, gives fields `Gₖ`, Hölder on the ball, with
`‖Gₖ‖_{Lᵖ(D)} ≤ ‖G‖_{Lᵖ(D)}` and `Gₖ → G` in `L²(D)`. -/
theorem exists_holderOnWith_eLpNorm_le_tendsto_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p) (hp_top : p ≠ ⊤) {D : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {y₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hD : (D : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball y₀ R)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : MemLp G p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hG0 : MemLp (fun x => G x - 0) 2
      (volume.restrict (D : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃ Gk : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      (∀ k, ∃ K, HolderOnWith K 2⁻¹ (Gk k) (ball y₀ R)) ∧
      (∀ k, eLpNorm (Gk k) p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin (n + 1))))) ≤
        eLpNorm G p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin (n + 1)))))) ∧
      ∃ hGk0 : ∀ k, MemLp (fun x => Gk k x - 0) 2
          (volume.restrict (D : Set (EuclideanSpace ℝ (Fin (n + 1))))),
        Tendsto (fun k => (hGk0 k).toLp) atTop (𝓝 hG0.toLp) := by
  have hDm := D.isOpen.measurableSet
  have hrestr : (volume.restrict (ball y₀ R)).restrict (D : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      volume.restrict (D : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [Measure.restrict_restrict hDm, inter_eq_left.2 hD]
  have hG' : MemLp ((D : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator G) p
      (volume.restrict (ball y₀ R)) := by
    rwa [memLp_indicator_iff_restrict hDm.nullMeasurableSet, hrestr]
  have hG'norm : eLpNorm ((D : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator G) p
      (volume.restrict (ball y₀ R)) =
        eLpNorm G p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hDm.nullMeasurableSet, hrestr]
  obtain ⟨Gk, hGkc, hGkp, hGk2, hGlim⟩ :=
    exists_holderOnWith_eLpNorm_le_tendsto_eLpNorm_sub hp hp_top hG'
  have hGk0 (k : ℕ) : MemLp (fun x => Gk k x - 0) 2
      (volume.restrict (D : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    simpa only [sub_zero] using (hGk2 k).restrict (D : Set (EuclideanSpace ℝ (Fin (n + 1))))
  refine ⟨Gk, hGkc, fun k => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((hGkp k).trans_eq hG'norm), hGk0, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGlim (fun _ => zero_le)
    fun k => (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _
      (Measure.restrict_mono hD le_rfl))
  filter_upwards [(hGk0 k).coeFn_toLp, hG0.coeFn_toLp, ae_restrict_mem hDm] with x h₁ h₂ hx
  rw [Pi.sub_apply, Pi.sub_apply, h₁, h₂, sub_zero, sub_zero, indicator_of_mem hx]


end PDE

end TauCeti
