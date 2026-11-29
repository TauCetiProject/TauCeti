/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundedDomain
import TauCeti.Analysis.PDE.DirichletProblem.ContinuousDependence
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.UniformConvergence
import TauCeti.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.MetricSpace.Holder

/-!
# Stability of affine Dirichlet heights near a flat boundary

A common affine lifting gives weak solutions of the scalar divergence equation with the same
boundary class. Energy stability gives convergence in `H¹`. Subtracting the lifting gives a
zero-boundary equation with a uniformly Hölder flux. The local boundary estimate then gives a
common Hölder modulus for the gradients, and convergence in measure upgrades to uniform
convergence of their representatives up to the flat side on a smaller ball.
-/

public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace TauCeti.PDE

variable {n : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ

variable {lam Lam : ℝ}

private theorem tendsto_affineDirichlet_height {Ω : Opens V} {a : V → Mat} {a' : ℕ → V → Mat}
    {α K : ℝ≥0} (hα : 0 < α) (hΩ : Bornology.IsBounded (Ω : Set V))
    (hell : UniformlyEllipticOn (closure (Ω : Set V)) a lam Lam)
    (hell' : ∀ i, UniformlyEllipticOn (closure (Ω : Set V)) (a' i) lam Lam)
    (ha : HolderOnWith K α (fun y ↦ matrixBilinearForm (a y)) (closure (Ω : Set V)))
    (ha' : ∀ i, HolderOnWith K α (fun y ↦ matrixBilinearForm (a' i y)) (closure (Ω : Set V)))
    (hlim : ∀ y ∈ (Ω : Set V), Tendsto (fun i ↦ a' i y) atTop (𝓝 (a y)))
    {g u : W1p volume Ω 2} {u' : ℕ → W1p volume Ω 2}
    (hug : u - g ∈ w1p0Submodule volume Ω 2)
    (hug' : ∀ i, u' i - g ∈ w1p0Submodule volume Ω 2)
    (hu : ∀ w : W1p0 volume Ω 2, energyFormH1 a 0 0 u (w : W1p volume Ω 2) = 0)
    (hu' : ∀ i, ∀ w : W1p0 volume Ω 2, energyFormH1 (a' i) 0 0 (u' i) (w : W1p volume Ω 2) = 0) :
    Tendsto u' atTop (𝓝 u) := by
  have hc := memLp_energyIntegrand_of_holderOnWith (mu := volume) (B := Ω) subset_closure
    (hell.mono_set subset_closure) hα ha
  have hc' (i : ℕ) := memLp_energyIntegrand_of_holderOnWith (mu := volume) (B := Ω) subset_closure
    ((hell' i).mono_set subset_closure) hα (ha' i)
  have hm (i : ℕ) := aestronglyMeasurable_of_holderOnWith_matrixBilinearForm
    (mu := volume) Ω.isOpen.measurableSet subset_closure hα (ha' i)
  obtain ⟨R, hR, hΩR⟩ := hΩ.subset_ball_lt 0 (0 : V)
  have hsmall : (0 : ℝ) * (2 * R) < lam := by simpa using hell.pos
  have hC := energyFormH1_poincare_constant_pos (le_refl (0 : ℝ)) (by positivity) hsmall
  have hcoer (i : ℕ) (w : W1p0 volume Ω 2) :=
    ((hell' i).mono_set subset_closure).mul_norm_sq_le_energyFormH1_self_of_subset_ball
      (b := 0) (c := 0) (beta := 0) (gamma := 0) (hm i) aestronglyMeasurable_const
      aestronglyMeasurable_const (by simp) (by simp) (by simp) hΩR w.property
  refine tendsto_of_forall_energyFormH1_eq_of_tendsto_ae hc hc' hC
    (fun i w ↦ by
      change _ ≤ energyFormH1 (a' i) 0 0 (w : W1p volume Ω 2) (w : W1p volume Ω 2)
      simpa only [Submodule.norm_coe] using hcoer i w) hm (Lam := 2 * Lam)
    (fun i ↦ ?_) (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hlim)
    (ℓ := 0) hu hu' (fun i ↦ ?_)
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    intro ξ η
    rw [Matrix.sub_mulVec, dotProduct_sub, two_mul, add_mul, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hell.upper_bound (subset_closure hy) ξ η)
      ((hell' i).upper_bound (subset_closure hy) ξ η))
  · simpa only [← ClosedSubmodule.mem_toSubmodule_iff, sub_sub_sub_cancel_right] using
      (w1p0Submodule volume Ω 2).toSubmodule.sub_mem (hug' i) hug

private theorem energyFormH1_affine_correction {Ω : Opens V} {a : V → Mat}
    {g u : W1p volume Ω 2} {p : V}
    (hcoeff : MemLp (fun y ↦ energyIntegrand (a y) 0 0) ⊤ (volume.restrict Ω))
    (hg : W1p.gradient g =ᵐ[volume.restrict Ω] fun _ ↦ p)
    (hu : ∀ w : W1p0 volume Ω 2, energyFormH1 a 0 0 u (w : W1p volume Ω 2) = 0) (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 a 0 0 (u - g) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ y in Ω, inner ℝ (-continuousLinearMapOfBilin (matrixBilinearForm (a y)).flip p)
        (∇ (φ : V → ℝ) y) := by
  let w := W1p.ofTestFunctionₗ volume Ω 2 φ
  have huw : energyFormH1 a 0 0 u (w : W1p volume Ω 2) = 0 :=
    hu ⟨w, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  rw [energyFormH1_sub_left (b := 0) (c := 0) hcoeff, huw, zero_sub,
    energyFormH1_zero_zero_eq_setIntegral]
  simp_rw [inner_neg_left, integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards [hg, gradientTestFunctionLp_apply_ae (mu := volume) (2 : ℝ≥0∞) φ] with y hy hφy
  rw [W1p.gradient_ofTestFunctionₗ, hy, hφy, continuousLinearMapOfBilin_apply,
    ContinuousLinearMap.flip_apply]

private theorem exists_holderOnWith_affineDirichlet_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β K : ℝ≥0} (hβ : 0 < β) (hβ₁ : β < 1) (hβα : β ≤ α)
    {q : ℝ≥0∞} (hq : 2 ≤ q) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    {Ω : Opens V} (hΩ : Bornology.IsBounded (Ω : Set V)) {x : V}
    {e : V ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {h₀ r₀ : ℝ} (hex : e x = 0)
    (hh₀ : 0 < h₀) (hr₀ : 0 < r₀)
    (hflat : ∀ z ∈ normalCylinder h₀ r₀, e.symm z ∈ Ω ↔ 0 < z.fst)
    (p : V) (B : ℝ≥0) :
    ∃ ρ > 0, ∃ L : ℝ≥0, ∀ {a : V → Mat} {u g : W1p volume Ω 2},
      UniformlyEllipticOn (closure (Ω : Set V)) a lam Lam →
      HolderOnWith K α (fun y ↦ matrixBilinearForm (a y)) (closure (Ω : Set V)) →
      u - g ∈ w1p0Submodule volume Ω 2 →
      (W1p.gradient g =ᵐ[volume.restrict Ω] fun _ ↦ p) →
      (∀ w : W1p0 volume Ω 2, energyFormH1 a 0 0 u (w : W1p volume Ω 2) = 0) →
      ‖u - g‖ ≤ B → ∃ f : V → V,
        W1p.gradient u =ᵐ[volume.restrict ((Ω : Set V) ∩ ball x ρ)] f ∧
        HolderOnWith L β f (ball x ρ ∩ closure (Ω : Set V)) := by
  obtain ⟨ρ, hρ, κ, hS⟩ := exists_holderOnWith_gradient_ball_inter_closure_of_graph
    hβ hβ₁ hβα hq hβq hΩ hex hh₀ hr₀ (γ := fun _ : E ↦ 0) (Kγ := 0) rfl
    contDiff_const (by simp)
    hflat lam Lam (K : ℝ)
  refine ⟨ρ, hρ, κ * (K * ‖p‖₊ + B), fun {a u g} hell ha hug hg hu hB ↦ ?_⟩
  let w : W1p0 volume Ω 2 := ⟨u - g, hug⟩
  let G := fun y ↦ -continuousLinearMapOfBilin (matrixBilinearForm (a y)).flip p
  have hG : HolderOnWith (K * ‖p‖₊) α G (closure (Ω : Set V)) :=
    (holderOnWith_continuousLinearMapOfBilin_flip_matrixBilinearForm ha p).neg
  have hcoeff := memLp_energyIntegrand_of_holderOnWith (mu := volume) (B := Ω) subset_closure
    (hell.mono_set subset_closure) (hβ.trans_le hβα) ha
  obtain ⟨f, hf, hfK, _⟩ := hS (u := w) (G := G) (f := (0 : V → ℝ))
    hell ha le_rfl hG MemLp.zero (fun φ ↦ by
      simpa [w, G] using energyFormH1_affine_correction hcoeff hg hu φ)
  have hμ : volume.restrict ((Ω : Set V) ∩ ball x ρ) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono_set _ inter_subset_left
  refine ⟨fun y ↦ f y + p, ?_, ?_⟩
  · filter_upwards [hf, (W1p.gradient_sub_ae u g).filter_mono (ae_mono hμ),
      hg.filter_mono (ae_mono hμ)] with y hy hsub hgy
    change W1p.gradient (u - g) y = f y at hy
    rw [hsub, Pi.sub_apply, hgy] at hy
    exact sub_eq_iff_eq_add.1 hy
  · have hconst : HolderOnWith 0 β (fun _ : V ↦ p) (ball x ρ ∩ closure (Ω : Set V)) := by
      intro y _ z _
      simp
    have hadd := hfK.add hconst
    rw [add_zero] at hadd
    apply hadd.mono_const
    have hw : ‖w‖ = ‖u - g‖ := rfl
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [eLpNorm_zero, ENNReal.toReal_zero, add_zero, hw]
    have hsum : (↑(K * ‖p‖₊) : ℝ) + ‖u - g‖ ≤ ↑(K * ‖p‖₊) + (B : ℝ) := by
      gcongr
    refine (Real.toNNReal_le_toNNReal hsum).trans_eq ?_
    rw [← NNReal.coe_add, Real.toNNReal_coe]

private theorem tendstoUniformlyOn_closedBall_inter_of_tendsto_affineGradients
    {Ω : Opens V} {x : V} {ρ : ℝ} (hρ : 0 < ρ) {β L : ℝ≥0} (hβ : 0 < β)
    {w : Lp V 2 (volume.restrict (Ω : Set V))} {w' : ℕ → Lp V 2 (volume.restrict (Ω : Set V))}
    (hw : Tendsto w' atTop (𝓝 w)) {f : V → V} {f' : ℕ → V → V}
    (hf : w =ᵐ[volume.restrict ((Ω : Set V) ∩ ball x ρ)] f)
    (hf' : ∀ i, w' i =ᵐ[volume.restrict ((Ω : Set V) ∩ ball x ρ)] f' i)
    (hK : HolderOnWith L β f (ball x ρ ∩ closure (Ω : Set V)))
    (hK' : ∀ i, HolderOnWith L β (f' i) (ball x ρ ∩ closure (Ω : Set V))) :
    TendstoUniformlyOn f' f atTop (closedBall x (ρ / 4) ∩ closure (Ω : Set V)) := by
  let U := (Ω : Set V) ∩ ball x (ρ / 2)
  let S := ball x ρ ∩ closure (Ω : Set V)
  have hUS : U ⊆ S := fun _ hy ↦ ⟨ball_subset_ball (by linarith) hy.2, subset_closure hy.1⟩
  have hU : IsOpen U := Ω.isOpen.inter isOpen_ball
  have hUt : TotallyBounded U := (isCompact_closedBall x (ρ / 2)).totallyBounded.subset
    (inter_subset_right.trans ball_subset_closedBall)
  have hμ : volume.restrict U ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono_set _ inter_subset_left
  have hμ' : volume.restrict U ≤ volume.restrict ((Ω : Set V) ∩ ball x ρ) :=
    Measure.restrict_mono_set _ (inter_subset_inter_right _ (ball_subset_ball (by linarith)))
  have hmeas := tendstoInMeasure_of_tendsto_Lp hw
  have hmeasU : TendstoInMeasure (volume.restrict U) (fun i ↦ (w' i : V → V)) atTop w := by
    intro ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (𝓝 0))
      (hmeas ε hε) (fun _ ↦ zero_le) (fun _ ↦ hμ _)
  have hconv : TendstoUniformlyOn f' f atTop U :=
    (hmeasU.congr' (Eventually.of_forall fun i ↦ (hf' i).filter_mono (ae_mono hμ'))
      (hf.filter_mono (ae_mono hμ'))).tendstoUniformlyOn_of_uniformEquicontinuousOn hU hUt
        (HolderOnWith.uniformEquicontinuousOn _ hβ fun i ↦ (hK' i).mono hUS)
        ((hK.mono hUS).uniformContinuousOn hβ)
  have hcl : closure U ⊆ S := fun _ hy ↦
    ⟨closedBall_subset_ball (by linarith) (closure_minimal
      (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall hy),
      closure_mono inter_subset_left hy⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv (ε / 2) (by positivity)] with i hi y hy
  have hy' : y ∈ closure U := isOpen_ball.closure_inter
    ⟨hy.2, closedBall_subset_ball (by linarith) hy.1⟩
  have hc : ContinuousOn (fun z ↦ dist (f z) (f' i z)) (closure U) := by
    simp only [dist_eq_norm]
    exact (((hK.continuousOn hβ).sub ((hK' i).continuousOn hβ)).norm).mono hcl
  exact (le_on_closure (fun z hz ↦ (hi z hz).le) hc continuousOn_const hy').trans_lt (by linarith)

/-- **First-order stability at a flat boundary.** Suppose uniformly elliptic coefficients converge
pointwise on a common bounded domain and have a common positive Hölder exponent and constant on
its closure. The weak homogeneous Dirichlet heights with a common affine lifting converge in
`H¹`, and their gradients have a common Hölder modulus and converge uniformly up to the flat
side on a fixed smaller closed ball. Convergence in `C^{0,α}` implies the coefficient hypotheses.
The finite exponent `q` can be any one with `2 ≤ q` and `β ≤ 1 - (n + 1) / q`. -/
theorem tendsto_affineDirichlet_gradient_flat_boundary {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β K : ℝ≥0} (hβ : 0 < β) (hβ₁ : β < 1) (hβα : β ≤ α)
    {q : ℝ≥0∞} (hq : 2 ≤ q) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    {Ω : Opens V} (hΩ : Bornology.IsBounded (Ω : Set V)) {x : V}
    {e : V ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {h₀ r₀ : ℝ} (hex : e x = 0)
    (hh₀ : 0 < h₀) (hr₀ : 0 < r₀)
    (hflat : ∀ z ∈ normalCylinder h₀ r₀, e.symm z ∈ Ω ↔ 0 < z.fst)
    {a : V → Mat} {a' : ℕ → V → Mat}
    (hell : UniformlyEllipticOn (closure (Ω : Set V)) a lam Lam)
    (hell' : ∀ i, UniformlyEllipticOn (closure (Ω : Set V)) (a' i) lam Lam)
    (ha : HolderOnWith K α (fun y ↦ matrixBilinearForm (a y)) (closure (Ω : Set V)))
    (ha' : ∀ i, HolderOnWith K α (fun y ↦ matrixBilinearForm (a' i y)) (closure (Ω : Set V)))
    (hlim : ∀ y ∈ (Ω : Set V), Tendsto (fun i ↦ a' i y) atTop (𝓝 (a y)))
    {g u : W1p volume Ω 2} {u' : ℕ → W1p volume Ω 2} {p : V}
    (hg : W1p.gradient g =ᵐ[volume.restrict Ω] fun _ ↦ p)
    (hug : u - g ∈ w1p0Submodule volume Ω 2)
    (hug' : ∀ i, u' i - g ∈ w1p0Submodule volume Ω 2)
    (hu : ∀ w : W1p0 volume Ω 2, energyFormH1 a 0 0 u (w : W1p volume Ω 2) = 0)
    (hu' : ∀ i, ∀ w : W1p0 volume Ω 2, energyFormH1 (a' i) 0 0 (u' i) (w : W1p volume Ω 2) = 0) :
    Tendsto u' atTop (𝓝 u) ∧ Tendsto (fun i ↦ W1p.gradient (u' i)) atTop (𝓝 (W1p.gradient u)) ∧
      ∃ ρ > 0, ∃ L : ℝ≥0, ∃ (f : V → V) (f' : ℕ → V → V),
        (W1p.gradient u =ᵐ[volume.restrict ((Ω : Set V) ∩ closedBall x ρ)] f) ∧
        (∀ i, W1p.gradient (u' i) =ᵐ[volume.restrict ((Ω : Set V) ∩ closedBall x ρ)] f' i) ∧
        HolderOnWith L β f (closedBall x ρ ∩ closure (Ω : Set V)) ∧
        (∀ i, HolderOnWith L β (f' i) (closedBall x ρ ∩ closure (Ω : Set V))) ∧
        TendstoUniformlyOn f' f atTop (closedBall x ρ ∩ closure (Ω : Set V)) := by
  have hH := tendsto_affineDirichlet_height (hβ.trans_le hβα) hΩ hell hell' ha ha' hlim
    hug hug' hu hu'
  have hL := (W1p.gradientL.continuous.tendsto u).comp hH
  simp only [Function.comp_def, W1p.gradientL_apply] at hL
  have hH' : Tendsto (fun i ↦ u' i - g) atTop (𝓝 (u - g)) := hH.sub_const g
  obtain ⟨b, hb⟩ := (isBounded_range_of_tendsto _ hH').exists_norm_le
  let B : ℝ≥0 := (max b ‖u - g‖).toNNReal
  have hB : ‖u - g‖ ≤ B := (le_max_right _ _).trans (Real.le_coe_toNNReal _)
  have hB' (i : ℕ) : ‖u' i - g‖ ≤ B :=
    (hb _ (mem_range_self i)).trans ((le_max_left _ _).trans (Real.le_coe_toNNReal _))
  obtain ⟨ρ, hρ, L, hS⟩ := exists_holderOnWith_affineDirichlet_gradient
    (lam := lam) (Lam := Lam) (K := K) hβ hβ₁ hβα hq hβq hΩ hex hh₀ hr₀ hflat p B
  obtain ⟨f, hf, hK⟩ := hS hell ha hug hg hu hB
  choose f' hf' hK' using fun i ↦ hS (hell' i) (ha' i) (hug' i) hg (hu' i) (hB' i)
  have hsub : closedBall x (ρ / 4) ⊆ ball x ρ := closedBall_subset_ball (by linarith)
  have hμ := Measure.restrict_mono_set (volume : Measure V)
    (inter_subset_inter_right (Ω : Set V) hsub)
  refine ⟨hH, hL, ρ / 4, by positivity, L, f, f', hf.filter_mono (ae_mono hμ),
    fun i ↦ (hf' i).filter_mono (ae_mono hμ), hK.mono (inter_subset_inter_left _ hsub),
    fun i ↦ (hK' i).mono (inter_subset_inter_left _ hsub), ?_⟩
  exact tendstoUniformlyOn_closedBall_inter_of_tendsto_affineGradients hρ hβ hL hf hf' hK hK'

end TauCeti.PDE
