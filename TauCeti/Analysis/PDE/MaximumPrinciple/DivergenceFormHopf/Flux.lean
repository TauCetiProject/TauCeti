/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.DivergenceFormHopf.Ball
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.Basic
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundedDomain
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.SphereChart
import TauCeti.Analysis.PDE.Ellipticity.ScalarWeight
import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.Analysis.Sobolev.W1p.DivergenceFree
import TauCeti.Analysis.Sobolev.W1p.Lipschitz
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Topology.Instances.Matrix
import TauCeti.Analysis.SpecialFunctions.Exp.Lipschitz

/-!
# Hopf's boundary-point lemma with a flux term inside the divergence

Let `B = ball y R` be a ball in an open set `Ω ⊆ ℝ^{n+1}` and let `x₀` lie on its bounding sphere.
This file proves Hopf's boundary-point lemma for weak supersolutions of

`-∂ᵢ(aⁱʲ ∂ⱼu + eⁱ u) + βⁱ ∂ᵢu + c u ≥ 0`,

with `a` uniformly elliptic and Hölder on the closed ball, a Hölder flux coefficient `e`, a drift
`β ∈ L^q` and a zeroth-order coefficient `c ∈ L^{q/2}` in the Morrey space `L^{1, n + γ}`,
`q > max(2, n + 1)`, under the weak sign condition `-∂ᵢeⁱ + c ≥ 0`: a supersolution that is
continuous on the closed ball with a strict minimum `g x₀ ≤ 0` at `x₀` leaves `x₀` at a positive
linear rate along the inward normal
(`TauCeti.PDE.exists_pos_mul_le_sub_of_forall_energyFormH1_add_setIntegral_flux_nonneg`). This is
Rosales's Theorem 4.1 on a ball, including his first-order term `bⁱ u` inside the divergence; the
case `e = 0` is `TauCeti.PDE.exists_pos_mul_le_sub_of_forall_energyFormH1_nonneg_of_memLp`.

## The argument

The flux term is absorbed into the principal part by a change of unknown.

* **The weight.** Let `h ∈ H¹₀(B)` solve `-∂ᵢ(aⁱʲ ∂ⱼh) = -div e`. By the global Schauder estimate
  on the ball, `∇h` agrees with a field `G` that is Hölder and bounded on the closed ball, and `h`
  with a function `H` that is Lipschitz there. The field `σ = e - a G` is bounded with weak
  divergence zero, so `∫_B w ⟪σ, ∇φ⟫ + ∫_B ⟪σ, ∇w⟫ φ = 0` for `w ∈ H¹(B)` and `φ ∈ H¹₀(B)`
  (in the namespace `TauCeti.W1p`,
  `setIntegral_value_mul_inner_gradient_add_setIntegral_inner_gradient_mul_value_eq_zero`).
* **The change of unknown.** With `s₀ = g x₀`, the function `v = e^H (u - s₀)` lies in `H¹(B)`
  (`TauCeti.W1p.exists_value_gradient_ae_eq_mul_of_lipschitzOnWith`), and
  `a ∇u + e (u - s₀) = e^{-H} a ∇v + σ (u - s₀)`. Using the sign condition for the shift by
  `s₀ ≤ 0` and the divergence identity for the `σ` terms, `v ≥ 0` is a weak supersolution of
  `-∂ᵢ(e^{-H} aⁱʲ ∂ⱼv) + e^{-H} (β - σ)ⁱ ∂ᵢv + c' v ≥ 0` with
  `c' = (e^{-H} (c - ⟪β - σ, G⟫))⁺`, which has no flux term, a drift in `L^q` and a nonnegative
  zeroth-order coefficient in `L^{q/2}` and in a Morrey space, since `L^q` lies in
  `L^{1, n + 1 - (n + 1)/q}`.
* **Hopf's lemma for `v`.** The lemma without flux term applies to `v`, whose minimum `0` is
  attained at `x₀`, and `g - s₀ = e^{-H} v` inherits the linear growth.

## References

* L. Rosales, *Generalizing Hopf's boundary point lemma*, Canad. Math. Bull. **62** (2019),
  arXiv:1806.07003, Theorem 4.1.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.1 (the sign condition `(8.8)`) and Theorem 8.33 (the global `C^{1,α}` estimate).
-/

public section

noncomputable section

open Filter Function Metric Set TopologicalSpace MeasureTheory TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology InnerProductSpace Gradient Distributions

namespace TauCeti

namespace PDE

section ChangeOfUnknown

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {U : Opens (EuclideanSpace ℝ ι)}

/-- **The change of unknown `v = e^H (u - s₀)`.** Let `σ = e - a G`, in the sense
`⟪σ, η⟫ = ⟪e, η⟫ - ⟨η, a G⟩`, and suppose that `∫ (u - s₀) ⟪σ, ∇φ⟫ + ∫ ⟪σ, ∇u⟫ φ = 0`. If `u` is a
weak supersolution of `-∂ᵢ(aⁱʲ ∂ⱼu + eⁱ u) + βⁱ ∂ᵢu + c u ≥ 0`, the sign condition holds, `s₀ ≤ 0`
and `u ≥ s₀`, then `v = e^H (u - s₀)` with `∇v = e^H (∇u + (u - s₀) G)` is a weak supersolution of
`-∂ᵢ(e^{-H} aⁱʲ ∂ⱼv) + e^{-H} (β - σ)ⁱ ∂ᵢv + c' v ≥ 0` with `c' = (e^{-H} (c - ⟪β - σ, G⟫))⁺`,
tested against `φ`. The flux term has been absorbed into the principal part. -/
private theorem energyFormH1_exp_mul_nonneg {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {β e σ G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c H : EuclideanSpace ℝ ι → ℝ} {s₀ : ℝ}
    (hs₀ : s₀ ≤ 0)
    (hσ : ∀ x η, ⟪σ x, η⟫_ℝ = ⟪e x, η⟫_ℝ - matrixBilinearForm (a x) η (G x))
    {u v : W1p mu U 2} (φ : W1p0 mu U 2)
    (hu0 : ∀ᵐ x ∂mu.restrict U, s₀ ≤ W1p.value u x)
    (hvv : W1p.value v =ᵐ[mu.restrict U] fun x => Real.exp (H x) * (W1p.value u x - s₀))
    (hvg : W1p.gradient v =ᵐ[mu.restrict U]
      fun x => Real.exp (H x) • (W1p.gradient u x + (W1p.value u x - s₀) • G x))
    (hφ : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (φ : W1p mu U 2) x)
    (hprin : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict U))
    (hdrift : Integrable (fun x => ⟪β x, W1p.gradient u x⟫_ℝ * W1p.value (φ : W1p mu U 2) x)
      (mu.restrict U))
    (hmass : Integrable (fun x => c x * W1p.value u x * W1p.value (φ : W1p mu U 2) x)
      (mu.restrict U))
    (hflux : Integrable (fun x => W1p.value u x * ⟪e x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ)
      (mu.restrict U))
    (hsignI : Integrable (fun x => c x * W1p.value (φ : W1p mu U 2) x +
      ⟪e x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ) (mu.restrict U))
    (hσ1 : Integrable (fun x => (W1p.value u x - s₀) * ⟪σ x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ)
      (mu.restrict U))
    (hσ2 : Integrable (fun x => ⟪σ x, W1p.gradient u x⟫_ℝ * W1p.value (φ : W1p mu U 2) x)
      (mu.restrict U))
    (hdiv : ∫ x in U, (W1p.value u x - s₀) * ⟪σ x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ ∂mu +
      ∫ x in U, ⟪σ x, W1p.gradient u x⟫_ℝ * W1p.value (φ : W1p mu U 2) x ∂mu = 0)
    (hu : 0 ≤ energyFormH1 a 0 0 u (φ : W1p mu U 2) +
      ∫ x in U, ⟪β x, W1p.gradient u x⟫_ℝ * W1p.value (φ : W1p mu U 2) x ∂mu +
      ∫ x in U, c x * W1p.value u x * W1p.value (φ : W1p mu U 2) x ∂mu +
      ∫ x in U, W1p.value u x * ⟪e x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ ∂mu)
    (hsign : 0 ≤ ∫ x in U, c x * W1p.value (φ : W1p mu U 2) x +
      ⟪e x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ ∂mu) :
    0 ≤ energyFormH1 (fun x => Real.exp (-H x) • a x) (fun x => Real.exp (-H x) • (β x - σ x))
      (fun x => max (Real.exp (-H x) * (c x - ⟪β x - σ x, G x⟫_ℝ)) 0) v (φ : W1p mu U 2) := by
  set Φ : W1p mu U 2 := (φ : W1p mu U 2)
  rw [energyFormH1_def]
  by_cases hI : Integrable (fun x => energyIntegrand (Real.exp (-H x) • a x)
      (Real.exp (-H x) • (β x - σ x)) (max (Real.exp (-H x) * (c x - ⟪β x - σ x, G x⟫_ℝ)) 0)
      (jetField v x) (jetField Φ x)) (mu.restrict U)
  swap
  · rw [integral_undef hI]
  have hP0 : energyFormH1 a 0 0 u Φ =
      ∫ x in U, energyIntegrand (a x) 0 0 (jetField u x) (jetField Φ x) ∂mu := by
    rw [energyFormH1_def]
    simp only [Pi.zero_apply]
  -- The lower bound, integrated term by term.
  have hP := integrable_energyIntegrand_jetField hprin u Φ
  have hPD := hP.add hdrift
  have hPDM := hPD.add hmass
  have hA := hPDM.add hflux
  have hS := hsignI.const_mul s₀
  have hB := hσ1.add hσ2
  refine le_trans ?_ (integral_mono_ae ((hA.sub hS).sub hB) hI ?_)
  · rw [integral_sub' (hA.sub hS) hB, integral_sub' hA hS, integral_add' hPDM hflux,
      integral_add' hPD hmass, integral_add' hP hdrift, integral_add' hσ1 hσ2, integral_const_mul,
      ← hP0, hdiv]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hs₀ hsign]
  filter_upwards [hu0, hvv, hvg, hφ] with x hx0 hxv hxg hxφ
  simp only [Pi.add_apply, Pi.sub_apply, energyIntegrand_apply, jetField_apply, driftForm_apply,
    massForm_apply, hxv, hxg, inner_zero_left, zero_mul, add_zero, matrixBilinearForm_smul_apply,
    map_smul, map_add, smul_eq_mul, inner_smul_left, RCLike.conj_to_real, inner_sub_left, hσ x]
  have hE : Real.exp (-H x) * Real.exp (H x) = 1 := by rw [← Real.exp_add, neg_add_cancel,
    Real.exp_zero]
  have hw : 0 ≤ Real.exp (H x) * (W1p.value u x - s₀) * W1p.value Φ x :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 hx0)) hxφ
  have hmax := mul_le_mul_of_nonneg_right
    (le_max_left (Real.exp (-H x) * (c x - (⟪β x, G x⟫_ℝ - (⟪e x, G x⟫_ℝ -
      matrixBilinearForm (a x) (G x) (G x))))) 0) hw
  linear_combination hmax - (matrixBilinearForm (a x) (W1p.gradient Φ x) (W1p.gradient u x) +
    (W1p.value u x - s₀) * matrixBilinearForm (a x) (W1p.gradient Φ x) (G x) +
    (⟪β x, W1p.gradient u x⟫_ℝ - ⟪e x, W1p.gradient u x⟫_ℝ +
      matrixBilinearForm (a x) (W1p.gradient u x) (G x)) * W1p.value Φ x +
    c x * (W1p.value u x - s₀) * W1p.value Φ x) * hE

/-- **Testing on a subdomain.** If `u ∈ H¹(Ω)` is a weak supersolution of
`-∂ᵢ(aⁱʲ ∂ⱼu + eⁱ u) + βⁱ ∂ᵢu + c u ≥ 0` on `Ω`, tested against nonnegative `φ ∈ H¹₀(Ω)`, then its
restriction to an open `U ⊆ Ω` is one on `U`: a nonnegative `φ ∈ H¹₀(U)` is tested through its
zero extension to `Ω`. -/
private theorem energyFormH1_restrictL_add_setIntegral_flux_nonneg
    {Ω : Opens (EuclideanSpace ℝ ι)} (hUΩ : U ≤ Ω) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {β e : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {u : W1p mu Ω 2}
    (hu : ∀ φ : W1p0 mu Ω 2, (∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      0 ≤ W1p.value (φ : W1p mu Ω 2) x) →
      0 ≤ energyFormH1 a β c u (φ : W1p mu Ω 2) +
        ∫ x in Ω, W1p.value u x * ⟪e x, W1p.gradient (φ : W1p mu Ω 2) x⟫_ℝ ∂mu)
    (φ : W1p0 mu U 2) (hφ : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (φ : W1p mu U 2) x) :
    0 ≤ energyFormH1 a β c (W1p.restrictL hUΩ u) (φ : W1p mu U 2) +
      ∫ x in U, W1p.value (W1p.restrictL hUΩ u) x *
        ⟪e x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ ∂mu := by
  have hUm : MeasurableSet (U : Set (EuclideanSpace ℝ ι)) := U.isOpen.measurableSet
  have hφ₀ : ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      0 ≤ W1p.value (W1p0.extendByZeroL hUΩ φ : W1p mu Ω 2) x := by
    filter_upwards [W1p0.value_extendByZeroL_ae hUΩ φ,
      ae_restrict_of_ae ((ae_restrict_iff' hUm).1 hφ)] with x h1 h2
    rw [h1]
    by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
    · rw [indicator_of_mem hxU]
      exact h2 hxU
    · rw [indicator_of_notMem hxU]
  have hflux : ∫ x in Ω, W1p.value u x *
      ⟪e x, W1p.gradient (W1p0.extendByZeroL hUΩ φ : W1p mu Ω 2) x⟫_ℝ ∂mu =
        ∫ x in U, W1p.value (W1p.restrictL hUΩ u) x *
          ⟪e x, W1p.gradient (φ : W1p mu U 2) x⟫_ℝ ∂mu := by
    have h := W1p0.setIntegral_gradient_restrictL_extendByZeroL hUΩ le_rfl φ
      (fun x g => W1p.value u x * ⟪e x, g⟫_ℝ) fun x => by rw [inner_zero_right, mul_zero]
    rw [W1p.restrictL_self, inter_eq_right.2 (SetLike.coe_subset_coe.2 hUΩ)] at h
    refine h.trans (integral_congr_ae ?_)
    filter_upwards [W1p.value_restrictL_ae hUΩ u] with x hx
    rw [hx]
  rw [energyFormH1_restrictL a β c hUΩ u φ, ← hflux]
  exact hu _ hφ₀

end ChangeOfUnknown

section Flux

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The weight of the change of unknown.** For coefficients `a`, uniformly elliptic and Hölder on
`closedBall y R`, and a Hölder field `e` there, the solution `h ∈ H¹₀(B)` of
`-∂ᵢ(aⁱʲ ∂ⱼh) = -div e` on `B = ball y R` has a gradient `G` that is continuous and bounded on the
closed ball, by the global Schauder estimate, and a representative `H` that is Lipschitz on the
closed ball. So `a ∇H - e` is a bounded field of weak divergence zero on `B`. -/
private theorem exists_lipschitzOnWith_forall_setIntegral_matrixBilinearForm_eq
    {a : 𝔼 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {e : 𝔼 → 𝔼} {y : 𝔼} {R lam Lam : ℝ}
    {α Ka Ke : ℝ≥0} (hα : 0 < α) (hR : 0 < R)
    (hell : UniformlyEllipticOn (closedBall y R) a lam Lam)
    (hhol : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closedBall y R))
    (he : HolderOnWith Ke α e (closedBall y R)) :
    ∃ (H : 𝔼 → ℝ) (G : 𝔼 → 𝔼) (KH : ℝ≥0) (MG : ℝ),
      LipschitzOnWith KH H (closedBall y R) ∧ ContinuousOn G (closedBall y R) ∧
      (∀ x ∈ closedBall y R, ‖G x‖ ≤ MG) ∧ (∇ H =ᵐ[volume.restrict (ball y R)] G) ∧
      ∀ ψ : W1p0 volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2,
        ∫ x in ball y R, matrixBilinearForm (a x)
            (W1p.gradient (ψ : W1p volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2) x) (G x) =
          ∫ x in ball y R,
            ⟪e x, W1p.gradient (ψ : W1p volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2) x⟫_ℝ := by
  have : Fact (Module.finrank ℝ 𝔼 = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  set U : Opens 𝔼 := ⟨ball y R, isOpen_ball⟩ with hU
  have hcl : closure (U : Set 𝔼) = closedBall y R := closure_ball y hR.ne'
  -- A common exponent `α₁ ≤ 1/2` for the coefficients and the field.
  set α₁ : ℝ≥0 := min α (1 / 2)
  have hα₁ : 0 < α₁ := lt_min hα (by norm_num)
  have hα₁1 : α₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨Me, hMe⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn
    (he.continuousOn hα)
  obtain ⟨K₁, hhol₁⟩ : ∃ K₁ : ℝ≥0,
      HolderOnWith K₁ α₁ (fun x => matrixBilinearForm (a x)) (closedBall y R) :=
    ⟨_, hhol.of_le_of_norm_le (D := Lam.toNNReal) (fun x hx =>
      (hell.opNorm_matrixBilinearForm_le hx).trans (Real.le_coe_toNNReal _))
      (min_le_left _ _) one_pos⟩
  obtain ⟨Ke₁, he₁⟩ : ∃ Ke₁ : ℝ≥0, HolderOnWith Ke₁ α₁ e (closedBall y R) :=
    ⟨_, he.of_le_of_norm_le (D := Me.toNNReal) (fun x hx =>
      (hMe x hx).trans (Real.le_coe_toNNReal _)) (min_le_left _ _) one_pos⟩
  -- The solution `h ∈ H¹₀(B)` of `-∂ᵢ(aⁱʲ ∂ⱼh) = -div e`.
  have ham : AEStronglyMeasurable a (volume.restrict (U : Set 𝔼)) :=
    ((continuousOn_of_continuousOn_matrixBilinearForm (hhol.continuousOn hα)).mono
      ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have heL2 : MemLp (-e) 2 (volume.restrict (U : Set 𝔼)) :=
    (he.continuousOn hα).neg.memLp_restrict_of_subset_isCompact (isCompact_closedBall y R)
      measurableSet_ball ball_subset_closedBall 2
  obtain ⟨h, hh⟩ := (hell.mono_set (ball_subset_closedBall : (U : Set 𝔼) ⊆ _))
    |>.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top ham measure_ball_lt_top.ne heL2
  have hh' : ∀ ψ : W1p0 volume U 2, energyFormH1 a 0 0 (h : W1p volume U 2) ψ =
      ∫ x in U, ⟪e x, W1p.gradient (ψ : W1p volume U 2) x⟫_ℝ := fun ψ => by
    rw [hh ψ, ← integral_neg]
    simp only [Pi.neg_apply, inner_neg_left, neg_neg]
  -- The global `C^{1,α₁}` estimate on the ball.
  obtain ⟨C, -, HS⟩ := exists_holderOnWith_gradient_closure_of_isBounded (n := n)
    (E := EuclideanSpace ℝ (Fin n)) hα₁ hα₁1 le_rfl (q := ⊤) le_top (by simp [hα₁1.le])
    (Ω := U) isBounded_ball (fun x hx => by
      rw [hU, Opens.coe_mk, frontier_ball y hR.ne'] at hx
      obtain ⟨ch, γ, Kγ, h0, hγ0, hγ, hK, hgraph⟩ :=
        exists_affineIsometryEquiv_graph_ball (n := n) hR hx hα₁1.le
      exact ⟨ch, γ, R / 4, R / 4, Kγ, h0, by positivity, by positivity, hγ0, hγ, hK, hgraph⟩)
    lam Lam K₁
  obtain ⟨G, hGae, hGhol, hGbd⟩ := HS (u := h) (a := a) (G := e) (f := 0) (Ka := K₁) (KG := Ke₁)
    (by rwa [hcl]) (by rwa [hcl]) le_rfl (by rwa [hcl]) MemLp.zero (fun φ => by
      rw [hh' ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩]
      simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx])
  rw [hcl] at hGhol hGbd
  set MG := C * (Ke₁ + (eLpNorm (0 : 𝔼 → ℝ) ⊤ (volume.restrict (U : Set 𝔼))).toReal +
    ‖h‖)
  obtain ⟨H, hHlip, hHae⟩ := W1p.exists_lipschitzOnWith_closure_ae_eq_of_ae_norm_gradient_le
    (convex_ball y R) (h : W1p volume U 2) (M := MG.toNNReal) (by
      filter_upwards [hGae, ae_restrict_mem measurableSet_ball] with x hx hxB
      rw [hx]
      exact (hGbd x (ball_subset_closedBall hxB)).trans (Real.le_coe_toNNReal _))
  rw [hcl] at hHlip
  have hgradH := W1p.gradient_ae_eq_of_locallyLipschitzOn (h : W1p volume U 2) hHae
    (hHlip.mono ball_subset_closedBall).locallyLipschitzOn
  refine ⟨H, G, MG.toNNReal, MG, hHlip, hGhol.continuousOn hα₁, hGbd,
    hgradH.symm.trans hGae, fun ψ => ?_⟩
  refine Eq.trans ?_ (hh' ψ)
  rw [energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards [hGae] with x hx
  simp [energyIntegrand_apply, jetField_apply, hx]

/-- **The zeroth-order coefficient of the transformed equation.** On `B = ball y R`, let `|w| ≤ W`,
let `G` be bounded by `MG`, let `b ∈ L^q(B)` with `n + 1 < q`, and let `c ∈ L^{q/2}(B)` lie in the
Morrey space `L^{1, n + γ}(B)` for some `γ > 0`. Then `(w (c - ⟪b, G⟫))⁺` lies in `L^{q/2}(B)` and
in the Morrey space `L^{1, n + γ'}(B)` for some `γ' > 0`, since `L^q(B)` lies in
`L^{1, n + 1 - (n + 1)/q}(B)`. -/
private theorem exists_pos_memLp_and_morreyNormPow_max_mul_sub_inner_ne_top {w c : 𝔼 → ℝ}
    {b G : 𝔼 → 𝔼} {y : 𝔼} {R W MG : ℝ} {γ : ℝ≥0} {q : ℝ≥0∞} (hR : 0 < R)
    (hqn : (n : ℝ) + 1 < q.toReal) (hwm : AEStronglyMeasurable w (volume.restrict (ball y R)))
    (hw : ∀ᵐ x ∂volume.restrict (ball y R), |w x| ≤ W)
    (hGm : AEStronglyMeasurable G (volume.restrict (ball y R)))
    (hG : ∀ᵐ x ∂volume.restrict (ball y R), ‖G x‖ ≤ MG)
    (hb : MemLp b q (volume.restrict (ball y R)))
    (hc : MemLp c (q / 2) (volume.restrict (ball y R))) (hγ : 0 < γ)
    (hcM : morreyNormPow volume (ball y R) 1 (n + γ) c ≠ ⊤) :
    ∃ γ' : ℝ≥0, 0 < γ' ∧
      MemLp (fun x => max (w x * (c x - ⟪b x, G x⟫_ℝ)) 0) (q / 2) (volume.restrict (ball y R)) ∧
      morreyNormPow volume (ball y R) 1 (n + γ') (fun x => max (w x * (c x - ⟪b x, G x⟫_ℝ)) 0) ≠
        ⊤ := by
  have : IsFiniteMeasure (volume.restrict (ball y R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hq0 : 0 < q.toReal := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hqtop : q ≠ ⊤ := by
    rintro rfl
    rw [ENNReal.toReal_top] at hq0
    exact lt_irrefl _ hq0
  -- The coefficient is dominated by `W |c| + W MG |b|`.
  have hcvm : AEStronglyMeasurable (fun x => max (w x * (c x - ⟪b x, G x⟫_ℝ)) 0)
      (volume.restrict (ball y R)) :=
    (hwm.mul (hc.aestronglyMeasurable.sub (hb.aestronglyMeasurable.inner hGm))).sup
      aestronglyMeasurable_const
  have hcvb : ∀ᵐ x ∂volume.restrict (ball y R), ‖max (w x * (c x - ⟪b x, G x⟫_ℝ)) 0‖ ≤
      ‖W * ‖c x‖ + W * MG * ‖b x‖‖ := by
    filter_upwards [hw, hG] with x hx hGx
    have hW : 0 ≤ W := (abs_nonneg _).trans hx
    have hMG : 0 ≤ MG := (norm_nonneg _).trans hGx
    have hin := abs_le.1 ((abs_real_inner_le_norm (b x) (G x)).trans
      (mul_le_mul_of_nonneg_left hGx (norm_nonneg _)))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
      abs_of_nonneg (by positivity)]
    refine max_le ?_ (by positivity)
    rw [Real.norm_eq_abs]
    calc w x * (c x - ⟪b x, G x⟫_ℝ) ≤ |w x| * |c x - ⟪b x, G x⟫_ℝ| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ W * (|c x| + ‖b x‖ * MG) := mul_le_mul hx (abs_le.2
          ⟨by linarith [neg_abs_le (c x)], by linarith [le_abs_self (c x)]⟩) (abs_nonneg _) hW
      _ = _ := by ring
  have hf₁ : MemLp (fun x => W * ‖c x‖) (q / 2) (volume.restrict (ball y R)) :=
    hc.norm.const_mul _
  have hf₂ : MemLp (fun x => W * MG * ‖b x‖) q (volume.restrict (ball y R)) := hb.norm.const_mul _
  -- The Morrey exponent `n + min γ δ` with `δ = 1 - (n + 1) / q`.
  set δ : ℝ≥0 := (1 - ((n : ℝ) + 1) / q.toReal).toNNReal
  have hδ : (δ : ℝ) = 1 - ((n : ℝ) + 1) / q.toReal :=
    Real.coe_toNNReal _ (by rw [sub_nonneg, div_le_one hq0]; exact hqn.le)
  have hδ0 : 0 < δ := by
    rw [← NNReal.coe_pos, hδ, sub_pos, div_lt_one hq0]
    exact hqn
  have hd : diam (ball y R) ≤ 2 * R := diam_ball hR.le
  have hM1 : morreyNormPow volume (ball y R) 1 (n + min γ δ) (fun x => W * ‖c x‖) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
      (morreyNormPow_le_ofReal_rpow_mul_of_le (lam := (n : ℝ) + γ) isBounded_ball hd
        (by positivity) (by positivity) (by linarith [NNReal.coe_le_coe.2 (min_le_left γ δ)]))
    refine ne_top_of_le_ne_top ?_ (morreyNormPow_mono_ae (h := W • c) zero_le_one
      (ae_of_all _ fun x => by simp [Real.norm_eq_abs]))
    rw [morreyNormPow_smul zero_le_one]
    exact ENNReal.mul_ne_top (by simp) hcM
  have hM2 : morreyNormPow volume (ball y R) 1 (n + min γ δ) (fun x => W * MG * ‖b x‖) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
      (morreyNormPow_le_ofReal_rpow_mul_of_le (lam := (n : ℝ) + δ) isBounded_ball hd
        (by positivity) (by positivity) (by linarith [NNReal.coe_le_coe.2 (min_le_right γ δ)]))
    have hexp : (n : ℝ) + δ = Module.finrank ℝ 𝔼 * (1 - 1 / q.toReal) := by
      rw [hδ, finrank_euclideanSpace_fin]
      push_cast
      field_simp
      ring
    rw [hexp]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_one ?_)
      (ENNReal.rpow_ne_top_of_nonneg (by
        rw [sub_nonneg, div_le_one hq0]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) measure_closedBall_lt_top.ne))
      (morreyNormPow_le_eLpNorm_rpow_mul (p := 1) (q := q.toReal) one_pos (by
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hf₂.aestronglyMeasurable)
    rw [ENNReal.ofReal_toReal hqtop]
    exact hf₂.eLpNorm_ne_top
  refine ⟨min γ δ, lt_min hγ hδ0,
    (hf₁.add (hf₂.mono_exponent ENNReal.half_le_self)).of_le hcvm hcvb,
    ne_top_of_le_ne_top ?_ (morreyNormPow_mono_ae zero_le_one hcvb)⟩
  have h := morreyNormPow_add_rpow_le (μ := volume) (Ω := ball y R) (lam := n + min γ δ) le_rfl
    hf₁.aestronglyMeasurable hf₂.aestronglyMeasurable
  simp only [div_one, ENNReal.rpow_one] at h
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hM1, hM2⟩) h

/-- **The divergence-free field.** Let `a`, `e` and `G` be continuous on `closedBall y R`, with
`∫_B ⟨∇ψ, a G⟩ = ∫_B ⟪e, ∇ψ⟫` for every `ψ ∈ H¹₀(B)` on `B = ball y R`. Then the field
`σ = e - a G`, in the sense `⟪σ, η⟫ = ⟪e, η⟫ - ⟨η, a G⟩`, is bounded on `B` and of weak divergence
zero. -/
private theorem exists_memLp_top_forall_setIntegral_inner_gradient_eq_zero
    {a : 𝔼 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {e G : 𝔼 → 𝔼} {y : 𝔼} {R : ℝ}
    (ha : ContinuousOn (fun x => matrixBilinearForm (a x)) (closedBall y R))
    (he : ContinuousOn e (closedBall y R)) (hG : ContinuousOn G (closedBall y R))
    (hdivG : ∀ ψ : W1p0 volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2,
      ∫ x in ball y R, matrixBilinearForm (a x)
          (W1p.gradient (ψ : W1p volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2) x) (G x) =
        ∫ x in ball y R,
          ⟪e x, W1p.gradient (ψ : W1p volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2) x⟫_ℝ) :
    ∃ σ : 𝔼 → 𝔼, (∀ x η, ⟪σ x, η⟫_ℝ = ⟪e x, η⟫_ℝ - matrixBilinearForm (a x) η (G x)) ∧
      MemLp σ ⊤ (volume.restrict (ball y R)) ∧
      ∀ ψ : W1p0 volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2,
        ∫ x in ball y R,
          ⟪σ x, W1p.gradient (ψ : W1p volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2) x⟫_ℝ = 0 := by
  set U : Opens 𝔼 := ⟨ball y R, isOpen_ball⟩
  have hUm : MeasurableSet (U : Set 𝔼) := measurableSet_ball
  have : IsFiniteMeasure (volume.restrict (U : Set 𝔼)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set σ : 𝔼 → 𝔼 := fun x =>
    e x - (InnerProductSpace.toDual ℝ 𝔼).symm ((matrixBilinearForm (a x)).flip (G x))
  have hσ : ∀ x η, ⟪σ x, η⟫_ℝ = ⟪e x, η⟫_ℝ - matrixBilinearForm (a x) η (G x) := fun x η => by
    simp only [σ, inner_sub_left, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.flip_apply]
  have hσc : ContinuousOn σ (closedBall y R) :=
    he.sub ((InnerProductSpace.toDual ℝ 𝔼).symm.continuous.comp_continuousOn
      (((ContinuousLinearMap.flipₗᵢ ℝ 𝔼 𝔼 ℝ).continuous.comp_continuousOn ha).clm_apply hG))
  obtain ⟨Mσ, hMσ⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn hσc
  obtain ⟨Me, hMe⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn he
  have hσtop : MemLp σ ⊤ (volume.restrict (U : Set 𝔼)) :=
    memLp_top_of_bound ((hσc.mono ball_subset_closedBall).aestronglyMeasurable hUm) Mσ
      ((ae_restrict_iff' hUm).2 (ae_of_all _ fun x hx => hMσ x (ball_subset_closedBall hx)))
  have hetop : MemLp e ⊤ (volume.restrict (U : Set 𝔼)) :=
    memLp_top_of_bound ((he.mono ball_subset_closedBall).aestronglyMeasurable hUm) Me
      ((ae_restrict_iff' hUm).2 (ae_of_all _ fun x hx => hMe x (ball_subset_closedBall hx)))
  refine ⟨σ, hσ, hσtop, fun ψ => ?_⟩
  have h1 := (memLp_inner_gradient hetop (ψ : W1p volume U 2)).integrable one_le_two
  have h2 := (memLp_inner_gradient hσtop (ψ : W1p volume U 2)).integrable one_le_two
  have h3 : ∫ x in U, ⟪e x, W1p.gradient (ψ : W1p volume U 2) x⟫_ℝ -
      ⟪σ x, W1p.gradient (ψ : W1p volume U 2) x⟫_ℝ =
        ∫ x in U, ⟪e x, W1p.gradient (ψ : W1p volume U 2) x⟫_ℝ := by
    refine Eq.trans ?_ (hdivG ψ)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hσ]
    ring
  rw [integral_sub h1 h2, sub_eq_self] at h3
  exact h3

/-- **The supersolution property of `v`.** On an open set `U` of finite measure, let `u ∈ H¹(U)`
be a weak supersolution of `-∂ᵢ(aⁱʲ ∂ⱼu + eⁱ u) + βⁱ ∂ᵢu + c u ≥ 0` with bounded `a`, `e` and `u`,
`β ∈ L^q(U)` and `c ∈ L^{q/2}(U)`, `q > max(2, n + 1)`, under the weak sign condition
`-∂ᵢeⁱ + c ≥ 0`. Let `σ = e - a G` be bounded of weak divergence zero, let `s₀ ≤ 0` with
`u ≥ s₀`, let `w = u - s₀` and let `v = e^H w` with `∇ e^H = e^H G`. Then `v` is a weak
supersolution of `-∂ᵢ(e^{-H} aⁱʲ ∂ⱼv) + e^{-H} (β - σ)ⁱ ∂ᵢv + c' v ≥ 0` with
`c' = (e^{-H} (c - ⟪β - σ, G⟫))⁺`. -/
private theorem forall_energyFormH1_exp_mul_nonneg {U : Opens 𝔼}
    {a : 𝔼 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {β e σ G : 𝔼 → 𝔼} {c H : 𝔼 → ℝ} {s₀ : ℝ}
    {q : ℝ≥0∞} (hfin : volume (U : Set 𝔼) ≠ ⊤) (hq2 : 2 < q) (hqn : (n : ℝ) + 1 < q.toReal)
    (hprin : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (volume.restrict (U : Set 𝔼)))
    (hβ : MemLp β q (volume.restrict (U : Set 𝔼)))
    (hcq : MemLp c (q / 2) (volume.restrict (U : Set 𝔼)))
    (hetop : MemLp e ⊤ (volume.restrict (U : Set 𝔼)))
    (hσ : ∀ x η, ⟪σ x, η⟫_ℝ = ⟪e x, η⟫_ℝ - matrixBilinearForm (a x) η (G x))
    (hσtop : MemLp σ ⊤ (volume.restrict (U : Set 𝔼)))
    (hdivσ : ∀ ψ : W1p0 volume U 2, ∫ x in U, ⟪σ x, W1p.gradient (ψ : W1p volume U 2) x⟫_ℝ = 0)
    (hsign : ∀ φ : W1p0 volume U 2, (∀ᵐ x ∂volume.restrict (U : Set 𝔼),
      0 ≤ W1p.value (φ : W1p volume U 2) x) →
      0 ≤ ∫ x in U, c x * W1p.value (φ : W1p volume U 2) x +
        ⟪e x, W1p.gradient (φ : W1p volume U 2) x⟫_ℝ)
    {u w v : W1p volume U 2}
    (hu : ∀ φ : W1p0 volume U 2, (∀ᵐ x ∂volume.restrict (U : Set 𝔼),
      0 ≤ W1p.value (φ : W1p volume U 2) x) →
      0 ≤ energyFormH1 a β c u (φ : W1p volume U 2) +
        ∫ x in U, W1p.value u x * ⟪e x, W1p.gradient (φ : W1p volume U 2) x⟫_ℝ)
    (huM : MemLp (W1p.value u) ⊤ (volume.restrict (U : Set 𝔼))) (hs₀ : s₀ ≤ 0)
    (hu0 : ∀ᵐ x ∂volume.restrict (U : Set 𝔼), s₀ ≤ W1p.value u x)
    (hwv : W1p.value w =ᵐ[volume.restrict (U : Set 𝔼)] fun x => W1p.value u x - s₀)
    (hwg : W1p.gradient w = W1p.gradient u)
    (hvv : W1p.value v =ᵐ[volume.restrict (U : Set 𝔼)]
      fun x => Real.exp (H x) * W1p.value w x)
    (hvg : W1p.gradient v =ᵐ[volume.restrict (U : Set 𝔼)] fun x =>
      Real.exp (H x) • W1p.gradient w x + W1p.value w x • ∇ (fun z => Real.exp (H z)) x)
    (hgψ : (fun x => ∇ (fun z => Real.exp (H z)) x) =ᵐ[volume.restrict (U : Set 𝔼)]
      fun x => Real.exp (H x) • G x) :
    ∀ φ : W1p0 volume U 2, (∀ᵐ x ∂volume.restrict (U : Set 𝔼),
      0 ≤ W1p.value (φ : W1p volume U 2) x) →
      0 ≤ energyFormH1 (fun x => Real.exp (-H x) • a x)
        (fun x => Real.exp (-H x) • (β x - σ x))
        (fun x => max (Real.exp (-H x) * (c x - ⟪β x - σ x, G x⟫_ℝ)) 0) v
        (φ : W1p volume U 2) := by
  intro φ hφ
  have : IsFiniteMeasure (volume.restrict (U : Set 𝔼)) := isFiniteMeasure_restrict.2 hfin
  obtain ⟨qs, hpq, S, hsob⟩ := exists_inv_add_inv_eq_and_forall_eLpNorm_value_le_of_measure_ne_top
    (mu := volume) (Omega := U) hfin hq2 (by simpa using hqn)
  obtain ⟨hr, hr1, hrn⟩ := coe_toNNReal_div_two_and_one_lt_and_finrank_mul_sub_lt (n := n) hq2 hqn
  have hcr : MemLp c (q / 2).toNNReal (volume.restrict (U : Set 𝔼)) := by
    rw [hr]
    exact hcq
  have hφs := W1p.memLp_value_of_eLpNorm_le (hsob _ φ.property)
  have hdrift := integrable_inner_gradient_mul_value (beta := 0) (d := fun x => ‖β x‖)
    hβ.aestronglyMeasurable hβ.norm (fun x _ => by simp) hpq u hφs
  have hmass := W1p0.integrable_mul_value_of_memLp hfin hr1 hrn (hcr.fun_mul huM) φ
  have heφ := memLp_inner_gradient hetop (φ : W1p volume U 2)
  have hσφ := memLp_inner_gradient hσtop (φ : W1p volume U 2)
  have hflux := (Lp.memLp (W1p.value u)).integrable_mul heφ
  have hsignI := (W1p0.integrable_mul_value_of_memLp hfin hr1 hrn hcr φ).add
    (heφ.integrable one_le_two)
  have hσ1 := ((Lp.memLp (W1p.value u)).sub (memLp_const s₀)).integrable_mul hσφ
  have hσ2 := (memLp_inner_gradient hσtop u).integrable_mul
    (Lp.memLp (W1p.value (φ : W1p volume U 2)))
  have h1 := hu φ hφ
  rw [energyFormH1_eq_principal_add_setIntegral_of_integrable hprin hdrift hmass] at h1
  have hsplit : ∫ x in U, (⟪β x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x) *
      W1p.value (φ : W1p volume U 2) x =
        (∫ x in U, ⟪β x, W1p.gradient u x⟫_ℝ * W1p.value (φ : W1p volume U 2) x) +
          ∫ x in U, c x * W1p.value u x * W1p.value (φ : W1p volume U 2) x := by
    rw [← integral_add hdrift hmass]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [hsplit] at h1
  have hdiv :=
    W1p.setIntegral_value_mul_inner_gradient_add_setIntegral_inner_gradient_mul_value_eq_zero
      hσtop hdivσ w φ
  rw [hwg] at hdiv
  have hdiv' : (∫ x in U, (W1p.value u x - s₀) *
      ⟪σ x, W1p.gradient (φ : W1p volume U 2) x⟫_ℝ) +
      ∫ x in U, ⟪σ x, W1p.gradient u x⟫_ℝ * W1p.value (φ : W1p volume U 2) x = 0 := by
    rw [← hdiv]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hwv] with x hx
    rw [hx]
  refine energyFormH1_exp_mul_nonneg hs₀ hσ φ hu0 ?_ ?_ hφ hprin hdrift hmass hflux hsignI
    hσ1 hσ2 hdiv' (by linarith) (hsign φ hφ)
  · filter_upwards [hvv, hwv] with x h1 h2
    rw [h1, h2]
  · filter_upwards [hvg, hwv, hgψ] with x h1 h2 h3
    rw [h1, hwg, h2, h3, smul_add, smul_comm (W1p.value u x - s₀)]

/-- A linear lower bound `ε t ≤ e^h d` with `ε, t > 0` and `h ≤ M` gives `ε e^{-M} t ≤ d`. -/
private theorem mul_exp_neg_mul_le_of_mul_le_exp_mul {ε t h d M : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (hhM : h ≤ M) (hle : ε * t ≤ Real.exp h * d) : ε * Real.exp (-M) * t ≤ d := by
  have hd : 0 < d := pos_of_mul_pos_right ((mul_pos hε ht).trans_le hle) (Real.exp_pos h).le
  calc ε * Real.exp (-M) * t = Real.exp (-M) * (ε * t) := by ring
    _ ≤ Real.exp (-M) * (Real.exp M * d) := mul_le_mul_of_nonneg_left
        (hle.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hhM) hd.le)) (Real.exp_pos _).le
    _ = d := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **Hopf's lemma with a flux term inside the divergence.** Let `B = ball y R ⊆ Ω ⊆ ℝⁿ⁺¹` and
let `x₀` lie on its bounding sphere. Let `a` be uniformly elliptic on `B` with constants `λ, Λ`, not
necessarily symmetric, and `α`-Hölder on `closedBall y R`, let the flux coefficient `e` be
`α`-Hölder on `closedBall y R`, let the drift `β` lie in `L^q(B)` for a finite exponent
`max(2, n + 1) < q < ∞`, and let the zeroth-order coefficient `c` lie in `L^{q/2}(B)` and in the
Morrey space `L^{1, n + γ}(B)` for some `γ > 0`. Suppose the weak sign condition
`∫_B c φ + ⟪e, ∇φ⟫ ≥ 0` for every nonnegative `φ ∈ H¹₀(B)`, that is `-∂ᵢeⁱ + c ≥ 0` weakly. Let
`u ∈ H¹(Ω)` be a weak supersolution of `-∂ᵢ(aⁱʲ ∂ⱼu + eⁱ u) + βⁱ ∂ᵢu + c u ≥ 0`, in the sense
that `energyFormH1 a β c u φ + ∫_Ω u ⟪e, ∇φ⟫ ≥ 0` for every nonnegative `φ ∈ H¹₀(Ω)`, equal almost
everywhere on `B` to a function `g` continuous on `closedBall y R` with `g x₀ < g x` for every
`x ∈ B` and `g x₀ ≤ 0`. Then, with `ν = (x₀ - y) / R` the outer unit normal of `B` at `x₀`,
`ε t ≤ g (x₀ - t ν) - g x₀` for some `ε > 0` and all small `t > 0`.

In Rosales's sign convention, whose operator is `∂ᵢ(aⁱʲ ∂ⱼu + bⁱ u) + cⁱ ∂ᵢu + d u`, the
coefficients here are `e = b`, `β = -c` and `c = -d`, and the sign condition is his weak
non-positivity of `(b, d)`; this is his Theorem 4.1 for a ball, without the symmetry of `a` at the
boundary point, except that `q > 2` is also required, which matters only in dimension one. -/
theorem exists_pos_mul_le_sub_of_forall_energyFormH1_add_setIntegral_flux_nonneg {Ω : Opens 𝔼}
    {u : W1p volume Ω 2} {a : 𝔼 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {β e : 𝔼 → 𝔼}
    {c g : 𝔼 → ℝ} {y x₀ : 𝔼} {R lam Lam : ℝ} {α γ Ka Ke : ℝ≥0} {q : ℝ≥0∞} (hα : 0 < α)
    (hR : 0 < R) (hx₀ : x₀ ∈ sphere y R) (hB : ball y R ⊆ Ω)
    (hell : UniformlyEllipticOn (ball y R) a lam Lam)
    (hhol : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closedBall y R))
    (he : HolderOnWith Ke α e (closedBall y R))
    (hβ : MemLp β q (volume.restrict (ball y R))) (hq2 : 2 < q) (hqn : (n : ℝ) + 1 < q.toReal)
    (hcq : MemLp c (q / 2) (volume.restrict (ball y R)))
    (hγ : 0 < γ) (hcM : morreyNormPow volume (ball y R) 1 (n + γ) c ≠ ⊤)
    (hsign : ∀ φ : W1p0 volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2,
      (∀ᵐ x ∂volume.restrict (ball y R),
        0 ≤ W1p.value (φ : W1p volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2) x) →
      0 ≤ ∫ x in ball y R,
        c x * W1p.value (φ : W1p volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2) x +
        ⟪e x, W1p.gradient (φ : W1p volume (⟨ball y R, isOpen_ball⟩ : Opens 𝔼) 2) x⟫_ℝ)
    (hu : ∀ φ : W1p0 volume Ω 2, (∀ᵐ x ∂volume.restrict (Ω : Set 𝔼),
      0 ≤ W1p.value (φ : W1p volume Ω 2) x) →
      0 ≤ energyFormH1 a β c u (φ : W1p volume Ω 2) +
        ∫ x in Ω, W1p.value u x * ⟪e x, W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ)
    (hg : ContinuousOn g (closedBall y R))
    (hug : W1p.value u =ᵐ[volume.restrict (ball y R)] g)
    (hmin : ∀ x ∈ ball y R, g x₀ < g x) (hg₀ : g x₀ ≤ 0) :
    ∃ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ε * t ≤ g (x₀ - t • (R⁻¹ • (x₀ - y))) - g x₀ := by
  set U : Opens 𝔼 := ⟨ball y R, isOpen_ball⟩
  have hUΩ : U ≤ Ω := hB
  have hUm : MeasurableSet (U : Set 𝔼) := measurableSet_ball
  have hfin : volume (U : Set 𝔼) ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (U : Set 𝔼)) := isFiniteMeasure_restrict.2 hfin
  have hellc : UniformlyEllipticOn (closedBall y R) a lam Lam := by
    have h := hell.closure_of_continuousOn
      (by rw [closure_ball y hR.ne']; exact hhol.continuousOn hα)
    rwa [closure_ball y hR.ne'] at h
  -- The weight `H`, with `∇H = G`, `a G - e` of weak divergence zero.
  obtain ⟨H, G, KH, MG, hHlip, hGc, hGb, hHG, hdivG⟩ :=
    exists_lipschitzOnWith_forall_setIntegral_matrixBilinearForm_eq hα hR hellc hhol he
  obtain ⟨MH, hMH⟩ : ∃ MH, ∀ x ∈ closedBall y R, |H x| ≤ MH := by
    simpa only [Real.norm_eq_abs] using
      (isCompact_closedBall y R).exists_bound_of_continuousOn hHlip.continuousOn
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn hg
  have hHM : ∀ x ∈ closedBall y R, Real.exp (-MH) ≤ Real.exp (-H x) ∧
      Real.exp (-H x) ≤ Real.exp MH := fun x hx => by
    have := abs_le.1 (hMH x hx)
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  set s₀ := g x₀
  set uU : W1p volume U 2 := W1p.restrictL hUΩ u
  have huU : W1p.value uU =ᵐ[volume.restrict (U : Set 𝔼)] g :=
    (W1p.value_restrictL_ae hUΩ u).trans hug
  have hu0 : ∀ᵐ x ∂volume.restrict (U : Set 𝔼), s₀ ≤ W1p.value uU x := by
    filter_upwards [huU, ae_restrict_mem hUm] with x h hx
    rw [h]
    exact (hmin x hx).le
  -- The shifted function `w = u - s₀` and the change of unknown `v = e^H w`.
  set w : W1p volume U 2 := uU - W1p.const s₀
  have hwv : W1p.value w =ᵐ[volume.restrict (U : Set 𝔼)] fun x => W1p.value uU x - s₀ := by
    filter_upwards [W1p.value_sub_ae uU (W1p.const s₀), W1p.value_const_ae (mu := volume)
      (Omega := U) (p := 2) s₀] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hwg : W1p.gradient w = W1p.gradient uU := by
    rw [W1p.gradient_sub, W1p.gradient_const, sub_zero]
  obtain ⟨v, hvv, hvg⟩ := W1p.exists_value_gradient_ae_eq_mul_of_lipschitzOnWith
    ((hHlip.rexp_of_le fun x hx => (le_abs_self _).trans (hMH x hx)).mono ball_subset_closedBall)
    (M := Real.exp MH) (fun x hx => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hMH x (ball_subset_closedBall hx)))) w
  -- `∇ e^H = e^H G` almost everywhere on `B`.
  have hgψ : (fun x => ∇ (fun z => Real.exp (H z)) x) =ᵐ[volume.restrict (U : Set 𝔼)]
      fun x => Real.exp (H x) • G x := by
    have hdiff := (ae_restrict_iff' hUm).2 ((hHlip.mono ball_subset_closedBall).locallyLipschitzOn
      |>.ae_differentiableAt_of_mem (μ := volume) isOpen_ball)
    filter_upwards [hdiff, hHG] with x hx hxG
    rw [← hxG, gradient, gradient, hx.hasFDerivAt.exp.fderiv, map_smul]
  -- The divergence-free field `σ = e - a G`.
  obtain ⟨σ, hσ, hσtop, hdivσ⟩ := exists_memLp_top_forall_setIntegral_inner_gradient_eq_zero
    (hhol.continuousOn hα) (he.continuousOn hα) hGc hdivG
  obtain ⟨Me, hMe⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn (he.continuousOn hα)
  have hetop : MemLp e ⊤ (volume.restrict (U : Set 𝔼)) := memLp_top_of_bound
    (((he.continuousOn hα).mono ball_subset_closedBall).aestronglyMeasurable hUm) Me
    ((ae_restrict_iff' hUm).2 (ae_of_all _ fun x hx => hMe x (ball_subset_closedBall hx)))
  have huM : MemLp (W1p.value uU) ⊤ (volume.restrict (U : Set 𝔼)) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) Mg (by
      filter_upwards [huU, ae_restrict_mem hUm] with x h hx
      rw [h]
      exact hMg x (ball_subset_closedBall hx))
  -- The supersolution inequality for `v`.
  have hv := forall_energyFormH1_exp_mul_nonneg hfin hq2 hqn
    ((hell.mono_set (subset_refl (U : Set 𝔼))).memLp_energyIntegrand_zero_zero (mu := volume)
      (((continuousOn_of_continuousOn_matrixBilinearForm (hhol.continuousOn hα)).mono
        ball_subset_closedBall).aestronglyMeasurable hUm))
    hβ hcq hetop hσ hσtop hdivσ hsign (energyFormH1_restrictL_add_setIntegral_flux_nonneg hUΩ hu)
    huM hg₀ hu0 hwv hwg hvv hvg hgψ
  -- The coefficients of the equation for `v`.
  have hMH0 : 0 ≤ MH := (abs_nonneg _).trans (hMH y (mem_closedBall_self hR.le))
  have hexpM : Real.exp (-MH) ≤ Real.exp MH := Real.exp_le_exp.2 (by linarith)
  have hellv := hell.smul (s := fun x => Real.exp (-H x)) (Real.exp_pos (-MH)) hexpM
    fun x hx => hHM x (ball_subset_closedBall hx)
  set α₁ : ℝ≥0 := min α 1
  have hα₁ : 0 < α₁ := lt_min hα one_pos
  have hHlip' : LipschitzOnWith KH (fun x => -H x) (closedBall y R) :=
    LipschitzOnWith.of_dist_le_mul fun x hx z hz => by
      rw [dist_neg_neg]
      exact hHlip.dist_le_mul x hx z hz
  have hexpH := (hHlip'.rexp_of_le fun x hx => (neg_le_abs (H x)).trans (hMH x hx))
    |>.holderOnWith_of_norm_le (M := (Real.exp MH).toNNReal) (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (hHM x hx).2.trans (Real.le_coe_toNNReal _)) (min_le_right α 1)
  obtain ⟨Kv, hholv⟩ : ∃ Kv, HolderOnWith Kv α₁
      (fun x => matrixBilinearForm (Real.exp (-H x) • a x)) (closedBall y R) := by
    have h := hexpH.smul_of_norm_le
      (hhol.of_le_of_norm_le (D := Lam.toNNReal) (fun x hx =>
        (hellc.opNorm_matrixBilinearForm_le hx).trans (Real.le_coe_toNNReal _))
        (min_le_left _ _) one_pos)
      (Mc := (Real.exp MH).toNNReal) (Mf := Lam.toNNReal)
      (fun x hx => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact (hHM x hx).2.trans (Real.le_coe_toNNReal _))
      (fun x hx => (hellc.opNorm_matrixBilinearForm_le hx).trans (Real.le_coe_toNNReal _))
    refine ⟨_, h.congr fun x _ => ?_⟩
    ext η ξ
    simp only [matrixBilinearForm_smul_apply, _root_.smul_apply, smul_eq_mul]
  have hEm : AEStronglyMeasurable (fun x => Real.exp (-H x)) (volume.restrict (U : Set 𝔼)) :=
    Real.continuous_exp.comp_aestronglyMeasurable
      ((hHlip.continuousOn.mono ball_subset_closedBall).aestronglyMeasurable hUm).neg
  have hEb : ∀ᵐ x ∂volume.restrict (U : Set 𝔼), |Real.exp (-H x)| ≤ Real.exp MH :=
    (ae_restrict_iff' hUm).2 (ae_of_all _ fun x hx => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact (hHM x (ball_subset_closedBall hx)).2)
  have hβσ : MemLp (fun x => β x - σ x) q (volume.restrict (U : Set 𝔼)) :=
    hβ.sub (hσtop.mono_exponent le_top)
  have hβv : MemLp (fun x => Real.exp (-H x) • (β x - σ x)) q (volume.restrict (U : Set 𝔼)) :=
    (hβσ.norm.const_mul (Real.exp MH)).of_le (hEm.smul hβσ.aestronglyMeasurable) (by
      filter_upwards [hEb] with x hx
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_norm,
        abs_of_pos (Real.exp_pos MH)]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  -- The zeroth-order coefficient `c' = (e^{-H} (c - ⟪β - σ, G⟫))⁺`.
  obtain ⟨γ', hγ', hcvq, hMv⟩ := exists_pos_memLp_and_morreyNormPow_max_mul_sub_inner_ne_top hR
    hqn hEm hEb ((hGc.mono ball_subset_closedBall).aestronglyMeasurable hUm)
    ((ae_restrict_iff' hUm).2 (ae_of_all _ fun x hx => hGb x (ball_subset_closedBall hx)))
    hβσ hcq hγ hcM
  -- Hopf's lemma for `v`, whose minimum `0` over `B` is attained at `x₀`.
  have hgv : ContinuousOn (fun x => Real.exp (H x) * (g x - s₀)) (closedBall y R) :=
    (Real.continuous_exp.comp_continuousOn hHlip.continuousOn).mul (hg.sub continuousOn_const)
  have hugv : W1p.value v =ᵐ[volume.restrict (ball y R)]
      fun x => Real.exp (H x) * (g x - s₀) := by
    filter_upwards [hvv, hwv, huU] with x h1 h2 h3
    rw [h1, h2, h3]
  obtain ⟨ε, hε, δ', hδ', hlin⟩ := exists_pos_mul_le_sub_of_forall_energyFormH1_nonneg_of_memLp
    (Ω := U) hα₁ hR hx₀ le_rfl hellv hholv hβv hq2 hqn hcvq (fun _ _ => le_max_right _ _) hγ' hMv
    hv hgv hugv (fun x hx => by
      simp only [s₀, sub_self, mul_zero]
      exact mul_pos (Real.exp_pos _) (sub_pos.2 (hmin x hx)))
    (fun x _ => by simp [s₀])
  refine ⟨ε * Real.exp (-MH), by positivity, min δ' R, lt_min hδ' hR, fun t ht => ?_⟩
  have hlt := hlin t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  simp only [s₀, sub_self, mul_zero, sub_zero] at hlt
  -- The point `x₀ - t ν` lies in the closed ball, where `H ≤ MH`.
  have hz : x₀ - t • (R⁻¹ • (x₀ - y)) ∈ closedBall y R := by
    have htR : t * R⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hR]
      exact (ht.2.trans_le (min_le_right _ _)).le
    convert (convex_closedBall y R).add_smul_sub_mem (sphere_subset_closedBall hx₀)
      (mem_closedBall_self hR.le) ⟨by have := ht.1; positivity, htR⟩ using 1
    module
  exact mul_exp_neg_mul_le_of_mul_le_exp_mul hε ht.1 ((le_abs_self _).trans (hMH _ hz)) hlt

end Flux

end PDE

end TauCeti
