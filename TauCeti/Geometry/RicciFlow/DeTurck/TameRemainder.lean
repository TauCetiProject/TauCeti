/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.DeTurck.Regularity
import TauCeti.Analysis.Holder.Jet.Bounds

/-!
# Quantitative bounds for the Ricci–DeTurck remainder

The estimates use the entrywise supremum matrix norms from `Matrix.Norms.Elementwise`,
with supremum norms over the jet directions and across the product of the first two slots.
The constants are stated for this choice of norms.

The scalar principal-part identity yields a difference estimate for the source
after subtracting the frozen principal operator. Only the lower jet is confined
to a compact set. In particular the coefficient of the highest derivative
difference can be made small near the reference metric.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

noncomputable section

open scoped ContDiff Matrix.Norms.Elementwise Topology
open Set

namespace TauCeti.RicciDeTurck

open TauCeti.Manifold MetricTwoJet Matrix

variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]

/-- The full source with the current second jet set to zero. The reference
second jet is retained. -/
def lowerJetSource (background : MetricTwoJet ι) (p : MetricLowerJet ι) : Matrix ι ι ℝ :=
  fun i j ↦ ricciDeTurckOfJet background (ofLowerJet p 0) i j

/-- The lower-order source evaluates the full source at zero current second jet. -/
@[simp] theorem lowerJetSource_apply (background : MetricTwoJet ι) (p : MetricLowerJet ι)
    (i j : ι) :
    lowerJetSource background p i j = ricciDeTurckOfJet background (ofLowerJet p 0) i j := (rfl)

/-- The lower-order source at a projected jet retains only its value and first derivative. -/
theorem lowerJetSource_lowerJet (background q : MetricTwoJet ι) :
    lowerJetSource background q.lowerJet = ricciDeTurckOfJet background (eraseSecondJet q) := by
  funext i j
  rw [lowerJetSource_apply, ofLowerJet_lowerJet_zero]

/-- The actual lower-order source is smooth on the nonsingular locus. -/
theorem contDiffAt_lowerJetSource {n : ℕ∞ω} (background : MetricTwoJet ι)
    (p : MetricLowerJet ι) (hp : p.1.det ≠ 0) :
    ContDiffAt ℝ n (lowerJetSource background) p := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact ContDiffAt.ricciDeTurckOfJet_of_backgroundChristoffel
    (q := fun p : MetricLowerJet ι ↦ ofLowerJet p 0)
    (background := fun _ ↦ background) (fun _ _ ↦ by simp only [ofLowerJet_value]; fun_prop)
    (by simpa only [ofLowerJet_value] using hp)
    (fun _ _ _ ↦ by simp only [ofLowerJet_first]; fun_prop)
    (fun _ _ _ _ ↦ by simp only [ofLowerJet_second]; exact contDiffAt_const)
    (fun _ _ _ ↦ contDiffAt_const) (fun _ _ _ _ ↦ contDiffAt_const) i j

/-- On a compact nonsingular lower-jet region, both the inverse metric and the
lower-order source have finite Lipschitz constants. Convexity of the region is
unnecessary because both functions are smooth in ambient neighborhoods. -/
theorem exists_lowerJet_lipschitzOnWith (background : MetricTwoJet ι)
    {K : Set (MetricLowerJet ι)} (hK : IsCompact K)
    (hn : ∀ p ∈ K, p.1.det ≠ 0) :
    ∃ LI L₀ : NNReal, LipschitzOnWith LI (fun p : MetricLowerJet ι ↦ p.1⁻¹) K ∧
      LipschitzOnWith L₀ (lowerJetSource background) K := by
  have hi (p : MetricLowerJet ι) (hp : p ∈ K) :
      ContDiffAt ℝ 1 (fun q : MetricLowerJet ι ↦ q.1⁻¹) p :=
    contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦
      ContDiffAt.matrix_inv_apply (fun _ _ ↦ by fun_prop) (hn p hp) i j
  obtain ⟨LI, hI⟩ := hK.exists_lipschitzOnWith_of_contDiffAt hi
  obtain ⟨L₀, hL⟩ := hK.exists_lipschitzOnWith_of_contDiffAt fun p hp ↦
    contDiffAt_lowerJetSource background p (hn p hp)
  exact ⟨LI, L₀, hI, hL⟩

/-- The remainder obtained by subtracting the principal operator with the
inverse coefficient matrix frozen at the reference metric. -/
def fixedPrincipalRemainder (background : MetricTwoJet ι) (p : MetricLowerJet ι)
    (Q : ι → ι → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of (fun i j ↦ ricciDeTurckOfJet background (ofLowerJet p Q) i j) -
    secondJetContraction background.value⁻¹ Q

/-- The fixed remainder subtracts the reference principal contraction from the full source. -/
theorem fixedPrincipalRemainder_def (background : MetricTwoJet ι) (p : MetricLowerJet ι)
    (Q : ι → ι → Matrix ι ι ℝ) :
    fixedPrincipalRemainder background p Q =
      Matrix.of (fun i j ↦ ricciDeTurckOfJet background (ofLowerJet p Q) i j) -
        secondJetContraction background.value⁻¹ Q := (rfl)

/-- When the metric value is symmetric and the second jet is symmetric in both index pairs,
the exact remainder splits into a second-derivative contraction and the lower-order source. -/
theorem fixedPrincipalRemainder_eq (background : MetricTwoJet ι) (p : MetricLowerJet ι)
    (Q : ι → ι → Matrix ι ι ℝ) (hp : p.1.IsSymm)
    (hQm : ∀ a b i j, Q a b i j = Q a b j i)
    (hQd : ∀ a b i j, Q a b i j = Q b a i j) :
    fixedPrincipalRemainder background p Q =
      secondJetContraction (p.1⁻¹ - background.value⁻¹) Q + lowerJetSource background p := by
  have hprincipal :
      Matrix.of (fun i j ↦ ricciDeTurckOfJet background (ofLowerJet p Q) i j) =
        secondJetContraction p.1⁻¹ Q + lowerJetSource background p := by
    ext i j
    simpa only [Matrix.of_apply, Matrix.add_apply, ofLowerJet_value, ofLowerJet_second,
      eraseSecondJet_ofLowerJet, lowerJetSource_apply] using
      ricciDeTurckOfJet_eq_principal_add background (ofLowerJet p Q)
        (by simpa only [ofLowerJet_value] using hp)
        (by simpa only [ofLowerJet_second] using hQm)
        (by simpa only [ofLowerJet_second] using hQd) i j
  rw [fixedPrincipalRemainder_def, hprincipal, map_sub, sub_apply]
  abel

/-- The difference of exact remainders separates the highest-jet difference,
the change in the inverse coefficient and the lower-order difference. -/
theorem fixedPrincipalRemainder_sub (background : MetricTwoJet ι) (p q : MetricLowerJet ι)
    (Q S : ι → ι → Matrix ι ι ℝ) (hp : p.1.IsSymm) (hq : q.1.IsSymm)
    (hQm : ∀ a b i j, Q a b i j = Q a b j i)
    (hQd : ∀ a b i j, Q a b i j = Q b a i j)
    (hSm : ∀ a b i j, S a b i j = S a b j i)
    (hSd : ∀ a b i j, S a b i j = S b a i j) :
    fixedPrincipalRemainder background p Q - fixedPrincipalRemainder background q S =
      secondJetContraction (p.1⁻¹ - background.value⁻¹) (Q - S) +
        secondJetContraction (p.1⁻¹ - q.1⁻¹) S +
          (lowerJetSource background p - lowerJetSource background q) := by
  rw [fixedPrincipalRemainder_eq background p Q hp hQm hQd,
    fixedPrincipalRemainder_eq background q S hq hSm hSd]
  simp only [map_sub, sub_apply]
  abel

/-- A mixed estimate for the remainder. No uniform upper bound is imposed on
either second jet. -/
theorem norm_fixedPrincipalRemainder_sub_le (background : MetricTwoJet ι)
    (p q : MetricLowerJet ι) (Q S : ι → ι → Matrix ι ι ℝ)
    (hp : p.1.IsSymm) (hq : q.1.IsSymm)
    (hQm : ∀ a b i j, Q a b i j = Q a b j i)
    (hQd : ∀ a b i j, Q a b i j = Q b a i j)
    (hSm : ∀ a b i j, S a b i j = S a b j i)
    (hSd : ∀ a b i j, S a b i j = S b a i j) {LI L₀ : NNReal}
    (hI : ‖p.1⁻¹ - q.1⁻¹‖ ≤ (LI : ℝ) * ‖p - q‖)
    (hL : ‖lowerJetSource background p - lowerJetSource background q‖ ≤ (L₀ : ℝ) * ‖p - q‖) :
    ‖fixedPrincipalRemainder background p Q - fixedPrincipalRemainder background q S‖ ≤
      (Fintype.card ι : ℝ) ^ 2 * ‖p.1⁻¹ - background.value⁻¹‖ * ‖Q - S‖ +
        ((L₀ : ℝ) + (Fintype.card ι : ℝ) ^ 2 * (LI : ℝ) * ‖S‖) * ‖p - q‖ := by
  rw [fixedPrincipalRemainder_sub background p q Q S hp hq hQm hQd hSm hSd]
  calc
    _ ≤ (‖secondJetContraction (p.1⁻¹ - background.value⁻¹) (Q - S)‖ +
        ‖secondJetContraction (p.1⁻¹ - q.1⁻¹) S‖) +
          ‖lowerJetSource background p - lowerJetSource background q‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ((Fintype.card ι : ℝ) ^ 2 * ‖p.1⁻¹ - background.value⁻¹‖ * ‖Q - S‖ +
        (Fintype.card ι : ℝ) ^ 2 * ((LI : ℝ) * ‖p - q‖) * ‖S‖) + (L₀ : ℝ) * ‖p - q‖ := by
      refine add_le_add (add_le_add (norm_secondJetContraction_le _ _) ?_) hL
      exact (norm_secondJetContraction_le _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI (sq_nonneg _)) (norm_nonneg S))
    _ = _ := by ring

/-- Compact lower-jet regions containing the reference jet admit uniform mixed
estimates. The top-order coefficient vanishes at the reference. -/
theorem exists_norm_fixedPrincipalRemainder_sub_le (background : MetricTwoJet ι)
    {K : Set (MetricLowerJet ι)} (hK : IsCompact K) (hn : ∀ p ∈ K, p.1.det ≠ 0)
    (hbase : background.lowerJet ∈ K) :
    ∃ LI L₀ : NNReal, ∀ p ∈ K, ∀ q ∈ K, p.1.IsSymm → q.1.IsSymm →
      ∀ Q S : ι → ι → Matrix ι ι ℝ,
      (∀ a b i j, Q a b i j = Q a b j i) → (∀ a b i j, Q a b i j = Q b a i j) →
      (∀ a b i j, S a b i j = S a b j i) → (∀ a b i j, S a b i j = S b a i j) →
      ‖fixedPrincipalRemainder background p Q - fixedPrincipalRemainder background q S‖ ≤
        ((Fintype.card ι : ℝ) ^ 2 * (LI : ℝ) * ‖p - background.lowerJet‖) *
          ‖Q - S‖ + ((L₀ : ℝ) + (Fintype.card ι : ℝ) ^ 2 * (LI : ℝ) * ‖S‖) * ‖p - q‖ := by
  obtain ⟨LI, L₀, hI, hL⟩ := exists_lowerJet_lipschitzOnWith background hK hn
  refine ⟨LI, L₀, ?_⟩
  intro p hp q hq hps hqs Q S hQm hQd hSm hSd
  have hi : ‖p.1⁻¹ - q.1⁻¹‖ ≤ (LI : ℝ) * ‖p - q‖ := by
    simpa only [dist_eq_norm] using hI.dist_le_mul p hp q hq
  have hl : ‖lowerJetSource background p - lowerJetSource background q‖ ≤
      (L₀ : ℝ) * ‖p - q‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul p hp q hq
  have hb : ‖p.1⁻¹ - background.value⁻¹‖ ≤
      (LI : ℝ) * ‖p - background.lowerJet‖ := by
    simpa only [dist_eq_norm, lowerJet_fst] using hI.dist_le_mul p hp _ hbase
  refine (norm_fixedPrincipalRemainder_sub_le background p q Q S hps hqs
    hQm hQd hSm hSd hi hl).trans ?_
  refine add_le_add_left ?_ _
  calc
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * ((LI : ℝ) *
        ‖p - background.lowerJet‖) * ‖Q - S‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- The exact perturbation forcing after subtracting the reference principal
operator on the perturbation `g - g₀`, rather than on `g` itself. -/
def perturbationRemainder (background : MetricTwoJet ι) (dp : MetricLowerJet ι)
    (DQ : ι → ι → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of (fun i j ↦ ricciDeTurckOfJet background
    (ofLowerJet (background.lowerJet + dp) (background.second + DQ)) i j) -
      secondJetContraction background.value⁻¹ DQ

/-- The perturbation remainder subtracts the reference contraction on the second-jet
perturbation from the source at the perturbed jet. -/
theorem perturbationRemainder_def (background : MetricTwoJet ι) (dp : MetricLowerJet ι)
    (DQ : ι → ι → Matrix ι ι ℝ) :
    perturbationRemainder background dp DQ =
      Matrix.of (fun i j ↦ ricciDeTurckOfJet background
        (ofLowerJet (background.lowerJet + dp) (background.second + DQ)) i j) -
          secondJetContraction background.value⁻¹ DQ := (rfl)

/-- The perturbation forcing is smooth on the nonsingular locus, jointly in
the lower and second jet perturbations. -/
theorem contDiffAt_perturbationRemainder {n : ℕ∞ω} (background : MetricTwoJet ι)
    (z : MetricLowerJet ι × (ι → ι → Matrix ι ι ℝ))
    (hz : (background.value + z.1.1).det ≠ 0) :
    ContDiffAt ℝ n (fun z : MetricLowerJet ι × (ι → ι → Matrix ι ι ℝ) ↦
      perturbationRemainder background z.1 z.2) z := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [perturbationRemainder_def, Matrix.sub_apply, Matrix.of_apply]
  apply ContDiffAt.sub
  · refine ContDiffAt.ricciDeTurckOfJet_of_backgroundChristoffel
      (q := fun y : MetricLowerJet ι × (ι → ι → Matrix ι ι ℝ) ↦
        ofLowerJet (background.lowerJet + y.1) (background.second + y.2))
      (background := fun _ ↦ background) ?_ ?_ ?_ ?_ ?_ ?_ i j
    · intro a b
      simp only [ofLowerJet_value, Prod.fst_add, lowerJet_fst, Matrix.add_apply]
      fun_prop
    · simpa only [ofLowerJet_value, Prod.fst_add, lowerJet_fst] using hz
    · intro a b c
      simp only [ofLowerJet_first, Prod.snd_add, lowerJet_snd, Pi.add_apply, Matrix.add_apply]
      fun_prop
    · intro a b c d
      simp only [ofLowerJet_second, Pi.add_apply, Matrix.add_apply]
      fun_prop
    · exact fun _ _ _ ↦ contDiffAt_const
    · exact fun _ _ _ _ ↦ contDiffAt_const
  · simp only [secondJetContraction_apply]
    exact ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦
      contDiffAt_const.mul (by fun_prop)

/-- The forcing for the perturbation differs from the frozen-principal
remainder for the full current jet by a constant reference contraction. -/
theorem perturbationRemainder_eq (background : MetricTwoJet ι) (dp : MetricLowerJet ι)
    (DQ : ι → ι → Matrix ι ι ℝ) :
    perturbationRemainder background dp DQ =
      fixedPrincipalRemainder background (background.lowerJet + dp)
        (background.second + DQ) + secondJetContraction background.value⁻¹ background.second := by
  simp only [perturbationRemainder_def, fixedPrincipalRemainder_def, map_add]
  abel

/-- Subtraction cancels the constant reference contraction. -/
theorem perturbationRemainder_sub (background : MetricTwoJet ι) (dp dq : MetricLowerJet ι)
    (DQ DS : ι → ι → Matrix ι ι ℝ) :
    perturbationRemainder background dp DQ - perturbationRemainder background dq DS =
      fixedPrincipalRemainder background (background.lowerJet + dp)
        (background.second + DQ) -
      fixedPrincipalRemainder background (background.lowerJet + dq)
        (background.second + DS) := by
  rw [perturbationRemainder_eq, perturbationRemainder_eq, add_sub_add_right_eq_sub]

/-- Near any nonsingular symmetric reference jet, the perturbation forcing
obeys a mixed estimate with arbitrarily small highest-order coefficient.
Both perturbed metric values remain nonsingular. -/
theorem exists_norm_perturbationRemainder_sub_le (background : MetricTwoJet ι)
    (hb : background.value.det ≠ 0) (hG : background.value.IsSymm)
    (hBm : ∀ a b i j, background.second a b i j = background.second a b j i)
    (hBd : ∀ a b i j, background.second a b i j = background.second b a i j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ LI L₀ : NNReal,
      (∀ dp : MetricLowerJet ι, ‖dp‖ ≤ r → (background.value + dp.1).det ≠ 0) ∧
      ∀ dp dq : MetricLowerJet ι, dp.1.IsSymm → dq.1.IsSymm → ‖dp‖ ≤ r → ‖dq‖ ≤ r →
      ∀ DQ DS : ι → ι → Matrix ι ι ℝ,
      (∀ a b i j, DQ a b i j = DQ a b j i) → (∀ a b i j, DQ a b i j = DQ b a i j) →
      (∀ a b i j, DS a b i j = DS a b j i) → (∀ a b i j, DS a b i j = DS b a i j) →
      ‖perturbationRemainder background dp DQ - perturbationRemainder background dq DS‖ ≤
        ε * ‖DQ - DS‖ +
          ((L₀ : ℝ) + (Fintype.card ι : ℝ) ^ 2 * (LI : ℝ) * ‖background.second + DS‖) *
            ‖dp - dq‖ := by
  let p₀ : MetricLowerJet ι := background.lowerJet
  have hc : Continuous (fun p : MetricLowerJet ι ↦ p.1.det) :=
    continuous_fst.matrix_det
  have hn : {p : MetricLowerJet ι | p.1.det ≠ 0} ∈ 𝓝 p₀ :=
    (isOpen_ne.preimage hc).mem_nhds (by
      simpa only [mem_preimage, mem_ofPred_eq, p₀, lowerJet_fst] using hb)
  obtain ⟨δ, hδ, hneigh⟩ := Metric.mem_nhds_iff.mp hn
  let r₀ := δ / 2
  have hr₀ : 0 < r₀ := half_pos hδ
  have hball : Metric.closedBall p₀ r₀ ⊆ {p : MetricLowerJet ι | p.1.det ≠ 0} :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hneigh
  obtain ⟨LI, L₀, ht⟩ := exists_norm_fixedPrincipalRemainder_sub_le background
    (isCompact_closedBall p₀ r₀) (fun p hp ↦ hball hp) (Metric.mem_closedBall_self hr₀.le)
  let C : ℝ := (Fintype.card ι : ℝ) ^ 2 * (LI : ℝ)
  have hC : 0 ≤ C := by positivity
  have hden : 0 < 1 + C := by linarith
  let r := min r₀ (ε / (1 + C))
  have hr : 0 < r := lt_min hr₀ (div_pos hε hden)
  have hmem (dp : MetricLowerJet ι) (hdp : ‖dp‖ ≤ r) : p₀ + dp ∈ Metric.closedBall p₀ r₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hdp.trans (min_le_left _ _)
  have hsmall (dp : MetricLowerJet ι) (hdp : ‖dp‖ ≤ r) : C * ‖dp‖ ≤ ε := by
    have hm := (le_div_iff₀ hden).mp (hdp.trans (min_le_right r₀ (ε / (1 + C))))
    nlinarith only [hm, norm_nonneg dp]
  refine ⟨r, hr, LI, L₀, ?_, ?_⟩
  · intro dp hdp
    simpa only [mem_ofPred_eq, p₀, Prod.fst_add, lowerJet_fst] using hball (hmem dp hdp)
  intro dp dq hdps hdqs hdp hdq DQ DS hQm hQd hSm hSd
  have hQm' a b i j : (background.second + DQ) a b i j = (background.second + DQ) a b j i := by
    simp only [Pi.add_apply, Matrix.add_apply, hBm a b i j, hQm a b i j]
  have hQd' a b i j : (background.second + DQ) a b i j = (background.second + DQ) b a i j := by
    simp only [Pi.add_apply, Matrix.add_apply, hBd a b i j, hQd a b i j]
  have hSm' a b i j : (background.second + DS) a b i j = (background.second + DS) a b j i := by
    simp only [Pi.add_apply, Matrix.add_apply, hBm a b i j, hSm a b i j]
  have hSd' a b i j : (background.second + DS) a b i j = (background.second + DS) b a i j := by
    simp only [Pi.add_apply, Matrix.add_apply, hBd a b i j, hSd a b i j]
  have h := ht (p₀ + dp) (hmem dp hdp) (p₀ + dq) (hmem dq hdq)
    (by simpa only [p₀, Prod.fst_add, lowerJet_fst] using hG.add hdps)
    (by simpa only [p₀, Prod.fst_add, lowerJet_fst] using hG.add hdqs)
    (background.second + DQ) (background.second + DS)
    hQm' hQd' hSm' hSd'
  rw [perturbationRemainder_sub]
  simp only [p₀, add_sub_cancel_left, add_sub_add_left_eq_sub] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_right (hsmall dp hdp) (norm_nonneg _)) _)

end TauCeti.RicciDeTurck
