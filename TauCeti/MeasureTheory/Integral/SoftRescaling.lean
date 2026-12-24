/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.MeasureTheory.Integral.BallRadius
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# Soft rescaling at a point of energy concentration

Let `e n ≥ 0` be densities on a ball `B_δ(z)` of a proper metric space whose energies concentrate a
mass `m` at `z`: for small `r > 0`, `∫_{B_r(z)} e n → m + ∫_{B_r(z) \ {z}} f`, as in
`TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le`. In Gromov
compactness the densities are the energy densities of a sequence of pseudoholomorphic curves or
Floer solutions, and `z` is a bubbling point. To find the bubble tree at `z` one rescales the
curves at `z` *softly*: by the factor at which a fixed part `a < m` of the mass is first captured
by a ball, rather than by the factor at which the derivative blows up. The rescaled curves then
carry at most the energy `a` on every unit disc and exactly `a` on the unit disc about the origin,
while the energy outside that disc tends to `m - a` plus the energy of the limit on the punctured
ball. When `m - a` is below the energy threshold for bubbling, no bubble can form outside the unit
disc, and when `a` is less than `m`, the energy of the rescaled curves cannot concentrate at a
single point of the unit disc; these are the two properties used to show that the bubbles of the
rescaled curves form the next level of the tree and that the levels are stable.

This file constructs the scales and centres of a soft rescaling, for densities on a proper metric
space whose spheres are null, as are the spheres of an additive Haar measure on a nontrivial
finite-dimensional normed space (`MeasureTheory.Measure.addHaar_sphere`). It relies on the joint
continuity of the energy `∫_{B_r(x) ∩ s} g` of a ball in its radius and centre
(`TauCeti.continuous_setIntegral_ball_inter`).

* **The first radius capturing a given energy**
  (`TauCeti.exists_setIntegral_ball_inter_eq_and_forall_lt`). If some ball of radius `η` centred
  in a compact set `K` carries energy at least `a > 0`, there is a least radius `ε ∈ (0, η]` at
  which some ball centred in `K` carries energy `a`: below `ε` every ball centred in `K` carries
  less, at `ε` every ball centred in `K` carries at most `a`, and one of them, centred at `c`,
  carries exactly `a`.
* **The first radius in the whole space**
  (`TauCeti.exists_setIntegral_ball_eq_and_forall_le`). For an integrable density of energy more
  than `a` on a proper space, there is a ball of energy exactly `a` such that every ball of the same
  radius carries energy at most `a`.
* **Soft rescaling**
  (`TauCeti.exists_setIntegral_ball_inter_eq_and_le_of_tendsto_setIntegral_ball`). Let
  `0 < a < m` and suppose that the energy of the limit on the punctured ball `B_δ(z) \ {z}` is
  less than `a`. Then there are scales `ε n → 0` and centres `c n → z` such that eventually every
  ball of radius `ε n` centred in `closedBall z δ` carries energy at most `a` in `B_δ(z)`, the ball
  `B_{ε n}(c n)` carries exactly `a`, and the energy of `B_δ(z) \ B_{ε n}(c n)` tends to `m - a`
  plus the energy of the limit on the punctured ball. The proof takes for `ε n` the first radius
  at which a ball of `B_δ(z)` centred in `closedBall z δ` carries energy `a`, and for `c n` such a
  centre. The scales tend to zero because the small balls about `z` eventually carry energy close
  to `m > a`; the centres tend to `z` because a ball away from `z` eventually carries little more
  than the energy of the limit there, which is less than `a`.
* **The masses seen by the rescaled maps.** In a real normed space, if for small `r > 0` the
  energies of the balls `B_{ε n r}(c n + ε n • w)` converge to a mass `m` plus a nonnegative term,
  as they do at a bubbling point `w` of the rescaled maps, then `m ≤ a`
  (`TauCeti.le_of_tendsto_setIntegral_ball_add_smul_of_setIntegral_ball_inter_le`), and `m` is at
  most the limit of the energies of `B_δ(z) \ B_{ε n}(c n)` when `‖w‖ > 1`
  (`TauCeti.le_of_tendsto_setIntegral_ball_add_smul_of_one_lt_norm`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (the soft rescaling at a bubbling point in
  the proof that bubbles connect, Proposition 4.7.1) and Section 5.3 (the iteration of the soft
  rescaling in the proof of Gromov compactness, Theorem 5.3.1).
-/

public section

open Filter Function MeasureTheory Metric Set Topology

namespace TauCeti

section MovingBalls

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- **The first radius capturing a given energy.** Let the spheres of `X` be `μ`-null, `g` be
integrable on `s`, `K` be compact and `a > 0`. If some ball `B_η(x₀)` centred in `K` carries energy
`∫_{B_η(x₀) ∩ s} g ≥ a`, then there is a radius `ε ∈ (0, η]` and a centre `c ∈ K` such that
`B_ε(c)` carries energy exactly `a`, every ball of radius `ε` centred in `K` carries energy at most
`a`, and every ball of radius `r ∈ [0, ε)` centred in `K` carries energy less than `a`. So `ε` is
the least radius at which a ball centred in `K` carries energy `a`. -/
theorem exists_setIntegral_ball_inter_eq_and_forall_lt (hμ : ∀ x r, μ (sphere x r) = 0)
    {g : X → ℝ} {s K : Set X} (hg : IntegrableOn g s μ) (hK : IsCompact K) {a η : ℝ} (ha : 0 < a)
    {x₀ : X} (hx₀ : x₀ ∈ K) (hx₀a : a ≤ ∫ y in ball x₀ η ∩ s, g y ∂μ) :
    ∃ ε ∈ Ioc 0 η, ∃ c ∈ K, ∫ y in ball c ε ∩ s, g y ∂μ = a ∧
      (∀ x ∈ K, ∫ y in ball x ε ∩ s, g y ∂μ ≤ a) ∧
      ∀ r ∈ Ico 0 ε, ∀ x ∈ K, ∫ y in ball x r ∩ s, g y ∂μ < a := by
  -- A ball of radius `η < 0` is empty and carries no energy.
  have hη : 0 ≤ η := le_of_not_gt fun h ↦ ha.not_ge (by simpa [ball_eq_empty.2 h.le] using hx₀a)
  set F : ℝ → X → ℝ := fun r x ↦ ∫ y in ball x r ∩ s, g y ∂μ with hFdef
  have hF : Continuous ↿F := continuous_setIntegral_ball_inter hμ hg
  have hFr (r : ℝ) : Continuous (F r) := hF.comp (continuous_const.prodMk continuous_id)
  -- `G r` is the largest energy of a ball of radius `r` centred in `K`; it is attained.
  set G : ℝ → ℝ := fun r ↦ sSup (F r '' K)
  have hG : Continuous G := hK.continuous_sSup hF
  have hle (r : ℝ) {x : X} (hx : x ∈ K) : F r x ≤ G r :=
    le_csSup (hK.image (hFr r)).bddAbove (mem_image_of_mem _ hx)
  have hmem (r : ℝ) : ∃ c ∈ K, F r c = G r := (hK.image (hFr r)).sSup_mem ⟨F r x₀, x₀, hx₀, rfl⟩
  have hG0 : G 0 = 0 := by
    obtain ⟨c, -, hc⟩ := hmem 0
    rw [← hc, hFdef]
    simp
  -- `ε` is the least radius in `[0, η]` at which `G` reaches `a`.
  set S : Set ℝ := Icc 0 η ∩ {r | a ≤ G r}
  have hηS : η ∈ S := ⟨⟨hη, le_rfl⟩, hx₀a.trans (hle η hx₀)⟩
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hG)
  have hεS : sInf S ∈ S := hSc.csInf_mem ⟨η, hηS⟩ ⟨0, fun r hr ↦ hr.1.1⟩
  have hεη : sInf S ≤ η := csInf_le ⟨0, fun r hr ↦ hr.1.1⟩ hηS
  have hε0 : 0 < sInf S := by
    refine hεS.1.1.lt_of_ne fun h ↦ ?_
    have h2 : a ≤ G (sInf S) := hεS.2
    rw [← h, hG0] at h2
    exact ha.not_ge h2
  have hlt : ∀ r ∈ Ico 0 (sInf S), G r < a := fun r hr ↦ lt_of_not_ge fun h ↦
    hr.2.not_ge (csInf_le ⟨0, fun r hr ↦ hr.1.1⟩ ⟨⟨hr.1, hr.2.le.trans hεη⟩, h⟩)
  have hGε : G (sInf S) = a := by
    refine le_antisymm (le_of_tendsto (x := 𝓝[<] sInf S)
      (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_)
        hεS.2
    filter_upwards [Ico_mem_nhdsLT hε0] with r hr using (hlt r hr).le
  obtain ⟨c, hcK, hc⟩ := hmem (sInf S)
  exact ⟨sInf S, ⟨hε0, hεη⟩, c, hcK, hc.trans hGε, fun x hx ↦ (hle _ hx).trans hGε.le,
    fun r hr x hx ↦ (hle r hx).trans_lt (hlt r hr)⟩

/-- **The first radius capturing a given energy in the whole space.** Let the spheres of the proper
space `X` be `μ`-null, `g ≥ 0` be integrable and `0 < a < ∫ g`. Then there are a radius `ε > 0` and
a centre `c` such that `B_ε(c)` carries energy exactly `a` and every ball of radius `ε` carries
energy at most `a`. For the energy density of a finite-energy pseudoholomorphic plane, the plane
rescaled by `w ↦ c + ε • w` carries energy `a` on the unit disc about the origin and at most `a` on
every unit disc. -/
theorem exists_setIntegral_ball_eq_and_forall_le [ProperSpace X]
    (hμ : ∀ x r, μ (sphere x r) = 0) {g : X → ℝ} (hg : Integrable g μ) (hg0 : ∀ y, 0 ≤ g y) {a : ℝ}
    (ha : 0 < a) (hag : a < ∫ y, g y ∂μ) :
    ∃ ε > 0, ∃ c, ∫ y in ball c ε, g y ∂μ = a ∧ ∀ x, ∫ y in ball x ε, g y ∂μ ≤ a := by
  have : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact ha.not_gt (hag.trans_eq integral_of_isEmpty)
  let x₀ : X := Classical.arbitrary X
  -- All but less than `a` of the energy, and more than `a` of it, lies in a ball `B_R(x₀)`.
  have hlim : Tendsto (fun n : ℕ ↦ ∫ y in ball x₀ n, g y ∂μ) atTop (𝓝 (∫ y, g y ∂μ)) := by
    have h := tendsto_setIntegral_of_monotone (μ := μ) (f := g) (s := fun n : ℕ ↦ ball x₀ n)
      (fun _ ↦ measurableSet_ball) (fun m n hmn ↦ ball_subset_ball (by exact_mod_cast hmn))
      hg.integrableOn
    rwa [iUnion_ball_nat, setIntegral_univ] at h
  obtain ⟨n, hna, hnE⟩ := ((hlim.eventually (lt_mem_nhds hag)).and
    (hlim.eventually (lt_mem_nhds (sub_lt_self (∫ y, g y ∂μ) ha)))).exists
  set R : ℝ := (n : ℝ)
  obtain ⟨ε, hε, c, -, hca, hle, -⟩ := exists_setIntegral_ball_inter_eq_and_forall_lt hμ
    (s := univ) hg.integrableOn (isCompact_closedBall x₀ (2 * R)) ha
    (mem_closedBall_self (by positivity)) (η := R) (by simpa only [inter_univ] using hna.le)
  simp only [inter_univ] at hca hle
  refine ⟨ε, hε.1, c, hca, fun x ↦ ?_⟩
  by_cases hx : x ∈ closedBall x₀ (2 * R)
  · exact hle x hx
  -- A ball of radius `ε ≤ R` centred outside `closedBall x₀ (2 R)` misses `B_R(x₀)`.
  have hsub : ball x ε ⊆ (ball x₀ R)ᶜ := fun y hy hyR ↦ hx <| mem_closedBall.2 <| by
    linarith [dist_triangle_left x x₀ y, mem_ball.1 hy, mem_ball.1 hyR, hε.2]
  have hcompl := integral_add_compl (μ := μ) (measurableSet_ball (x := x₀) (ε := R)) hg
  linarith [setIntegral_mono_set hg.integrableOn (ae_of_all _ hg0) hsub.eventuallySubset]

end MovingBalls

section SoftRescaling

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}

/-- Balls of radii tending to zero that carry energy `a` in `B_δ(z)` have centres tending to `z`
when the limit carries less than `a` on the punctured ball: a ball away from `z` lies in some
`B_δ(z) \ B_ρ(z)`, whose energy tends to that of the limit there. -/
private theorem tendsto_center_of_setIntegral_ball_inter_eq {e : ℕ → X → ℝ} {f : X → ℝ} {z : X}
    {δ m a : ℝ} (hδ : 0 < δ) (he : ∀ n, IntegrableOn (e n) (ball z δ) μ)
    (he0 : ∀ n, ∀ y ∈ ball z δ, 0 ≤ e n y)
    (hpunct : Tendsto (fun r ↦ ∫ y in ball z r \ {z}, f y ∂μ) (𝓝[>] 0) (𝓝 0))
    (hmδ : Tendsto (fun n ↦ ∫ y in ball z δ, e n y ∂μ) atTop
      (𝓝 (m + ∫ y in ball z δ \ {z}, f y ∂μ)))
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r, e n y ∂μ) atTop
      (𝓝 (m + ∫ y in ball z r \ {z}, f y ∂μ)))
    (hfa : ∫ y in ball z δ \ {z}, f y ∂μ < a) {ε : ℕ → ℝ} {c : ℕ → X}
    (hε : ∀ η > 0, ∀ᶠ n in atTop, ε n ≤ η)
    (hc : ∀ᶠ n in atTop, ∫ y in ball (c n) (ε n) ∩ ball z δ, e n y ∂μ = a) :
    Tendsto c atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  -- A radius `ρ ≤ η / 2` such that `B_δ(z) \ B_ρ(z)` eventually carries energy less than `a`.
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∫ y in ball z δ \ {z}, f y ∂μ - ∫ y in ball z r \ {z}, f y ∂μ < a :=
    (tendsto_const_nhds.sub hpunct).eventually (gt_mem_nhds (by simpa using hfa))
  obtain ⟨ρ, hρm, hρa, hρ⟩ :=
    (hm.and (hev.and (Ioc_mem_nhdsGT (lt_min (half_pos hη) hδ)))).exists
  have hdiff : ∀ᶠ n in atTop, ∫ y in ball z δ \ ball z ρ, e n y ∂μ < a := by
    filter_upwards [(hmδ.sub hρm).eventually (gt_mem_nhds (show m + ∫ y in ball z δ \ {z}, f y ∂μ -
      (m + ∫ y in ball z ρ \ {z}, f y ∂μ) < a by linarith))] with n hn
    rwa [setIntegral_sdiff measurableSet_ball (he n)
      (ball_subset_ball (hρ.2.trans (min_le_right _ _)))]
  filter_upwards [hdiff, hε (η / 2) (half_pos hη), hc] with n hn hεn hcn
  refine lt_of_not_ge fun hcz ↦ hn.not_ge ?_
  rw [← hcn]
  refine setIntegral_mono_set ((he n).mono_set sdiff_subset)
    (ae_restrict_of_forall_mem (measurableSet_ball.diff measurableSet_ball)
      fun y hy ↦ he0 n y hy.1) (LE.le.eventuallySubset ?_)
  rintro y ⟨hyc, hyz⟩
  refine ⟨hyz, fun hyρ ↦ ?_⟩
  have h₁ := mem_ball.1 hyc
  have h₂ := mem_ball.1 hyρ
  have h₃ := dist_triangle (c n) y z
  rw [dist_comm] at h₁
  linarith [hρ.2.trans (min_le_left _ _)]

omit [OpensMeasurableSpace X] in
/-- Arbitrarily small balls about a point carrying a mass `m > a` eventually carry energy more
than `a`, since the energy of the limit on the punctured balls tends to zero. -/
private theorem exists_mem_Ioc_eventually_lt_setIntegral_ball {e : ℕ → X → ℝ} {f : X → ℝ}
    {z : X} {δ m a : ℝ} (hδ : 0 < δ)
    (hpunct : Tendsto (fun r ↦ ∫ y in ball z r \ {z}, f y ∂μ) (𝓝[>] 0) (𝓝 0))
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r, e n y ∂μ) atTop
      (𝓝 (m + ∫ y in ball z r \ {z}, f y ∂μ)))
    (ham : a < m) (η : ℝ) (hη : 0 < η) :
    ∃ r ∈ Ioc 0 (min η δ), ∀ᶠ n in atTop, a < ∫ y in ball z r, e n y ∂μ := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), a < m + ∫ y in ball z r \ {z}, f y ∂μ :=
    (tendsto_const_nhds.add hpunct).eventually (lt_mem_nhds (by simpa using ham))
  obtain ⟨r, hrm, hra, hr⟩ := (hm.and (hev.and (Ioc_mem_nhdsGT (lt_min hη hδ)))).exists
  exact ⟨r, hr, hrm.eventually (lt_mem_nhds hra)⟩

/-- **Soft rescaling at a point of energy concentration.** Let the spheres of the proper metric
space `X` be `μ`-null, and let `e n ≥ 0` be densities integrable on `B_δ(z)` whose energies
concentrate a mass `m` at `z`: `∫_{B_r(z)} e n → m + ∫_{B_r(z) \ {z}} f` for `r = δ` and for all
small `r > 0`, with `f` integrable on `B_δ(z) \ {z}`. Let `0 < a < m` with
`∫_{B_δ(z) \ {z}} f < a`. Then there are scales `ε n → 0⁺` and centres `c n → z` such that the
energy of `B_δ(z) \ B_{ε n}(c n)` tends to `m + ∫_{B_δ(z) \ {z}} f - a` and, eventually,
`c n ∈ closedBall z δ`, the ball `B_{ε n}(c n)` carries energy exactly `a` in `B_δ(z)`, and every
ball of radius `ε n` centred in `closedBall z δ` carries energy at most `a` in `B_δ(z)`.

For maps of a domain of `ℂ` with these energy densities, whose energy is conformally invariant,
the maps rescaled by `w ↦ c n + ε n • w` therefore carry energy `a` on the unit disc about the
origin, at most `a` on every unit disc of their domain, and asymptotically
`m + ∫_{B_δ(z) \ {z}} f - a` outside the unit disc. -/
theorem exists_setIntegral_ball_inter_eq_and_le_of_tendsto_setIntegral_ball [ProperSpace X]
    (hμ : ∀ x r, μ (sphere x r) = 0) {e : ℕ → X → ℝ} {f : X → ℝ} {z : X} {δ m a : ℝ}
    (hδ : 0 < δ) (he : ∀ n, IntegrableOn (e n) (ball z δ) μ)
    (he0 : ∀ n, ∀ y ∈ ball z δ, 0 ≤ e n y) (hf : IntegrableOn f (ball z δ \ {z}) μ)
    (hmδ : Tendsto (fun n ↦ ∫ y in ball z δ, e n y ∂μ) atTop
      (𝓝 (m + ∫ y in ball z δ \ {z}, f y ∂μ)))
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r, e n y ∂μ) atTop
      (𝓝 (m + ∫ y in ball z r \ {z}, f y ∂μ)))
    (ha : 0 < a) (ham : a < m) (hfa : ∫ y in ball z δ \ {z}, f y ∂μ < a) :
    ∃ (ε : ℕ → ℝ) (c : ℕ → X), Tendsto ε atTop (𝓝[>] 0) ∧ Tendsto c atTop (𝓝 z) ∧
      Tendsto (fun n ↦ ∫ y in ball z δ \ ball (c n) (ε n), e n y ∂μ) atTop
        (𝓝 (m + ∫ y in ball z δ \ {z}, f y ∂μ - a)) ∧
      ∀ᶠ n in atTop, c n ∈ closedBall z δ ∧ ∫ y in ball (c n) (ε n) ∩ ball z δ, e n y ∂μ = a ∧
        ∀ x ∈ closedBall z δ, ∫ y in ball x (ε n) ∩ ball z δ, e n y ∂μ ≤ a := by
  have hK : IsCompact (closedBall z δ) := isCompact_closedBall z δ
  have hz : z ∈ closedBall z δ := mem_closedBall_self hδ.le
  have hpunct := tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero hδ hf
  have hsmall := exists_mem_Ioc_eventually_lt_setIntegral_ball hδ hpunct hm ham
  -- For each `n`, the first radius at which a ball centred in `closedBall z δ` carries `a`.
  have hchoice (n : ℕ) : ∃ ε ∈ Ioc 0 δ, ∃ c : X,
      (∃ x ∈ closedBall z δ, a ≤ ∫ y in ball x δ ∩ ball z δ, e n y ∂μ) →
      c ∈ closedBall z δ ∧ ∫ y in ball c ε ∩ ball z δ, e n y ∂μ = a ∧
      (∀ x ∈ closedBall z δ, ∫ y in ball x ε ∩ ball z δ, e n y ∂μ ≤ a) ∧
      ∀ r ∈ Ico 0 ε, ∀ x ∈ closedBall z δ, ∫ y in ball x r ∩ ball z δ, e n y ∂μ < a := by
    by_cases h : ∃ x ∈ closedBall z δ, a ≤ ∫ y in ball x δ ∩ ball z δ, e n y ∂μ
    · obtain ⟨x₀, hx₀, hx₀a⟩ := h
      obtain ⟨ε, hε, c, hc, hca, hle, hlt⟩ :=
        exists_setIntegral_ball_inter_eq_and_forall_lt hμ (he n) hK ha hx₀ hx₀a
      exact ⟨ε, hε, c, fun _ ↦ ⟨hc, hca, hle, hlt⟩⟩
    · exact ⟨δ, ⟨hδ, le_rfl⟩, z, fun h' ↦ absurd h' h⟩
  choose ε hε c hc using hchoice
  have hball (r : ℝ) (hr : r ≤ δ) : ball z r ∩ ball z δ = ball z r :=
    inter_eq_left.2 (ball_subset_ball hr)
  -- The first radius is eventually defined, and eventually smaller than any `η > 0`.
  have hP : ∀ᶠ n in atTop, ∃ x ∈ closedBall z δ, a ≤ ∫ y in ball x δ ∩ ball z δ, e n y ∂μ := by
    obtain ⟨r, hr, hra⟩ := hsmall δ hδ
    filter_upwards [hra] with n hn
    refine ⟨z, hz, hn.le.trans ?_⟩
    rw [inter_self]
    exact setIntegral_mono_set (he n) (ae_restrict_of_forall_mem measurableSet_ball (he0 n))
      (ball_subset_ball (hr.2.trans (min_le_right _ _))).eventuallySubset
  have hεle : ∀ η > 0, ∀ᶠ n in atTop, ε n ≤ η := by
    intro η hη
    obtain ⟨r, hr, hra⟩ := hsmall η hη
    filter_upwards [hra, hP] with n hn hPn
    refine (le_of_not_gt fun hlt ↦ ?_).trans (hr.2.trans (min_le_left _ _))
    have := (hc n hPn).2.2.2 r ⟨hr.1.le, hlt⟩ z hz
    rw [hball r (hr.2.trans (min_le_right _ _))] at this
    exact hn.not_gt this
  have hεtends : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun b hb ↦ .of_forall fun n ↦
      hb.trans (hε n).1, fun b hb ↦ ?_⟩, .of_forall fun n ↦ (hε n).1⟩
    filter_upwards [hεle (b / 2) (half_pos hb)] with n hn
    linarith
  refine ⟨ε, c, hεtends, tendsto_center_of_setIntegral_ball_inter_eq hδ he he0 hpunct hmδ hm hfa
    hεle (hP.mono fun n hn ↦ (hc n hn).2.1), ?_, hP.mono fun n hn ↦ ⟨(hc n hn).1,
    (hc n hn).2.1, (hc n hn).2.2.1⟩⟩
  -- The energy outside `B_{ε n}(c n)` is the energy of `B_δ(z)` minus `a`.
  refine (hmδ.sub_const a).congr' ?_
  filter_upwards [hP] with n hn
  rw [← sdiff_inter_self_eq_sdiff, setIntegral_sdiff (measurableSet_ball.inter measurableSet_ball)
    (he n) inter_subset_right, (hc n hn).2.1]

end SoftRescaling

section RescaledBalls

/-! ### The masses seen by the rescaled maps

After a soft rescaling, the energy of the rescaled maps over the ball `B_r(w)` is the energy of the
original maps over `B_{ε n r}(c n + ε n • w)`. The two lemmas below bound the mass `m` that these
energies leave at a point `w` in the limit: by `a` at every point, since a ball of radius at most
`ε n` carries at most `a`, and by the asymptotic energy outside `B_{ε n}(c n)` at a point outside
the closed unit ball, whose small balls eventually lie outside `B_{ε n}(c n)`. -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [OpensMeasurableSpace V] {μ : Measure V} {e : ℕ → V → ℝ} {f : ℝ → ℝ} {ε : ℕ → ℝ} {c : ℕ → V}
  {z₀ w : V} {δ m : ℝ}

/-- **A rescaled point carries at most the captured energy.** Let `e n ≥ 0` be integrable on
`B_δ(z₀)`, `δ > 0`, let `ε n → 0⁺` and `c n → z₀`, and suppose that eventually every ball of radius
`ε n` centred in `closedBall z₀ δ` carries energy at most `a` in `B_δ(z₀)`, as the soft rescaling
`TauCeti.exists_setIntegral_ball_inter_eq_and_le_of_tendsto_setIntegral_ball` provides. If for all
small `r > 0` the energies of the balls `B_{ε n r}(c n + ε n • w)` converge to `m + f r` with
`f r ≥ 0`, then `m ≤ a`. -/
theorem le_of_tendsto_setIntegral_ball_add_smul_of_setIntegral_ball_inter_le {a : ℝ} (hδ : 0 < δ)
    (he : ∀ n, IntegrableOn (e n) (ball z₀ δ) μ) (he0 : ∀ n, ∀ y ∈ ball z₀ δ, 0 ≤ e n y)
    (hε : Tendsto ε atTop (𝓝[>] 0)) (hc : Tendsto c atTop (𝓝 z₀))
    (hle : ∀ᶠ n in atTop, ∀ x ∈ closedBall z₀ δ, ∫ y in ball x (ε n) ∩ ball z₀ δ, e n y ∂μ ≤ a)
    (hf : ∀ᶠ r in 𝓝[>] 0, 0 ≤ f r)
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (c n + ε n • w) (ε n * r), e n y ∂μ)
      atTop (𝓝 (m + f r))) :
    m ≤ a := by
  obtain ⟨r, ⟨hfr, hmr⟩, hr⟩ := ((hf.and hm).and (Ioc_mem_nhdsGT one_pos)).exists
  have hev : ∀ᶠ n in atTop, ∫ y in ball (c n + ε n • w) (ε n * r), e n y ∂μ ≤ a := by
    filter_upwards [hε.eventually self_mem_nhdsWithin, eventually_ball_add_smul_subset_ball hδ
      (tendsto_nhds_of_tendsto_nhdsWithin hε) hc w 1, hle] with n hn hsub hle
    rw [mul_one] at hsub
    have hsub' : ball (c n + ε n • w) (ε n * r) ⊆ ball (c n + ε n • w) (ε n) ∩ ball z₀ δ :=
      fun y hy ↦ ⟨ball_subset_ball (mul_le_of_le_one_right hn.le hr.2) hy,
        hsub (ball_subset_ball (mul_le_of_le_one_right hn.le hr.2) hy)⟩
    refine (setIntegral_mono_set ((he n).mono_set inter_subset_right)
      (ae_restrict_of_forall_mem (measurableSet_ball.inter measurableSet_ball)
        fun y hy ↦ he0 n y hy.2) hsub'.eventuallySubset).trans
      (hle _ (ball_subset_closedBall (hsub (mem_ball_self (by positivity)))))
  linarith [le_of_tendsto hmr hev]

/-- **A rescaled point outside the unit ball carries at most the outer energy.** Let `e n ≥ 0` be
integrable on `B_δ(z₀)`, `δ > 0`, let `ε n → 0⁺` and `c n → z₀`, and suppose that the energy of
`B_δ(z₀) \ B_{ε n}(c n)` converges to `b`, as for the soft rescaling
`TauCeti.exists_setIntegral_ball_inter_eq_and_le_of_tendsto_setIntegral_ball`. If `1 < ‖w‖` and for
all small `r > 0` the energies of the balls `B_{ε n r}(c n + ε n • w)` converge to `m + f r` with
`f r ≥ 0`, then `m ≤ b`. -/
theorem le_of_tendsto_setIntegral_ball_add_smul_of_one_lt_norm {b : ℝ} (hδ : 0 < δ)
    (he : ∀ n, IntegrableOn (e n) (ball z₀ δ) μ) (he0 : ∀ n, ∀ y ∈ ball z₀ δ, 0 ≤ e n y)
    (hε : Tendsto ε atTop (𝓝[>] 0)) (hc : Tendsto c atTop (𝓝 z₀))
    (hout : Tendsto (fun n ↦ ∫ y in ball z₀ δ \ ball (c n) (ε n), e n y ∂μ) atTop (𝓝 b))
    (hw : 1 < ‖w‖) (hf : ∀ᶠ r in 𝓝[>] 0, 0 ≤ f r)
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (c n + ε n • w) (ε n * r), e n y ∂μ)
      atTop (𝓝 (m + f r))) :
    m ≤ b := by
  have hrad : 0 < min 1 (‖w‖ - 1) := lt_min one_pos (sub_pos.mpr hw)
  obtain ⟨r, ⟨hfr, hmr⟩, hr⟩ := ((hf.and hm).and (Ioo_mem_nhdsGT hrad)).exists
  have hr1 : r < 1 := hr.2.trans_le (min_le_left _ _)
  have hev : ∀ᶠ n in atTop,
      ∫ y in ball (c n + ε n • w) (ε n * r), e n y ∂μ ≤
        ∫ y in ball z₀ δ \ ball (c n) (ε n), e n y ∂μ := by
    filter_upwards [hε.eventually self_mem_nhdsWithin, eventually_ball_add_smul_subset_ball hδ
      (tendsto_nhds_of_tendsto_nhdsWithin hε) hc w 1] with n hn hsub
    rw [mul_one] at hsub
    -- A point of `B_{ε n r}(c n + ε n • w)` is farther than `ε n` from `c n`.
    have hsub' : ball (c n + ε n • w) (ε n * r) ⊆ ball z₀ δ \ ball (c n) (ε n) := by
      intro y hy
      refine ⟨hsub (ball_subset_ball (mul_le_of_le_one_right hn.le hr1.le) hy), fun hyc ↦ ?_⟩
      have h₁ : dist (c n + ε n • w) (c n) = ε n * ‖w‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hn.le]
      have h₂ := dist_triangle (c n + ε n • w) y (c n)
      rw [mem_ball] at hy hyc
      rw [dist_comm] at hy
      have h₃ : ε n * (1 + r) < ε n * ‖w‖ :=
        mul_lt_mul_of_pos_left (by linarith [hr.2.trans_le (min_le_right _ _)]) hn
      nlinarith
    exact setIntegral_mono_set ((he n).mono_set sdiff_subset)
      (ae_restrict_of_forall_mem (measurableSet_ball.diff measurableSet_ball)
        fun y hy ↦ he0 n y hy.1) hsub'.eventuallySubset
  linarith [le_of_tendsto_of_tendsto hmr hout hev, hfr]

end RescaledBalls

end TauCeti
