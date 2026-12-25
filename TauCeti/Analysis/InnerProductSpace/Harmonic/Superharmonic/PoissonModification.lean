/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Superharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MinimumPrinciple
import TauCeti.Analysis.Normed.Module.Ball.Rescale

/-!
# Poisson modification of superharmonic functions

Let `s : ℝⁿ → EReal` be superharmonic on an open set `Ω` containing the closed ball
`closedBall c R`, `n ≠ 0`. Its *Poisson modification* on `ball c R` is the function equal to the
Poisson integral `P_{c,R}[s]` of its values on `sphere c R` inside the open ball and to `s`
elsewhere (`TauCeti.poissonModification`). It is again superharmonic on `Ω`, harmonic on the open
ball and at most `s`, and it is monotone in `s`. Replacing a superharmonic function on a ball by
the harmonic function with the same boundary values is the basic operation of Perron's method:
the lower envelope of a downward directed family of superharmonic functions that is closed under
Poisson modification is harmonic, and this is how greatest harmonic minorants and Perron
solutions are shown to be harmonic.

The boundary values `y ↦ (s y).toReal` are integrable on the sphere
(`TauCeti.IsSuperharmonicOn.integrable_toReal_sphere_comp_add_smul`), because `s` is finite
almost everywhere in the ball. The Poisson inequality
`TauCeti.IsSuperharmonicOn.rescaledBallPoissonIntegral_le` gives `P_{c,R}[s] ≤ s` in the ball,
so the modification lies below `s`. Superharmonicity is a local property
(`TauCeti.isSuperharmonicOn_of_frequently_ballMean_le`), so it is enough to check the
super-mean-value inequality on small balls. Inside the open ball the modification is harmonic.
Outside it, it equals `s` at the centre of the small ball and lies below `s` on the small ball,
so its ball means are at most those of `s`.

The remaining point is lower semicontinuity at the sphere. At a point `ξ` of the sphere and a
level `b < s ξ`, the function `s` exceeds `b` near `ξ`, so a continuous tent function `g` with
peak `b` at `ξ` and the value of a lower bound of `s` away from `ξ` lies below `s` on the
sphere. Its Poisson integral lies below `P_{c,R}[s]` and tends to `g ξ = b` at `ξ`. Hence
`P_{c,R}[s]` eventually exceeds every level below `s ξ` as the point approaches `ξ` through the
ball.

## Main declarations

* `TauCeti.poissonModification`: the Poisson modification of `s` on `ball c R`.
* `TauCeti.poissonModification_of_mem`, `TauCeti.poissonModification_of_notMem`: its values
  inside and outside the open ball.
* `TauCeti.harmonicOnNhd_toReal_poissonModification`: it is harmonic on the open ball.
* `TauCeti.IsSuperharmonicOn.poissonModification_le`: it lies below `s`.
* `TauCeti.IsSuperharmonicOn.poissonModification`: it is superharmonic on `Ω`.
* `TauCeti.IsSuperharmonicOn.poissonModification_mono`: it is monotone in `s`.

## References

* D. H. Armitage, S. J. Gardiner, *Classical Potential Theory*, Springer, 2001, Chapter 3
  (Poisson modification of superharmonic functions).
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter Topology

variable {n : ℕ} {s t : EuclideanSpace ℝ (Fin n) → EReal} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {c x : EuclideanSpace ℝ (Fin n)} {R : ℝ}

open scoped Classical in
/-- The **Poisson modification** of `s` on the ball `ball c R`: the Poisson integral
`P_{c,R}[s]` of the values of `s` on `sphere c R` inside the open ball, and `s` elsewhere. For `s`
superharmonic near `closedBall c R` it is superharmonic, harmonic in the ball and at most `s`
(`TauCeti.IsSuperharmonicOn.poissonModification`). -/
def poissonModification (s : EuclideanSpace ℝ (Fin n) → EReal) (c : EuclideanSpace ℝ (Fin n))
    (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  if x ∈ ball c R then (rescaledBallPoissonIntegral c R (fun y ↦ (s y).toReal) x : EReal)
  else s x

/-- Inside the ball, the Poisson modification is the Poisson integral of the boundary values. -/
@[simp]
theorem poissonModification_of_mem (hx : x ∈ ball c R) :
    poissonModification s c R x = rescaledBallPoissonIntegral c R (fun y ↦ (s y).toReal) x := by
  simp [poissonModification, hx]

/-- Outside the open ball, the Poisson modification is the function itself. -/
@[simp]
theorem poissonModification_of_notMem (hx : x ∉ ball c R) : poissonModification s c R x = s x := by
  simp [poissonModification, hx]

/-- **The Poisson modification is harmonic in the ball.** It is real-valued there, and its real
part is harmonic on `ball c R`. -/
theorem harmonicOnNhd_toReal_poissonModification (s : EuclideanSpace ℝ (Fin n) → EReal)
    (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    HarmonicOnNhd (fun x ↦ (poissonModification s c R x).toReal) (ball c R) := by
  intro x hx
  refine (harmonicAt_congr_nhds ?_).1 (harmonicOnNhd_rescaledBallPoissonIntegral c
    (pos_of_mem_ball hx).le (fun y ↦ (s y).toReal) x
      (sphere_disjoint_ball.symm.subset_compl_right hx))
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  rw [poissonModification_of_mem hy, EReal.toReal_coe]

/-- A superharmonic function near `closedBall c R`, `0 < R`, is finite at some point of the open
ball, so its values on the sphere are finite almost everywhere and integrable. -/
private theorem IsSuperharmonicOn.integrable_and_ae_ne_top_sphere (hn : n ≠ 0)
    (hs : IsSuperharmonicOn s Ω) (hΩ : IsOpen Ω) (hR : 0 < R) (hsub : closedBall c R ⊆ Ω) :
    Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (s (c + R • (θ : _))).toReal)
      volume.toSphere ∧
    ∀ᵐ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂volume.toSphere, s (c + R • (θ : _)) ≠ ⊤ := by
  obtain ⟨x₀, hx₀, hfin⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_ball.measure_ne_zero volume ⟨c, mem_ball_self hR⟩)
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hsub) (hs.ae_ne_top hΩ))
  exact ⟨hs.integrable_toReal_sphere_comp_add_smul hn hsub hx₀ hfin,
    hs.ae_ne_top_sphere_comp_add_smul hn hsub hx₀ hfin⟩

/-- **Lower semicontinuity of the Poisson integral at the sphere.** At a point `ξ` of the sphere,
the Poisson integral of the values of a superharmonic function eventually exceeds every level
below `s ξ` as the point approaches `ξ` through the ball. -/
private theorem IsSuperharmonicOn.eventually_lt_rescaledBallPoissonIntegral (hn : n ≠ 0)
    (hs : IsSuperharmonicOn s Ω) (hΩ : IsOpen Ω) (hsub : closedBall c R ⊆ Ω)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ sphere c R) {a : EReal} (ha : a < s ξ) :
    ∀ᶠ y in 𝓝[ball c R] ξ,
      a < (rescaledBallPoissonIntegral c R (fun y ↦ (s y).toReal) y : EReal) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 hR, nhdsWithin_empty]
    exact eventually_bot
  obtain ⟨hint, hae⟩ := hs.integrable_and_ae_ne_top_sphere hn hΩ hR hsub
  obtain ⟨b, hab, hbs⟩ := EReal.exists_between_coe_real ha
  obtain ⟨m, hm⟩ := hs.exists_forall_coe_le (isCompact_closedBall c R) hsub
  have hξΩ : ξ ∈ Ω := hsub (sphere_subset_closedBall hξ)
  have hev := hs.lowerSemicontinuousOn ξ hξΩ b hbs
  rw [nhdsWithin_eq_nhds.2 (hΩ.mem_nhds hξΩ)] at hev
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hev
  -- A tent function with peak `b` at `ξ`, equal to `k = min m b` at distance at least `δ`.
  set k := min m b
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ max k (b - (b - k) / δ * dist y ξ)
  have hbk : 0 ≤ b - k := sub_nonneg.2 (min_le_right m b)
  have hgc : Continuous g := by fun_prop
  have hgs : ∀ y ∈ sphere c R, (g y : EReal) ≤ s y := by
    intro y hy
    by_cases hyξ : dist y ξ < δ
    · have hgb : g y ≤ b :=
        max_le (min_le_right m b) (sub_le_self _ (by positivity))
      exact (EReal.coe_le_coe_iff.2 hgb).trans (hδb hyξ).le
    · have hgk : g y ≤ k := by
        refine max_le le_rfl ?_
        have : b - k ≤ (b - k) / δ * dist y ξ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          exact mul_le_mul_of_nonneg_left (not_lt.1 hyξ) hbk
        linarith
      exact (EReal.coe_le_coe_iff.2 (hgk.trans (min_le_left m b))).trans
        (hm y (sphere_subset_closedBall hy))
  have hgξ : g ξ = b := by
    simp only [g, dist_self, mul_zero, sub_zero]
    exact max_eq_right (min_le_right m b)
  -- The Poisson integral of `g` tends to `b` at `ξ` and lies below that of `s`.
  have hlim := tendsto_rescaledBallPoissonIntegral hgc.continuousOn hξ
  rw [hgξ] at hlim
  have hgle : ∀ y ∈ ball c R, rescaledBallPoissonIntegral c R g y ≤
      rescaledBallPoissonIntegral c R (fun y ↦ (s y).toReal) y := by
    intro y hy
    refine rescaledBallPoissonIntegral_mono_ae
      ((hgc.comp (by fun_prop)).integrable_of_hasCompactSupport (.of_compactSpace _)) hint
      (hae.mono fun θ hθ ↦ ?_) hy
    have hθs := hgs _ (add_smul_mem_sphere_one hR.le θ.property)
    rw [← EReal.toReal_coe (g _)]
    exact EReal.toReal_le_toReal hθs (EReal.coe_ne_bot _) hθ
  filter_upwards [((continuous_coe_real_ereal.tendsto b).comp hlim).eventually (lt_mem_nhds hab),
    self_mem_nhdsWithin] with y hy hyB
  exact hy.trans_le (EReal.coe_le_coe_iff.2 (hgle y hyB))

/-- **The Poisson modification is lower semicontinuous.** -/
private theorem IsSuperharmonicOn.lowerSemicontinuousOn_poissonModification (hn : n ≠ 0)
    (hs : IsSuperharmonicOn s Ω) (hΩ : IsOpen Ω) (hsub : closedBall c R ⊆ Ω) :
    LowerSemicontinuousOn (poissonModification s c R) Ω := by
  intro x hx a ha
  by_cases hxB : x ∈ ball c R
  · -- Near a point of the open ball, the modification is the continuous Poisson integral.
    have hcont := (continuous_coe_real_ereal.continuousAt).comp
      (harmonicOnNhd_rescaledBallPoissonIntegral c (pos_of_mem_ball hxB).le
        (fun y ↦ (s y).toReal) x (sphere_disjoint_ball.symm.subset_compl_right hxB)).1.continuousAt
    rw [poissonModification_of_mem hxB] at ha
    filter_upwards [nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds ha)),
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxB)] with y hy hyB
    rw [poissonModification_of_mem hyB]
    exact hy
  -- Outside the open ball, the modification is `s` and the Poisson integral exceeds `a` near `x`.
  rw [poissonModification_of_notMem hxB] at ha
  have hP : ∀ᶠ y in 𝓝[ball c R] x,
      a < (rescaledBallPoissonIntegral c R (fun y ↦ (s y).toReal) y : EReal) := by
    by_cases hcl : x ∈ closure (ball c R)
    · have hxS : x ∈ sphere c R :=
        le_antisymm (mem_closedBall.1 (closure_ball_subset_closedBall hcl)) (not_lt.1 hxB)
      exact hs.eventually_lt_rescaledBallPoissonIntegral hn hΩ hsub hxS ha
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hcl]
      exact eventually_bot
  filter_upwards [hs.lowerSemicontinuousOn x hx a ha,
    nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 hP)] with y hys hyP
  by_cases hyB : y ∈ ball c R
  · rw [poissonModification_of_mem hyB]
    exact hyP hyB
  · rwa [poissonModification_of_notMem hyB]

/-- **The Poisson modification lies below the function.** If `s` is superharmonic on a set
containing `closedBall c R` in `ℝⁿ`, `n ≠ 0`, its Poisson modification on `ball c R` is at most
`s` everywhere. -/
theorem IsSuperharmonicOn.poissonModification_le (hn : n ≠ 0) (hs : IsSuperharmonicOn s Ω)
    (hsub : closedBall c R ⊆ Ω) : poissonModification s c R ≤ s := by
  intro x
  by_cases hx : x ∈ ball c R
  · rw [poissonModification_of_mem hx]
    exact hs.rescaledBallPoissonIntegral_le hn hsub hx
  · exact (poissonModification_of_notMem hx).le

/-- **Poisson modification preserves superharmonicity.** If `s` is superharmonic on an open set
`Ω` of `ℝⁿ`, `n ≠ 0`, containing `closedBall c R`, its Poisson modification on `ball c R` is
superharmonic on `Ω`. It is harmonic in the ball
(`TauCeti.harmonicOnNhd_toReal_poissonModification`) and at most `s`
(`TauCeti.IsSuperharmonicOn.poissonModification_le`). -/
theorem IsSuperharmonicOn.poissonModification (hn : n ≠ 0) (hs : IsSuperharmonicOn s Ω)
    (hΩ : IsOpen Ω) (hsub : closedBall c R ⊆ Ω) :
    IsSuperharmonicOn (TauCeti.poissonModification s c R) Ω := by
  have hle := hs.poissonModification_le hn hsub
  refine isSuperharmonicOn_of_frequently_ballMean_le
    (hs.lowerSemicontinuousOn_poissonModification hn hΩ hsub) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    fun x hx ↦ ?_
  · by_cases hxB : x ∈ ball c R
    · rw [poissonModification_of_mem hxB]
      exact EReal.coe_ne_bot _
    · rw [poissonModification_of_notMem hxB]
      exact hs.ne_bot x hx
  · rw [hΩ.interior_eq] at hx
    refine Eventually.frequently ?_
    by_cases hxB : x ∈ ball c R
    · -- In the ball, the modification agrees with a harmonic function.
      have hP : IsSuperharmonicOn (TauCeti.poissonModification s c R) (ball c R) :=
        ((harmonicOnNhd_rescaledBallPoissonIntegral c (pos_of_mem_ball hxB).le
          (fun y ↦ (s y).toReal)).mono sphere_disjoint_ball.symm.subset_compl_right
            |>.isSuperharmonicOn).congr fun y hy ↦ (poissonModification_of_mem hy).symm
      exact hP.eventually_ballMean_le (isOpen_ball.mem_nhds hxB)
    · -- Outside the ball, the modification equals `s` at `x` and lies below `s`.
      filter_upwards [hs.eventually_ballMean_le (hΩ.mem_nhds hx)] with r hr
      rw [poissonModification_of_notMem hxB]
      exact (ballMean_mono fun y _ ↦ hle y).trans hr
  · obtain ⟨y, hy, hfin⟩ := hs.exists_ne_top x hx
    exact ⟨y, hy, ne_top_of_le_ne_top hfin (hle y)⟩

/-- **Poisson modification is monotone.** If `s ≤ t` on an open set `Ω` of `ℝⁿ`, `n ≠ 0`,
containing `closedBall c R`, where both are superharmonic, then their Poisson modifications on
`ball c R` satisfy the same inequality on `Ω`. -/
theorem IsSuperharmonicOn.poissonModification_mono (hn : n ≠ 0) (hs : IsSuperharmonicOn s Ω)
    (ht : IsSuperharmonicOn t Ω) (hΩ : IsOpen Ω) (hsub : closedBall c R ⊆ Ω)
    (hst : ∀ x ∈ Ω, s x ≤ t x) :
    ∀ x ∈ Ω, TauCeti.poissonModification s c R x ≤ TauCeti.poissonModification t c R x := by
  intro x hx
  by_cases hxB : x ∈ ball c R
  · have hR : 0 < R := pos_of_mem_ball hxB
    obtain ⟨hsi, -⟩ := hs.integrable_and_ae_ne_top_sphere hn hΩ hR hsub
    obtain ⟨hti, hae⟩ := ht.integrable_and_ae_ne_top_sphere hn hΩ hR hsub
    rw [poissonModification_of_mem hxB, poissonModification_of_mem hxB, EReal.coe_le_coe_iff]
    refine rescaledBallPoissonIntegral_mono_ae hsi hti (hae.mono fun θ hθ ↦ ?_) hxB
    have hθΩ := hsub (sphere_subset_closedBall (add_smul_mem_sphere_one hR.le θ.property))
    exact EReal.toReal_le_toReal (hst _ hθΩ) (hs.ne_bot _ hθΩ) hθ
  · rw [poissonModification_of_notMem hxB, poissonModification_of_notMem hxB]
    exact hst x hx

end TauCeti
