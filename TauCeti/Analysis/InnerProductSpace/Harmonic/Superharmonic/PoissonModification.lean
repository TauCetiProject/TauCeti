/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Superharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MinimumPrinciple
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.SmallBalls
import TauCeti.Analysis.Normed.Module.Ball.Rescale.Basic

/-!
# Poisson modification of superharmonic functions

Let `s : ℝⁿ → EReal` be superharmonic on an open set `Ω` containing the closed ball
`closedBall c R`, `n ≠ 0`. Its *Poisson modification* on `ball c R` is the function equal to the
Poisson integral `P_{c,R}[s]` of its values on `sphere c R` inside the open ball and to `s`
elsewhere (`TauCeti.poissonModification`). It is again superharmonic on `Ω`, harmonic on the open
ball and at most `s`, and it is monotone in `s`. Replacing a superharmonic function on a ball by
the harmonic function with the same boundary values is the basic operation of Perron's method:
the lower envelope of a downward directed family of superharmonic functions that is closed under
Poisson modification is, on each component of `Ω`, either harmonic or identically `-∞`, and this
is how greatest harmonic minorants and Perron solutions are shown to be harmonic.

The boundary values `y ↦ (s y).toReal` are integrable on the sphere
(`TauCeti.IsSuperharmonicOn.integrable_toReal_sphere_comp_add_smul_of_isOpen`), because `s` is
finite almost everywhere in the ball. The Poisson inequality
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
* `TauCeti.poissonModification_neg`: it commutes with negation. Hence the subharmonic versions
  `TauCeti.ESubharmonicOn.le_poissonModification`, `TauCeti.ESubharmonicOn.poissonModification`
  and `TauCeti.ESubharmonicOn.poissonModification_mono`.
* `TauCeti.ESubharmonicOn.poissonModification_le_poissonModification`: it preserves `u ≤ s` for
  `u` subharmonic and `s` superharmonic.

## References

* D. H. Armitage, S. J. Gardiner, *Classical Potential Theory*, Springer, 2001, Chapter 3
  (Poisson modification of superharmonic functions).
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter Topology

variable {n : ℕ} {s t u : EuclideanSpace ℝ (Fin n) → EReal} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {c x : EuclideanSpace ℝ (Fin n)} {R : ℝ}

open scoped Classical in
/-- The **Poisson modification** of `s` on the ball `ball c R`: the Poisson integral
`P_{c,R}[s]` of the values of `s` on `sphere c R` inside the open ball, and `s` elsewhere. For
`n ≠ 0` and `s` superharmonic on an open set containing `closedBall c R` it is superharmonic,
harmonic in the ball and at most `s` (`TauCeti.IsSuperharmonicOn.poissonModification`). -/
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

/-- Poisson modification commutes with negation. This carries statements about superharmonic
functions over to subharmonic ones. -/
@[simp]
theorem poissonModification_neg (s : EuclideanSpace ℝ (Fin n) → EReal)
    (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    poissonModification (-s) c R = -poissonModification s c R := by
  ext1 x
  by_cases hx : x ∈ ball c R
  · have h := rescaledBallPoissonIntegral_smul c R (-1) (fun y ↦ (s y).toReal) x
    rw [neg_one_smul, neg_one_smul] at h
    rw [Pi.neg_apply, poissonModification_of_mem hx, poissonModification_of_mem hx,
      ← EReal.coe_neg, ← h]
    simp only [Pi.neg_def, EReal.toReal_neg_eq]
  · simp [hx]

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

/-- **Lower semicontinuity of the Poisson integral at the sphere.** At a point `ξ` of the sphere,
the Poisson integral of the values of a superharmonic function eventually exceeds every level
below `s ξ` as the point approaches `ξ` through the ball. -/
private theorem IsSuperharmonicOn.eventually_lt_rescaledBallPoissonIntegral
    (hs : IsSuperharmonicOn s Ω) (hΩ : IsOpen Ω) (hsub : closedBall c R ⊆ Ω)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ sphere c R) {a : EReal} (ha : a < s ξ) :
    ∀ᶠ y in 𝓝[ball c R] ξ,
      a < (rescaledBallPoissonIntegral c R (fun y ↦ (s y).toReal) y : EReal) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 hR, nhdsWithin_empty]
    exact eventually_bot
  have hint := hs.integrable_toReal_sphere_comp_add_smul_of_isOpen hΩ hR hsub
  have hae := hs.ae_ne_top_sphere_comp_add_smul_of_isOpen hΩ hR hsub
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
private theorem IsSuperharmonicOn.lowerSemicontinuousOn_poissonModification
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
      exact hs.eventually_lt_rescaledBallPoissonIntegral hΩ hsub hxS ha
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
    (hs.lowerSemicontinuousOn_poissonModification hΩ hsub) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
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

/-- Comparison of Poisson modifications of functions with integrable boundary values: `f ≤ g` on
`Ω ⊇ closedBall c R` passes to the modifications if, almost everywhere on the sphere, `f` is not
`⊥` and `g` is not `⊤`. The boundary values matter only when the ball is nonempty, so they are
only constrained for `0 < R`. -/
private theorem poissonModification_le_poissonModification_of_ae
    {f g : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : 0 < R → Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (f (c + R • (θ : _))).toReal) volume.toSphere)
    (hg : 0 < R → Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (g (c + R • (θ : _))).toReal) volume.toSphere)
    (hae : 0 < R → ∀ᵐ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂volume.toSphere,
      f (c + R • (θ : _)) ≠ ⊥ ∧ g (c + R • (θ : _)) ≠ ⊤)
    (hsub : closedBall c R ⊆ Ω) (hfg : ∀ x ∈ Ω, f x ≤ g x) :
    ∀ x ∈ Ω, poissonModification f c R x ≤ poissonModification g c R x := by
  intro x hx
  by_cases hxB : x ∈ ball c R
  · have hR : 0 < R := pos_of_mem_ball hxB
    rw [poissonModification_of_mem hxB, poissonModification_of_mem hxB, EReal.coe_le_coe_iff]
    refine rescaledBallPoissonIntegral_mono_ae (hf hR) (hg hR) ((hae hR).mono fun θ hθ ↦ ?_) hxB
    have hθΩ := hsub (sphere_subset_closedBall (add_smul_mem_sphere_one hR.le θ.property))
    exact EReal.toReal_le_toReal (hfg _ hθΩ) hθ.1 hθ.2
  · rw [poissonModification_of_notMem hxB, poissonModification_of_notMem hxB]
    exact hfg x hx

/-- **Poisson modification is monotone.** If `s ≤ t` on an open set `Ω` of `ℝⁿ` containing
`closedBall c R`, where both are superharmonic, then their Poisson modifications on
`ball c R` satisfy the same inequality on `Ω`. -/
theorem IsSuperharmonicOn.poissonModification_mono (hs : IsSuperharmonicOn s Ω)
    (ht : IsSuperharmonicOn t Ω) (hΩ : IsOpen Ω) (hsub : closedBall c R ⊆ Ω)
    (hst : ∀ x ∈ Ω, s x ≤ t x) :
    ∀ x ∈ Ω, TauCeti.poissonModification s c R x ≤ TauCeti.poissonModification t c R x :=
  poissonModification_le_poissonModification_of_ae
    (fun hR ↦ hs.integrable_toReal_sphere_comp_add_smul_of_isOpen hΩ hR hsub)
    (fun hR ↦ ht.integrable_toReal_sphere_comp_add_smul_of_isOpen hΩ hR hsub)
    (fun hR ↦ (ht.ae_ne_top_sphere_comp_add_smul_of_isOpen hΩ hR hsub).mono fun θ hθ ↦
      ⟨hs.ne_bot _ (hsub (sphere_subset_closedBall
        (add_smul_mem_sphere_one hR.le θ.property))), hθ⟩)
    hsub hst

/-- **The Poisson modification of a subharmonic function lies above it.** If `u` is subharmonic
on a set containing `closedBall c R` in `ℝⁿ`, `n ≠ 0`, then `u` is at most its Poisson
modification on `ball c R` everywhere. -/
theorem ESubharmonicOn.le_poissonModification (hn : n ≠ 0) (hu : ESubharmonicOn u Ω)
    (hsub : closedBall c R ⊆ Ω) : u ≤ poissonModification u c R := by
  by_cases hbot : ∃ y ∈ closedBall c R, u y ≠ ⊥
  · have hneg : IsSuperharmonicOn (-u) (closedBall c R) := by
      refine (hu.mono hsub).isSuperharmonicOn_neg fun x hx ↦ ?_
      rwa [(convex_closedBall c R).isPreconnected.connectedComponentIn hx]
    intro x
    simpa [EReal.neg_le_neg_iff] using hneg.poissonModification_le hn subset_rfl x
  · push Not at hbot
    intro x
    by_cases hx : x ∈ ball c R
    · simp [hbot x (ball_subset_closedBall hx)]
    · exact (poissonModification_of_notMem hx).ge

/-- **Poisson modification preserves subharmonicity.** If `u` is subharmonic on an open set `Ω`
of `ℝⁿ`, `n ≠ 0`, containing `closedBall c R`, and finite somewhere on each connected component
of `Ω`, then its Poisson modification on `ball c R` is subharmonic on `Ω`. The finiteness
hypothesis excludes `u = ⊥` near the ball, whose modification is `0` in the ball and `⊥` on the
sphere, hence not upper semicontinuous. -/
theorem ESubharmonicOn.poissonModification (hn : n ≠ 0) (hu : ESubharmonicOn u Ω)
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥) (hΩ : IsOpen Ω)
    (hsub : closedBall c R ⊆ Ω) : ESubharmonicOn (TauCeti.poissonModification u c R) Ω := by
  have h := (hu.isSuperharmonicOn_neg hfin).poissonModification hn hΩ hsub
  rw [poissonModification_neg] at h
  exact (isSuperharmonicOn_neg_iff.1 h).1

/-- **Poisson modification is monotone on subharmonic functions.** If `u ≤ v` on an open set `Ω`
of `ℝⁿ` containing `closedBall c R`, where both are subharmonic, and `u` is finite somewhere on
each connected component of `Ω`, then their Poisson modifications on `ball c R` satisfy the same
inequality on `Ω`. The finiteness hypothesis excludes `u = ⊥`, whose modification is `0` in the
ball. -/
theorem ESubharmonicOn.poissonModification_mono {v : EuclideanSpace ℝ (Fin n) → EReal}
    (hu : ESubharmonicOn u Ω) (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    (hv : ESubharmonicOn v Ω) (hΩ : IsOpen Ω) (hsub : closedBall c R ⊆ Ω)
    (huv : ∀ x ∈ Ω, u x ≤ v x) :
    ∀ x ∈ Ω, TauCeti.poissonModification u c R x ≤ TauCeti.poissonModification v c R x := by
  have hvfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, v y ≠ ⊥ := fun x hx ↦
    let ⟨y, hy, hne⟩ := hfin x hx
    ⟨y, hy, ne_bot_of_le_ne_bot hne (huv y (connectedComponentIn_subset Ω x hy))⟩
  intro x hx
  simpa [EReal.neg_le_neg_iff] using
    (hv.isSuperharmonicOn_neg hvfin).poissonModification_mono (hu.isSuperharmonicOn_neg hfin) hΩ
      hsub (fun y hy ↦ EReal.neg_le_neg_iff.2 (huv y hy)) x hx

/-- **Poisson modification preserves comparison of a subharmonic and a superharmonic function.**
If `u` is subharmonic and `s` superharmonic on an open set `Ω` of `ℝⁿ` containing
`closedBall c R`, `u` is finite somewhere on each connected component of `Ω`, and `u ≤ s` on `Ω`,
then their Poisson modifications on `ball c R` satisfy the same inequality on `Ω`. -/
theorem ESubharmonicOn.poissonModification_le_poissonModification (hu : ESubharmonicOn u Ω)
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥) (hs : IsSuperharmonicOn s Ω)
    (hΩ : IsOpen Ω) (hsub : closedBall c R ⊆ Ω) (hus : ∀ x ∈ Ω, u x ≤ s x) :
    ∀ x ∈ Ω, TauCeti.poissonModification u c R x ≤ TauCeti.poissonModification s c R x := by
  have hneg := hu.isSuperharmonicOn_neg hfin
  refine poissonModification_le_poissonModification_of_ae (fun hR ↦ ?_)
    (fun hR ↦ hs.integrable_toReal_sphere_comp_add_smul_of_isOpen hΩ hR hsub) (fun hR ↦ ?_)
    hsub hus
  · simpa [EReal.toReal_neg_eq] using
      (hneg.integrable_toReal_sphere_comp_add_smul_of_isOpen hΩ hR hsub).neg
  · filter_upwards [hneg.ae_ne_top_sphere_comp_add_smul_of_isOpen hΩ hR hsub,
      hs.ae_ne_top_sphere_comp_add_smul_of_isOpen hΩ hR hsub] with θ hu' hs'
    exact ⟨by simpa [EReal.neg_eq_top_iff] using hu', hs'⟩

end TauCeti
