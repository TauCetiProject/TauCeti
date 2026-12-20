/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Subharmonicity from the sub-mean-value inequality on small balls

Let `E` be a finite-dimensional real inner product space with its volume measure. A function
`u : E → EReal` is subharmonic on `U` in the sense of `TauCeti.ESubharmonicOn` when it is upper
semicontinuous, never `⊤`, and satisfies the sub-mean-value inequality on every sphere whose closed
ball lies in `U`. This file shows that a local condition on small balls suffices: if at
every interior point `x` of `U` the value `u x` is at most the mean of `u` over `ball x r` for
arbitrarily small radii `r > 0`, the mean being taken with the extended-real integral
`MeasureTheory.erealIntegral`, then `u` is subharmonic on `U`
(`UpperSemicontinuousOn.eSubharmonicOn_of_frequently_mul_le_erealIntegral_ball`). This is the
implication d) ⇒ b) of Demailly's Theorem-Definition 4.12. For continuous real-valued functions the
hypothesis is the defining property of `TauCeti.SubharmonicOn`, and the agreement of the two
notions is `TauCeti.eSubharmonicOn_coe_iff`.

The proof goes through the comparison principle on a ball
(`UpperSemicontinuousOn.le_of_le_sphere_of_frequently_mul_le_erealIntegral_ball`): such a `u` lies
below every harmonic function `h` that dominates it on the boundary sphere. If not, `u - h` is
positive somewhere inside, and for small `ε > 0` the upper semicontinuous function
`u - h + ε ‖· - c‖²` attains its maximum over the closed ball at an interior point `z₀`. On a small
ball about `z₀` it lies below its value at `z₀`, so the sub-mean-value inequality for `u` and the
mean-value property of `h` force the mean of `‖· - c‖²` over that ball to be at most its value at
`z₀`. But `‖· - c‖²` has Laplacian `2n > 0`, so its mean over every ball exceeds its value at the
centre (`TauCeti.mul_le_setIntegral_ball_add_of_neg_le_laplacian`). The quadratic perturbation
makes the inequality strict, so no measure-theoretic analysis of the set where the maximum is
attained is needed.

The sub-mean-value inequality on a sphere then follows from the comparison principle against the
harmonic extensions of the continuous majorants of `u` on the sphere
(`TauCeti.mul_le_erealIntegral_toSphere_of_forall_le_of_harmonicOnNhd`), since the integral of `u`
over the sphere is the infimum of the integrals of those majorants
(`UpperSemicontinuous.erealIntegral_eq_iInf_integral`).

The local criterion identifies subharmonic functions with the negatives of superharmonic functions
in the sense of `TauCeti.IsSuperharmonicOn`, whose mean-value inequality is tested on balls by
continuous minorants. If `s` is superharmonic on `U`, then near each interior point where `s` is
finite it is superharmonic on a small ball, so its real part is integrable there and its ball means
are Lebesgue averages; this is the sub-mean-value inequality on small balls for `-s`, which is
therefore subharmonic (`TauCeti.IsSuperharmonicOn.eSubharmonicOn_neg`). With the converse
`TauCeti.ESubharmonicOn.isSuperharmonicOn_neg`, `-u` is superharmonic exactly when `u` is
subharmonic and finite somewhere on each connected component of `U`
(`TauCeti.isSuperharmonicOn_neg_iff`). Results proved for superharmonic functions, such as the
superharmonic representative of a limit in `L¹_loc`, thus yield subharmonic functions.

## Main declarations

* `TauCeti.mul_le_erealIntegral_toSphere_of_forall_le_of_harmonicOnNhd`: an upper semicontinuous
  function, never `⊤` on a sphere, that lies at the centre below every harmonic function dominating
  it on the sphere satisfies the sub-mean-value inequality on that sphere.
* `UpperSemicontinuousOn.le_of_le_sphere_of_frequently_mul_le_erealIntegral_ball`: the comparison
  principle on a ball for an upper semicontinuous function with the sub-mean-value inequality on
  small balls.
* `UpperSemicontinuousOn.eSubharmonicOn_of_frequently_mul_le_erealIntegral_ball`: the
  sub-mean-value inequality on the balls of arbitrarily small radius about each interior point
  suffices for subharmonicity.
* `TauCeti.IsSuperharmonicOn.eSubharmonicOn_neg`: the negative of a superharmonic function is
  subharmonic.
* `TauCeti.isSuperharmonicOn_neg_iff`: `-u` is superharmonic if and only if `u` is subharmonic and
  finite somewhere on each connected component.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4,
  Theorem-Definition 4.12, d) ⇒ b).
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → EReal} {U : Set E}

/-- **The sub-mean-value inequality on a sphere from harmonic majorants.** Let `u : E → EReal` be
upper semicontinuous on `sphere x r`, `0 < r`, and never `⊤` there. If `u x ≤ h x` for every
function `h` harmonic on `ball x r` and continuous on `closedBall x r` that dominates `u` on the
sphere, then `u` satisfies the sub-mean-value inequality on the sphere of radius `r` about `x`. -/
theorem mul_le_erealIntegral_toSphere_of_forall_le_of_harmonicOnNhd {x : E} {r : ℝ} (hr : 0 < r)
    (hu : UpperSemicontinuousOn u (sphere x r)) (htop : ∀ y ∈ sphere x r, u y ≠ ⊤)
    (hcomp : ∀ h : E → ℝ, HarmonicOnNhd h (ball x r) → ContinuousOn h (closedBall x r) →
      (∀ y ∈ sphere x r, u y ≤ h y) → u x ≤ h x) :
    ((volume : Measure E).toSphere.real univ : EReal) * u x ≤
      erealIntegral (volume : Measure E).toSphere fun θ ↦ u (x + r • (θ : E)) :=
  le_erealIntegral_toSphere_of_forall_harmonicOnNhd hr hu htop fun h hh hhc hle ↦ by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (hcomp h hh hhc hle) (EReal.coe_nonneg.2 measureReal_nonneg)

/-- A function lying below `h - ε ‖· - c‖²` on `ball z₀ ρ`, with `h` harmonic and `ε > 0`, and
equal to it at `z₀`, violates the sub-mean-value inequality on that ball: the quadratic term has
Laplacian `2nε`, so the mean of the majorant over the ball is strictly smaller than its value at the
centre. -/
private lemma erealIntegral_ball_lt_mul_of_le_sub_mul_norm_sub_sq [Nontrivial E] {z₀ c : E}
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) {h : E → ℝ} (hh : HarmonicOnNhd h (closedBall z₀ ρ))
    (hle : ∀ z ∈ ball z₀ ρ, u z ≤ ((h z - ε * ‖z - c‖ ^ 2 : ℝ) : EReal))
    (heq : u z₀ = ((h z₀ - ε * ‖z₀ - c‖ ^ 2 : ℝ) : EReal)) :
    erealIntegral ((volume : Measure E).restrict (ball z₀ ρ)) u <
      ((volume : Measure E).real (ball z₀ ρ) : EReal) * u z₀ := by
  set B := (volume : Measure E).real (ball z₀ ρ)
  have hq : ContDiff ℝ 2 fun z : E ↦ ‖z - c‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hhc : ContinuousOn h (closedBall z₀ ρ) := hh.contDiffOn.continuousOn
  have hint : ∀ f : E → ℝ, ContinuousOn f (closedBall z₀ ρ) →
      IntegrableOn f (ball z₀ ρ) (volume : Measure E) := fun f hf ↦
    (hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hqint := hint _ hq.continuous.continuousOn
  -- The integral of `u` is at most that of its majorant.
  have h₁ : erealIntegral ((volume : Measure E).restrict (ball z₀ ρ)) u ≤
      ((∫ z in ball z₀ ρ, (h z - ε * ‖z - c‖ ^ 2) : ℝ) : EReal) := by
    have hgint : IntegrableOn (fun z ↦ h z - ε * ‖z - c‖ ^ 2) (ball z₀ ρ) (volume : Measure E) :=
      (hint h hhc).sub (hqint.const_mul ε)
    rw [← erealIntegral_coe hgint]
    exact erealIntegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono hle)
  -- The mean-value property of `h` and the strict sub-mean-value inequality of `‖· - c‖²`.
  have hsplit : ∫ z in ball z₀ ρ, (h z - ε * ‖z - c‖ ^ 2) =
      B * h z₀ - ε * ∫ z in ball z₀ ρ, ‖z - c‖ ^ 2 := by
    rw [integral_sub (hint h hhc) (hqint.const_mul ε), integral_const_mul,
      hh.setIntegral_ball_eq, smul_eq_mul]
  have hqmean := mul_le_setIntegral_ball_add_of_neg_le_laplacian (μ := (volume : Measure E))
    (x₀ := z₀) (R := ρ) (K := -(2 * (Module.finrank ℝ E : ℝ))) hq.contDiffOn
    hq.continuous.continuousOn (fun x _ ↦ by simp)
  have hgap : 0 < 2 * (Module.finrank ℝ E : ℝ) * ρ ^ 2 / (2 * (Module.finrank ℝ E + 2)) * B := by
    have hn : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 Module.finrank_pos
    have hB : 0 < B := measureReal_ball_pos _ z₀ hρ
    positivity
  have hI : B * ‖z₀ - c‖ ^ 2 < ∫ z in ball z₀ ρ, ‖z - c‖ ^ 2 := by
    have : -(2 * (Module.finrank ℝ E : ℝ)) * ρ ^ 2 / (2 * (Module.finrank ℝ E + 2)) * B =
        -(2 * (Module.finrank ℝ E : ℝ) * ρ ^ 2 / (2 * (Module.finrank ℝ E + 2)) * B) := by ring
    linarith
  rw [heq, ← EReal.coe_mul]
  refine h₁.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
  rw [hsplit]
  nlinarith [mul_lt_mul_of_pos_left hI hε]

omit [MeasurableSpace E] [BorelSpace E] in
/-- If `u` is upper semicontinuous on `closedBall c r`, never `⊤` on `ball c r`, and lies below the
continuous function `h` on `sphere c r` but not at some point of the closed ball, then for some
`ε > 0` and real `M` the function `u` lies below `M + h - ε ‖· - c‖²` on the closed ball, with
equality at a point of the open ball: a maximum point of `u - h + ε ‖· - c‖²`. -/
private lemma exists_forall_le_add_sub_mul_norm_sub_sq {c : E} {r : ℝ}
    (hu : UpperSemicontinuousOn u (closedBall c r)) (htop : ∀ y ∈ ball c r, u y ≠ ⊤)
    {h : E → ℝ} (hhc : ContinuousOn h (closedBall c r)) (hle : ∀ y ∈ sphere c r, u y ≤ h y)
    {y : E} (hy : y ∈ closedBall c r) (hyu : (h y : EReal) < u y) :
    ∃ ε > 0, ∃ z₀ ∈ ball c r, ∃ M : ℝ,
      (∀ z ∈ closedBall c r, u z ≤ ((M + h z - ε * ‖z - c‖ ^ 2 : ℝ) : EReal)) ∧
      u z₀ = ((M + h z₀ - ε * ‖z₀ - c‖ ^ 2 : ℝ) : EReal) := by
  have hyb : y ∈ ball c r := mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hy)
    fun hd ↦ (hle y (mem_sphere.2 hd)).not_gt hyu)
  -- `u y - h y = a > 0`; perturb by `ε ‖· - c‖²` with `ε r² < a`.
  have hy' : u y = ((u y).toReal : EReal) :=
    (EReal.coe_toReal (htop y hyb) (ne_bot_of_gt hyu)).symm
  set a := (u y).toReal - h y
  have ha : 0 < a := by
    rw [hy', EReal.coe_lt_coe_iff] at hyu
    linarith
  obtain ⟨ε, hε, hεr⟩ := exists_pos_mul_lt ha (r ^ 2)
  -- The upper semicontinuous function `w = u - h + ε ‖· - c‖²` attains its maximum over the
  -- closed ball at some `z₀`.
  set w : E → EReal := fun z ↦ u z + ((ε * ‖z - c‖ ^ 2 - h z : ℝ) : EReal) with hw_def
  have hwc : UpperSemicontinuousOn w (closedBall c r) :=
    hu.add' (continuous_coe_real_ereal.comp_continuousOn
      ((continuous_const.mul (by fun_prop)).continuousOn.sub hhc)).upperSemicontinuousOn
      fun z _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  obtain ⟨z₀, hz₀, hmax⟩ := hwc.exists_isMaxOn ⟨y, hy⟩ (isCompact_closedBall c r)
  have hwy : (a : EReal) ≤ w z₀ := by
    refine le_trans ?_ (hmax hy)
    simp only [hw_def]
    rw [hy', ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ‖y - c‖]
  -- On the sphere `w ≤ ε r² < a`, so `z₀` lies in the open ball.
  have hz₀b : z₀ ∈ ball c r := by
    refine mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hz₀) fun hd ↦ hwy.not_gt ?_)
    calc w z₀ ≤ ((h z₀ : ℝ) : EReal) + ((ε * ‖z₀ - c‖ ^ 2 - h z₀ : ℝ) : EReal) := by
          simp only [hw_def]
          gcongr
          exact hle z₀ (mem_sphere.2 hd)
      _ = ((ε * r ^ 2 : ℝ) : EReal) := by
          rw [← EReal.coe_add, ← dist_eq_norm, hd]
          ring_nf
      _ < a := EReal.coe_lt_coe_iff.2 (by linarith)
  -- Write `w z₀ = M`; then `u ≤ M + h - ε ‖· - c‖²` on the closed ball.
  have hz₀bot : u z₀ ≠ ⊥ := by
    intro hbot
    simp [hw_def, hbot] at hwy
  have hz₀eq : u z₀ = ((u z₀).toReal : EReal) := (EReal.coe_toReal (htop z₀ hz₀b) hz₀bot).symm
  set M := (u z₀).toReal + (ε * ‖z₀ - c‖ ^ 2 - h z₀) with hM_def
  have hwz₀ : w z₀ = (M : EReal) := by
    simp only [hw_def]
    rw [hz₀eq, ← EReal.coe_add]
  refine ⟨ε, hε, z₀, hz₀b, M, fun z hz ↦ ?_, ?_⟩
  · have hz' : w z ≤ M := hwz₀ ▸ hmax hz
    rw [hw_def, ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)), ← EReal.coe_sub] at hz'
    exact hz'.trans_eq (congrArg _ (by ring))
  · rw [hz₀eq, hM_def]
    congr 1
    ring

/-- **The comparison principle on a ball, for the sub-mean-value inequality on small balls.**
Let `u : E → EReal` be upper semicontinuous on `closedBall c r` and never `⊤` on `ball c r`, and
suppose that at every point `y` of the open ball, `u y` is at most the mean of `u` over the balls
about `y` of arbitrarily small radius. Then `u` lies below every function harmonic on `ball c r`
and continuous on `closedBall c r` that dominates it on `sphere c r`. -/
theorem _root_.UpperSemicontinuousOn.le_of_le_sphere_of_frequently_mul_le_erealIntegral_ball
    [Nontrivial E] {c : E} {r : ℝ} (hu : UpperSemicontinuousOn u (closedBall c r))
    (htop : ∀ y ∈ ball c r, u y ≠ ⊤)
    (hmean : ∀ y ∈ ball c r, ∃ᶠ ρ : ℝ in 𝓝[>] 0,
      ((volume : Measure E).real (ball y ρ) : EReal) * u y ≤
        erealIntegral ((volume : Measure E).restrict (ball y ρ)) u)
    {h : E → ℝ} (hh : HarmonicOnNhd h (ball c r)) (hhc : ContinuousOn h (closedBall c r))
    (hle : ∀ y ∈ sphere c r, u y ≤ h y) : ∀ y ∈ closedBall c r, u y ≤ h y := by
  intro y hy
  by_contra! hyu
  -- `u` touches `M + h - ε ‖· - c‖²` from below at an interior point `z₀`, which is impossible
  -- on a small ball about `z₀` with the sub-mean-value inequality.
  obtain ⟨ε, hε, z₀, hz₀b, M, hkey, hz₀eq⟩ :=
    exists_forall_le_add_sub_mul_norm_sub_sq hu htop hhc hle hy hyu
  obtain ⟨ρ, hρmean, hρ⟩ := ((hmean z₀ hz₀b).and_eventually
    (Ioo_mem_nhdsGT (sub_pos.2 (mem_ball.1 hz₀b)))).exists
  have hρb : closedBall z₀ ρ ⊆ ball c r := closedBall_subset_ball' (by linarith [hρ.2])
  refine hρmean.not_gt (erealIntegral_ball_lt_mul_of_le_sub_mul_norm_sub_sq (c := c) hρ.1 hε
    (((harmonicOnNhd_const M).add hh).mono hρb) (fun z hz ↦ ?_) ?_)
  · simpa only [Pi.add_apply, add_sub_assoc] using
      hkey z (hρb.trans ball_subset_closedBall (ball_subset_closedBall hz))
  · simpa only [Pi.add_apply, add_sub_assoc] using hz₀eq

/-- **The local criterion for subharmonicity on balls.** An upper semicontinuous function
`u : E → EReal`, never `⊤` on `U`, such that at every interior point `x` of `U` the value `u x` is
at most the mean of `u` over the balls about `x` of arbitrarily small radius, is subharmonic on
`U`. -/
theorem _root_.UpperSemicontinuousOn.eSubharmonicOn_of_frequently_mul_le_erealIntegral_ball
    (hu : UpperSemicontinuousOn u U) (htop : ∀ x ∈ U, u x ≠ ⊤)
    (hmean : ∀ x ∈ interior U, ∃ᶠ r : ℝ in 𝓝[>] 0,
      ((volume : Measure E).real (ball x r) : EReal) * u x ≤
        erealIntegral ((volume : Measure E).restrict (ball x r)) u) :
    ESubharmonicOn u U := by
  refine ⟨hu, htop, fun x r hr hxr ↦ ?_⟩
  rcases subsingleton_or_nontrivial E with _ | _
  · -- In the trivial space the unit sphere is empty, and both sides vanish.
    simp [Measure.eq_zero_of_isEmpty]
  -- `u` lies below the harmonic functions dominating it on the sphere, by the comparison
  -- principle on the closed ball, whose interior lies in the interior of `U`.
  exact mul_le_erealIntegral_toSphere_of_forall_le_of_harmonicOnNhd hr
    (hu.mono (sphere_subset_closedBall.trans hxr))
    (fun y hy ↦ htop y (hxr (sphere_subset_closedBall hy)))
    fun h hh hhc hle ↦ (hu.mono hxr).le_of_le_sphere_of_frequently_mul_le_erealIntegral_ball
      (fun y hy ↦ htop y (hxr (ball_subset_closedBall hy)))
      (fun y hy ↦ hmean y (interior_maximal (ball_subset_closedBall.trans hxr) isOpen_ball hy))
      hh hhc hle x (mem_closedBall_self hr.le)

/-! ### Negatives of superharmonic functions -/

/-- **Superharmonic and subharmonic functions.** If `s` is superharmonic on `U` in the sense of
`TauCeti.IsSuperharmonicOn`, then `-s` is subharmonic on `U` in the sense of
`TauCeti.ESubharmonicOn`. -/
theorem IsSuperharmonicOn.eSubharmonicOn_neg {s : E → EReal} (hs : IsSuperharmonicOn s U) :
    ESubharmonicOn (-s) U := by
  refine UpperSemicontinuousOn.eSubharmonicOn_of_frequently_mul_le_erealIntegral_ball
    (continuous_neg.comp_lowerSemicontinuousOn_antitone hs.lowerSemicontinuousOn
      fun _ _ h ↦ EReal.neg_le_neg_iff.2 h)
    (fun x hx ↦ by simpa [EReal.neg_eq_top_iff] using hs.ne_bot x hx) fun x hx ↦ ?_
  obtain ⟨R, hR, hxR⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hRU : ball x R ⊆ U := hxR.trans interior_subset
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hpos : 0 < (volume : Measure E).real (ball x r) := measureReal_ball_pos _ x hr.1
  rcases eq_or_ne (s x) ⊤ with hxtop | hxtop
  · simp [hxtop, EReal.coe_mul_bot_of_pos hpos]
  -- `s` is superharmonic on the connected `ball x R`, which contains the finite point `x`. So its
  -- mean over `ball x r` is the Lebesgue average of its real part, and `-s` is the coercion of
  -- `-s.toReal` almost everywhere there.
  have hB : IsSuperharmonicOn s (ball x R) :=
    { lowerSemicontinuousOn := hs.lowerSemicontinuousOn.mono hRU
      ne_bot := fun y hy ↦ hs.ne_bot y (hRU hy)
      ballMean_le := fun _ _ hr hsub ↦ hs.ballMean_le hr (hsub.trans hRU)
      exists_ne_top := fun _ hy ↦ ⟨x, (convex_ball x R).isPreconnected.subset_connectedComponentIn
        hy subset_rfl (mem_ball_self hR), hxtop⟩ }
  have hsub : closedBall x r ⊆ ball x R := closedBall_subset_ball hr.2
  have hint : IntegrableOn (fun y ↦ (s y).toReal) (ball x r) :=
    ((hB.locallyIntegrableOn isOpen_ball).integrableOn_compact_subset hsub
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hae : (-s) =ᵐ[(volume : Measure E).restrict (ball x r)]
      fun y ↦ ((-(s y).toReal : ℝ) : EReal) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hsub)
      (hB.ae_ne_top isOpen_ball), ae_restrict_mem measurableSet_ball] with y hy hyB
    rw [Pi.neg_apply, EReal.coe_neg, EReal.coe_toReal hy
      (hB.ne_bot y (ball_subset_ball hr.2.le hyB))]
  have hmean := hB.setAverage_toReal_le isOpen_ball hr.1 hsub
  rw [← EReal.coe_toReal hxtop (hs.ne_bot x (hRU (mem_ball_self hR))), EReal.coe_le_coe_iff,
    setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos] at hmean
  rw [erealIntegral_congr_ae hae, erealIntegral_coe (f := fun y ↦ -(s y).toReal) hint.neg,
    integral_neg, Pi.neg_apply,
    ← EReal.coe_toReal hxtop (hs.ne_bot x (hRU (mem_ball_self hR))), ← EReal.coe_neg,
    ← EReal.coe_mul, EReal.coe_le_coe_iff]
  linarith

/-- **Subharmonic functions are the negatives of superharmonic functions.** The negative of
`u : E → EReal` is superharmonic on `U` in the sense of `TauCeti.IsSuperharmonicOn` if and only if
`u` is subharmonic on `U` and finite somewhere on each connected component of `U`. -/
theorem isSuperharmonicOn_neg_iff :
    IsSuperharmonicOn (-u) U ↔
      ESubharmonicOn u U ∧ ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥ := by
  refine ⟨fun h ↦ ⟨by simpa using h.eSubharmonicOn_neg, fun x hx ↦ ?_⟩,
    fun h ↦ h.1.isSuperharmonicOn_neg h.2⟩
  obtain ⟨y, hy, hne⟩ := h.exists_ne_top x hx
  exact ⟨y, hy, by simpa [EReal.neg_eq_top_iff] using hne⟩

end TauCeti
