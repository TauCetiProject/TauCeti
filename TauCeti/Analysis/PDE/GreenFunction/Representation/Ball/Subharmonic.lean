/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.PDE.GreenFunction.Representation.Mollification
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.PDE.GreenFunction.Disk
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Complex.Poisson.Approximation
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.RadialMollification
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.GreenFunction.Representation.Ball.Laplacian
import TauCeti.Analysis.PDE.GreenFunction.Representation.Jensen
import TauCeti.Analysis.PDE.GreenFunction.Representation.PlanarL1
import TauCeti.Analysis.PDE.PoissonIntegral.Subharmonic
import TauCeti.Topology.Semicontinuity.Basic

/-!
# The Riesz representation of a subharmonic function on the unit ball and on discs

Let `u : ℝⁿ → [-∞, ∞)` be subharmonic (`TauCeti.ESubharmonicOn`) on an open set `Ω` containing the
closed unit ball, finite somewhere on each connected component of `Ω`, and let `ν` be its Riesz
measure: the measure on `Ω` with `∫ Δφ u = ∫ φ dν` for every test function `φ` on `Ω`. For
`n ≠ 0, 2` this file proves that almost everywhere in the unit ball `B`,
`u(x) = P[u](x) - ∫_B G(x, t) dν(t)`,
where `P[u]` is the Poisson integral of the restriction of `u` to the unit sphere
(`TauCeti.ballPoissonIntegral`) and `G = TauCeti.ballGreenKernel n` is the Dirichlet Green kernel
of `B` (`TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel`). In
particular `u` is finite almost everywhere in `B`.

In dimension two `TauCeti.ballGreenKernel` vanishes identically, and the Green kernel of a disc
`D = ball c R` of `ℂ` is `TauCeti.planarGreenKernelDisk c R`. For `u` subharmonic on an open
`Ω ⊆ ℂ` containing the closed disc, the same representation
`u(x) = P_{c,R}[u](x) - ∫_D G(t, x) dν(t)` holds almost everywhere in `D`, with the planar Poisson
integral `P_{c,R} = TauCeti.planarPoissonIntegral · c R` of the values of `u` on the circle
(`TauCeti.ESubharmonicOn.ae_eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk`).

The proof passes to the limit in Green's representation formula
`uₖ(x) = P[uₖ](x) - ∫_B G(x, y) Δuₖ(y) dy` for the smooth radial mollifications `uₖ = ρₖ ⋆ u`
(`TauCeti.eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel_mul_laplacian`, and
`TauCeti.eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk_mul_laplacian` on a
disc). Radial kernels mollify a subharmonic function from above and converge to it at every point
(`TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal`). So `uₖ(x)`
tends to `u(x)` everywhere in `B`. The Green potentials of the measures `Δuₖ` converge in `L¹(B)`
to that of `ν` (`TauCeti.tendsto_integral_laplacian_convolution_smul_ballGreenKernelL1`,
`TauCeti.tendsto_integral_laplacian_convolution_smul_planarGreenKernelDiskL1`), hence almost
everywhere along a subsequence. On the sphere `u ≤ uₖ ≤ sup u`, which gives the domination under
which the Poisson integrals converge. On the unit ball of `ℝⁿ`, `u` is integrable on the sphere
because `-u` is superharmonic (`TauCeti.IsSuperharmonicOn.integrable_toReal_sphere`), and the
Poisson integrals converge (`TauCeti.ESubharmonicOn.tendsto_ballPoissonIntegral_of_le`). On a disc,
integrability on the circle comes instead from Fatou's lemma: at a point `x₀` where the Green
potentials converge, Green's representation makes the Poisson integrals `P[uₖ](x₀)` converge, so
they are bounded below (`TauCeti.tendsto_planarPoissonIntegral_of_le_of_tendsto`).

## Main declarations

* `TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel`: the Riesz
  representation of a subharmonic function on the unit ball, almost everywhere.
* `TauCeti.ESubharmonicOn.ae_eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk`: the
  Riesz representation of a subharmonic function on a disc of `ℂ`, almost everywhere.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4 (Proposition 4.22,
  the Riesz representation on balls).
-/

public section

namespace TauCeti

open ContinuousLinearMap Laplacian Metric MeasureTheory Set Filter Topology
open scoped Convolution ContDiff Distributions

section Mollification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : TopologicalSpace.Opens E} {u : E → EReal}

/-- The mollifications `ρ k ⋆ u` of a subharmonic function `u` by the radial kernels of
`TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal` are eventually
`C²` near a closed ball `closedBall c R ⊆ Ω`, lie above `u` there and are bounded above uniformly
in `k`. -/
private theorem ESubharmonicOn.exists_eventually_contDiffAt_convolution_and_le
    (hu : ESubharmonicOn u Ω) (hloc : LocallyIntegrableOn (fun y ↦ (u y).toReal) Ω) {c : E}
    {R : ℝ} (hR : 0 ≤ R) (hΩ : closedBall c R ⊆ Ω) {ρ : ℕ → E → ℝ}
    (hρd : ∀ k, ContDiff ℝ ∞ (ρ k)) (hρ0 : ∀ k y, 0 ≤ ρ k y) (hρ1 : ∀ k, ∫ y, ρ k y = 1)
    (hρs : ∀ k : ℕ, Function.support (ρ k) ⊆ ball 0 (1 / (k + 1)))
    (hρle : ∀ (k : ℕ) x, closedBall x (1 / (k + 1)) ⊆ Ω →
      u x ≤ ((ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal)) :
    ∃ M : ℝ, ∀ᶠ k : ℕ in atTop, ∀ y ∈ closedBall c R,
      ContDiffAt ℝ 2 (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y ∧
        u y ≤ ((ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y : EReal) ∧
          (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y ≤ M := by
  obtain ⟨δ, hδ, hδΩ⟩ := exists_pos_closedBall_add_subset Ω.isOpen hR hΩ
  -- `u` is bounded above on the compact neighbourhood `closedBall c (δ + R)` of the closed ball.
  obtain ⟨b, hb⟩ := (hu.upperSemicontinuousOn.mono hδΩ).exists_forall_le_coe
    (isCompact_closedBall c (δ + R)) fun y hy ↦ hu.ne_top y (hδΩ hy)
  refine ⟨max b 0, ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with k hk
  intro y hy
  have hyδ : closedBall y (1 / ((k : ℝ) + 1)) ⊆ closedBall c (δ + R) :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hy])
  refine ⟨((hρd k).of_le (by simp)).contDiffAt_convolution_left_of_locallyIntegrableOn (n := 2)
    ((hρs k).trans ball_subset_closedBall) Ω.isOpen hloc (hyδ.trans hδΩ),
    hρle k y (hyδ.trans hδΩ), ?_⟩
  -- Where the mollification exists it averages values of `(u ·).toReal ≤ max b 0`; elsewhere it
  -- is `0`.
  by_cases hex : ConvolutionExistsAt (ρ k) (fun y ↦ (u y).toReal) y (lsmul ℝ ℝ)
  · refine convolution_lsmul_le_of_forall_le (hρs k) (hρ0 k) (hρ1 k) hex fun z hz ↦ ?_
    have hzK := hyδ (ball_subset_closedBall hz)
    by_cases hz' : u z = ⊥
    · simp [hz']
    have := hb z hzK
    rw [← EReal.coe_toReal (hu.ne_top z (hδΩ hzK)) hz', EReal.coe_le_coe_iff] at this
    exact this.trans (le_max_left _ _)
  · rw [convolution_def, integral_undef hex]
    exact le_max_right _ _

/-- The regularisation of a subharmonic function `u` near a closed ball `closedBall c R ⊆ Ω`, with
everything the Riesz representation needs: the real part of `u` is locally integrable on `Ω` and
`u ≠ ⊥` almost everywhere there, and there are smooth nonnegative kernels `ρ k` of integral `1`
with supports shrinking to `0` whose mollifications of the real part of `u` converge to `u` at
every point of `Ω`, in `EReal`, and are eventually `C²` near the closed ball, above `u` and
bounded above there. -/
private theorem ESubharmonicOn.exists_mollification (hu : ESubharmonicOn u Ω)
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥) {c : E} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : closedBall c R ⊆ Ω) :
    LocallyIntegrableOn (fun y ↦ (u y).toReal) Ω ∧ (∀ᵐ y, y ∈ (Ω : Set E) → u y ≠ ⊥) ∧
      ∃ ρ : ℕ → E → ℝ, (∀ k, ContDiff ℝ ∞ (ρ k)) ∧ (∀ k y, 0 ≤ ρ k y) ∧
        (∀ k, ∫ y, ρ k y = 1) ∧ Tendsto (fun k ↦ Function.support (ρ k)) atTop (𝓝 0).smallSets ∧
        (∀ y ∈ Ω, Tendsto (fun k ↦ ((ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y : EReal)) atTop
          (𝓝 (u y))) ∧
        ∃ M : ℝ, ∀ᶠ k : ℕ in atTop, ∀ y ∈ closedBall c R,
          ContDiffAt ℝ 2 (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y ∧
            u y ≤ ((ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y : EReal) ∧
              (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y ≤ M := by
  -- `-u` is superharmonic, so the real part of `u` is locally integrable and `u ≠ ⊥` a.e.
  have hs := hu.isSuperharmonicOn_neg hfin
  have hloc : LocallyIntegrableOn (fun y ↦ (u y).toReal) Ω := by
    convert (hs.locallyIntegrableOn Ω.isOpen).neg using 1
    ext y
    simp
  have hbot : ∀ᵐ y, y ∈ (Ω : Set E) → u y ≠ ⊥ := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 (hs.ae_ne_top Ω.isOpen)]
      with y hy hyΩ
    simpa [EReal.neg_eq_top_iff] using hy hyΩ
  -- Smooth radial kernels `ρ k` supported in `ball 0 (1 / (k + 1))` mollify `u` from above, and
  -- the mollifications converge to `u` at every point of `Ω`.
  obtain ⟨ρ, hρ, hρle, hρlim⟩ :=
    hu.exists_contDiff_radial_tendsto_convolution_lsmul_toReal Ω.isOpen hbot
  simp only [forall_and] at hρ
  obtain ⟨hρd, -, hρ0, hρ1, hρsupp⟩ := hρ
  have hρb (k : ℕ) := (hρsupp k).subset
  refine ⟨hloc, hbot, ρ, hρd, hρ0, hρ1, ?_, fun y hy ↦ (hρlim y hy).mono_right nhdsWithin_le_nhds,
    hu.exists_eventually_contDiffAt_convolution_and_le hloc hR hΩ hρd hρ0 hρ1 hρb hρle⟩
  exact ((tendsto_closedBall_smallSets 0).comp
    tendsto_one_div_add_atTop_nhds_zero_nat).smallSets_mono
      (.of_forall fun k ↦ (hρb k).trans ball_subset_closedBall)

end Mollification

variable {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → EReal} {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν]

/-- **The Riesz representation on the unit ball, almost everywhere.** Let `n ≠ 0, 2`, and let `u`
be subharmonic on an open `Ω` containing the closed unit ball, in the sense of functions with
values in `[-∞, ∞)`, and finite somewhere on each connected component of `Ω`. Let `ν` be a measure
on `Ω`, finite on compact sets, representing the distributional Laplacian of `u` on `Ω`. Then for
almost every `x` in the unit ball, `u x = P[u](x) - ∫_B G(x, t) dν(t)`, with `P[u]` the Poisson
integral of the values of `u` on the unit sphere and `G` the Green kernel of the unit ball. -/
theorem ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel (hn : n ≠ 2)
    (hn0 : n ≠ 0) (hu : ESubharmonicOn u Ω)
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • (u x).toReal =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω) :
    ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      u x = ((ballPoissonIntegral
          (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u y).toReal) x -
        ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball 0 1, ballGreenKernel n x t ∂ν : ℝ) :
          EReal) := by
  -- Smooth kernels `ρ k` mollify `u` from above near the closed ball, and the mollifications
  -- converge to `u`.
  obtain ⟨hloc, hbot, ρ, hρd, hρ0, hρ1, hρs, hlim, M, hM⟩ :=
    hu.exists_mollification hfin zero_le_one hΩ
  have hconv {y : EuclideanSpace ℝ (Fin n)} (hyΩ : y ∈ Ω) (hy : u y ≠ ⊥) :
      Tendsto (fun k ↦ (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y) atTop (𝓝 (u y).toReal) := by
    simpa [Function.comp_def] using (EReal.tendsto_toReal (hu.ne_top y hyΩ) hy).comp (hlim y hyΩ)
  -- The Poisson integrals of the mollifications converge to that of `u`.
  have hP := hu.tendsto_ballPoissonIntegral_of_le hn0 Ω.isOpen hfin hΩ (l := atTop)
    (w := fun k ↦ ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal)
    (hM.mono fun k hk ↦ ContinuousOn.domRestrict (fun y hy ↦
      (hk y (sphere_subset_closedBall hy)).1.continuousAt.continuousWithinAt)
        |>.aestronglyMeasurable)
    (hM.mono fun k hk y hy ↦ (hk y (sphere_subset_closedBall hy)).2.1)
    (hM.mono fun k hk y hy ↦ (hk y (sphere_subset_closedBall hy)).2.2)
    fun y hy ↦ hconv (hΩ (sphere_subset_closedBall hy))
  -- Along a subsequence, the Green potentials of the mollified measures converge a.e. to that of
  -- `ν`.
  obtain ⟨ns, hns, hG⟩ :=
    exists_seq_tendsto_ae_setIntegral_ballGreenKernel_mul_laplacian_convolution hloc huν hΩ
      (.of_forall hρd) (.of_forall hρ0) (.of_forall hρ1) hρs
  filter_upwards [hG, ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hbot] with x hxG hx hxb
  have hxΩ : x ∈ Ω := hΩ (ball_subset_closedBall hx)
  have hux := hxb hxΩ
  -- By Green's representation of the mollifications, their Green potentials at `x` also converge
  -- to `P[u](x) - u(x)`.
  have hG' : Tendsto (fun k ↦ ∫ y in ball 0 1, ballGreenKernel n x y *
      Δ (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y) atTop
      (𝓝 (ballPoissonIntegral
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u y).toReal) x - (u x).toReal)) := by
    refine ((hP x).sub (hconv hxΩ hux)).congr' ?_
    filter_upwards [hM] with k hk
    have := eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel_mul_laplacian hn hn0
      (fun y hy ↦ (hk y hy).1) hx
    linarith
  rw [← EReal.coe_toReal (hu.ne_top x hxΩ) hux, EReal.coe_eq_coe_iff,
    ← tendsto_nhds_unique (hG'.comp hns.tendsto_atTop) hxG]
  ring

/-- The Poisson integrals on a disc of `C²` approximations `w k` of a subharmonic `u` from above
converge to that of `u`, once the Green potentials of their Laplacians converge along a
subsequence at one point `x₀` of the disc where `u` is finite: by Green's representation, the
Poisson integrals at `x₀` then converge along the subsequence, which bounds them below. -/
private theorem ESubharmonicOn.tendsto_planarPoissonIntegral_of_contDiffAt_le
    {Ω : TopologicalSpace.Opens ℂ} {u : ℂ → EReal} {c : ℂ} {R : ℝ} (hu : ESubharmonicOn u Ω)
    (hΩ : closedBall c R ⊆ Ω) {w : ℕ → ℂ → ℝ} {M : ℝ}
    (hM : ∀ᶠ k in atTop, ∀ y ∈ closedBall c R, ContDiffAt ℝ 2 (w k) y ∧ u y ≤ w k y ∧ w k y ≤ M)
    (hlim : ∀ y ∈ Ω, Tendsto (fun k ↦ (w k y : EReal)) atTop (𝓝 (u y))) {ns : ℕ → ℕ}
    (hns : StrictMono ns) {x₀ : ℂ} (hx₀ : x₀ ∈ ball c R) (hx₀b : u x₀ ≠ ⊥) {g : ℝ}
    (hG : Tendsto (fun j ↦ ∫ y in ball c R, planarGreenKernelDisk c R y x₀ * Δ (w (ns j)) y)
      atTop (𝓝 g))
    {x : ℂ} (hx : x ∈ ball c R) :
    Tendsto (fun k ↦ planarPoissonIntegral (w k) c R x) atTop
      (𝓝 (planarPoissonIntegral (fun y ↦ (u y).toReal) c R x)) := by
  have hRa : |R| = R := abs_of_pos (pos_of_mem_ball hx)
  have hx₀Ω : x₀ ∈ Ω := hΩ (ball_subset_closedBall hx₀)
  -- By Green's representation, `P[w (ns j)](x₀) = w (ns j) x₀ + (Green potential)` converges.
  have hw₀ : Tendsto (fun k ↦ w k x₀) atTop (𝓝 (u x₀).toReal) := by
    simpa [Function.comp_def] using
      (EReal.tendsto_toReal (hu.ne_top x₀ hx₀Ω) hx₀b).comp (hlim x₀ hx₀Ω)
  have hP₀ := (hw₀.comp hns.tendsto_atTop).add hG
  have hC : ∃ᶠ k in atTop, (u x₀).toReal + g - 1 ≤ planarPoissonIntegral (w k) c R x₀ := by
    refine hns.tendsto_atTop.frequently (Eventually.frequently ?_)
    filter_upwards [hP₀.eventually (lt_mem_nhds (sub_one_lt _)),
      hns.tendsto_atTop.eventually hM] with j hj hjM
    have := eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk_mul_laplacian
      (fun y hy ↦ (hjM y hy).1) hx₀
    simp only [Function.comp_apply] at hj
    linarith
  have hS {y : ℂ} (hy : y ∈ sphere c |R|) : y ∈ closedBall c R :=
    sphere_subset_closedBall (hRa ▸ hy)
  rw [← hRa] at hx hx₀
  exact tendsto_planarPoissonIntegral_of_le_of_tendsto (M := M)
    (hM.mono fun k hk ↦ ContinuousOn.circleIntegrable' fun y hy ↦
      (hk y (hS hy)).1.continuousAt.continuousWithinAt)
    (hM.mono fun k hk y hy ↦ (hk y (hS hy)).2.1) (hM.mono fun k hk y hy ↦ (hk y (hS hy)).2.2)
    (fun y hy ↦ hlim y (hΩ (hS hy))) hx₀ hC (Set.disjoint_right.mp sphere_disjoint_ball hx)

/-- **The Riesz representation on a disc, almost everywhere.** Let `u` be subharmonic on an open
`Ω ⊆ ℂ` containing the closed disc `closedBall c R`, in the sense of functions with values in
`[-∞, ∞)`, and finite somewhere on each connected component of `Ω`. Let `ν` be a measure on `Ω`,
finite on compact sets, representing the distributional Laplacian of `u` on `Ω`. Then for almost
every `x` in the disc `D = ball c R`, `u x = P_{c,R}[u](x) - ∫_D G(t, x) dν(t)`, with `P_{c,R}[u]`
the Poisson integral of the values of `u` on the circle and `G = TauCeti.planarGreenKernelDisk c R`
the Green kernel of the disc, with pole `t`. -/
theorem ESubharmonicOn.ae_eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk
    {Ω : TopologicalSpace.Opens ℂ} {u : ℂ → EReal} {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν]
    {c : ℂ} {R : ℝ} (hu : ESubharmonicOn u Ω)
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : ℂ → ℝ) x • (u x).toReal = ∫ t, (φ : ℂ → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω) :
    ∀ᵐ x ∂volume.restrict (ball c R),
      u x = ((planarPoissonIntegral (fun y ↦ (u y).toReal) c R x -
        ∫ t in ((↑) : Ω → ℂ) ⁻¹' ball c R, planarGreenKernelDisk c R t x ∂ν : ℝ) : EReal) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  -- Smooth kernels `ρ k` mollify `u` from above near the closed disc, and the mollifications
  -- `w k` converge to `u`.
  obtain ⟨hloc, hbot, ρ, hρd, hρ0, hρ1, hρs, hlim, M, hM⟩ :=
    hu.exists_mollification hfin hR.le hΩ
  set w : ℕ → ℂ → ℝ := fun k ↦ ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal
  have hconv {y : ℂ} (hyΩ : y ∈ Ω) (hy : u y ≠ ⊥) :
      Tendsto (fun k ↦ w k y) atTop (𝓝 (u y).toReal) := by
    simpa [Function.comp_def] using (EReal.tendsto_toReal (hu.ne_top y hyΩ) hy).comp (hlim y hyΩ)
  -- Green's representation of the mollifications on the disc.
  have hrep : ∀ᶠ k in atTop, ∀ x ∈ ball c R, w k x = planarPoissonIntegral (w k) c R x -
      ∫ y in ball c R, planarGreenKernelDisk c R y x * Δ (w k) y :=
    hM.mono fun k hk x hx ↦
      eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk_mul_laplacian
        (fun y hy ↦ (hk y hy).1) hx
  -- Along a subsequence, the Green potentials of the mollified measures converge a.e. to that of
  -- `ν`.
  obtain ⟨ns, hns, hG⟩ :=
    exists_seq_tendsto_ae_setIntegral_planarGreenKernelDisk_mul_laplacian_convolution hloc huν hΩ
      (.of_forall hρd) (.of_forall hρ0) (.of_forall hρ1) hρs
  -- At a point `x₀` of the disc where the Green potentials converge and `u` is finite, this
  -- makes the Poisson integrals of the mollifications converge to that of `u` in the whole disc.
  have : (ae (volume.restrict (ball c R))).NeBot :=
    ae_restrict_neBot.2 (measure_ball_pos volume c hR).ne'
  obtain ⟨x₀, hx₀G, hx₀, hx₀b⟩ := (hG.and ((ae_restrict_mem measurableSet_ball).and
    (ae_restrict_of_ae hbot))).exists
  have hP (x : ℂ) (hx : x ∈ ball c R) := hu.tendsto_planarPoissonIntegral_of_contDiffAt_le hΩ hM
    hlim hns hx₀ (hx₀b (hΩ (ball_subset_closedBall hx₀))) hx₀G hx
  filter_upwards [hG, ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hbot] with x hxG hx hxb
  have hxΩ : x ∈ Ω := hΩ (ball_subset_closedBall hx)
  have hux := hxb hxΩ
  -- By Green's representation of the mollifications, their Green potentials at `x` also converge
  -- to `P[u](x) - u(x)`.
  have hG' : Tendsto (fun k ↦ ∫ y in ball c R, planarGreenKernelDisk c R y x * Δ (w k) y) atTop
      (𝓝 (planarPoissonIntegral (fun y ↦ (u y).toReal) c R x - (u x).toReal)) := by
    refine ((hP x hx).sub (hconv hxΩ hux)).congr' ?_
    filter_upwards [hrep] with k hk
    linarith [hk x hx]
  rw [← EReal.coe_toReal (hu.ne_top x hxΩ) hux, EReal.coe_eq_coe_iff,
    ← tendsto_nhds_unique (hG'.comp hns.tendsto_atTop) hxG]
  ring

end TauCeti
