/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
public import TauCeti.Analysis.PDE.GreenFunction.Disk
import TauCeti.Analysis.Complex.Poisson.Approximation
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.RadialMollification
import TauCeti.Analysis.PDE.GreenFunction.Representation.Jensen
import TauCeti.Analysis.PDE.GreenFunction.Representation.PlanarL1

/-!
# The Riesz representation of a subharmonic function on a disc

Let `u : ℂ → [-∞, ∞)` be subharmonic (`TauCeti.ESubharmonicOn`) on an open set `Ω ⊆ ℂ` containing
the closed disc `closedBall c R`, finite somewhere on each connected component of `Ω`, and let `ν`
be its Riesz measure: the measure on `Ω` with `∫ Δφ u = ∫ φ dν` for every test function `φ` on
`Ω`. This file proves that almost everywhere in the disc `D = ball c R`,
`u(x) = P_{c,R}[u](x) - ∫_D G(t, x) dν(t)`,
where `P_{c,R} = TauCeti.planarPoissonIntegral · c R` is the planar Poisson integral of the values
of `u` on the circle and `G = TauCeti.planarGreenKernelDisk c R` is the Green kernel of the disc
(`TauCeti.ESubharmonicOn.ae_eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk`). This
is the two-dimensional counterpart of
`TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel`, whose kernel
`TauCeti.ballGreenKernel` vanishes identically in dimension two.

The proof passes to the limit in Green's representation formula
`uₖ(x) = P[uₖ](x) - ∫_D G(y, x) Δuₖ(y) dy` for the smooth radial mollifications `uₖ = ρₖ ⋆ u`
(`TauCeti.eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk_mul_laplacian`), which lie
above `u` near the closed disc, are bounded above there and converge to `u` at every point
(`TauCeti.ESubharmonicOn.exists_mollification`). The Green potentials of the measures `Δuₖ`
converge in `L¹(D)` to that of `ν`, hence almost everywhere along a subsequence
(`TauCeti.exists_seq_tendsto_ae_setIntegral_planarGreenKernelDisk_mul_laplacian_convolution`).
Unlike on the unit ball of `ℝⁿ`, integrability of `u` on the circle is not available beforehand; it
comes from Fatou's lemma instead. At a point `x₀` where the Green potentials converge, Green's
representation makes the Poisson integrals `P[uₖ](x₀)` converge, so they are bounded below, and
then the Poisson integrals converge everywhere in the disc
(`TauCeti.tendsto_planarPoissonIntegral_of_le_of_tendsto`).

## Main declarations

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
