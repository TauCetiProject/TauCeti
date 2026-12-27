/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.RieszMeasure
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
public import TauCeti.Analysis.PDE.GreenFunction.Disk
public import TauCeti.Analysis.PDE.GreenFunction.Greenian
import TauCeti.Analysis.Complex.Poisson.Approximation
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Circle
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.RadialMollification
import TauCeti.Analysis.PDE.GreenFunction.Representation.Jensen
import TauCeti.Analysis.PDE.GreenFunction.Representation.PlanarL1
import TauCeti.Analysis.PDE.GreenFunction.Representation.Pointwise
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic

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

The identity then holds at **every** point of the disc. Read on `ℝ² = EuclideanSpace ℝ (Fin 2)`
through a linear isometry `e : ℝ² ≃ ℂ`, under which `u ∘ e` stays subharmonic
(`TauCeti.ESubharmonicOn.comp_linearIsometryEquiv`), both `P_{c,R}[u] - u` and the Green potential
of `ν` are superharmonic on the disc, so the almost-everywhere identity holds everywhere
(`TauCeti.ESubharmonicOn.eqOn_sub_setLIntegral_greenFunction_ball_two_of_ae_eq`). In this form the
Green potential is computed with the Green function `TauCeti.greenFunction` of the disc, valued in
`[0, ∞]` and equal to `⊤` on the diagonal: it is infinite at the atoms of `ν`, and `u = -∞` exactly
where it is infinite. Where `u` is finite, `ν` has no atom and the real formula with
`TauCeti.planarGreenKernelDisk` holds.

The real part of `u` is weakly subharmonic on `Ω`, so its distributional Laplacian is the Riesz
measure `μ_u = TauCeti.rieszMeasure volume Ω (fun y ↦ (u y).toReal)`, and the representation at
every point holds with `ν = μ_u`.

## Main declarations

* `TauCeti.ESubharmonicOn.ae_eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk`: the
  Riesz representation of a subharmonic function on a disc of `ℂ`, almost everywhere.
* `TauCeti.ESubharmonicOn.eq_planarPoissonIntegral_sub_setLIntegral_greenFunction_ball_two`: the
  Riesz representation on a disc at every point, with the Green function valued in `[0, ∞]`.
* `ESubharmonicOn.eq_planarPoissonIntegral_sub_setLIntegral_greenFunction_ball_two_rieszMeasure`:
  the same with `ν` the Riesz measure of `u`.
* `TauCeti.ESubharmonicOn.eq_bot_iff_setLIntegral_greenFunction_ball_two_eq_top`: the polar set
  `{u = -∞}` in the disc is where the Green potential of `ν` is infinite.
* `TauCeti.ESubharmonicOn.eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk`: the real
  Riesz representation at every point of the disc where `u` is finite.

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

/-! ### The Riesz representation at every point -/

section EveryPoint

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open InnerProductSpace
open scoped ENNReal

variable (e : ℝ² ≃ₗᵢ[ℝ] ℂ) {Ω : TopologicalSpace.Opens ℂ} {ν : Measure Ω} {c : ℂ} {R : ℝ}

/-- The map `t ↦ e⁻¹ t` from `Ω` to `ℝ²` is a measurable embedding. -/
private theorem measurableEmbedding_symm_comp_coe :
    MeasurableEmbedding fun t : Ω ↦ e.symm t :=
  e.symm.toHomeomorph.measurableEmbedding.comp
    (MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet)

/-- The preimage of the disc `B(e⁻¹ c, R)` of `ℝ²` under `t ↦ e⁻¹ t` is the preimage of `B(c, R)`
in `Ω`. -/
private theorem preimage_symm_comp_coe_ball :
    (fun t : Ω ↦ e.symm t) ⁻¹' ball (e.symm c) R = ((↑) : Ω → ℂ) ⁻¹' ball c R := by
  ext t
  simp only [mem_preimage, mem_ball, LinearIsometryEquiv.dist_map]

/-- Integrals over the disc `B(e⁻¹ c, R)` of `ℝ²` against the image of `ν` under `t ↦ e⁻¹ t` are
integrals over the preimage of `B(c, R)` in `Ω` against `ν`. -/
private theorem setIntegral_map_symm_comp_coe (k : ℂ → ℝ) :
    ∫ z in ball (e.symm c) R, k (e z) ∂ν.map (fun t : Ω ↦ e.symm t) =
      ∫ t in ((↑) : Ω → ℂ) ⁻¹' ball c R, k t ∂ν := by
  rw [(measurableEmbedding_symm_comp_coe e).restrict_map,
    (measurableEmbedding_symm_comp_coe e).integral_map, preimage_symm_comp_coe_ball]
  simp only [e.apply_symm_apply]

/-- The lower-integral version of `setIntegral_map_symm_comp_coe`. -/
private theorem setLIntegral_map_symm_comp_coe (k : ℂ → ℝ≥0∞) :
    ∫⁻ z in ball (e.symm c) R, k (e z) ∂ν.map (fun t : Ω ↦ e.symm t) =
      ∫⁻ t in ((↑) : Ω → ℂ) ⁻¹' ball c R, k t ∂ν := by
  rw [(measurableEmbedding_symm_comp_coe e).restrict_map,
    (measurableEmbedding_symm_comp_coe e).lintegral_map, preimage_symm_comp_coe_ball]
  simp only [e.apply_symm_apply]

variable [IsFiniteMeasureOnCompacts ν] {u : ℂ → EReal} {x : ℂ}

/-- **The Riesz representation on a disc holds at every point.** Let `u` be subharmonic on an
open `Ω ⊆ ℂ` containing the closed disc `closedBall c R`, in the sense of functions with values in
`[-∞, ∞)`, and finite somewhere on each connected component of `Ω`. Let `ν` be a measure on `Ω`,
finite on compact sets, representing the distributional Laplacian of `u` on `Ω`. Then for every
`x` in the disc `D = ball c R`,

`u(x) = P_{c,R}[u](x) - ∫_D G_D(x, t) dν(t)`,

in `[-∞, ∞)`, with `P_{c,R}[u]` the Poisson integral of the values of `u` on the circle and
`G_D = TauCeti.greenFunction` the Green function of the disc, valued in `[0, ∞]` and equal to `⊤`
on the diagonal, read in coordinates given by any linear isometry `e : ℝ² ≃ ℂ`. Off the diagonal
`G_D` is the Green kernel `TauCeti.planarGreenKernelDisk c R` (`TauCeti.greenFunction_ball_two`);
both sides are `⊥` where the Green potential is infinite. -/
theorem ESubharmonicOn.eq_planarPoissonIntegral_sub_setLIntegral_greenFunction_ball_two
    (hu : ESubharmonicOn u Ω) (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : ℂ → ℝ) x • (u x).toReal = ∫ t, (φ : ℂ → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω) (hx : x ∈ ball c R) :
    u x = (planarPoissonIntegral (fun y ↦ (u y).toReal) c R x : EReal) -
      ((∫⁻ t in ((↑) : Ω → ℂ) ⁻¹' ball c R,
        greenFunction (ball (e.symm c) R) (e.symm x) (e.symm t) ∂ν : ℝ≥0∞) : EReal) := by
  have hR : 0 < R := pos_of_mem_ball hx
  set P := planarPoissonIntegral (fun y ↦ (u y).toReal) c R with hP_def
  set ν' : Measure ℝ² := ν.map (fun t : Ω ↦ e.symm t) with hν'_def
  have hpre : e ⁻¹' ball c R = ball (e.symm c) R := e.preimage_ball c R
  -- On `ℝ²`, `u ∘ e` is subharmonic and `P ∘ e` harmonic on the disc `B(e⁻¹ c, R)`.
  have hu' : ESubharmonicOn (u ∘ e) (ball (e.symm c) R) :=
    hpre ▸ (hu.mono (ball_subset_closedBall.trans hΩ)).comp_linearIsometryEquiv e
  have hP : HarmonicOnNhd (P ∘ e) (ball (e.symm c) R) := by
    refine hpre ▸ (harmonicOnNhd_comp_linearIsometryEquiv_right_iff e).2 fun y hy ↦
      harmonicOnNhd_planarPoissonIntegral (hu.circleIntegrable_toReal Ω.isOpen
        (hfin c (hΩ (mem_closedBall_self hR.le))) hR hΩ) y ?_
    rw [abs_of_pos hR]
    exact Set.disjoint_right.mp sphere_disjoint_ball hy
  -- The image of `ν` is finite on the disc, `Ω` containing the compact closed disc.
  have hν' : ν' (ball (e.symm c) R) ≠ ⊤ := by
    have hK : IsCompact (((↑) : Ω → ℂ) ⁻¹' closedBall c R) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset fun y hy ↦ ⟨⟨y, hΩ hy⟩, rfl⟩]
      exact isCompact_closedBall c R
    rw [(measurableEmbedding_symm_comp_coe e).map_apply, preimage_symm_comp_coe_ball]
    exact ((measure_mono (preimage_mono ball_subset_closedBall)).trans_lt hK.measure_lt_top).ne
  -- The almost-everywhere representation on `ℂ`, read on `ℝ²` through `e`.
  have hae : ∀ᵐ y, y ∈ ball (e.symm c) R → (u ∘ e) y = (((P ∘ e) y -
      ∫ z in ball (e.symm c) R, planarGreenKernelDisk (e (e.symm c)) R (e y) (e z) ∂ν' : ℝ) :
        EReal) := by
    have h := e.measurePreserving.quasiMeasurePreserving.ae <|
      (ae_restrict_iff' measurableSet_ball).1
        (hu.ae_eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk hfin huν hΩ)
    filter_upwards [h] with y hy hyB
    rw [← hpre] at hyB
    rw [Function.comp_apply, hy hyB, e.apply_symm_apply,
      setIntegral_map_symm_comp_coe e fun t ↦ planarGreenKernelDisk c R (e y) t]
    simp only [hP_def, Function.comp_apply, planarGreenKernelDisk_comm c R (e y)]
  -- Every point: `P ∘ e - u ∘ e` and the Green potential are superharmonic on the disc.
  have hxB : e.symm x ∈ ball (e.symm c) R := by
    rwa [← hpre, mem_preimage, e.apply_symm_apply]
  have h := hu'.eqOn_sub_setLIntegral_greenFunction_ball_two_of_ae_eq e hP hν' hae hxB
  simp only [Function.comp_apply, e.apply_symm_apply] at h
  rw [h, ← setLIntegral_map_symm_comp_coe e fun t ↦
    greenFunction (ball (e.symm c) R) (e.symm x) (e.symm t)]
  simp only [hν'_def, e.symm_apply_apply]

/-- **The polar set of a subharmonic function on a disc.** Under the hypotheses of the Riesz
representation on a disc
(`TauCeti.ESubharmonicOn.eq_planarPoissonIntegral_sub_setLIntegral_greenFunction_ball_two`), a
point `x` of the disc has `u(x) = -∞` exactly when the Green potential `∫_D G_D(x, t) dν(t)` of
the Riesz measure is infinite. -/
theorem ESubharmonicOn.eq_bot_iff_setLIntegral_greenFunction_ball_two_eq_top
    (hu : ESubharmonicOn u Ω) (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : ℂ → ℝ) x • (u x).toReal = ∫ t, (φ : ℂ → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω) (hx : x ∈ ball c R) :
    u x = ⊥ ↔ ∫⁻ t in ((↑) : Ω → ℂ) ⁻¹' ball c R,
      greenFunction (ball (e.symm c) R) (e.symm x) (e.symm t) ∂ν = ⊤ := by
  rw [hu.eq_planarPoissonIntegral_sub_setLIntegral_greenFunction_ball_two e hfin huν hΩ hx]
  rw [sub_eq_add_neg, EReal.add_eq_bot_iff, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff,
    or_iff_right (EReal.coe_ne_bot _)]

/-- **The real Riesz representation on a disc at every point where the function is finite.**
Let `u` be subharmonic on an open `Ω ⊆ ℂ` containing the closed disc `closedBall c R`, finite
somewhere on each connected component of `Ω`, and let `ν` be a measure on `Ω`, finite on compact
sets, representing the distributional Laplacian of `u` on `Ω`. Then at every point `x` of the disc
`D = ball c R` with `u(x) ≠ -∞`,

`u(x) = P_{c,R}[u](x) - ∫_D G(t, x) dν(t)`,

with `G = TauCeti.planarGreenKernelDisk c R` the Green kernel of the disc, with pole `t`. This is
the identity of
`TauCeti.ESubharmonicOn.ae_eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk`, now at
each such point rather than almost everywhere. -/
theorem ESubharmonicOn.eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk
    (hu : ESubharmonicOn u Ω) (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : ℂ → ℝ) x • (u x).toReal = ∫ t, (φ : ℂ → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω) (hx : x ∈ ball c R) (hux : u x ≠ ⊥) :
    u x = ((planarPoissonIntegral (fun y ↦ (u y).toReal) c R x -
      ∫ t in ((↑) : Ω → ℂ) ⁻¹' ball c R, planarGreenKernelDisk c R t x ∂ν : ℝ) : EReal) := by
  let e : ℝ² ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hxB : e.symm x ∈ ball (e.symm c) R := by
    rwa [← e.preimage_ball, mem_preimage, e.apply_symm_apply]
  have hk := (hu.eq_bot_iff_setLIntegral_greenFunction_ball_two_eq_top e hfin huν hΩ hx).not.1 hux
  -- On `ℝ²`, with `ν` pushed forward along `t ↦ e⁻¹ t`: the Green function is `⊤` at the pole,
  -- so the finite potential forces the image of `ν` to have no atom there.
  set ν' : Measure ℝ² := ν.map (fun t : Ω ↦ e.symm t)
  have hpot : ∫⁻ z in ball (e.symm c) R, greenFunction (ball (e.symm c) R) (e.symm x) z ∂ν' =
      ∫⁻ t in ((↑) : Ω → ℂ) ⁻¹' ball c R,
        greenFunction (ball (e.symm c) R) (e.symm x) (e.symm t) ∂ν := by
    simpa only [e.symm_apply_apply] using setLIntegral_map_symm_comp_coe e fun t ↦
      greenFunction (ball (e.symm c) R) (e.symm x) (e.symm t)
  have h := setIntegral_planarGreenKernelDisk_eq_toReal_setLIntegral_greenFunction_ball_two e hxB
    (measure_singleton_eq_zero_of_setLIntegral_ne_top hxB (greenFunction_ball_two_self hxB)
      (hpot.trans_ne hk))
  rw [e.apply_symm_apply, e.apply_symm_apply, setIntegral_map_symm_comp_coe e
    (planarGreenKernelDisk c R x), hpot] at h
  simp only [planarGreenKernelDisk_comm c R x] at h
  rw [hu.eq_planarPoissonIntegral_sub_setLIntegral_greenFunction_ball_two e hfin huν hΩ hx,
    ← EReal.coe_ennreal_toReal hk, ← EReal.coe_sub, h]

/-- **The Riesz representation on a disc with the Riesz measure, at every point.** Let `u` be
subharmonic on an open `Ω ⊆ ℂ` containing the closed disc `closedBall c R`, in the sense of
functions with values in `[-∞, ∞)`, and finite somewhere on each connected component of `Ω` (for
instance, `Ω` connected and `u ≢ -∞`). Then for every `x` in the disc `D = ball c R`,

`u(x) = P_{c,R}[u](x) - ∫_D G_D(x, t) dμ_u(t)`,

in `[-∞, ∞)`, with `P_{c,R}[u]` the Poisson integral of the values of `u` on the circle,
`G_D = TauCeti.greenFunction` the Green function of the disc, valued in `[0, ∞]` and read in
coordinates given by any linear isometry `e : ℝ² ≃ ℂ`, and
`μ_u = TauCeti.rieszMeasure volume Ω (fun y ↦ (u y).toReal)` the Riesz measure of `u`, its
distributional Laplacian on `Ω`. -/
theorem
    ESubharmonicOn.eq_planarPoissonIntegral_sub_setLIntegral_greenFunction_ball_two_rieszMeasure
    (hu : ESubharmonicOn u Ω) (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    (hΩ : closedBall c R ⊆ Ω) (hx : x ∈ ball c R) :
    u x = (planarPoissonIntegral (fun y ↦ (u y).toReal) c R x : EReal) -
      ((∫⁻ t in ((↑) : Ω → ℂ) ⁻¹' ball c R,
        greenFunction (ball (e.symm c) R) (e.symm x) (e.symm t)
          ∂rieszMeasure volume Ω (fun y ↦ (u y).toReal) : ℝ≥0∞) : EReal) :=
  hu.eq_planarPoissonIntegral_sub_setLIntegral_greenFunction_ball_two e hfin
    (fun φ ↦ by simpa only [smul_eq_mul] using
      hu.weaklySubharmonicOn_toReal.integral_laplacian_mul_eq_integral_rieszMeasure φ) hΩ hx

end EveryPoint

end TauCeti
