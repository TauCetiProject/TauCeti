/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Pullback
public import TauCeti.Geometry.Manifold.DifferentialForm.DiscFamily
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection
import TauCeti.Topology.Circle.FreeLoop

/-!
# Stabilization of the framed charges of a smooth disc in a manifold

Let `(V, J)` be a Hermitian line over a manifold `M`, carrying metric connections `∇ₖ` for which
`J` is parallel and smooth sections `αₖ`, indexed along a filter `l` (for instance a sequence of
Seiberg–Witten solutions at parameters `rₖ → ∞`), and let `Θₖ = d(χ(|αₖ|²) τₖ) - fₖ` be their
cutoff currents (`CovariantDerivative.cutoffCurrent`). The **charge** of a smooth disc
`σ : ℂ → M` on the closed disc `D` of radius `r` is

`∫_D Θₖ(σ z)(∂ₛσ z, ∂ₜσ z) dz`,

with `∂ₛσ z` and `∂ₜσ z` the derivatives of `σ` along `1` and `i`. This file proves Taubes's
stabilization of these charges: if the collar `σ {r ≤ ‖z‖ ≤ b}` lies in an open set `A` on which,
eventually, `χ = 1` near `|αₖ|²` (the vacuum), and the `Θₖ` converge as currents, that is, their
readings in charts converge as distributions, then the charges of `σ` are eventually `2π n` for
one integer `n`
(`CovariantDerivative.IsHermitianLine.exists_int_eventually_setIntegral_cutoffCurrent_mfderiv_eq`).
That theorem takes a section of unit length on a neighbourhood of `σ(D_b)`; every point of `M` has
a neighbourhood on which one exists, so the conclusion holds for all discs in that neighbourhood
with no frame given (`CovariantDerivative.IsHermitianLine.`
`exists_mem_nhds_forall_exists_int_eventually_setIntegral_cutoffCurrent_mfderiv_eq`).

The proof has three steps.

* **The charge is a winding number.** For a section `e` of unit length near `σ(D_b)` and a cutoff
  `ψ` equal to `1` on `D` and supported inside radius `b`, the smoothed charge
  `∫ ψ(z) Θ(σ z)(∂ₛσ z, ∂ₜσ z) dz` is `2π` times the degree of the loop of coordinates of
  `α / |α|` in the frame `(e, J e)` along the circle of radius `r`
  (`CovariantDerivative.IsHermitianLine.integral_mul_cutoffCurrent_mfderiv_eq_two_pi_mul_degree`).
  This is `CovariantDerivative.IsHermitianLine.`
  `integralTopForm_smul_mpullback_cutoffCurrent_eq_two_pi_mul_degree`, read as a planar integral
  through `TauCeti.integralTopForm_euclideanSpace_smul_mpullback_comp_eq_integral`; in particular
  the smoothed charge lies in `2π ℤ`
  (`CovariantDerivative.IsHermitianLine.exists_int_integral_mul_cutoffCurrent_mfderiv_eq`).
* **Homotopy invariance.** Along a family of smooth discs `σ_p`, continuous in `p` along the circle
  of radius `r` over a preconnected set of parameters, with collars in the vacuum and images in
  the frame region, the loops of coordinates form a continuous family of circle maps, whose degree
  is locally constant; so all the discs carry the same smoothed charge
  (`CovariantDerivative.IsHermitianLine.integral_mul_cutoffCurrent_mfderiv_eq_of_continuousOn`).
* **Averaging over moved discs.** The flows of finitely many compactly supported vector fields
  move `σ` through a family of discs `φ_t ∘ σ` that is a submersion near `t = 0`
  (`TauCeti.exists_forall_eventually_isSubmersionAt_orderedFlowOf_comp`). For small times the moved
  discs keep their collars in the vacuum and their images in the frame region, so they all carry
  the smoothed charge of `σ`, and averaging over the times turns this common value into a pairing
  of `Θₖ` with fixed test functions, which converges; a convergent family in `2π ℤ` is eventually
  constant (`TauCeti.exists_int_eventually_eq_mul_of_contMDiffOn_of_surjective_mfderiv`). Finally
  `Θₖ` vanishes on the collar (`CovariantDerivative.IsHermitianLine.cutoffCurrent_eq_zero`), so the
  smoothed charge is the charge on `D`.

For a trivial line over a vector space the same stabilization is `TauCeti.SeibergWitten.`
`exists_int_eventually_integral_cutoffCurrent_comp_closedBall_eq_of_submersion`.
In Taubes's passage from Seiberg–Witten solutions on a symplectic four-manifold to
pseudoholomorphic curves, these eventually constant integers are the framed charges of discs from
which the limiting curve is reconstructed.

## Main results

In the namespace `CovariantDerivative.IsHermitianLine`:

* `integral_mul_cutoffCurrent_mfderiv_eq_two_pi_mul_degree`: the smoothed charge of a smooth disc is
  `2π` times a boundary winding number.
* `integral_mul_cutoffCurrent_mfderiv_eq_of_continuousOn`: homotopy invariance of the charge.
* `exists_int_eventually_setIntegral_cutoffCurrent_mfderiv_eq`: stabilization of the charges.
* `exists_mem_nhds_forall_exists_int_eventually_setIntegral_cutoffCurrent_mfderiv_eq`: stabilization
  for all small discs near a point, without a given frame.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5 (Proposition 5.6) and §6 (Lemma 6.2).
-/

public section

open Bundle Filter Function MeasureTheory Set TauCeti
open Metric Topology TopologicalSpace
open scoped ContDiff Distributions Manifold Real Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {J : Π x : M, V x →L[ℝ] V x}

namespace IsHermitianLine

/-! ### The coordinate of a nonvanishing section in a unit frame -/

/-- The coordinate `⟪e, α / |α|⟫ + i ⟪J e, α / |α|⟫` of the unit vector `α y / |α y|` in the frame
`(e y, J e y)` of the fibre of a Hermitian line. -/
def frameCoord (J : Π x : M, V x →L[ℝ] V x) (e α : Π x : M, V x) (y : M) : ℂ :=
  inner ℝ (e y) (‖α y‖⁻¹ • α y) + inner ℝ (J y (e y)) (‖α y‖⁻¹ • α y) * Complex.I

omit [TopologicalSpace M] [FiniteDimensional ℝ E] [T2Space M] in
/-- The value of `CovariantDerivative.IsHermitianLine.frameCoord`: the coordinate
`⟪e, α / |α|⟫ + i ⟪J e, α / |α|⟫` of `α y / |α y|` in the frame `(e y, J e y)`. -/
theorem frameCoord_apply (J : Π x : M, V x →L[ℝ] V x) (e α : Π x : M, V x) (y : M) :
    frameCoord J e α y =
      inner ℝ (e y) (‖α y‖⁻¹ • α y) + inner ℝ (J y (e y)) (‖α y‖⁻¹ • α y) * Complex.I :=
  (rfl)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- At a point where `e` has length one and `α` does not vanish, the frame coordinate of
`α / |α|` lies on the unit circle. -/
theorem norm_frameCoord {cov : CovariantDerivative I F V} (hL : cov.IsHermitianLine J)
    {e α : Π x : M, V x} {y : M} (he : ‖e y‖ = 1) (hα : α y ≠ 0) :
    ‖frameCoord J e α y‖ = 1 := by
  have hu : ‖‖α y‖⁻¹ • α y‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hα
  rw [frameCoord_apply, Complex.norm_add_mul_I, hL.inner_sq_add_inner_apply_sq_eq_norm_sq he, hu,
    one_pow, Real.sqrt_one]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- For smooth sections `e` and `α`, the frame coordinate of `α / |α|` is continuous at every
point where `α` does not vanish. -/
theorem continuousAt_frameCoord {cov : CovariantDerivative I F V}
    (hL : cov.IsHermitianLine J) {e α : Π x : M, V x} (he : CMDiff ∞ (T% e))
    (hα : CMDiff ∞ (T% α)) {y : M} (hy : α y ≠ 0) : ContinuousAt (frameCoord J e α) y := by
  have hu := TauCeti.VectorBundle.contMDiffAt_inv_norm_smul hα hy
  have hJe : CMDiff ∞ (T% fun x ↦ J x (e x)) := hL.contMDiff.clm_bundle_apply he
  have h₁ := ((he y).inner_bundle hu).continuousAt
  have h₂ := ((hJe y).inner_bundle hu).continuousAt
  exact (Complex.continuous_ofReal.continuousAt.comp h₁).add
    ((Complex.continuous_ofReal.continuousAt.comp h₂).mul continuousAt_const)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The frame coordinates `y ↦ ⟪e, α / |α|⟫ + i ⟪J e, α / |α|⟫` at the points `γ y` of a continuous
map `γ : Y → M` along which `α` does not vanish and `e` has length one, as a continuous map to the
unit circle. Along the boundary circle of a disc this is the loop whose degree is the charge of the
disc
(`CovariantDerivative.IsHermitianLine.integral_mul_cutoffCurrent_mfderiv_eq_two_pi_mul_degree`). -/
def frameCoordMap {cov : CovariantDerivative I F V} (hL : cov.IsHermitianLine J)
    {e α : Π x : M, V x} (he : CMDiff ∞ (T% e)) (hα : CMDiff ∞ (T% α)) {Y : Type*}
    [TopologicalSpace Y] (γ : C(Y, M)) (hγα : ∀ y, α (γ y) ≠ 0) (hγe : ∀ y, ‖e (γ y)‖ = 1) :
    C(Y, Circle) where
  toFun y := ⟨frameCoord J e α (γ y),
    mem_sphere_zero_iff_norm.2 (norm_frameCoord hL (hγe y) (hγα y))⟩
  continuous_toFun := (continuous_iff_continuousAt.2 fun y ↦
    (continuousAt_frameCoord hL he hα (hγα y)).comp γ.continuous.continuousAt).subtype_mk _

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The value of `CovariantDerivative.IsHermitianLine.frameCoordMap` at `y` is the frame coordinate
at `γ y`. -/
@[simp]
theorem coe_frameCoordMap_apply {cov : CovariantDerivative I F V} (hL : cov.IsHermitianLine J)
    {e α : Π x : M, V x} (he : CMDiff ∞ (T% e)) (hα : CMDiff ∞ (T% α)) {Y : Type*}
    [TopologicalSpace Y] (γ : C(Y, M)) (hγα : ∀ y, α (γ y) ≠ 0) (hγe : ∀ y, ‖e (γ y)‖ = 1)
    (y : Y) : (hL.frameCoordMap he hα γ hγα hγe y : ℂ) = frameCoord J e α (γ y) :=
  (rfl)

/-- If a cutoff equals `1` on the closed disc of radius `r > 0` and is supported in the open disc
of radius `b`, the points `r ζ` of the circle of radius `r` lie in the closed annulus
`r ≤ ‖z‖ ≤ b`. -/
private theorem mem_closedBall_and_le_norm {ψ : ℂ → ℝ} {r b : ℝ} (hr : 0 < r)
    (hψr : ∀ z ∈ closedBall (0 : ℂ) r, ψ z = 1) (hψb : tsupport ψ ⊆ ball 0 b) (ζ : Circle) :
    (r : ℂ) * ζ ∈ closedBall (0 : ℂ) b ∧ r ≤ ‖(r : ℂ) * ζ‖ := by
  -- `ψ r = 1`, so `r ∈ tsupport ψ ⊆ ball 0 b`.
  have hψ₁ : ψ r = 1 := hψr r (by simp [abs_of_pos hr])
  have hrb : r < b := by
    simpa [abs_of_pos hr] using hψb (subset_tsupport ψ (by simp [hψ₁] : (r : ℂ) ∈ support ψ))
  simp [abs_of_pos hr, hrb.le]

/-! ### The charge of a smooth disc -/

variable {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

/-- **The charge of a smooth disc is a winding number.** Let `σ : ℂ → M` be a smooth disc in the
base of a Hermitian line, `ψ` a `C¹` cutoff on `ℂ` equal to `1` on the closed disc of radius
`r > 0` and supported in the open disc of radius `b`, and `α` a smooth section such that, on the
image under `σ` of the closed annulus `r ≤ ‖z‖ ≤ b`, `α` does not vanish and `χ(|α|²) = 1`. Let `e`
be a smooth section of length one on an open set containing `σ` of the closed disc of radius `b`.
Then

`∫ ψ(z) Θ(σ z)(∂ₛσ z, ∂ₜσ z) dz = 2π deg d`,

where `d` is the loop `ζ ↦ ⟪e, α / |α|⟫ + i ⟪J e, α / |α|⟫` of coordinates of `α / |α|` in the frame
`(e, J e)` at the points `σ (r ζ)` (`CovariantDerivative.IsHermitianLine.frameCoord`), for instance
`CovariantDerivative.IsHermitianLine.frameCoordMap` along `ζ ↦ σ (r ζ)`. -/
theorem integral_mul_cutoffCurrent_mfderiv_eq_two_pi_mul_degree (hL : cov.IsHermitianLine J)
    {σ : ℂ → M} (hσ : ContMDiff 𝓘(ℝ, ℂ) I ∞ σ) {r b : ℝ} (hr : 0 < r)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψr : ∀ z ∈ closedBall (0 : ℂ) r, ψ z = 1)
    (hψb : tsupport ψ ⊆ ball 0 b)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαr : ∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ → α (σ z) ≠ 0 ∧ χ (‖α (σ z)‖ ^ 2) = 1)
    {e : Π x : M, V x} (he : CMDiff ∞ (T% e)) {W : Set M} (hW : IsOpen W)
    (hbW : σ '' closedBall 0 b ⊆ W) (he₁ : ∀ y ∈ W, ‖e y‖ = 1)
    (d : C(Circle, Circle))
    (hd : ∀ ζ : Circle, (d ζ : ℂ) = frameCoord J e α (σ (r * ζ))) :
    ∫ z, ψ z * cov.cutoffCurrent J χ α (σ z)
        ![mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I σ z Complex.I] =
      2 * π * Circle.degree d.toBasedLoop := by
  set ℓ := Complex.orthonormalBasisOneI.repr
  set f : EuclideanSpace ℝ (Fin 2) → M := σ ∘ ℓ.symm
  have hℓ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞ ℓ.symm :=
    ℓ.symm.toContinuousLinearEquiv.contDiff.contMDiff
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ f := hσ.comp hℓ
  let fb : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); I, M⟯ := ⟨f, hf⟩
  have hnorm : ∀ x, ‖ℓ.symm x‖ = ‖x‖ := ℓ.symm.norm_map
  have hψN : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 1 (ψ ∘ ℓ.symm) :=
    (hψ.comp ℓ.symm.toContinuousLinearEquiv.contDiff).contMDiff
  have hsupp : tsupport (ψ ∘ ℓ.symm) ⊆ id '' ball 0 b := by
    rw [image_id]
    intro x hx
    simpa [hnorm] using hψb (tsupport_comp_subset_preimage ψ ℓ.symm.continuous hx)
  have key := hL.integralTopForm_smul_mpullback_cutoffCurrent_eq_two_pi_mul_degree
    (Manifold.Orientation.euclideanSpace 2) fb (U := ⊤) (g := id) (b := b)
    isOpen_univ.isOpenEmbedding_subtypeVal
    (fun x _ ↦ Manifold.Orientation.isOrientationPreservingAt_id _ x)
    hr (fun _ _ ↦ Set.mem_univ _) (fun x _ ↦ contMDiffAt_id)
    (ψ := ψ ∘ ℓ.symm) hψN (fun x hx ↦ hψr _ (by simpa [hnorm] using hx)) hsupp hα hχ hχ₀
    (fun x hx hxr ↦ hαr _ (by simpa [hnorm] using hx) (by simpa [hnorm] using hxr))
    (e := fun y ↦ e (fb y)) (he.comp fb.contMDiff)
    (hW.preimage hf.continuous) (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hbW ⟨_, by simpa [hnorm] using hx, rfl⟩)
    (fun y hy ↦ he₁ _ hy) d (fun ζ y hy ↦ by
      have hy' : fb y = σ (↑r * ↑ζ) := by simp [fb, f, hy, ℓ]
      rw [hd ζ, ← hy', frameCoord_apply])
  -- Read the oriented integral over `ℝ²` as a planar integral over `ℂ`.
  rw [← key]
  exact (integralTopForm_euclideanSpace_smul_mpullback_comp_eq_integral (hσ.of_le (by simp))
    ((hL.isSmoothForm_cutoffCurrent hα hχ hχ₀).of_le bot_le) hψ.continuous
    (.of_tsupport_subset_image (isCompact_closedBall (0 : ℂ) b) continuous_id.continuousOn
      (by simpa using hψb.trans ball_subset_closedBall))).symm

/-- **The charge of a smooth disc is an integer multiple of `2π`.** Under the hypotheses of
`CovariantDerivative.IsHermitianLine.integral_mul_cutoffCurrent_mfderiv_eq_two_pi_mul_degree` on
`σ`, `ψ`, `α`, `χ` and the frame `e`, the smoothed charge `∫ ψ(z) Θ(σ z)(∂ₛσ z, ∂ₜσ z) dz` is `2π n`
for some integer `n`. -/
theorem exists_int_integral_mul_cutoffCurrent_mfderiv_eq (hL : cov.IsHermitianLine J)
    {σ : ℂ → M} (hσ : ContMDiff 𝓘(ℝ, ℂ) I ∞ σ) {r b : ℝ} (hr : 0 < r)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψr : ∀ z ∈ closedBall (0 : ℂ) r, ψ z = 1)
    (hψb : tsupport ψ ⊆ ball 0 b)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαr : ∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ → α (σ z) ≠ 0 ∧ χ (‖α (σ z)‖ ^ 2) = 1)
    {e : Π x : M, V x} (he : CMDiff ∞ (T% e)) {W : Set M} (hW : IsOpen W)
    (hbW : σ '' closedBall 0 b ⊆ W) (he₁ : ∀ y ∈ W, ‖e y‖ = 1) :
    ∃ n : ℤ, ∫ z, ψ z * cov.cutoffCurrent J χ α (σ z)
        ![mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I σ z Complex.I] = 2 * π * n := by
  have hS := mem_closedBall_and_le_norm hr hψr hψb
  have hcirc : Continuous fun ζ : Circle ↦ σ ((r : ℂ) * ζ) := hσ.continuous.comp (by fun_prop)
  let d := hL.frameCoordMap he hα ⟨_, hcirc⟩ (fun ζ ↦ (hαr _ (hS ζ).1 (hS ζ).2).1)
    fun ζ ↦ he₁ _ (hbW ⟨_, (hS ζ).1, rfl⟩)
  exact ⟨_, hL.integral_mul_cutoffCurrent_mfderiv_eq_two_pi_mul_degree hσ hr hψ hψr hψb hα hχ hχ₀
    hαr he hW hbW he₁ d fun _ ↦ hL.coe_frameCoordMap_apply he hα _ _ _ _⟩

/-- **The smoothed charge is the charge on the disc.** Let `ψ` be a cutoff on `ℂ` equal to `1` on
the closed disc of radius `r` and supported in the open disc of radius `b`, and let `σ : ℂ → M`
map the points `r < ‖z‖ ≤ b` into the vacuum of `α`, where `α ≠ 0` and `χ = 1` near `|α|²`. Since
the cutoff current vanishes there,

`∫ ψ(z) Θ(σ z)(∂ₛσ z, ∂ₜσ z) dz = ∫_{‖z‖ ≤ r} Θ(σ z)(∂ₛσ z, ∂ₜσ z) dz`. -/
theorem integral_mul_cutoffCurrent_mfderiv_eq_setIntegral (hL : cov.IsHermitianLine J)
    {σ : ℂ → M} {r b : ℝ} {ψ : ℂ → ℝ} (hψr : ∀ z ∈ closedBall (0 : ℂ) r, ψ z = 1)
    (hψb : tsupport ψ ⊆ ball 0 b) {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ}
    (hvac : ∀ z ∈ closedBall (0 : ℂ) b, r < ‖z‖ →
      α (σ z) ≠ 0 ∧ χ =ᶠ[𝓝 (‖α (σ z)‖ ^ 2)] 1) :
    ∫ z, ψ z * cov.cutoffCurrent J χ α (σ z)
        ![mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I σ z Complex.I] =
      ∫ z in closedBall (0 : ℂ) r, cov.cutoffCurrent J χ α (σ z)
        ![mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I σ z Complex.I] := by
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  by_cases hz : z ∈ closedBall (0 : ℂ) r
  · simp [indicator_of_mem hz, hψr z hz]
  rw [indicator_of_notMem hz]
  by_cases hzb : z ∈ closedBall (0 : ℂ) b
  · obtain ⟨h0, hχ⟩ := hvac z hzb (by simpa using hz)
    rw [hL.cutoffCurrent_eq_zero hα h0 hχ]
    simp
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hzb (ball_subset_closedBall (hψb h)), zero_mul]

/-- **Homotopy invariance of the charge.** Let `σ_p : ℂ → M`, `p ∈ S`, be smooth discs, depending
continuously on `p` along the circle of radius `r > 0`, over a preconnected set `S` of parameters.
Suppose that for every `p ∈ S` the disc `σ_p` satisfies the hypotheses of
`CovariantDerivative.IsHermitianLine.integral_mul_cutoffCurrent_mfderiv_eq_two_pi_mul_degree`, with
one cutoff `ψ` and one unit section `e` on an open set `W`: on the image of the closed annulus
`r ≤ ‖z‖ ≤ b`, `α` does not vanish and `χ(|α|²) = 1`, and `σ_p` maps the closed disc of radius `b`
into `W`. Then all the discs `σ_p`, `p ∈ S`, have the same smoothed charge
`∫ ψ(z) Θ(σ_p z)(∂ₛσ_p z, ∂ₜσ_p z) dz`. -/
theorem integral_mul_cutoffCurrent_mfderiv_eq_of_continuousOn (hL : cov.IsHermitianLine J)
    {P : Type*} [TopologicalSpace P] {S : Set P} (hS : IsPreconnected S) {σ : P → ℂ → M}
    (hσ : ∀ p ∈ S, ContMDiff 𝓘(ℝ, ℂ) I ∞ (σ p)) {r b : ℝ} (hr : 0 < r)
    (hσc : ContinuousOn (uncurry σ) (S ×ˢ sphere 0 r))
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψr : ∀ z ∈ closedBall (0 : ℂ) r, ψ z = 1)
    (hψb : tsupport ψ ⊆ ball 0 b)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαr : ∀ p ∈ S, ∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ →
      α (σ p z) ≠ 0 ∧ χ (‖α (σ p z)‖ ^ 2) = 1)
    {e : Π x : M, V x} (he : CMDiff ∞ (T% e)) {W : Set M} (hW : IsOpen W)
    (hbW : ∀ p ∈ S, σ p '' closedBall 0 b ⊆ W) (he₁ : ∀ y ∈ W, ‖e y‖ = 1)
    {p q : P} (hp : p ∈ S) (hq : q ∈ S) :
    ∫ z, ψ z * cov.cutoffCurrent J χ α (σ p z)
        ![mfderiv 𝓘(ℝ, ℂ) I (σ p) z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I (σ p) z Complex.I] =
      ∫ z, ψ z * cov.cutoffCurrent J χ α (σ q z)
        ![mfderiv 𝓘(ℝ, ℂ) I (σ q) z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I (σ q) z Complex.I] := by
  have hA := mem_closedBall_and_le_norm hr hψr hψb
  -- The boundary loops of the discs, read in the frame `(e, J e)`, form a continuous family of
  -- circle maps over `S`.
  have hloop : Continuous fun x : S × Circle ↦ σ x.1 ((r : ℂ) * x.2) :=
    hσc.comp_continuous (f := fun x : S × Circle ↦ ((x.1 : P), (r : ℂ) * x.2)) (by fun_prop)
      fun x ↦ ⟨x.1.property, by simp [abs_of_pos hr]⟩
  let G := hL.frameCoordMap he hα ⟨_, hloop⟩
    (fun x ↦ (hαr _ x.1.property _ (hA x.2).1 (hA x.2).2).1)
    fun x ↦ he₁ _ (hbW _ x.1.property ⟨_, (hA x.2).1, rfl⟩)
  have hcharge : ∀ x : S, ∫ z, ψ z * cov.cutoffCurrent J χ α (σ x z)
      ![mfderiv 𝓘(ℝ, ℂ) I (σ x) z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I (σ x) z Complex.I] =
      2 * π * (G.curry x).circleDegree := fun x ↦ by
    rw [← Circle.degree_toBasedLoop]
    exact hL.integral_mul_cutoffCurrent_mfderiv_eq_two_pi_mul_degree (hσ _ x.property) hr hψ hψr
      hψb hα hχ hχ₀ (hαr _ x.property) he hW (hbW _ x.property) he₁ (G.curry x) fun _ ↦ by simp [G]
  -- The degree is locally constant, hence constant on the preconnected set `S`.
  have := isPreconnected_iff_preconnectedSpace.1 hS
  have hdeg := (ContinuousMap.continuous_circleDegree.comp
    G.curry.continuous).isConst_of_preconnectedSpace ⟨p, hp⟩ ⟨q, hq⟩
  rw [hcharge ⟨p, hp⟩, hcharge ⟨q, hq⟩]
  simp only [Function.comp_apply] at hdeg
  rw [hdeg]

/-! ### Stabilization along a sequence of Hermitian lines -/

/-- The smoothed charges of the discs `G (t, ·)` of a smooth family through `σ = G (0, ·)`, for
times `t` in a ball over which the discs keep their collars in the vacuum and their images in the
frame region, are all the smoothed charge of `σ`, and that charge lies in `2π ℤ`. Here the
derivatives of the discs are read as derivatives of the family along `(0, 1)` and `(0, i)`. -/
private theorem forall_integral_mul_cutoffCurrent_eq_and_exists_int (hL : cov.IsHermitianLine J)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : X × ℂ → M}
    (hG : ContMDiff (𝓘(ℝ, X).prod 𝓘(ℝ, ℂ)) I ∞ G) {σ : ℂ → M} (hG₀ : (fun z ↦ G (0, z)) = σ)
    {ε r b : ℝ} (hε : 0 < ε) (hr : 0 < r) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψr : ∀ z ∈ closedBall (0 : ℂ) r, ψ z = 1) (hψb : tsupport ψ ⊆ ball 0 b)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαr : ∀ t ∈ ball (0 : X) ε, ∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ →
      α (G (t, z)) ≠ 0 ∧ χ (‖α (G (t, z))‖ ^ 2) = 1)
    {e : Π x : M, V x} (he : CMDiff ∞ (T% e)) {W : Set M} (hW : IsOpen W)
    (hGW : ∀ t ∈ ball (0 : X) ε, ∀ z ∈ closedBall (0 : ℂ) b, G (t, z) ∈ W)
    (he₁ : ∀ y ∈ W, ‖e y‖ = 1) :
    (∀ t ∈ ball (0 : X) ε, ∫ z, ψ z * cov.cutoffCurrent J χ α (G (t, z))
        ![mfderiv 𝓘(ℝ, X × ℂ) I G (t, z) (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I G (t, z) (0, Complex.I)] =
      ∫ z, ψ z * cov.cutoffCurrent J χ α (σ z)
        ![mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I σ z Complex.I]) ∧
    ∃ n : ℤ, ∫ z, ψ z * cov.cutoffCurrent J χ α (σ z)
        ![mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I σ z Complex.I] = 2 * π * n := by
  have hG' : ContMDiff 𝓘(ℝ, X × ℂ) I ∞ G := by
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hG
  have hdisc : ∀ t, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun z ↦ G (t, z) := fun t ↦
    hG'.comp (contDiff_prodMk_right t).contMDiff
  -- The derivative of the family along `(0, v)` is that of the disc `G (t, ·)` along `v`.
  have hpart : ∀ t z (v : ℂ), mfderiv 𝓘(ℝ, X × ℂ) I G (t, z) (0, v) =
      mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ G (t, z)) z v := fun t z v ↦ by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact MDifferentiableAt.mfderiv_uncurry_apply_zero_mk (f := fun t z ↦ G (t, z))
      ((hG (t, z)).mdifferentiableAt (by simp)) v
  have hGW' : ∀ t ∈ ball (0 : X) ε, (fun z ↦ G (t, z)) '' closedBall 0 b ⊆ W := by
    rintro t ht _ ⟨z, hz, rfl⟩
    exact hGW t ht z hz
  -- Charges are read as a function `Q` of the disc, so that `σ` can be substituted for `G (0, ·)`.
  let Q : (ℂ → M) → ℝ := fun f ↦ ∫ z, ψ z * cov.cutoffCurrent J χ α (f z)
    ![mfderiv 𝓘(ℝ, ℂ) I f z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I f z Complex.I]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · simp only [hpart]
    have h : Q (fun z ↦ G (t, z)) = Q (fun z ↦ G (0, z)) :=
      hL.integral_mul_cutoffCurrent_mfderiv_eq_of_continuousOn
        (convex_ball (0 : X) ε).isPreconnected (σ := fun t z ↦ G (t, z)) (fun t _ ↦ hdisc t) hr
        hG'.continuous.continuousOn hψ hψr hψb hα hχ hχ₀ hαr he hW hGW' he₁ ht
        (mem_ball_self hε)
    rwa [hG₀] at h
  · obtain ⟨n, hn⟩ := hL.exists_int_integral_mul_cutoffCurrent_mfderiv_eq (hdisc 0) hr hψ hψr hψb
      hα hχ hχ₀ (hαr 0 (mem_ball_self hε)) he hW (hGW' 0 (mem_ball_self hε)) he₁
    have h : Q (fun z ↦ G (0, z)) = 2 * π * n := hn
    rw [hG₀] at h
    exact ⟨n, h⟩

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]

/-- **Stabilization of the framed charges of a smooth disc.** Let `(V, J)` be a Hermitian line over
a finite-dimensional boundaryless Hausdorff manifold `M`, with connections `∇ₖ` and smooth sections
`αₖ` along a filter `l`, and cutoff currents `Θₖ` for a cutoff `χ` vanishing near `0`. Let
`σ : ℂ → M` be a smooth disc, `0 < r < b`, and suppose that

* the image of the closed annulus `r ≤ ‖z‖ ≤ b` under `σ` lies in an open set `A` on which,
  eventually along `l`, `χ = 1` near `|αₖ|²` (the vacuum);
* some smooth section `e` has length one on an open set `W` containing `σ` of the closed disc of
  radius `b`;
* the readings of the `Θₖ` in every preferred chart of `M` converge as distributions on the chart
  target.

Then the charges `∫_D Θₖ(σ z)(∂ₛσ z, ∂ₜσ z) dz` over the closed disc `D` of radius `r` are
eventually `2π n` for one integer `n`. -/
theorem exists_int_eventually_setIntegral_cutoffCurrent_mfderiv_eq {ι : Type*} {l : Filter ι}
    {cov : ι → CovariantDerivative I F V} [∀ k, ContMDiffCovariantDerivative (cov k) ∞]
    (hL : ∀ k, (cov k).IsHermitianLine J) {α : ι → Π x : M, V x}
    (hα : ∀ k, CMDiff ∞ (T% (α k))) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    {σ : ℂ → M} (hσ : ContMDiff 𝓘(ℝ, ℂ) I ∞ σ) {r b : ℝ} (hr : 0 < r) (hrb : r < b)
    {A : Set M} (hA : IsOpen A) (hσA : ∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ → σ z ∈ A)
    (hvac : ∀ᶠ k in l, ∀ y ∈ A, χ =ᶠ[𝓝 (‖α k y‖ ^ 2)] 1)
    {e : Π x : M, V x} (he : CMDiff ∞ (T% e)) {W : Set M} (hW : IsOpen W)
    (hσW : σ '' closedBall 0 b ⊆ W) (he₁ : ∀ y ∈ W, ‖e y‖ = 1)
    {ν : Measure E} [ν.IsAddHaarMeasure]
    (hlim : ∀ (y : M) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (extChartAt I y).target → ∀ m : Fin 2 → E,
        ∃ L, Tendsto (fun k ↦ ∫ v, φ v * ((cov k).cutoffCurrent J χ (α k)).inChartAt y v m ∂ν) l
          (𝓝 L)) :
    ∃ n : ℤ, ∀ᶠ k in l, ∫ z in closedBall (0 : ℂ) r, (cov k).cutoffCurrent J χ (α k) (σ z)
        ![mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I σ z Complex.I] = 2 * π * n := by
  -- In the vacuum, `χ(|α|²) = 1` near `|α|²`, and `α` has no zero since `χ` vanishes near `0`.
  have hvac' : ∀ k, (∀ y ∈ A, χ =ᶠ[𝓝 (‖α k y‖ ^ 2)] 1) → ∀ y ∈ A,
      α k y ≠ 0 ∧ χ (‖α k y‖ ^ 2) = 1 := fun k hk y hy ↦ by
    refine ⟨fun h ↦ ?_, (hk y hy).self_of_nhds⟩
    have h₁ := (hk y hy).self_of_nhds
    rw [h, norm_zero, zero_pow two_ne_zero, hχ₀.self_of_nhds] at h₁
    exact zero_ne_one h₁
  -- A cutoff `ψ` equal to `1` on the disc of radius `r` and supported in the disc of radius `b`.
  let β : ContDiffBump (0 : ℂ) := ⟨r, (r + b) / 2, hr, by linarith⟩
  have hψr : ∀ z ∈ closedBall (0 : ℂ) r, β z = 1 := fun z hz ↦ β.one_of_mem_closedBall hz
  have hψb : tsupport β ⊆ ball 0 b := by
    rw [β.tsupport_eq]
    exact closedBall_subset_ball (by simp only [β]; linarith)
  -- Flows of finitely many fields move `σ` through a family of discs `G (t, ·)` along which
  -- common quantized smoothed charges stabilize.
  obtain ⟨d, X, C, hC, hX, hXC, hstab⟩ :=
    exists_forall_exists_int_eventually_eq_mul_of_orderedFlowOf (I := I) hσ β.contDiff
      β.hasCompactSupport
  have hc : ∀ i, IsCompleteVectorField (X i) := fun i ↦
    isCompleteVectorField_of_isCompact_of_eq_zero_off ((hX i).of_le (by simp)) hC (hXC i)
  set G : (Fin d → ℝ) × ℂ → M := fun p ↦ orderedFlowOf X p.1 (σ p.2) with hG_def
  have hG : ContMDiff (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) I ∞ G :=
    (contMDiff_orderedFlowOf_uncurry le_top hX hc).comp
      (contMDiff_fst.prodMk (hσ.comp contMDiff_snd))
  have hG₀ : (fun z ↦ G (0, z)) = σ := funext fun z ↦ by
    simp [hG_def, Pi.zero_def, orderedFlowOf_zero]
  -- By compactness, for small times the moved discs keep their images in the frame region and
  -- their collars in the vacuum.
  have hnear : ∀ {K : Set ℂ} {U : Set M}, IsCompact K → IsOpen U → σ '' K ⊆ U →
      ∀ᶠ t in 𝓝 (0 : Fin d → ℝ), ∀ z ∈ K, G (t, z) ∈ U := fun hK hU hKU ↦
    hK.eventually_forall_of_forall_eventually fun z hz ↦
      hG.continuous.continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by simpa [← congrFun hG₀ z] using hKU ⟨z, hz, rfl⟩))
  obtain ⟨ε, hε, hεG⟩ := Metric.eventually_nhds_iff_ball.1
    ((hnear (isCompact_closedBall 0 b) hW hσW).and (hnear ((isCompact_closedBall 0 b).inter_right
      (isClosed_le continuous_const continuous_norm)) hA (by
        rintro _ ⟨z, ⟨hz, hzr⟩, rfl⟩
        exact hσA z hz hzr)))
  -- Eventually, the moved discs all carry the smoothed charge of `σ`, which lies in `2π ℤ`.
  have hk := hvac.mono fun k hk ↦ forall_integral_mul_cutoffCurrent_eq_and_exists_int (hL k) hG
    hG₀ hε hr (β.contDiff (n := 1)) hψr hψb (hα k) hχ hχ₀
    (fun t ht z hz hzr ↦ hvac' k hk _ ((hεG t ht).2 z ⟨hz, hzr⟩)) he hW
    (fun t ht ↦ (hεG t ht).1) he₁
  obtain ⟨n, hn⟩ := hstab _ (ball_mem_nhds 0 hε) (ν := ν)
    (fun k ↦ ((hL k).isSmoothForm_cutoffCurrent (hα k) hχ hχ₀).of_le bot_le) hlim
    (hk.mono fun _ h ↦ h.1) (hk.mono fun _ h ↦ h.2)
  -- On the collar the cutoff current vanishes, and `ψ = 1` on the disc, so the smoothed charge is
  -- the charge on the disc.
  refine ⟨n, (hn.and hvac).mono fun k ⟨hkn, hkv⟩ ↦ ?_⟩
  rw [← (hL k).integral_mul_cutoffCurrent_mfderiv_eq_setIntegral hψr hψb (hα k)
    fun z hz hzr ↦ ⟨(hvac' k hkv _ (hσA z hz hzr.le)).1, hkv _ (hσA z hz hzr.le)⟩]
  exact hkn

/-- **Stabilization of the framed charges of small discs.** Under the hypotheses of
`CovariantDerivative.IsHermitianLine.exists_int_eventually_setIntegral_cutoffCurrent_mfderiv_eq` on
the Hermitian lines and the convergence of their cutoff currents, every point `x` of `M` has a
neighbourhood `W` such that, for every smooth disc `σ` mapping the closed disc of radius `b > r > 0`
into `W` whose image of the closed annulus `r ≤ ‖z‖ ≤ b` lies in an open set where, eventually,
`χ = 1` near `|αₖ|²`, the charges of `σ` on the closed disc of radius `r` are eventually `2π n` for
one integer `n`. No unit section has to be given: one exists near `x`. -/
theorem exists_mem_nhds_forall_exists_int_eventually_setIntegral_cutoffCurrent_mfderiv_eq
    {ι : Type*} {l : Filter ι} {cov : ι → CovariantDerivative I F V}
    [∀ k, ContMDiffCovariantDerivative (cov k) ∞] (hL : ∀ k, (cov k).IsHermitianLine J)
    {α : ι → Π x : M, V x} (hα : ∀ k, CMDiff ∞ (T% (α k))) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {ν : Measure E} [ν.IsAddHaarMeasure]
    (hlim : ∀ (y : M) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (extChartAt I y).target → ∀ m : Fin 2 → E,
        ∃ L, Tendsto (fun k ↦ ∫ v, φ v * ((cov k).cutoffCurrent J χ (α k)).inChartAt y v m ∂ν) l
          (𝓝 L))
    (x : M) : ∃ W ∈ 𝓝 x, ∀ {σ : ℂ → M}, ContMDiff 𝓘(ℝ, ℂ) I ∞ σ → ∀ {r b : ℝ}, 0 < r → r < b →
      σ '' closedBall 0 b ⊆ W → ∀ {A : Set M}, IsOpen A →
      (∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ → σ z ∈ A) →
      (∀ᶠ k in l, ∀ y ∈ A, χ =ᶠ[𝓝 (‖α k y‖ ^ 2)] 1) →
      ∃ n : ℤ, ∀ᶠ k in l, ∫ z in closedBall (0 : ℂ) r, (cov k).cutoffCurrent J χ (α k) (σ z)
        ![mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I σ z Complex.I] = 2 * π * n := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    -- With no lines at all, every statement along `l` holds.
    exact ⟨univ, univ_mem, fun _ _ _ _ _ _ _ _ _ _ ↦ ⟨0, Eventually.of_forall isEmptyElim⟩⟩
  | inr h =>
    -- Near `x` the line has a unit section, a frame on a neighbourhood.
    obtain ⟨e, he, W, hW, hxW, he₁⟩ := TauCeti.VectorBundle.exists_contMDiff_section_norm_eq_one
      I F V (by rw [(hL h.some).finrank_eq_two]; norm_num) x
    exact ⟨W, hW.mem_nhds hxW, fun hσ _ _ hr hrb hσW _ hA hσA hvac ↦
      exists_int_eventually_setIntegral_cutoffCurrent_mfderiv_eq hL hα hχ hχ₀ hσ hr hrb hA hσA
        hvac he hW hσW he₁ hlim⟩

end IsHermitianLine

end CovariantDerivative
