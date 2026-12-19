/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Pullback
public import TauCeti.Geometry.Manifold.DifferentialForm.DiscFamily
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Euclidean
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Discrete
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection
import TauCeti.Topology.Circle.FreeLoop

/-!
# Stabilization of the disc charges of Hermitian lines

Let `(V, J, ∇ₖ)` be a family of Hermitian lines on one bundle `V` over a manifold `M`, along a
filter `l`, with smooth sections `αₖ` and cutoff currents `Θₖ = d(χ(|αₖ|²) τₖ) - fₖ`
(`CovariantDerivative.cutoffCurrent`). The *charge* of a smooth disc `σ : ℂ → M` is the pairing
`∫ ψ(z) Θₖ(σ z)(∂ₛσ, ∂ₜσ) dz` of `Θₖ` with `σ`, against a cutoff `ψ` equal to `1` on the closed
disc of radius `r` and supported in the disc of radius `b`. When `σ` maps the annulus
`r ≤ ‖z‖ ≤ b` into the vacuum region, where `αₖ` does not vanish and `χ(|αₖ|²) = 1`, it is the
framed charge `2π deg dₖ` of the disc, where `dₖ` is the loop of coordinates of `αₖ / |αₖ|` in a
unit frame along the circle of radius `r`. This file shows that these integers are eventually
constant when the cutoff currents converge as currents.

* **The disc charge in plane coordinates.** The disc charge along a smooth map
  (`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_smul_mpullback_cutoffCurrent_eq_two_pi_mul_degree`), read through the
  identification `ℂ ≃ ℝ²` of `Complex.orthonormalBasisOneI`, is the plane pairing above
  (`CovariantDerivative.IsHermitianLine.`
  `integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree`). The coordinates of
  `α / |α|` in an orthonormal frame `(e, J e)` lie on the unit circle, so every disc with a unit
  frame along it has a charge in `2π ℤ` (`CovariantDerivative.IsHermitianLine.`
  `exists_int_integral_mul_cutoffCurrent_apply_mfderiv_eq`).
* **Homotopy invariance.** Along a family of smooth discs `σ_p`, continuous in `p` along the circle
  of radius `r` over a preconnected set of parameters, with collars in the vacuum and images where
  one section `e` has length one, the boundary loops of frame coordinates form a continuous family
  of circle maps, whose degree is locally constant; so all the discs carry the same charge
  (`CovariantDerivative.IsHermitianLine.`
  `integral_mul_cutoffCurrent_apply_mfderiv_eq_of_continuousOn`).
* **The charge on the closed disc.** Since `Θ` vanishes where `χ = 1` near `|α|²`, the plane
  pairing is the integral `∫_{‖z‖ ≤ r} Θ(σ z)(∂ₛσ, ∂ₜσ) dz` over the closed disc
  (`CovariantDerivative.IsHermitianLine.integral_mul_cutoffCurrent_apply_mfderiv_eq_setIntegral`).
* **Stabilization.** Suppose that a fixed open neighbourhood `O` of the image of the annulus lies
  eventually in every vacuum region, that a unit section `e` of `V` is given on a neighbourhood of
  the image of the closed disc, and that the readings of `Θₖ` in the preferred charts converge as
  distributions. Then the charges of `σ` are eventually `2π n` for one integer `n`
  (`CovariantDerivative.IsHermitianLine.`
  `exists_int_eventually_integral_mul_cutoffCurrent_apply_mfderiv_eq`). The same holds for the
  charges on the closed disc of radius `r` (`CovariantDerivative.IsHermitianLine.`
  `exists_int_eventually_setIntegral_cutoffCurrent_apply_mfderiv_eq`). Every point of `M` has a
  neighbourhood carrying a unit section, so for all discs in that neighbourhood the stabilization
  needs no given frame (`CovariantDerivative.IsHermitianLine.`
  `exists_mem_nhds_forall_exists_int_eventually_setIntegral_cutoffCurrent_apply_mfderiv_eq`).

The proof moves `σ` by the flows `φ^X_t` of finitely many compactly supported vector fields
spanning the tangent spaces along it
(`TauCeti.exists_forall_exists_int_eventually_eq_mul_of_orderedFlowOf`).
For small times `t` the moved discs `φ^X_t ∘ σ` keep the image of the annulus in `O` and the closed
disc where `e` is a unit frame, so their charges lie in `2π ℤ`. The charges depend continuously on
`t`, hence they are constant on a ball of times. A pairing common to the discs of such a family is
a pairing of `Θₖ` with fixed test functions, so it converges, and being quantized, it stabilizes.

## Main results

* `CovariantDerivative.IsHermitianLine.`
  `integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree`: the plane pairing of a disc is
  `2π` times its boundary winding number.
* `CovariantDerivative.IsHermitianLine.exists_int_integral_mul_cutoffCurrent_apply_mfderiv_eq`:
  the plane pairing of a disc with a unit frame lies in `2π ℤ`.
* `CovariantDerivative.IsHermitianLine.`
  `exists_int_eventually_integral_mul_cutoffCurrent_apply_mfderiv_eq`: stabilization of the
  charges along a family of Hermitian lines whose cutoff currents converge.
* `CovariantDerivative.IsHermitianLine.`
  `integral_mul_cutoffCurrent_apply_mfderiv_eq_of_continuousOn`: homotopy invariance of the charge.
* `CovariantDerivative.IsHermitianLine.`
  `exists_int_eventually_setIntegral_cutoffCurrent_apply_mfderiv_eq`: stabilization of the charges
  on the closed disc.
* `CovariantDerivative.IsHermitianLine.`
  `exists_mem_nhds_forall_exists_int_eventually_setIntegral_cutoffCurrent_apply_mfderiv_eq`:
  stabilization for all small discs near a point, without a given frame.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5 (Proposition 5.6) and §6 (Lemma 6.2).
-/

public section

open Bundle Filter Function MeasureTheory Set TauCeti
open Metric Topology TopologicalSpace
open scoped ContDiff Manifold Real Topology

noncomputable section

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {J : Π x : M, V x →L[ℝ] V x}

section Disc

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

variable {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

/-- **The disc charge in plane coordinates.** Let `u : ℂ → M` be a smooth disc in the base of a
Hermitian line, `ψ` a `C¹` cutoff on `ℂ` equal to `1` on `closedBall 0 r` and supported in
`ball 0 b`, and `α` a smooth section, with `χ` a smooth cutoff vanishing near `0`, such that on the
image of the annulus `r ≤ ‖z‖ ≤ b` the section `α` does not vanish and `χ(|α|²) = 1`. Let `e` be a
smooth section of `V` along `u`, of length one near `closedBall 0 b`. Then the cutoff current `Θ`
satisfies

`∫ ψ(z) Θ(u z)(∂ₛu, ∂ₜu) dz = 2π deg d`,

where `d` is the loop of coordinates `⟪e, α / |α|⟫ + i ⟪J e, α / |α|⟫` of `α ∘ u / |α ∘ u|` in the
frame `(e, J e)` along the circle of radius `r`. -/
theorem integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree
    (hL : cov.IsHermitianLine J) {u : ℂ → M} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) {r b : ℝ}
    (hr : 0 < r) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψr : ∀ z ∈ closedBall (0 : ℂ) r, ψ z = 1)
    (hψb : tsupport ψ ⊆ ball 0 b)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαr : ∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ → α (u z) ≠ 0 ∧ χ (‖α (u z)‖ ^ 2) = 1)
    {e : Π z : ℂ, V (u z)}
    (he : ContMDiff 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, F)) ∞ (fun z ↦ TotalSpace.mk' F (E := V) (u z) (e z)))
    {W : Set ℂ} (hW : IsOpen W) (hbW : closedBall 0 b ⊆ W) (he₁ : ∀ z ∈ W, ‖e z‖ = 1)
    (d : C(Circle, Circle))
    (hd : ∀ ζ : Circle, (d ζ : ℂ) =
      inner ℝ (e (r * ζ)) (‖α (u (r * ζ))‖⁻¹ • α (u (r * ζ))) +
        inner ℝ (J (u (r * ζ)) (e (r * ζ))) (‖α (u (r * ζ))‖⁻¹ • α (u (r * ζ))) * Complex.I) :
    ∫ z, ψ z * cov.cutoffCurrent J χ α (u z)
        ![mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I u z Complex.I] =
      2 * π * Circle.degree d.toBasedLoop := by
  -- Read the disc on `ℝ²` through `R`, where the disc charge along a map applies with `g = id`.
  set R : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr with hR
  have hRs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞ R.symm :=
    R.symm.contDiff.contMDiff
  let f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); I, M⟯ :=
    ⟨u ∘ R.symm, hu.comp hRs⟩
  have hnorm (x : EuclideanSpace ℝ (Fin 2)) : ‖R.symm x‖ = ‖x‖ := R.symm.norm_map x
  have hψc : HasCompactSupport ψ := (isCompact_closedBall 0 b).of_isClosed_subset
    (isClosed_tsupport ψ) (hψb.trans ball_subset_closedBall)
  have hsupp : tsupport (ψ ∘ R.symm) = R '' tsupport ψ :=
    Homeomorph.tsupport_comp_symm R.toHomeomorph ψ
  have key := hL.integralTopForm_smul_mpullback_cutoffCurrent_eq_two_pi_mul_degree
    (Manifold.Orientation.euclideanSpace 2) f (U := ⊤) (g := id)
    isOpen_univ.isOpenEmbedding_subtypeVal
    (fun x _ ↦ Manifold.Orientation.isOrientationPreservingAt_id _ x) hr
    (subset_univ _) (fun x _ ↦ contMDiffAt_id) (ψ := ψ ∘ R.symm)
    (hψ.comp R.symm.contDiff).contMDiff (fun x hx ↦ hψr _ (by simpa [hnorm] using hx))
    (by
      rw [hsupp]
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨R z, by simpa using hψb hz, rfl⟩)
    hα hχ hχ₀ (fun x hx hxr ↦ hαr _ (by simpa [hnorm] using hx) (by simpa [hnorm] using hxr))
    (e := fun y ↦ e (R.symm y)) (he.comp hRs) (hW.preimage R.symm.continuous)
    (by
      rintro _ ⟨y, hy, rfl⟩
      exact hbW (by simpa [hnorm] using hy))
    (fun y hy ↦ he₁ _ hy) d
    (by
      intro ζ y hy
      have hy' : R.symm y = r * ζ := by
        subst hy
        simp [hR]
      have h := hd ζ
      rw [← hy'] at h
      simpa only [f, ContMDiffMap.coeFn_mk, Function.comp_apply] using h)
  rw [show ⇑f = u ∘ R.symm from ContMDiffMap.coeFn_mk _ _] at key
  exact (integral_mul_apply_mfderiv_eq_integralTopForm
    ((hL.isSmoothForm_cutoffCurrent hα hχ hχ₀).of_le (by simp)) (hu.of_le (by simp)) hψ.continuous
    hψc).trans key

/-- **The disc charge is quantized.** Under the hypotheses of
`CovariantDerivative.IsHermitianLine.integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree`
on `u`, `ψ`, `α`, `χ` and the unit section `e` along `u`, the plane pairing
`∫ ψ(z) Θ(u z)(∂ₛu, ∂ₜu) dz` of the cutoff current with the disc is `2π n` for an integer `n`. -/
theorem exists_int_integral_mul_cutoffCurrent_apply_mfderiv_eq
    (hL : cov.IsHermitianLine J) {u : ℂ → M} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) {r b : ℝ}
    (hr : 0 < r) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψr : ∀ z ∈ closedBall (0 : ℂ) r, ψ z = 1)
    (hψb : tsupport ψ ⊆ ball 0 b)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαr : ∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ → α (u z) ≠ 0 ∧ χ (‖α (u z)‖ ^ 2) = 1)
    {e : Π z : ℂ, V (u z)}
    (he : ContMDiff 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, F)) ∞ (fun z ↦ TotalSpace.mk' F (E := V) (u z) (e z)))
    {W : Set ℂ} (hW : IsOpen W) (hbW : closedBall 0 b ⊆ W) (he₁ : ∀ z ∈ W, ‖e z‖ = 1) :
    ∃ n : ℤ, ∫ z, ψ z * cov.cutoffCurrent J χ α (u z)
        ![mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I u z Complex.I] = 2 * π * n := by
  -- The loop of coordinates of `α / |α|` in the frame `(e, J e)` along the circle of radius `r`,
  -- which lies in the annulus.
  have hmem := mem_closedBall_and_le_norm hr hψr hψb
  obtain ⟨d, hd⟩ := exists_continuousMap_frameCoordinate hL hα hu he
    (γ := fun ζ : Circle ↦ (r : ℂ) * ζ) (continuous_const.mul continuous_subtypeVal)
    (fun ζ ↦ (hαr _ (hmem ζ).1 (hmem ζ).2).1)
    fun ζ ↦ he₁ _ (hbW (hmem ζ).1)
  exact ⟨_, integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree hL hu hr hψ hψr hψb hα
    hχ hχ₀ hαr he hW hbW he₁ d hd⟩

/-- **The smoothed charge is the charge on the disc.** Let `ψ` be a cutoff on `ℂ` equal to `1` on
the closed disc of radius `r` and supported in the open disc of radius `b`, and let `u : ℂ → M`
map the points `r < ‖z‖ ≤ b` into the vacuum of `α`, where `α ≠ 0` and `χ = 1` near `|α|²`. Since
the cutoff current vanishes there,

`∫ ψ(z) Θ(u z)(∂ₛu, ∂ₜu) dz = ∫_{‖z‖ ≤ r} Θ(u z)(∂ₛu, ∂ₜu) dz`. -/
theorem integral_mul_cutoffCurrent_apply_mfderiv_eq_setIntegral (hL : cov.IsHermitianLine J)
    {u : ℂ → M} {r b : ℝ} {ψ : ℂ → ℝ} (hψr : ∀ z ∈ closedBall (0 : ℂ) r, ψ z = 1)
    (hψb : tsupport ψ ⊆ ball 0 b) {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ}
    (hvac : ∀ z ∈ closedBall (0 : ℂ) b, r < ‖z‖ →
      α (u z) ≠ 0 ∧ χ =ᶠ[𝓝 (‖α (u z)‖ ^ 2)] 1) :
    ∫ z, ψ z * cov.cutoffCurrent J χ α (u z)
        ![mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I u z Complex.I] =
      ∫ z in closedBall (0 : ℂ) r, cov.cutoffCurrent J χ α (u z)
        ![mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I u z Complex.I] := by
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

/-- **Homotopy invariance of the disc charge.** Let `σ_p : ℂ → M`, `p ∈ S`, be smooth discs,
depending continuously on `p` along the circle of radius `r > 0`, over a preconnected set `S` of
parameters. Suppose that every disc `σ_p` satisfies the hypotheses of
`CovariantDerivative.IsHermitianLine.integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree`
with one cutoff `ψ` and the restriction of one smooth section `e` of length one on an open set `W`:
on the image of the closed annulus `r ≤ ‖z‖ ≤ b`, `α` does not vanish and `χ(|α|²) = 1`, and `σ_p`
maps the closed disc of radius `b` into `W`. Then all the discs `σ_p`, `p ∈ S`, have the same
charge `∫ ψ(z) Θ(σ_p z)(∂ₛσ_p, ∂ₜσ_p) dz`. -/
theorem integral_mul_cutoffCurrent_apply_mfderiv_eq_of_continuousOn (hL : cov.IsHermitianLine J)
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
  obtain ⟨G, hG⟩ := exists_continuousMap_frameCoordinate hL hα contMDiff_id (e := e) he hloop
    (fun x ↦ (hαr _ x.1.property _ (hA x.2).1 (hA x.2).2).1)
    fun x ↦ he₁ _ (hbW _ x.1.property ⟨_, (hA x.2).1, rfl⟩)
  have hcharge (x : S) : ∫ z, ψ z * cov.cutoffCurrent J χ α (σ x z)
      ![mfderiv 𝓘(ℝ, ℂ) I (σ x) z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I (σ x) z Complex.I] =
      2 * π * (G.curry x).circleDegree := by
    have hx := hσ _ x.property
    rw [← Circle.degree_toBasedLoop]
    exact integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree hL hx hr hψ hψr hψb hα hχ
      hχ₀ (hαr _ x.property) (e := fun z ↦ e (σ x z)) (he.comp hx) (hW.preimage hx.continuous)
      (fun z hz ↦ hbW _ x.property ⟨z, hz, rfl⟩) (fun z hz ↦ he₁ _ hz) (G.curry x)
      fun ζ ↦ hG (x, ζ)
  -- The degree is locally constant, hence constant on the preconnected set `S`.
  have := isPreconnected_iff_preconnectedSpace.1 hS
  have hdeg := (ContinuousMap.continuous_circleDegree.comp
    G.curry.continuous).isConst_of_preconnectedSpace ⟨p, hp⟩ ⟨q, hq⟩
  rw [hcharge ⟨p, hp⟩, hcharge ⟨q, hq⟩]
  simp only [Function.comp_apply] at hdeg
  rw [hdeg]

end Disc

/-- **Stabilization of the disc charges of Hermitian lines.** Let `(V, J, ∇ₖ)` be Hermitian lines
on one bundle over a finite-dimensional boundaryless manifold `M`, along a filter `l`, with smooth
sections `αₖ` and a smooth cutoff `χ` vanishing near `0`, and suppose that the readings of the
cutoff currents `Θₖ` in the preferred charts converge as distributions. Let `σ : ℂ → M` be a smooth
disc and `ψ` a smooth cutoff on `ℂ`, equal to `1` on `closedBall 0 r` and supported in
`ball 0 b`. Suppose that an open set `O` containing the image of the annulus `r ≤ ‖z‖ ≤ b` lies
eventually in the vacuum region, where `αₖ` does not vanish and `χ(|αₖ|²) = 1`, and that a smooth
section `e` of `V` has length one on an open set `W` containing `σ (closedBall 0 b)`. Then the
charges `∫ ψ(z) Θₖ(σ z)(∂ₛσ, ∂ₜσ) dz` are eventually `2π n` for one integer `n`. -/
theorem exists_int_eventually_integral_mul_cutoffCurrent_apply_mfderiv_eq
    [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] {ι : Type*} {l : Filter ι}
    {cov : ι → CovariantDerivative I F V} [∀ k, ContMDiffCovariantDerivative (cov k) ∞]
    (hL : ∀ k, (cov k).IsHermitianLine J) {α : ι → Π x : M, V x}
    (hα : ∀ k, CMDiff ∞ (T% (α k))) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    {ν : Measure E} [ν.IsAddHaarMeasure]
    (hlim : ∀ (y : M) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (extChartAt I y).target → ∀ m : Fin 2 → E, ∃ L, Tendsto
        (fun k ↦ ∫ v, φ v * ((cov k).cutoffCurrent J χ (α k)).inChartAt y v m ∂ν) l (𝓝 L))
    {σ : ℂ → M} (hσ : ContMDiff 𝓘(ℝ, ℂ) I ∞ σ) {r b : ℝ} (hr : 0 < r) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψr : ∀ z ∈ closedBall (0 : ℂ) r, ψ z = 1)
    (hψb : tsupport ψ ⊆ ball 0 b) {O : Set M} (hO : IsOpen O)
    (hσO : ∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ → σ z ∈ O)
    (hvac : ∀ᶠ k in l, ∀ y ∈ O, α k y ≠ 0 ∧ χ (‖α k y‖ ^ 2) = 1)
    {e : Π x : M, V x} (he : CMDiff ∞ (T% e)) {W : Set M} (hW : IsOpen W)
    (hσW : σ '' closedBall 0 b ⊆ W) (he₁ : ∀ y ∈ W, ‖e y‖ = 1) :
    ∃ n : ℤ, ∀ᶠ k in l, ∫ z, ψ z * (cov k).cutoffCurrent J χ (α k) (σ z)
        ![mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I σ z Complex.I] = 2 * π * n := by
  set Θ : ι → RoughForm I M ℝ 2 := fun k ↦ (cov k).cutoffCurrent J χ (α k)
  have hΘ (k : ι) : IsSmoothForm I 0 (Θ k) :=
    ((hL k).isSmoothForm_cutoffCurrent (hα k) hχ hχ₀).of_le (by simp)
  have hψc : HasCompactSupport ψ := (isCompact_closedBall 0 b).of_isClosed_subset
    (isClosed_tsupport ψ) (hψb.trans ball_subset_closedBall)
  -- Move `σ` by the flows of fields spanning the tangent spaces along it.
  obtain ⟨d, X, C, hC, hX, hXC, hstab⟩ :=
    exists_forall_exists_int_eventually_eq_mul_of_orderedFlowOf hσ hψ hψc
  set G : (Fin d → ℝ) × ℂ → M := fun p ↦ orderedFlowOf X p.1 (σ p.2)
  have hG : ContMDiff 𝓘(ℝ, (Fin d → ℝ) × ℂ) I ∞ G := contMDiff_orderedFlowOf_comp hσ hC hX hXC
  have hslice (t : Fin d → ℝ) : ContMDiff 𝓘(ℝ, ℂ) I ∞ (fun z ↦ G (t, z)) :=
    hG.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hG0 (z : ℂ) : G (0, z) = σ z := congrFun (orderedFlowOf_zero X) (σ z)
  -- For small times the moved discs keep the annulus in `O` and the closed disc in `W`.
  have hnear : ∀ᶠ t in 𝓝 (0 : Fin d → ℝ), (∀ z ∈ closedBall (0 : ℂ) b ∩ {z | r ≤ ‖z‖},
      G (t, z) ∈ O) ∧ ∀ z ∈ closedBall (0 : ℂ) b, G (t, z) ∈ W := by
    refine (((isCompact_closedBall 0 b).inter_right
      (isClosed_le continuous_const continuous_norm)).eventually_forall_mem_of_continuousWithinAt
        (subset_univ _) hO (fun _ _ ↦ hG.continuous.continuousWithinAt) fun z hz ↦ ?_).and
      ((isCompact_closedBall 0 b).eventually_forall_mem_of_continuousWithinAt (subset_univ _) hW
        (fun _ _ ↦ hG.continuous.continuousWithinAt) fun z hz ↦ ?_) <;> rw [hG0]
    exacts [hσO z hz.1 hz.2, hσW (mem_image_of_mem σ hz)]
  obtain ⟨ε, hε, hεnear⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  -- The pairings of the moved discs.
  set P : ι → (Fin d → ℝ) → ℝ := fun k t ↦ ∫ z : ℂ, ψ z * Θ k (G (t, z))
    ![mfderiv 𝓘(ℝ, (Fin d → ℝ) × ℂ) I G (t, z) (0, 1),
      mfderiv 𝓘(ℝ, (Fin d → ℝ) × ℂ) I G (t, z) (0, Complex.I)] with hP
  -- They are the pairings of the slices of the family.
  have hPslice (k : ι) (t : Fin d → ℝ) (u : ℂ → M) (hu : (fun z ↦ G (t, z)) = u) :
      P k t = ∫ z : ℂ, ψ z * Θ k (u z)
        ![mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I u z Complex.I] := by
    have hD (z v : ℂ) : mfderiv 𝓘(ℝ, (Fin d → ℝ) × ℂ) I G (t, z) (0, v) =
        mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ G (t, z)) z v := by
      have h := (hG (t, z)).mdifferentiableAt (by simp)
      -- The model of `X × ℂ` is the product of the models of the factors.
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h ⊢
      exact h.mfderiv_uncurry_apply_zero_mk (f := fun t z ↦ G (t, z)) v
    subst hu
    simp only [hP, hD]
  -- They are quantized for small times,
  have hPint (k : ι) (hk : ∀ y ∈ O, α k y ≠ 0 ∧ χ (‖α k y‖ ^ 2) = 1) (t : Fin d → ℝ)
      (ht : t ∈ ball (0 : Fin d → ℝ) ε) : ∃ n : ℤ, P k t = 2 * π * n := by
    rw [hPslice k t _ rfl]
    exact exists_int_integral_mul_cutoffCurrent_apply_mfderiv_eq (hL k) (hslice t) hr
      (hψ.of_le (by simp)) hψr hψb (hα k) hχ hχ₀ (fun z hz hzr ↦ hk _ ((hεnear t ht).1 z ⟨hz, hzr⟩))
      (e := fun z ↦ e (G (t, z))) (he.comp (hslice t)) (hW.preimage (hslice t).continuous)
      (hεnear t ht).2 fun z hz ↦ he₁ _ hz
  -- and continuous in the time, hence constant on the ball of times.
  have hPconst (k : ι) (hk : ∀ y ∈ O, α k y ≠ 0 ∧ χ (‖α k y‖ ^ 2) = 1) :
      ∀ t ∈ ball (0 : Fin d → ℝ) ε, P k t = P k 0 := fun t ht ↦
    (convex_ball _ ε).isPreconnected.eq_of_forall_exists_eq_mul_intCast
      (continuous_integral_mul_apply_mfderiv (hΘ k) (hG.of_le (by simp)) hψ.continuous
        hψc).continuousOn (by positivity) (hPint k hk) ht (mem_ball_self hε)
  obtain ⟨n, hn⟩ := hstab (ball_mem_nhds 0 hε) (ν := ν) hΘ hlim (c := fun k ↦ P k 0)
    (hvac.mono fun k hk t ht ↦ hPconst k hk t ht)
    (hvac.mono fun k hk ↦ hPint k hk 0 (mem_ball_self hε))
  exact ⟨n, hn.mono fun k hk ↦ by rw [← hk, hPslice k 0 σ (funext hG0)]⟩

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]

/-- **Stabilization of the framed charges of a smooth disc.** Under the hypotheses of
`CovariantDerivative.IsHermitianLine.exists_int_eventually_integral_mul_cutoffCurrent_apply_mfderiv_eq`
on the Hermitian lines and the convergence of their cutoff currents, let `σ : ℂ → M` be a smooth
disc and `0 < r < b`. Suppose that the image of the closed annulus `r ≤ ‖z‖ ≤ b` lies in an open set
`O` on which, eventually along `l`, `χ = 1` near `|αₖ|²` (the vacuum), and that a smooth section
`e` has length one on an open set `W` containing `σ (closedBall 0 b)`. Then the charges
`∫_{‖z‖ ≤ r} Θₖ(σ z)(∂ₛσ, ∂ₜσ) dz` on the closed disc of radius `r` are eventually `2π n` for one
integer `n`. -/
theorem exists_int_eventually_setIntegral_cutoffCurrent_apply_mfderiv_eq {ι : Type*}
    {l : Filter ι} {cov : ι → CovariantDerivative I F V}
    [∀ k, ContMDiffCovariantDerivative (cov k) ∞] (hL : ∀ k, (cov k).IsHermitianLine J)
    {α : ι → Π x : M, V x} (hα : ∀ k, CMDiff ∞ (T% (α k))) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {ν : Measure E} [ν.IsAddHaarMeasure]
    (hlim : ∀ (y : M) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (extChartAt I y).target → ∀ m : Fin 2 → E, ∃ L, Tendsto
        (fun k ↦ ∫ v, φ v * ((cov k).cutoffCurrent J χ (α k)).inChartAt y v m ∂ν) l (𝓝 L))
    {σ : ℂ → M} (hσ : ContMDiff 𝓘(ℝ, ℂ) I ∞ σ) {r b : ℝ} (hr : 0 < r) (hrb : r < b)
    {O : Set M} (hO : IsOpen O) (hσO : ∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ → σ z ∈ O)
    (hvac : ∀ᶠ k in l, ∀ y ∈ O, χ =ᶠ[𝓝 (‖α k y‖ ^ 2)] 1)
    {e : Π x : M, V x} (he : CMDiff ∞ (T% e)) {W : Set M} (hW : IsOpen W)
    (hσW : σ '' closedBall 0 b ⊆ W) (he₁ : ∀ y ∈ W, ‖e y‖ = 1) :
    ∃ n : ℤ, ∀ᶠ k in l, ∫ z in closedBall (0 : ℂ) r, (cov k).cutoffCurrent J χ (α k) (σ z)
        ![mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I σ z Complex.I] = 2 * π * n := by
  -- In the vacuum, `χ(|α|²) = 1` near `|α|²`, and `α` has no zero since `χ` vanishes near `0`.
  have hvac' : ∀ k, (∀ y ∈ O, χ =ᶠ[𝓝 (‖α k y‖ ^ 2)] 1) → ∀ y ∈ O,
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
  obtain ⟨n, hn⟩ := exists_int_eventually_integral_mul_cutoffCurrent_apply_mfderiv_eq hL hα hχ hχ₀
    hlim hσ hr β.contDiff hψr hψb hO hσO (hvac.mono fun k hk ↦ hvac' k hk) he hW hσW he₁
  -- On the collar the cutoff current vanishes, and `ψ = 1` on the disc, so the smoothed charge is
  -- the charge on the disc.
  refine ⟨n, (hn.and hvac).mono fun k ⟨hkn, hkv⟩ ↦ ?_⟩
  rw [← (hL k).integral_mul_cutoffCurrent_apply_mfderiv_eq_setIntegral hψr hψb (hα k)
    fun z hz hzr ↦ ⟨(hvac' k hkv _ (hσO z hz hzr.le)).1, hkv _ (hσO z hz hzr.le)⟩]
  exact hkn

/-- **Stabilization of the framed charges of small discs.** Under the hypotheses of
`CovariantDerivative.IsHermitianLine.exists_int_eventually_setIntegral_cutoffCurrent_apply_mfderiv_eq`
on the Hermitian lines and the convergence of their cutoff currents, every point `x` of `M` has a
neighbourhood `W` such that, for every smooth disc `σ` mapping the closed disc of radius `b > r > 0`
into `W` whose image of the closed annulus `r ≤ ‖z‖ ≤ b` lies in an open set where, eventually,
`χ = 1` near `|αₖ|²`, the charges of `σ` on the closed disc of radius `r` are eventually `2π n` for
one integer `n`. No unit section has to be given: one exists near `x`. -/
theorem exists_mem_nhds_forall_exists_int_eventually_setIntegral_cutoffCurrent_apply_mfderiv_eq
    {ι : Type*} {l : Filter ι} {cov : ι → CovariantDerivative I F V}
    [∀ k, ContMDiffCovariantDerivative (cov k) ∞] (hL : ∀ k, (cov k).IsHermitianLine J)
    {α : ι → Π x : M, V x} (hα : ∀ k, CMDiff ∞ (T% (α k))) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {ν : Measure E} [ν.IsAddHaarMeasure]
    (hlim : ∀ (y : M) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (extChartAt I y).target → ∀ m : Fin 2 → E, ∃ L, Tendsto
        (fun k ↦ ∫ v, φ v * ((cov k).cutoffCurrent J χ (α k)).inChartAt y v m ∂ν) l (𝓝 L))
    (x : M) : ∃ W ∈ 𝓝 x, ∀ {σ : ℂ → M}, ContMDiff 𝓘(ℝ, ℂ) I ∞ σ → ∀ {r b : ℝ}, 0 < r → r < b →
      σ '' closedBall 0 b ⊆ W → ∀ {O : Set M}, IsOpen O →
      (∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ → σ z ∈ O) →
      (∀ᶠ k in l, ∀ y ∈ O, χ =ᶠ[𝓝 (‖α k y‖ ^ 2)] 1) →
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
    exact ⟨W, hW.mem_nhds hxW, fun hσ _ _ hr hrb hσW _ hO hσO hvac ↦
      exists_int_eventually_setIntegral_cutoffCurrent_apply_mfderiv_eq hL hα hχ hχ₀ hlim hσ hr hrb
        hO hσO hvac he hW hσW he₁⟩

end CovariantDerivative.IsHermitianLine
