/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Pullback
public import TauCeti.Geometry.Manifold.DifferentialForm.DiscFamily
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection.Contractible
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Euclidean
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Discrete
import TauCeti.Geometry.Manifold.MFDeriv.Prod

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
  frame along it has a charge in `2π ℤ`. Every disc has such a frame near its closed disc, which
  is contractible (`TauCeti.VectorBundle.exists_contMDiff_along_norm_eq_one_of_isCompact`), so the
  charge of every disc with its annulus in the vacuum region lies in `2π ℤ`, with no frame given
  (`CovariantDerivative.IsHermitianLine.exists_int_integral_mul_cutoffCurrent_apply_mfderiv_eq`).
* **Stabilization.** Suppose that a fixed open neighbourhood `O` of the image of the annulus lies
  eventually in every vacuum region, and that the readings of `Θₖ` in the preferred charts converge
  as distributions. Then the charges of `σ` are eventually `2π n` for one integer `n`
  (`CovariantDerivative.IsHermitianLine.`
  `exists_int_eventually_integral_mul_cutoffCurrent_apply_mfderiv_eq`).

The proof moves `σ` by the flows `φ^X_t` of finitely many compactly supported vector fields
spanning the tangent spaces along it
(`TauCeti.exists_forall_exists_int_eventually_eq_mul_of_orderedFlowOf`).
For small times `t` the moved discs `φ^X_t ∘ σ` keep the image of the annulus in `O`, so their
charges lie in `2π ℤ`. The charges depend continuously on `t`, hence they are constant on a ball of
times. A pairing common to the discs of such a family is a pairing of `Θₖ` with fixed test
functions, so it converges, and being quantized, it stabilizes.

## Main results

* `CovariantDerivative.IsHermitianLine.`
  `integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree`: the plane pairing of a disc is
  `2π` times its boundary winding number.
* `CovariantDerivative.IsHermitianLine.exists_int_integral_mul_cutoffCurrent_apply_mfderiv_eq`:
  the plane pairing of a disc with its annulus in the vacuum region lies in `2π ℤ`.
* `CovariantDerivative.IsHermitianLine.`
  `exists_int_eventually_integral_mul_cutoffCurrent_apply_mfderiv_eq`: stabilization of the
  charges along a family of Hermitian lines whose cutoff currents converge.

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
on `u`, `ψ`, `α` and `χ`, the plane pairing `∫ ψ(z) Θ(u z)(∂ₛu, ∂ₜu) dz` of the cutoff current
with the disc is `2π n` for an integer `n`. No frame along `u` needs to be given: the closed disc
is contractible, so `V` has a unit section along `u` near it
(`TauCeti.VectorBundle.exists_contMDiff_along_norm_eq_one_of_isCompact`). -/
theorem exists_int_integral_mul_cutoffCurrent_apply_mfderiv_eq
    (hL : cov.IsHermitianLine J) {u : ℂ → M} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) {r b : ℝ}
    (hr : 0 < r) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψr : ∀ z ∈ closedBall (0 : ℂ) r, ψ z = 1)
    (hψb : tsupport ψ ⊆ ball 0 b)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαr : ∀ z ∈ closedBall (0 : ℂ) b, r ≤ ‖z‖ → α (u z) ≠ 0 ∧ χ (‖α (u z)‖ ^ 2) = 1) :
    ∃ n : ℤ, ∫ z, ψ z * cov.cutoffCurrent J χ α (u z)
        ![mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I u z Complex.I] = 2 * π * n := by
  -- The circle of radius `r` lies in the annulus: `ψ = 1` at `r`, so `r < b`.
  have hrb : r < b := by
    have hψ₁ : ψ (r : ℂ) = 1 := hψr _ (by simp [abs_of_pos hr])
    have hr' : (r : ℂ) ∈ tsupport ψ := subset_tsupport _ (by simp [hψ₁])
    simpa [abs_of_pos hr] using hψb hr'
  have hmem (ζ : Circle) : (r : ℂ) * ζ ∈ closedBall (0 : ℂ) b ∧ r ≤ ‖(r : ℂ) * ζ‖ := by
    simpa [abs_of_pos hr] using hrb.le
  -- The fibres of `V` are nonzero, since `α` does not vanish on the circle of radius `r`.
  have hF : 0 < Module.finrank ℝ F := by
    obtain ⟨x, v, hv⟩ : ∃ (x : M) (v : V x), v ≠ 0 :=
      ⟨_, _, (hαr _ (hmem 1).1 (hmem 1).2).1⟩
    have : Nontrivial (V x) := ⟨⟨v, 0, hv⟩⟩
    have := ((trivializationAt F V x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv.symm.nontrivial
    exact Module.finrank_pos
  -- A unit section along `u` near the closed disc, which is contractible.
  have : ContractibleSpace (closedBall (0 : ℂ) b) :=
    (convex_closedBall 0 b).contractibleSpace (nonempty_closedBall.2 (hr.trans hrb).le)
  obtain ⟨e, he, W, hW, hbW, he₁⟩ :=
    TauCeti.VectorBundle.exists_contMDiff_along_norm_eq_one_of_isCompact (V := V) hF hu
      (isCompact_closedBall 0 b)
  -- The loop of coordinates of `α / |α|` in the frame `(e, J e)` along the circle of radius `r`.
  obtain ⟨d, hd⟩ := exists_frameCoordinate_loop hL hα hu he (γ := fun ζ ↦ (r : ℂ) * ζ)
    (continuous_const.mul continuous_subtypeVal) (fun ζ ↦ (hαr _ (hmem ζ).1 (hmem ζ).2).1)
    fun ζ ↦ he₁ _ (hbW (hmem ζ).1)
  exact ⟨_, integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree hL hu hr hψ hψr hψb hα
    hχ hχ₀ hαr he hW hbW he₁ d hd⟩

end Disc

/-- **Stabilization of the disc charges of Hermitian lines.** Let `(V, J, ∇ₖ)` be Hermitian lines
on one bundle over a finite-dimensional boundaryless manifold `M`, along a filter `l`, with smooth
sections `αₖ` and a smooth cutoff `χ` vanishing near `0`, and suppose that the readings of the
cutoff currents `Θₖ` in the preferred charts converge as distributions. Let `σ : ℂ → M` be a smooth
disc and `ψ` a smooth cutoff on `ℂ`, equal to `1` on `closedBall 0 r` and supported in
`ball 0 b`. Suppose that an open set `O` containing the image of the annulus `r ≤ ‖z‖ ≤ b` lies
eventually in the vacuum region, where `αₖ` does not vanish and `χ(|αₖ|²) = 1`. Then the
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
    (hvac : ∀ᶠ k in l, ∀ y ∈ O, α k y ≠ 0 ∧ χ (‖α k y‖ ^ 2) = 1) :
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
  -- For small times the moved discs keep the annulus in `O`.
  have hnear : ∀ᶠ t in 𝓝 (0 : Fin d → ℝ), ∀ z ∈ closedBall (0 : ℂ) b ∩ {z | r ≤ ‖z‖},
      G (t, z) ∈ O :=
    ((isCompact_closedBall 0 b).inter_right
      (isClosed_le continuous_const continuous_norm)).eventually_forall_mem_of_continuousWithinAt
        (subset_univ _) hO (fun _ _ ↦ hG.continuous.continuousWithinAt) fun z hz ↦ by
      rw [hG0]
      exact hσO z hz.1 hz.2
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
      (hψ.of_le (by simp)) hψr hψb (hα k) hχ hχ₀ fun z hz hzr ↦ hk _ (hεnear t ht z ⟨hz, hzr⟩)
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

end CovariantDerivative.IsHermitianLine
