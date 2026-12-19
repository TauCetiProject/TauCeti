/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ConfinedLimit
public import TauCeti.Analysis.PDE.SeibergWitten.Rescaling.Compactness
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.UniformLocalization
import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.PDE.SeibergWitten.CoarseBounds
import TauCeti.Topology.Order.Squeeze

/-!
# Confined blow-ups of large-parameter solutions are pulled-back plane vortices

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter `r` has normalized spinor `χ = α u₀ + β v₀`, where `u₀` spans the canonical
line and `v₀` its complement, and the natural length scale is `h = (2 r)^(-1/2)`. Near a
pseudoholomorphic curve, written in a flat chart `V = ℂ_base × ℂ_normal` whose base factor is
tangent to the curve, the solutions blown up by `h` about points of the curve converge, modulo
gauge, to the base-independent pullbacks of plane vortices. This file proves that statement in
sequential form, under the hypotheses below
(`TauCeti.SeibergWitten.exists_strictMono_vortex_tendstoLocallyUniformly_radialGauge_rescale`).

Let `(b n, α n u₀ + β n v₀)` be solutions at parameters `r n → ∞`, blown up about points `x n`,
with the inputs of the compactness theorem (uniform bounds on all derivatives of the blown-up
curvatures and covariant derivatives), Taubes's coarse bounds `|α|² ≤ 1 + K / r` and
`|β|² ≤ K / r`, and his curvature bound `|F| ≤ C r`. Suppose moreover that

* (*localization*) for every threshold `σ < 1` there is `L` such that, on each ball of radius
  `R h n` about `x n` and for all large `n`, every point with `|α n|² ≤ σ` lies within distance
  `L h n` of a zero of `α n`, the form of Taubes's zero localization proved in
  `TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.UniformLocalization`;
* (*confinement*) on each such ball, for all large `n`, the zeros of `α n` lie within normal
  distance `K₀ h n` of `x n`, that is in the slab `|z(w - x n)| ≤ K₀ h n`, where `z` is the
  normal coordinate.

Then a subsequence of the blown-up fields, in radial gauge, converges in every order on all of
`V` to the gauge transform, by a smooth unimodular function `g`, of the pullback
`(b_ξ ∘ z, (α_ξ ∘ z) u₀)` of a smooth framed plane vortex `ξ` along the normal coordinate. In
particular the limit's zero set is the product of the base with the zero divisor of `ξ`.

The proof extracts a smooth limit by compactness modulo gauge
(`TauCeti.SeibergWitten.exists_strictMono_contDiff_tendstoLocallyUniformly_radialGauge_rescale`).
The bound on `β` makes the limit's second component vanish, so it solves the flat limiting
equations on the canonical line. Localization and confinement together keep `|α|²` above every
`σ < 1` at blown-up points whose normal coordinate exceeds `K₀ + L`: a zero within distance `L` of
such a point would have normal coordinate above `K₀`. This gives the transverse vacuum condition
`|α| → 1` of the limit, uniformly along the base. The same argument, at a single point
(`TauCeti.SeibergWitten.lt_norm_sq_of_mul_lt_norm_normalCoord_sub`), shows that when localization
and confinement hold on a ball of fixed radius about `x n`, the solutions are in the vacuum
`|α n|² > σ` on the normal disc through `x n`, blown up by `h n`, outside the radius `K₀ + L`,
as far as any blown-up radius `R n` with `h n R n → 0`
(`TauCeti.SeibergWitten.eventually_forall_lt_norm_sq_add_smul_add_of_tendsto`). The radial gauge
does not change the curvature, so the rescaled curvature bound `h² |F| ≤ C / 2` passes to the
limit. Taubes's classification of confined flat limits
(`TauCeti.SeibergWitten.exists_vortex_norm_eq_one_and_eq_normalConnection_sub_phaseForm`) then
identifies the limit.

For a family of solutions satisfying the uniform hypotheses of Taubes's zero localization
(`TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le`), the
localization hypothesis is a consequence, and so are the vanishing of the blown-up forcing and the
curvature bound `|F| ≤ C r`, which come from the bounds on the blown-up curvatures about every
centre. Along any sequence of members with `r → ∞`, confinement of the zeros is then the only
further hypothesis
(`exists_strictMono_vortex_tendstoLocallyUniformly_radialGauge_rescale_of_family`, in the
namespace `TauCeti.SeibergWitten`).

As in the other files on the zero set, the analytic inputs are hypotheses here.

## Main results

* `TauCeti.SeibergWitten.exists_strictMono_vortex_tendstoLocallyUniformly_radialGauge_rescale`:
  localized and confined blow-ups converge, modulo gauge and in every order, to gauge transforms
  of pulled-back framed plane vortices.
* `exists_strictMono_vortex_tendstoLocallyUniformly_radialGauge_rescale_of_family`: the same for
  members of a family under the uniform hypotheses of Taubes's zero localization, with
  confinement of the zeros as the only additional hypothesis.
* `TauCeti.SeibergWitten.eventually_forall_lt_norm_sq_add_smul_add_of_tendsto`: localization and
  confinement on a ball of fixed radius give the vacuum on the blown-up normal discs.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4.
-/

public section

open CliffordAlgebra Filter InnerProductSpace Laplacian Metric Module MeasureTheory Set
open scoped ContDiff Gradient Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : OrthonormalBasis (Fin 4) ℝ V}

/-! ### The rescaled curvature and the transverse vacuum -/

/-- **Localization and confinement keep a section away from zero transversally.** Let `y` be a
point at which, if `|α y|² ≤ σ`, the section `α` has a zero within distance `L h` of `y`, and
suppose every such zero `w` lies within normal distance `K₀ h` of `x`: `|z(w - x)| ≤ K₀ h`, where
`z` is the normal coordinate. If the normal coordinate of `y - x` exceeds `(K₀ + L) h`, then
`σ < |α y|²`. -/
theorem lt_norm_sq_of_mul_lt_norm_normalCoord_sub {α : V → ℂ} {x y : V} {σ L K₀ h : ℝ}
    (hloc : ‖α y‖ ^ 2 ≤ σ → ∃ w, α w = 0 ∧ dist y w ≤ L * h)
    (hconf : ∀ w, α w = 0 → dist y w ≤ L * h → ‖normalCoord e (w - x)‖ ≤ K₀ * h)
    (hy : (K₀ + L) * h < ‖normalCoord e (y - x)‖) : σ < ‖α y‖ ^ 2 := by
  by_contra! hle
  obtain ⟨w, hw, hdist⟩ := hloc hle
  have hsum : (w - x) + (y - w) = y - x := by abel
  have : ‖normalCoord e (y - x)‖ ≤ K₀ * h + L * h :=
    calc ‖normalCoord e (y - x)‖
        = ‖normalCoord e (w - x) + normalCoord e (y - w)‖ := by rw [← map_add, hsum]
      _ ≤ ‖normalCoord e (w - x)‖ + ‖normalCoord e (y - w)‖ := norm_add_le _ _
      _ ≤ K₀ * h + L * h :=
          add_le_add (hconf w hw hdist)
            ((norm_normalCoord_le _).trans (by rw [← dist_eq_norm]; exact hdist))
  linarith

/-- **Localization and confinement keep a section away from zero at a blown-up point.** The
special case of `TauCeti.SeibergWitten.lt_norm_sq_of_mul_lt_norm_normalCoord_sub` at the point
`x + h • z` blown up by `h > 0` about `x`: if the normal coordinate of `z` exceeds `K₀ + L`, then
`σ < |α (x + h • z)|²`. -/
theorem lt_norm_sq_add_smul_of_add_lt_norm_normalCoord {α : V → ℂ} {x z : V} {σ L K₀ h : ℝ}
    (hh : 0 < h) (hloc : ‖α (x + h • z)‖ ^ 2 ≤ σ → ∃ w, α w = 0 ∧ dist (x + h • z) w ≤ L * h)
    (hconf : ∀ w, α w = 0 → dist (x + h • z) w ≤ L * h → ‖normalCoord e (w - x)‖ ≤ K₀ * h)
    (hz : K₀ + L < ‖normalCoord e z‖) : σ < ‖α (x + h • z)‖ ^ 2 :=
  lt_norm_sq_of_mul_lt_norm_normalCoord_sub hloc hconf <| by
    simpa [norm_smul, abs_of_pos hh, mul_comm] using mul_lt_mul_of_pos_left hz hh

/-- **Localization and confinement keep blown-up sections away from zero transversally.**
Suppose that, on each ball of radius `R h n` about `x n` and for all large `n`, every point at
which `|α n|² ≤ σ` lies within distance `L h n` of a zero of `α n`, and every zero of `α n` lies
within normal distance `K₀ h n` of `x n`. Then at every blown-up point `z` whose normal coordinate
exceeds `K₀ + L`, eventually `σ < |α n (x n + h n • z)|²`. -/
private theorem eventually_lt_norm_sq_of_add_lt_norm_normalCoord {h : ℕ → ℝ} {x : ℕ → V}
    {α : ℕ → V → ℂ} {σ L K₀ : ℝ} (hh : ∀ n, 0 < h n)
    (hloc : ∀ R, ∀ᶠ n in atTop, ∀ y ∈ ball (x n) (R * h n), ‖α n y‖ ^ 2 ≤ σ →
      ∃ w, α n w = 0 ∧ dist y w ≤ L * h n)
    (hconf : ∀ R, ∀ᶠ n in atTop, ∀ w ∈ ball (x n) (R * h n), α n w = 0 →
      ‖normalCoord e (w - x n)‖ ≤ K₀ * h n)
    {z : V} (hz : K₀ + L < ‖normalCoord e z‖) :
    ∀ᶠ n in atTop, σ < ‖α n (x n + h n • z)‖ ^ 2 := by
  filter_upwards [hloc (‖z‖ + 1), hconf (‖z‖ + L + 1)] with n hl hc
  have hhn := hh n
  have hdz : dist (x n + h n • z) (x n) = h n * ‖z‖ := by
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hhn.le]
  refine lt_norm_sq_add_smul_of_add_lt_norm_normalCoord hhn
    (hl _ (by rw [mem_ball, hdz]; nlinarith)) (fun w hw hdist ↦ hc w ?_ hw) hz
  -- A zero near the blown-up point lies in the ball on which confinement holds.
  rw [mem_ball]
  calc dist w (x n) ≤ dist w (x n + h n • z) + dist (x n + h n • z) (x n) := dist_triangle _ _ _
    _ < (‖z‖ + L + 1) * h n := by rw [dist_comm, hdz]; nlinarith

/-- **Localization and confinement give the vacuum on blown-up normal discs.** Let `x i` be
centres, `h i > 0` scales tending to zero and `R i` radii with `h i * R i → 0`. Suppose that,
eventually, on the ball of fixed radius `δ` about `x i`, every point at which `|α i|² ≤ σ` lies
within distance `M h i` of a zero of `α i`, and every zero of `α i` lies within normal distance
`K₀ h i` of `x i`. Let `w ↦ c + L w` be a normal disc: `z(c) = 0` and `z(L w) = w` for the normal
coordinate `z`. Then, eventually, `σ < |α i (x i + h i • (c + L w))|²` at every `w` with
`K₀ + M < |w| ≤ R i`: on the normal disc through `x i`, blown up by `h i`, the section is in the
vacuum outside the radius `K₀ + M`, as far as the radius `R i`. -/
theorem eventually_forall_lt_norm_sq_add_smul_add_of_tendsto {ι : Type*} {l : Filter ι}
    {h R : ι → ℝ} {x : ι → V} {α : ι → V → ℂ} {σ M K₀ δ : ℝ} (hh : ∀ i, 0 < h i)
    (hh₀ : Tendsto h l (𝓝 0)) (hhR : Tendsto (fun i ↦ h i * R i) l (𝓝 0)) (hδ : 0 < δ)
    (hloc : ∀ᶠ i in l, ∀ y ∈ ball (x i) δ, ‖α i y‖ ^ 2 ≤ σ →
      ∃ w, α i w = 0 ∧ dist y w ≤ M * h i)
    (hconf : ∀ᶠ i in l, ∀ w ∈ ball (x i) δ, α i w = 0 →
      ‖normalCoord e (w - x i)‖ ≤ K₀ * h i)
    {c : V} (hc : normalCoord e c = 0) {L : ℂ →L[ℝ] V} (hL : ∀ w, normalCoord e (L w) = w) :
    ∀ᶠ i in l, ∀ w : ℂ, K₀ + M < ‖w‖ → ‖w‖ ≤ R i →
      σ < ‖α i (x i + h i • (c + L w))‖ ^ 2 := by
  -- Eventually the blown-up disc of radius `R i`, enlarged by `|M| h i`, lies in the ball.
  have hsmall : Tendsto (fun i ↦ h i * ‖c‖ + ‖L‖ * (h i * R i) + |M| * h i) l (𝓝 0) := by
    simpa using ((hh₀.mul_const ‖c‖).add (hhR.const_mul ‖L‖)).add (hh₀.const_mul |M|)
  filter_upwards [hloc, hconf, hsmall.eventually (gt_mem_nhds hδ)] with i hl hc' hi w hw hwR
  have hhi := hh i
  set y := x i + h i • (c + L w)
  have hdy : dist y (x i) ≤ h i * ‖c‖ + ‖L‖ * (h i * R i) := by
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hhi.le]
    calc h i * ‖c + L w‖ ≤ h i * (‖c‖ + ‖L‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by gcongr; exact L.le_opNorm w))
            hhi.le
      _ ≤ h i * ‖c‖ + ‖L‖ * (h i * R i) := by
          nlinarith [mul_le_mul_of_nonneg_left hwR (mul_nonneg (norm_nonneg L) hhi.le)]
  have hM : 0 ≤ |M| * h i := by positivity
  refine lt_norm_sq_add_smul_of_add_lt_norm_normalCoord hhi (hl y (by rw [mem_ball]; linarith))
    (fun w' hw' hd ↦ hc' w' ?_ hw') (by simpa [hc, hL] using hw)
  -- A zero near `y` stays in the ball on which confinement holds.
  rw [mem_ball]
  calc dist w' (x i) ≤ dist y w' + dist y (x i) := by
        rw [dist_comm y w']; exact dist_triangle _ _ _
    _ < δ := by nlinarith [le_abs_self M]

/-- **The limit coefficients of localized and confined blow-ups.** Let unit gauges `u n` times the
coefficients `(α (φ n), β (φ n))`, blown up by `h (φ n)` about `x (φ n)`, converge locally
uniformly to `α'` along a sequence `φ n → ∞`. If, at the blown-up points, `|α n|² ≤ 1 + K / r n`
and `|β n|² ≤ K / r n` for all large `n`, with `r n → ∞`, then the second component of `α'`
vanishes. If moreover localization and confinement hold as in
`eventually_lt_norm_sq_of_add_lt_norm_normalCoord`, the first component satisfies the
transverse vacuum condition `|α' 0| → 1` as the normal coordinate tends to infinity. -/
private theorem forall_apply_one_eq_zero_and_tendsto_norm_apply_zero {h r : ℕ → ℝ} {x : ℕ → V}
    {α β u : ℕ → V → ℂ} {φ : ℕ → ℕ} {α' : V → Fin 2 → ℂ} {K K₀ : ℝ} (hh : ∀ n, 0 < h n)
    (hr : Tendsto r atTop atTop) (hφ : Tendsto φ atTop atTop) (hu : ∀ n z, ‖u n z‖ = 1)
    (hconv : TendstoLocallyUniformly
      (fun n z j ↦ u n z * ![α (φ n), β (φ n)] j (x (φ n) + h (φ n) • z)) α' atTop)
    (hα₁ : ∀ y, ∀ᶠ n in atTop, ‖α n (x n + h n • y)‖ ^ 2 ≤ 1 + K / r n)
    (hβ₁ : ∀ y, ∀ᶠ n in atTop, ‖β n (x n + h n • y)‖ ^ 2 ≤ K / r n)
    (hloc : ∀ σ < 1, ∃ L, ∀ R, ∀ᶠ n in atTop, ∀ y ∈ ball (x n) (R * h n),
      ‖α n y‖ ^ 2 ≤ σ → ∃ w, α n w = 0 ∧ dist y w ≤ L * h n)
    (hconf : ∀ R, ∀ᶠ n in atTop, ∀ w ∈ ball (x n) (R * h n), α n w = 0 →
      ‖normalCoord e (w - x n)‖ ≤ K₀ * h n) :
    (∀ z, α' z 1 = 0) ∧
      Tendsto (fun y ↦ ‖α' y 0‖) (comap (fun y ↦ ‖normalCoord e y‖) atTop) (𝓝 1) := by
  obtain ⟨hnorm, hα'1, hα'0⟩ :=
    tendsto_norm_and_apply_one_eq_zero_and_norm_apply_zero_le_one_of_tendstoLocallyUniformly hr hφ
      hu hconv hα₁ hβ₁
  -- Localization and confinement give the transverse vacuum condition of the limit.
  refine ⟨hα'1, tendsto_nhds_one_of_forall_lt_eventually_le_pow two_ne_zero
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall hα'0) fun σ hσ ↦ ?_⟩
  obtain ⟨L, hL⟩ := hloc σ hσ
  filter_upwards [(eventually_gt_atTop (K₀ + L)).comap _] with y hy
  exact ge_of_tendsto ((hnorm 0 y).pow 2) <|
    (hφ.eventually (eventually_lt_norm_sq_of_add_lt_norm_normalCoord hh hL hconf hy)).mono
      fun n hn ↦ by simpa using hn.le

/-- **The rescaled curvature bound passes to radial-gauge limits.** If the curvatures of the
connection forms `b n` satisfy Taubes's bound `|F| ≤ C r n` at the blown-up points for all large
`n`, where `h n ^ 2 * r n = 1 / 2`, and the radial connections of the blown-up connection forms
converge with their first derivatives locally uniformly to `b'`, then the normal curvature
component of the limit is bounded: `|db'(e₂, e₃)| ≤ C / 2`. -/
private theorem abs_extDeriv_apply_le_of_tendstoLocallyUniformly_radialConnection
    {h r : ℕ → ℝ} {x : ℕ → V} {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {b' : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {C : ℝ} (hrh : ∀ n, h n ^ 2 * r n = 1 / 2) (hb : ∀ n, ContDiff ℝ 2 (b n))
    (hb' : ContDiff ℝ 1 b')
    (hconv : ∀ m ≤ 1, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
      (radialConnection 0 fun z ↦ h n • b n (x n + h n • z))) (iteratedFDeriv ℝ m b') atTop)
    (hcurv : ∀ y, ∀ᶠ n in atTop, ‖extDeriv (b n) (x n + h n • y)‖ ≤ C * r n) (y : V) :
    |extDeriv b' y ![e 2, e 3]| ≤ C / 2 := by
  have hB (n : ℕ) : ContDiff ℝ 2 fun z ↦ h n • b n (x n + h n • z) :=
    ((hb n).comp (contDiff_const.add (contDiff_const.smul contDiff_id))).const_smul (h n)
  have h₁ (m : ℕ) (hm : (m : ℕ∞) ≤ 1) : m ≤ 1 := by exact_mod_cast hm
  -- The radial connections converge in `C¹` at `y`, so their curvatures converge.
  have hT : TendstoContDiffAt ℝ 1
      (fun n ↦ radialConnection 0 fun z ↦ h n • b n (x n + h n • z)) b' atTop y :=
    (tendstoContDiffAt_iff_tendstoLocallyUniformlyOn isOpen_univ fun m hm ↦
      (hb'.continuous_iteratedFDeriv (by exact_mod_cast h₁ m hm)).continuousOn).2
      (fun m hm ↦ tendstoLocallyUniformlyOn_univ.2 (hconv m (h₁ m hm))) y (mem_univ y)
  have hlim : Tendsto (fun n ↦ extDeriv
      (radialConnection 0 fun z ↦ h n • b n (x n + h n • z)) y) atTop (𝓝 (extDeriv b' y)) :=
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ).continuous.tendsto _).comp
      ((hT.tendsto_fderiv le_rfl).comp (tendsto_id.prodMk tendsto_const_nhds))
  -- The radial gauge does not change the curvature, and blowing up multiplies it by `h²`.
  simp only [extDeriv_radialConnection 0 (hB _)] at hlim
  have hle : ‖extDeriv b' y‖ ≤ C / 2 := by
    refine le_of_tendsto hlim.norm ((hcurv y).mono fun n hn ↦ ?_)
    rw [norm_extDeriv_comp_add_smul, Real.norm_eq_abs, sq_abs]
    calc h n ^ 2 * ‖extDeriv (b n) (x n + h n • y)‖ ≤ h n ^ 2 * (C * r n) :=
          mul_le_mul_of_nonneg_left hn (sq_nonneg _)
      _ = C / 2 := by linear_combination C * hrh n
  calc |extDeriv b' y ![e 2, e 3]| ≤ ‖extDeriv b' y‖ * ∏ i, ‖![e 2, e 3] i‖ := by
        rw [← Real.norm_eq_abs]
        exact (extDeriv b' y).le_opNorm _
    _ ≤ C / 2 := by simpa [Fin.prod_univ_two] using hle

/-- **Uniform bounds along a sequence of members of a family.** Let `(b i, α i, β i)`, `i ∈ I`, be
fields at parameters `r i` with `h i > 0` and `h i ^ 2 * r i = 1 / 2`, with forcings `η i`
bounded by one constant, curvatures blown up by `h i` about every centre bounded at the origin by
`A`, and Taubes's coarse bounds `|α i|² ≤ 1 + C / r i` and
`|β i|² ≤ (C / r i) max (1 - |α i|²) 0 + C / r i ^ 2`, `C ≥ 0`. Along members `ι n` with
`r (ι n) → ∞` and centres `x n`, at every blown-up point `x n + h (ι n) • y`: the blown-up forcing
tends to zero, `|α|² ≤ 1 + 2 C / r` and, for large `n`, `|β|² ≤ 2 C / r`, and the curvature
satisfies `|F| ≤ 2 A r`. -/
private theorem forall_tendsto_sq_smul_and_forall_eventually_norm_sq_le {I : Type*}
    {h r : I → ℝ} {b : I → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α β : I → V → ℂ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {η : I → V → F} {A C : ℝ} (hh : ∀ i, 0 < h i)
    (hr : ∀ i, h i ^ 2 * r i = 1 / 2) (hη : ∃ K, ∀ i y, ‖η i y‖ ≤ K)
    (hA : ∀ i x, ‖extDeriv (fun z ↦ h i • b i (x + h i • z)) 0‖ ≤ A)
    (hβ₁ : ∀ i y, ‖β i y‖ ^ 2 ≤ C / r i * max (1 - ‖α i y‖ ^ 2) 0 + C / r i ^ 2)
    (hup : ∀ i y, ‖α i y‖ ^ 2 ≤ 1 + C / r i) (hC : 0 ≤ C) {ι : ℕ → I} {x : ℕ → V}
    (hι : Tendsto (fun n ↦ r (ι n)) atTop atTop) :
    (∀ y, Tendsto (fun n ↦ h (ι n) ^ 2 • η (ι n) (x n + h (ι n) • y)) atTop (𝓝 0)) ∧
      (∀ y, ∀ᶠ n in atTop, ‖α (ι n) (x n + h (ι n) • y)‖ ^ 2 ≤ 1 + 2 * C / r (ι n)) ∧
      (∀ y, ∀ᶠ n in atTop, ‖β (ι n) (x n + h (ι n) • y)‖ ^ 2 ≤ 2 * C / r (ι n)) ∧
      ∀ y, ∀ᶠ n in atTop, ‖extDeriv (b (ι n)) (x n + h (ι n) • y)‖ ≤ 2 * A * r (ι n) := by
  have hr₀ (i : I) : 0 < r i :=
    pos_of_mul_pos_right (by rw [hr i]; norm_num) (pow_pos (hh i) 2).le
  obtain ⟨Kη, hKη⟩ := hη
  refine ⟨fun y ↦ tendsto_sq_smul_of_norm_le (fun n ↦ hr (ι n)) hι fun n ↦ hKη _ _,
    fun y ↦ .of_forall fun n ↦ ?_, fun y ↦ ?_, fun y ↦ .of_forall fun n ↦ ?_⟩
  · refine (hup _ _).trans ?_
    rw [mul_div_assoc]
    linarith [div_nonneg hC (hr₀ (ι n)).le]
  · -- Since `max (1 - |α|²) 0 ≤ 1` and `r ≥ 1` eventually, `|β|² ≤ 2 C / r`.
    filter_upwards [hι.eventually_ge_atTop 1] with n hn
    exact sq_le_two_mul_div hn hC
      (max_le (by linarith [sq_nonneg ‖α (ι n) (x n + h (ι n) • y)‖]) zero_le_one) (hβ₁ _ _)
  · -- The curvature blown up about `x n + h • y` is `h² F` at the origin.
    have hA' := hA (ι n) (x n + h (ι n) • y)
    rw [norm_extDeriv_comp_add_smul, Real.norm_eq_abs, sq_abs, smul_zero, add_zero] at hA'
    set F := ‖extDeriv (b (ι n)) (x n + h (ι n) • y)‖
    calc F = 2 * r (ι n) * (h (ι n) ^ 2 * F) := by linear_combination (-2 * F) * hr (ι n)
      _ ≤ 2 * r (ι n) * A := mul_le_mul_of_nonneg_left hA' (by have := hr₀ (ι n); positivity)
      _ = 2 * A * r (ι n) := by ring

/-! ### The classification of confined blow-ups -/

section Classification

variable [Fact (finrank ℝ V = 4)]

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {J : AlmostComplexStructure V} {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1)
  (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {u₀ : positiveHalfSpinors o ρ}
  (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀₁ : ‖u₀‖ = 1)

include hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ in
/-- **Confined blow-ups are pulled-back plane vortices up to gauge.** Let `e` be a positively
oriented unitary frame of `V = ℂ_base × ℂ_normal`, `J e₀ = e₁` and `J e₂ = e₃`, `u₀` a unit
spinor of the canonical line and `v₀` a second spinor. Let `(b n, α n u₀ + β n v₀)` be smooth
fields at parameters `r n → ∞`, with scales `h n > 0`, `h n ^ 2 * r n = 1 / 2`, blown up about
points `x n`: `Bₙ z = h n • b n (x n + h n • z)`. Suppose that

* at each point `y`, for all large `n`, the fields solve the large-parameter equations
  `∑ₖ c(eₖ) ∇_{b n, eₖ} (α n u₀ + β n v₀) = 0`,
  `F + ⋆F = (r n / 4) ω - q(√(r n) (α n u₀ + β n v₀)) - η n` at `x n + h n • y`, with blown-up
  forcing `h n ^ 2 • η n (x n + h n • y) → 0`, and satisfy the coarse bounds
  `|α n|² ≤ 1 + K / r n`, `|β n|² ≤ K / r n` and the curvature bound `|F| ≤ C r n` there;
* on every ball about the origin and for every order, the derivatives of the blown-up curvatures
  `dBₙ` and the iterated covariant derivatives `∇ʲ_{Bₙ}` of the blown-up `α n` and `β n` are
  bounded uniformly in `n`;
* for every `σ < 1` there is `L` such that, on each ball of radius `R h n` about `x n` and for all
  large `n`, every point with `|α n|² ≤ σ` lies within distance `L h n` of a zero of `α n`;
* on each ball of radius `R h n` about `x n`, for all large `n`, every zero `w` of `α n` has normal
  coordinate `|z(w - x n)| ≤ K₀ h n`.

Then there are a subsequence `φ`, a multiset `s` and a smooth plane vortex `ξ` with the
degree-`card s` end framing, whose section `α_ξ` vanishes exactly at the points of `s` with their
multiplicities, and a smooth function `g` with `|g| = 1`, such that, in every order and locally
uniformly on `V`, the blown-up fields in radial gauge centred at the origin converge to the gauge
transform by `g` of the pullback of `ξ` along the normal coordinate `z`: the radial connections
`K (dB_{φ n})` to `b_ξ ∘ z - Im (g⁻¹ dg)`, and the transformed coefficients
`(u_{φ n} α (φ n), u_{φ n} β (φ n))` to `(g · (α_ξ ∘ z), 0)`. -/
theorem exists_strictMono_vortex_tendstoLocallyUniformly_radialGauge_rescale
    (v₀ : positiveHalfSpinors o ρ) {h r : ℕ → ℝ} {x : ℕ → V}
    {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α β : ℕ → V → ℂ} {η : ℕ → V → ⋀[ℝ]^2 V} {K C K₀ : ℝ}
    (hh : ∀ n, 0 < h n) (hrh : ∀ n, h n ^ 2 * r n = 1 / 2) (hr : Tendsto r atTop atTop)
    (hb : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (b n)) (hα : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (α n))
    (hβ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (β n))
    (hD : ∀ y, ∀ᶠ n in atTop, ∑ i,
      (covariantDeriv (b n) (α n) (x n + h n • y) (e i) • ρ (ι Q (e i)) (u₀ : W) +
        covariantDeriv (b n) (β n) (x n + h n • y) (e i) • ρ (ι Q (e i)) (v₀ : W)) = 0)
    (hF : ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl (((√(r n) : ℝ) : ℂ) •
          (α n (x n + h n • y) • u₀ + β n (x n + h n • y) • v₀)) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y))
    (hη : ∀ y, Tendsto (fun n ↦ h n ^ 2 • η n (x n + h n • y)) atTop (𝓝 0))
    (hFb : ∀ R m, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h n • b n (x n + h n • z)) z‖ ≤ A)
    (hcovα : ∀ R m, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ α n (x n + h n • z)) m z‖ ≤ A)
    (hcovβ : ∀ R m, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ β n (x n + h n • z)) m z‖ ≤ A)
    (hα₁ : ∀ y, ∀ᶠ n in atTop, ‖α n (x n + h n • y)‖ ^ 2 ≤ 1 + K / r n)
    (hβ₁ : ∀ y, ∀ᶠ n in atTop, ‖β n (x n + h n • y)‖ ^ 2 ≤ K / r n)
    (hcurv : ∀ y, ∀ᶠ n in atTop, ‖extDeriv (b n) (x n + h n • y)‖ ≤ C * r n)
    (hloc : ∀ σ < 1, ∃ L, ∀ R, ∀ᶠ n in atTop, ∀ y ∈ ball (x n) (R * h n),
      ‖α n y‖ ^ 2 ≤ σ → ∃ w, α n w = 0 ∧ dist y w ≤ L * h n)
    (hconf : ∀ R, ∀ᶠ n in atTop, ∀ w ∈ ball (x n) (R * h n), α n w = 0 →
      ‖normalCoord e (w - x n)‖ ≤ K₀ * h n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s : Multiset ℂ, ∃ ξ : ℂ → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ ξ ∧ (∀ z, Vortex.equation ξ z = 0) ∧
      Tendsto (fun z ↦ Vortex.sectionValue ξ z * ((z / (‖z‖ : ℂ)) ^ Multiset.card s)⁻¹)
        (cocompact ℂ) (𝓝 1) ∧
      IsZeroMultiplicity (Vortex.sectionValue ξ) (fun z ↦ s.count z) ∧
      ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧ (∀ y, ‖g y‖ = 1) ∧
        (∀ m, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
          (radialConnection 0 fun z ↦ h (φ n) • b (φ n) (x (φ n) + h (φ n) • z)))
            (iteratedFDeriv ℝ m (normalConnection e ξ - phaseForm g)) atTop) ∧
        ∀ m, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
          (fun z j ↦ radialGauge 0 (fun z ↦ h (φ n) • b (φ n) (x (φ n) + h (φ n) • z)) z *
            ![α (φ n), β (φ n)] j (x (φ n) + h (φ n) • z)))
          (iteratedFDeriv ℝ m fun z ↦ ![g z * Vortex.sectionValue ξ (normalCoord e z), 0])
          atTop := by
  -- Extract a smooth limit of the blown-up fields, written in the frame `(u₀, v₀)`, in radial
  -- gauge.
  obtain ⟨φ, hφ, b', α', hb', hα', hconvb, hconvα, hflat⟩ :=
    exists_strictMono_contDiff_tendstoLocallyUniformly_radialGauge_rescale hkl e ![u₀, v₀]
      J.kahlerForm (h := h) (r := r) (x := x) (b := b) (α := fun n ↦ ![α n, β n]) (η := η) hrh hb
      (fun n j ↦ by fin_cases j <;> simp [hα, hβ])
      (fun y ↦ (hD y).mono fun n hn ↦ by simpa [Fin.sum_univ_two] using hn)
      (fun y ↦ (hF y).mono fun n hn ↦ by simpa [Fin.sum_univ_two] using hn)
      hη (fun m R ↦ hFb R m) fun m R ↦
        exists_forall_norm_iteratedCovariantDeriv_vecCons_comp_le
          (y := fun n z ↦ x n + h n • z) (hcovα R m) (hcovβ R m)
  -- The limit lies on the canonical line, satisfies the transverse vacuum condition and has
  -- bounded normal curvature.
  obtain ⟨hα'1, hlim⟩ := forall_apply_one_eq_zero_and_tendsto_norm_apply_zero hh hr
    hφ.tendsto_atTop (fun n ↦ norm_radialGauge 0 _)
    (tendstoLocallyUniformly_iteratedFDeriv_zero_iff.1 (hconvα 0)) hα₁ hβ₁ hloc hconf
  obtain ⟨hD', hF'⟩ :=
    sum_covariantDeriv_smul_eq_zero_and_add_hodgeStar_eq_of_forall_apply_one_eq_zero hkl hα'1 hflat
  have hC := abs_extDeriv_apply_le_of_tendstoLocallyUniformly_radialConnection (e := e)
    (fun n ↦ hrh (φ n)) (fun n ↦ contDiff_infty.1 (hb (φ n)) 2) (contDiff_infty.1 hb' 1)
    (fun m _ ↦ hconvb m) fun y ↦ hφ.tendsto_atTop.eventually (hcurv y)
  -- Taubes's classification of confined flat limits identifies the limit.
  obtain ⟨s, ξ, hξ, hsol, hframe, hzero, g, hg, hg₁, hαg, hbg⟩ :=
    exists_vortex_norm_eq_one_and_eq_normalConnection_sub_phaseForm hkl he h₀ h₂₃ hQ h₂ hρ hu₀
      hu₀₁ hb' ((contDiff_pi.1 hα' 0).differentiable (by simp)) hD' hF' hC hlim
  have hα'eq : α' = fun z ↦ ![g z * Vortex.sectionValue ξ (normalCoord e z), 0] := by
    funext z j
    fin_cases j
    · simpa using congrFun hαg z
    · simpa using hα'1 z
  refine ⟨φ, hφ, s, ξ, hξ, hsol, hframe, hzero, g, hg, hg₁, fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [← hbg]
    exact hconvb m
  · rw [← hα'eq]
    exact hconvα m

include hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ in
/-- **Confined blow-ups of a family of solutions are pulled-back plane vortices up to gauge.** Let
`e`, `J`, `u₀` and `v₀` be as in
`exists_strictMono_vortex_tendstoLocallyUniformly_radialGauge_rescale`, and let
`(b i, α i u₀ + β i v₀)`, `i ∈ I`, be smooth fields on `V` at parameters `r i`, with `h i > 0` and
`h i ^ 2 * r i = 1 / 2`, satisfying the uniform hypotheses of Taubes's zero localization
(`exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le`): the large-parameter equations
everywhere with bounded forcing, bounds in every order on the fields blown up about every centre,
the projected Weitzenböck inequality and gradient inequality for `|α|²`, Taubes's coarse bounds, and
his quadratic bound on the defect energy of balls, all with constants independent of `i`. Let
`ι n` be members with `r (ι n) → ∞` and `x n` centres such that, on each ball of radius
`R h (ι n)` about `x n` and for all large `n`, every zero `w` of `α (ι n)` has normal coordinate
`|z(w - x n)| ≤ K₀ h (ι n)`.

Then there are a subsequence `φ`, a multiset `s`, a smooth plane vortex `ξ` with the
degree-`card s` end framing whose section vanishes exactly at the points of `s` with their
multiplicities, and a smooth function `g` with `|g| = 1`, such that, in every order and locally
uniformly on `V`, the fields of `ι (φ n)` blown up about `x (φ n)`, in radial gauge centred at the
origin, converge to the gauge transform by `g` of the pullback of `ξ` along the normal coordinate.
-/
theorem exists_strictMono_vortex_tendstoLocallyUniformly_radialGauge_rescale_of_family
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {I : Type*}
    (v₀ : positiveHalfSpinors o ρ) {h r : I → ℝ} {b : I → V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {α β : I → V → ℂ} {η : I → V → ⋀[ℝ]^2 V} {da db q : I → V → ℝ} {C c₀ σ₀ K₀ : ℝ}
    (hh : ∀ i, 0 < h i) (hr : ∀ i, h i ^ 2 * r i = 1 / 2)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (hα : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (α i))
    (hβ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (β i))
    (hD : ∀ i y, ∑ k, (covariantDeriv (b i) (α i) y (e k) • ρ (ι Q (e k)) (u₀ : W) +
      covariantDeriv (b i) (β i) y (e k) • ρ (ι Q (e k)) (v₀ : W)) = 0)
    (hF : ∀ i y,
      (alternatingFormEquiv V 2).symm (-extDeriv (b i) y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b i) y)) =
        (r i / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
          (((√(r i) : ℝ) : ℂ) • (α i y • u₀ + β i y • v₀)) : ⋀[ℝ]^2 V) - η i y)
    (hη : ∃ K, ∀ i y, ‖η i y‖ ≤ K)
    (hFb : ∀ m R, ∃ A, ∀ i x, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h i • b i (x + h i • z)) z‖ ≤ A)
    (hcovα : ∀ m R, ∃ A, ∀ i x, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h i • b i (x + h i • z))
        (fun z ↦ α i (x + h i • z)) m z‖ ≤ A)
    (hcovβ : ∀ m R, ∃ A, ∀ i x, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h i • b i (x + h i • z))
        (fun z ↦ β i (x + h i • z)) m z‖ ≤ A)
    (hW : ∀ i y, -(C * ‖α i y‖ * (db i y + ‖α i y‖ + ‖β i y‖)) ≤
      -Δ (fun y ↦ ‖α i y‖ ^ 2) y / 2 + da i y ^ 2 +
        r i / 4 * (‖α i y‖ ^ 2 + ‖β i y‖ ^ 2 - 1) * ‖α i y‖ ^ 2)
    (hG : ∀ i y, ∀ ε > 0, 2 * ‖α i y‖ ^ 2 * ((1 - ε) * da i y ^ 2 -
      (2 + 18 / ε) * q i y ^ 2) ≤ ‖∇ (fun y ↦ ‖α i y‖ ^ 2) y‖ ^ 2)
    (hβ₁ : ∀ i y, ‖β i y‖ ^ 2 ≤ C / r i * max (1 - ‖α i y‖ ^ 2) 0 + C / r i ^ 2)
    (hgrad : ∀ i y, da i y ^ 2 + r i * db i y ^ 2 ≤ C * r i * max (1 - ‖α i y‖ ^ 2) 0 + C)
    (hup : ∀ i y, ‖α i y‖ ^ 2 ≤ 1 + C / r i) (hq : ∀ i y, q i y ^ 2 ≤ C)
    (hC : 1 ≤ C) (hσ₀ : 0 < σ₀)
    (hbound : ∀ i x σ, c₀ / √(r i) ≤ σ → σ ≤ σ₀ →
      defectMeasure μ (r i) (α i) (β i) (closedBall x σ) ≤ ENNReal.ofReal (C * σ ^ 2))
    {ι : ℕ → I} {x : ℕ → V} (hι : Tendsto (fun n ↦ r (ι n)) atTop atTop)
    (hconf : ∀ R, ∀ᶠ n in atTop, ∀ w ∈ ball (x n) (R * h (ι n)), α (ι n) w = 0 →
      ‖normalCoord e (w - x n)‖ ≤ K₀ * h (ι n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s : Multiset ℂ, ∃ ξ : ℂ → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ ξ ∧ (∀ z, Vortex.equation ξ z = 0) ∧
      Tendsto (fun z ↦ Vortex.sectionValue ξ z * ((z / (‖z‖ : ℂ)) ^ Multiset.card s)⁻¹)
        (cocompact ℂ) (𝓝 1) ∧
      IsZeroMultiplicity (Vortex.sectionValue ξ) (fun z ↦ s.count z) ∧
      ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧ (∀ y, ‖g y‖ = 1) ∧
        (∀ m, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
          (radialConnection 0 fun z ↦ h (ι (φ n)) • b (ι (φ n)) (x (φ n) + h (ι (φ n)) • z)))
            (iteratedFDeriv ℝ m (normalConnection e ξ - phaseForm g)) atTop) ∧
        ∀ m, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
          (fun z j ↦ radialGauge 0
            (fun z ↦ h (ι (φ n)) • b (ι (φ n)) (x (φ n) + h (ι (φ n)) • z)) z *
              ![α (ι (φ n)), β (ι (φ n))] j (x (φ n) + h (ι (φ n)) • z)))
          (iteratedFDeriv ℝ m fun z ↦ ![g z * Vortex.sectionValue ξ (normalCoord e z), 0])
          atTop := by
  -- Taubes's zero localization, with constants uniform over the family, along the sequence.
  have hloc (σ : ℝ) (hσ : σ < 1) : ∃ L, ∀ R, ∀ᶠ n in atTop, ∀ y ∈ ball (x n) (R * h (ι n)),
      ‖α (ι n) y‖ ^ 2 ≤ σ → ∃ w, α (ι n) w = 0 ∧ dist y w ≤ L * h (ι n) := by
    obtain ⟨L, r₀, -, hL⟩ := exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le hkl he h₀ h₂₃
      hQ h₂ hρ (w := ![u₀, v₀]) (by simpa using hu₀) (by simpa using hu₀₁) (μ := μ)
      (α := fun i ↦ ![α i, β i]) hh hr hb (fun i j ↦ by fin_cases j <;> simp [hα, hβ])
      (fun i y ↦ by simpa [Fin.sum_univ_two] using hD i y)
      (fun i y ↦ by simpa [Fin.sum_univ_two] using hF i y) hη hFb
      (fun m R ↦ (exists_forall_norm_iteratedCovariantDeriv_vecCons_comp_le
        (f := fun p : I × V ↦ α p.1) (g := fun p ↦ β p.1) (y := fun p z ↦ p.2 + h p.1 • z)
        ((hcovα m R).imp fun _ hA p ↦ hA p.1 p.2) ((hcovβ m R).imp fun _ hA p ↦ hA p.1 p.2)).imp
          fun _ hA i j x ↦ hA (i, x) j)
      (fun i y ↦ by simpa using hW i y) (fun i y ↦ by simpa using hG i y)
      (fun i y ↦ by simpa using hβ₁ i y) (fun i y ↦ by simpa using hgrad i y)
      (fun i y ↦ by simpa using hup i y) hq hC hσ₀ (fun i x σ ↦ by simpa using hbound i x σ) hσ
    exact ⟨L, fun R ↦ (hι.eventually_ge_atTop r₀).mono fun n hn y _ hy ↦
      by simpa using hL (ι n) hn y (by simpa using hy)⟩
  -- The forcing, coarse and curvature bounds along the sequence.
  obtain ⟨A, hA⟩ := hFb 0 1
  obtain ⟨hηlim, hα₂, hβ₂, hcurv⟩ := forall_tendsto_sq_smul_and_forall_eventually_norm_sq_le hh hr
    hη (fun i x ↦ by simpa using hA i x 0 (mem_ball_self one_pos)) hβ₁ hup
    (zero_le_one.trans hC) hι (x := x)
  exact exists_strictMono_vortex_tendstoLocallyUniformly_radialGauge_rescale hkl he h₀ h₂₃ hQ h₂
    hρ hu₀ hu₀₁ v₀ (h := fun n ↦ h (ι n)) (r := fun n ↦ r (ι n)) (x := x)
    (b := fun n ↦ b (ι n)) (α := fun n ↦ α (ι n)) (β := fun n ↦ β (ι n))
    (η := fun n ↦ η (ι n)) (fun n ↦ hh _) (fun n ↦ hr _) hι (fun n ↦ hb _) (fun n ↦ hα _)
    (fun n ↦ hβ _) (fun y ↦ .of_forall fun n ↦ hD _ _) (fun y ↦ .of_forall fun n ↦ hF _ _) hηlim
    (fun R m ↦ (hFb m R).imp fun _ hA n ↦ hA (ι n) (x n))
    (fun R m ↦ (hcovα m R).imp fun _ hA n ↦ hA (ι n) (x n))
    (fun R m ↦ (hcovβ m R).imp fun _ hA n ↦ hA (ι n) (x n)) hα₂ hβ₂ hcurv hloc hconf

end Classification

end TauCeti.SeibergWitten
