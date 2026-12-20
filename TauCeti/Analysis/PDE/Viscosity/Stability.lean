/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Viscosity.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Stability of viscosity solutions under locally uniform limits

Viscosity solutions are stable under locally uniform convergence of both the solutions and the
equations: if `Fₙ → F` locally uniformly with `F` continuous, and `uₙ → u` locally uniformly on an
open set `Ω` of a finite-dimensional space, where each `uₙ` is an upper semicontinuous viscosity
subsolution of `Fₙ = 0` in `Ω`, then `u` is a viscosity subsolution of `F = 0` in `Ω`. Dually for
supersolutions, and so for solutions. No regularity of the limit `u` is assumed.

The proof perturbs the contact, in `TauCeti.IsLocalMax.exists_perturbed_isLocalMax`. If `φ`
touches `u` from above at `x`, then
`ψ = φ + |x - ·|²` touches it strictly, for a Euclidean norm `|·|`. A maximum point `yₙ` of
`uₙ - ψ` on a small closed ball around `x` then satisfies `yₙ → x` and `uₙ(yₙ) → u(x)`, so the
inequalities `Fₙ(yₙ, uₙ(yₙ), Dψ(yₙ)) ≤ 0` pass to the limit `F(x, u(x), Dφ(x)) ≤ 0`.

The convergence is along an arbitrary nontrivial filter, so it covers sequences as well as
continuous parameters such as a vanishing viscosity `ε → 0⁺`.

## Main statements

* `TauCeti.IsLocalMax.exists_perturbed_isLocalMax`: a contact of a test function with `u` from
  above moves to nearby contacts with approximations `wₙ` of `u` from above.
* `TauCeti.isViscositySubsolution_of_tendstoLocallyUniformlyOn`: a locally uniform limit of upper
  semicontinuous subsolutions of locally uniformly convergent equations is a subsolution of the
  limit equation.
* `TauCeti.isViscositySupersolution_of_tendstoLocallyUniformlyOn`: the same for lower
  semicontinuous supersolutions.
* `TauCeti.isViscositySolution_of_tendstoLocallyUniformlyOn`: the same for continuous solutions.

## Provenance

The perturbed contact argument is adapted from
`PDE.Analysis.le_zero_of_tendstoLocallyUniformlyOn_upper_contacts` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Analysis/Calculus/ContactStability.lean`, and the stability theorems from
`PDE/Hyperbolic/HamiltonJacobi/Viscosity/Stability.lean`, Apache-2.0. PDEAtlas treats a fixed
Hamilton–Jacobi operator independent of `u`; here the equations vary and depend on `u`, which
needs the convergence `uₙ(yₙ) → u(x)` of the values at the perturbed contacts.

## References

* M. G. Crandall, L. C. Evans and P.-L. Lions, *Some properties of viscosity solutions of
  Hamilton–Jacobi equations*, Trans. Amer. Math. Soc. 282 (1984), Theorem 1.2.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §10.1.1.
-/

public section

namespace TauCeti

open Filter Set Metric
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} {l : Filter ι} {Ω : Set V}

/-- A strict `C¹` penalty at `x`: a nonnegative `C¹` function vanishing at `x`, along which
convergence to `0` forces convergence to `x`. It is `‖e (· - x)‖²` for a linear isomorphism `e`
onto a Euclidean space, since the norm of `V` itself need not be differentiable. -/
private theorem exists_strict_penalty (x : V) : ∃ Q : V → ℝ, ContDiff ℝ 1 Q ∧ Q x = 0 ∧
    (∀ y, 0 ≤ Q y) ∧ ∀ y : ι → V, Tendsto (fun n ↦ Q (y n)) l (𝓝 0) → Tendsto y l (𝓝 x) := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine ⟨fun y ↦ ‖e (y - x)‖ ^ 2,
    (contDiff_norm_sq ℝ).comp (e.contDiff.comp (contDiff_id.sub contDiff_const)), by simp,
    fun y ↦ by positivity, fun y hQy ↦ ?_⟩
  have h₀ : Tendsto (fun n ↦ e (y n - x)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using hQy.sqrt
  simpa using ((e.symm.continuous.tendsto 0).comp h₀).add_const x

/-- **Perturbed contacts.** Let `φ` touch `u` from above at `x ∈ Ω`, `Ω` open, and let the
`wₙ`, upper semicontinuous on `Ω`, approximate `u` from above near `x` in the sense that
`wₙ < u + ε` eventually, uniformly on a fixed neighbourhood of `x`, and `u(x) - ε < wₙ(zₙ)`
eventually, for points `zₙ → x`. Then a test function `ψ` with `Dψ(x) = Dφ(x)` touches `wₙ` from
above at points `yₙ ∈ Ω` with `yₙ → x` and `wₙ(yₙ) → u(x)`.

Locally uniform limits use `zₙ = x`; suprema of families use approximate maximizers `zₙ`. -/
theorem IsLocalMax.exists_perturbed_isLocalMax {u φ : V → ℝ} {x : V}
    (hmax : IsLocalMax (fun y ↦ u y - φ y) x) (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hφ : ContDiffAt ℝ 1 φ x) {w : ι → V → ℝ} (hw : ∀ n, UpperSemicontinuousOn (w n) Ω)
    (hupper : ∃ U ∈ 𝓝 x, ∀ ε > 0, ∀ᶠ n in l, ∀ y ∈ U, w n y < u y + ε) {z : ι → V}
    (hz : Tendsto z l (𝓝 x)) (hlower : ∀ ε > 0, ∀ᶠ n in l, u x - ε < w n (z n)) :
    ∃ ψ : V → ℝ, ContDiffAt ℝ 1 ψ x ∧ fderiv ℝ ψ x = fderiv ℝ φ x ∧ ∃ y : ι → V,
      Tendsto y l (𝓝 x) ∧ Tendsto (fun n ↦ w n (y n)) l (𝓝 (u x)) ∧
        ∀ᶠ n in l, y n ∈ Ω ∧ IsLocalMax (fun z ↦ w n z - ψ z) (y n) := by
  obtain ⟨Q, hQ, hQx, hQ₀, hQy⟩ := exists_strict_penalty (l := l) x
  let ψ : V → ℝ := fun y ↦ φ y + Q y
  have hψ : ContDiffAt ℝ 1 ψ x := hφ.add hQ.contDiffAt
  have hψφ : fderiv ℝ ψ x = fderiv ℝ φ x := by
    rw [fderiv_fun_add hφ.differentiableAt_one (hQ.differentiable_one x),
      IsLocalMin.fderiv_eq_zero (f := Q) (.of_forall fun y ↦ hQx ▸ hQ₀ y), add_zero]
  refine ⟨ψ, hψ, hψφ, ?_⟩
  -- A closed ball around `x` in `Ω ∩ U` on which `φ` touches `u` and `ψ` is continuous.
  obtain ⟨U, hU, hwU⟩ := hupper
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ y ∈ U ∧ u y - φ y ≤ u x - φ x ∧ ContDiffAt ℝ 1 ψ y :=
    (hΩ.eventually_mem hx).and ((eventually_mem_set.2 hU).and (hmax.and (hψ.eventually (by simp))))
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  have hψK : ContinuousOn ψ (closedBall x r) :=
    fun y hy ↦ (hball hy).2.2.2.continuousAt.continuousWithinAt
  -- The maximum points of `wₙ - ψ` on the ball.
  have husc (n : ι) : UpperSemicontinuousOn (fun y ↦ w n y - ψ y) (closedBall x r) := by
    simp only [sub_eq_add_neg]
    exact ((hw n).mono fun y hy ↦ (hball hy).1).add hψK.neg.upperSemicontinuousOn
  choose y hyK hymax using fun n ↦
    (husc n).exists_isMaxOn ⟨x, mem_closedBall_self hr.le⟩ (isCompact_closedBall x r)
  have hψz := Metric.tendsto_nhds.1 (hψ.continuousAt.tendsto.comp hz)
  -- At an index where the approximation holds up to `δ`, `Q(yₙ) < 3δ` and `wₙ(yₙ)` is close to
  -- `u(x)`.
  have hest {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in l, Q (y n) < 3 * δ ∧
      u x - 2 * δ + (ψ (y n) - ψ x) < w n (y n) ∧ w n (y n) < u x + (φ (y n) - φ x) + δ := by
    filter_upwards [hwU δ hδ, hlower δ hδ, hz.eventually (closedBall_mem_nhds x hr), hψz δ hδ]
      with n hn hzn hzK hψn
    have hcon : w n (z n) - ψ (z n) ≤ w n (y n) - ψ (y n) := hymax n hzK
    have hψx : ψ x = φ x := by simp [ψ, hQx]
    rw [Function.comp_apply, Real.dist_eq, abs_lt] at hψn
    simp only [ψ] at hcon hψx ⊢
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [hψn.1, hψn.2, hn (y n) (hball (hyK n)).2.1, (hball (hyK n)).2.2.1]
  have hy : Tendsto y l (𝓝 x) := hQy y <| Metric.tendsto_nhds.2 fun ε hε ↦ by
    filter_upwards [hest (by positivity : 0 < ε / 3)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hQ₀ _)]
    linarith [hn.1]
  refine ⟨y, hy, ?_, ?_⟩
  · have hψy := (hψ.continuousAt.tendsto.comp hy).sub_const (ψ x)
    have hφy := (hφ.continuousAt.tendsto.comp hy).sub_const (φ x)
    simp only [sub_self] at hψy hφy
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hε3 : 0 < ε / 3 := by positivity
    filter_upwards [hest hε3, Metric.tendsto_nhds.1 hψy _ hε3, Metric.tendsto_nhds.1 hφy _ hε3]
      with n hn hψn hφn
    simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_lt] at hψn hφn ⊢
    constructor <;> linarith [hn.2.1, hn.2.2]
  · filter_upwards [hy.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))] with n hn
    exact ⟨(hball (ball_subset_closedBall hn)).1,
      (hymax n).isLocalMax (mem_nhds_iff.2 ⟨ball x r, ball_subset_closedBall, isOpen_ball, hn⟩)⟩

/-- **Stability of viscosity subsolutions.** Let `Fₙ → F` locally uniformly along a nontrivial
filter, with `F` continuous, and let `uₙ → u` locally uniformly on the open set `Ω`. If each `uₙ`
is upper semicontinuous on `Ω` and a viscosity subsolution of `Fₙ = 0` in `Ω`, then `u` is a
viscosity subsolution of `F = 0` in `Ω`. -/
theorem isViscositySubsolution_of_tendstoLocallyUniformlyOn [l.NeBot] (hΩ : IsOpen Ω)
    {F : ι → V → ℝ → (V →L[ℝ] ℝ) → ℝ} {F₀ : V → ℝ → (V →L[ℝ] ℝ) → ℝ}
    (hF : TendstoLocallyUniformly (fun n (q : V × ℝ × (V →L[ℝ] ℝ)) ↦ F n q.1 q.2.1 q.2.2)
      (fun q ↦ F₀ q.1 q.2.1 q.2.2) l)
    (hF₀ : Continuous fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ F₀ q.1 q.2.1 q.2.2)
    {u : ι → V → ℝ} {u₀ : V → ℝ} (hu : ∀ n, UpperSemicontinuousOn (u n) Ω)
    (hsub : ∀ n, IsViscositySubsolution (F n) Ω (u n))
    (hlim : TendstoLocallyUniformlyOn u u₀ l Ω) : IsViscositySubsolution F₀ Ω u₀ := by
  refine ⟨fun x hx φ hφ hmax ↦ ?_⟩
  -- Uniform convergence on a compact ball around `x` gives the approximation from above.
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  have hunif := Metric.tendstoUniformlyOn_iff.mp <|
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hlim _ hrΩ (isCompact_closedBall x r)
  have hupper : ∃ U ∈ 𝓝 x, ∀ ε > 0, ∀ᶠ n in l, ∀ y ∈ U, u n y < u₀ y + ε :=
    ⟨_, closedBall_mem_nhds x hr, fun ε hε ↦ by
      filter_upwards [hunif ε hε] with n hn y hy
      linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hn y hy)).1]⟩
  have hlower (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in l, u₀ x - ε < u n x := by
    filter_upwards [hunif ε hε] with n hn
    linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hn x (mem_closedBall_self hr.le))).2]
  obtain ⟨ψ, hψ, hψφ, y, hy, huy, hev⟩ :=
    IsLocalMax.exists_perturbed_isLocalMax hmax hΩ hx hφ hu hupper tendsto_const_nhds hlower
  have hle : ∀ᶠ n in l, F n (y n) (u n (y n)) (fderiv ℝ ψ (y n)) ≤ 0 := by
    filter_upwards [hev, hy.eventually (hψ.eventually (by simp))] with n hn hψn
    exact (hsub n).le_zero hn.1 hψn hn.2
  have hDψ := ((hψ.continuousAt_fderiv one_ne_zero).tendsto.comp hy)
  rw [hψφ] at hDψ
  exact le_of_tendsto (hF.tendsto_comp hF₀.continuousAt (hy.prodMk_nhds (huy.prodMk_nhds hDψ)))
    hle

/-- **Stability of viscosity supersolutions.** Let `Fₙ → F` locally uniformly along a nontrivial
filter, with `F` continuous, and let `uₙ → u` locally uniformly on the open set `Ω`. If each `uₙ`
is lower semicontinuous on `Ω` and a viscosity supersolution of `Fₙ = 0` in `Ω`, then `u` is a
viscosity supersolution of `F = 0` in `Ω`. -/
theorem isViscositySupersolution_of_tendstoLocallyUniformlyOn [l.NeBot] (hΩ : IsOpen Ω)
    {F : ι → V → ℝ → (V →L[ℝ] ℝ) → ℝ} {F₀ : V → ℝ → (V →L[ℝ] ℝ) → ℝ}
    (hF : TendstoLocallyUniformly (fun n (q : V × ℝ × (V →L[ℝ] ℝ)) ↦ F n q.1 q.2.1 q.2.2)
      (fun q ↦ F₀ q.1 q.2.1 q.2.2) l)
    (hF₀ : Continuous fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ F₀ q.1 q.2.1 q.2.2)
    {u : ι → V → ℝ} {u₀ : V → ℝ} (hu : ∀ n, LowerSemicontinuousOn (u n) Ω)
    (hsup : ∀ n, IsViscositySupersolution (F n) Ω (u n))
    (hlim : TendstoLocallyUniformlyOn u u₀ l Ω) : IsViscositySupersolution F₀ Ω u₀ := by
  -- Pass to `-uₙ`, subsolutions of `-Fₙ(x, -r, -P) = 0`.
  let g : V × ℝ × (V →L[ℝ] ℝ) → V × ℝ × (V →L[ℝ] ℝ) := fun q ↦ (q.1, -q.2.1, -q.2.2)
  have hg : Continuous g := by fun_prop
  refine isViscositySubsolution_neg_iff.1 <| isViscositySubsolution_of_tendstoLocallyUniformlyOn
    (u := fun n x ↦ -u n x) hΩ (hF.comp g hg).neg (hF₀.comp hg).neg
    (fun n ↦ (hu n).neg) (fun n ↦ isViscositySubsolution_neg_iff.2 (hsup n)) hlim.neg

/-- **Stability of viscosity solutions.** Let `Fₙ → F` locally uniformly along a nontrivial
filter, with `F` continuous, and let `uₙ → u` locally uniformly on the open set `Ω`. If each `uₙ`
is continuous on `Ω` and a viscosity solution of `Fₙ = 0` in `Ω`, then `u` is a viscosity solution
of `F = 0` in `Ω`. -/
theorem isViscositySolution_of_tendstoLocallyUniformlyOn [l.NeBot] (hΩ : IsOpen Ω)
    {F : ι → V → ℝ → (V →L[ℝ] ℝ) → ℝ} {F₀ : V → ℝ → (V →L[ℝ] ℝ) → ℝ}
    (hF : TendstoLocallyUniformly (fun n (q : V × ℝ × (V →L[ℝ] ℝ)) ↦ F n q.1 q.2.1 q.2.2)
      (fun q ↦ F₀ q.1 q.2.1 q.2.2) l)
    (hF₀ : Continuous fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ F₀ q.1 q.2.1 q.2.2)
    {u : ι → V → ℝ} {u₀ : V → ℝ} (hu : ∀ n, ContinuousOn (u n) Ω)
    (hsol : ∀ n, IsViscositySolution (F n) Ω (u n))
    (hlim : TendstoLocallyUniformlyOn u u₀ l Ω) : IsViscositySolution F₀ Ω u₀ :=
  ⟨isViscositySubsolution_of_tendstoLocallyUniformlyOn hΩ hF hF₀
      (fun n ↦ (hu n).upperSemicontinuousOn) (fun n ↦ (hsol n).toIsViscositySubsolution) hlim,
    isViscositySupersolution_of_tendstoLocallyUniformlyOn hΩ hF hF₀
      (fun n ↦ (hu n).lowerSemicontinuousOn) (fun n ↦ (hsol n).toIsViscositySupersolution) hlim⟩

end TauCeti
