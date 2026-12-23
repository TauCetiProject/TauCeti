/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Viscosity.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.LocalExtr.ContactStability
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Stability of viscosity solutions under locally uniform limits

Viscosity solutions are stable under locally uniform convergence of both the solutions and the
equations: if `Fₙ → F` locally uniformly on `Ω × ℝ × V*` with `F` lower semicontinuous on
`Ω × ℝ × V*`, and `uₙ → u` locally uniformly on an open set `Ω` of a finite-dimensional space, where
eventually along `l`, each `uₙ` is an upper semicontinuous viscosity subsolution of `Fₙ = 0` in `Ω`,
then `u` is a viscosity subsolution of `F = 0` in `Ω`. Dually for upper semicontinuous `F` and
lower semicontinuous supersolutions, and so for continuous `F` and continuous solutions. No
regularity of the limit `u` is assumed.

The proof perturbs the contact using `IsLocalMax.exists_perturbed_isLocalMax`: if `φ` touches `u`
from above at `x`, then a perturbed test function `ψ` with `Dψ(x) = Dφ(x)` yields points `yₙ → x`
with `uₙ(yₙ) → u(x)` such that eventually along `l`, `yₙ ∈ Ω` and `ψ` touches `uₙ` from above at
`yₙ`, so the inequalities `Fₙ(yₙ, uₙ(yₙ), Dψ(yₙ)) ≤ 0` pass to the limit `F(x, u(x), Dφ(x)) ≤ 0`.

The convergence is along an arbitrary nontrivial filter, so it covers both sequences and continuous
parameter families `ε → 0⁺` of first-order equations.

## Main statements

* `IsOpen.isViscositySubsolution_of_tendstoLocallyUniformlyOn`: a locally uniform limit of
  eventually upper semicontinuous subsolutions of locally uniformly convergent equations with lower
  semicontinuous limit on `Ω × ℝ × V*` is a subsolution of the limit equation.
* `IsOpen.isViscositySupersolution_of_tendstoLocallyUniformlyOn`: the same for eventually lower
  semicontinuous supersolutions and an upper semicontinuous limit equation.
* `IsOpen.isViscositySolution_of_tendstoLocallyUniformlyOn`: the same for eventually continuous
  solutions and a continuous limit equation.

## Provenance

The stability theorems are adapted from
`PDE/Hyperbolic/HamiltonJacobi/Viscosity/Stability.lean` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`, Apache-2.0, and the perturbed contact
argument in `TauCeti.Analysis.Calculus.LocalExtr.ContactStability` from
`PDE.Analysis.le_zero_of_tendstoLocallyUniformlyOn_upper_contacts` in
`PDE/Analysis/Calculus/ContactStability.lean`. PDEAtlas treats a fixed Hamilton–Jacobi operator
independent of `u`; here the equations vary and depend on `u`, which needs the convergence
`uₙ(yₙ) → u(x)` of the values at the perturbed contacts.

## References

* M. G. Crandall, L. C. Evans and P.-L. Lions, *Some properties of viscosity solutions of
  Hamilton–Jacobi equations*, Trans. Amer. Math. Soc. 282 (1984), Theorem 1.2.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §10.1.1.
-/

public section

open Filter Set Metric TauCeti
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} {l : Filter ι} {Ω : Set V}

/-- **Stability of viscosity subsolutions.** Let `Fₙ → F` locally uniformly on `Ω × ℝ × V*` along
a nontrivial filter, with `F` lower semicontinuous on `Ω × ℝ × V*`, and let `uₙ → u` locally
uniformly on the open set `Ω`. If eventually along `l`, `uₙ` is upper semicontinuous on `Ω` and a
viscosity subsolution of `Fₙ = 0` in `Ω`, then `u` is a viscosity subsolution of `F = 0` in `Ω`. -/
theorem IsOpen.isViscositySubsolution_of_tendstoLocallyUniformlyOn [l.NeBot] (hΩ : IsOpen Ω)
    {F : ι → V → ℝ → (V →L[ℝ] ℝ) → ℝ} {F₀ : V → ℝ → (V →L[ℝ] ℝ) → ℝ}
    (hF : TendstoLocallyUniformlyOn (fun n (q : V × ℝ × (V →L[ℝ] ℝ)) ↦ F n q.1 q.2.1 q.2.2)
      (fun q ↦ F₀ q.1 q.2.1 q.2.2) l (Ω ×ˢ univ))
    (hF₀ : LowerSemicontinuousOn (fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ F₀ q.1 q.2.1 q.2.2) (Ω ×ˢ univ))
    {u : ι → V → ℝ} {u₀ : V → ℝ} (hu : ∀ᶠ n in l, UpperSemicontinuousOn (u n) Ω)
    (hsub : ∀ᶠ n in l, IsViscositySubsolution (F n) Ω (u n))
    (hlim : TendstoLocallyUniformlyOn u u₀ l Ω) : IsViscositySubsolution F₀ Ω u₀ := by
  refine ⟨fun x hx φ hφ hmax ↦ ?_⟩
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  have hupper : ∃ U ∈ 𝓝 x, ∀ ε > 0, ∀ᶠ n in l, ∀ y ∈ U, u n y < u₀ y + ε :=
    ⟨_, closedBall_mem_nhds x hr, fun ε hε ↦ by
      filter_upwards [hlim.eventually_forall_dist_lt (isCompact_closedBall x r) hrΩ hε]
        with n hn y hy
      linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hn y hy)).2]⟩
  have hlower (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in l, u₀ x - ε < u n x :=
    (hlim.tendsto_at hx).eventually_const_lt (sub_lt_self _ hε)
  obtain ⟨ψ, hψ, hψφ, y, hy, huy, hev⟩ :=
    hmax.exists_perturbed_isLocalMax (hΩ.mem_nhds hx) (hφ.differentiableAt one_ne_zero)
      hu hupper tendsto_const_nhds hlower
  have hle : ∀ᶠ n in l, F n (y n) (u n (y n)) (fderiv ℝ ψ (y n)) ≤ 0 := by
    filter_upwards [hsub, hev] with n hsubn hn
    exact hsubn.le_zero hn.1 hψ.contDiffAt hn.2
  have hDψ := ((hψ.continuous_fderiv one_ne_zero).tendsto x).comp hy
  rw [hψφ] at hDψ
  set q₀ : V × ℝ × (V →L[ℝ] ℝ) := (x, u₀ x, fderiv ℝ φ x)
  have hq₀ : q₀ ∈ Ω ×ˢ (univ : Set (ℝ × (V →L[ℝ] ℝ))) := ⟨hx, mem_univ _⟩
  have hq : Tendsto (fun n ↦ (y n, u n (y n), fderiv ℝ ψ (y n))) l (𝓝 q₀) :=
    hy.prodMk_nhds (huy.prodMk_nhds hDψ)
  by_contra! hpos
  have hopen : IsOpen (Ω ×ˢ (univ : Set (ℝ × (V →L[ℝ] ℝ)))) := hΩ.prod isOpen_univ
  have hFdist : ∀ᶠ n in l, dist (F₀ (y n) (u n (y n)) (fderiv ℝ ψ (y n)))
      (F n (y n) (u n (y n)) (fderiv ℝ ψ (y n))) < F₀ x (u₀ x) (fderiv ℝ φ x) / 2 :=
    ((hopen.tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hF q₀ hq₀).comp
      (tendsto_id.prodMk hq)) (Metric.dist_mem_uniformity (half_pos hpos))
  have hlsc : ∀ᶠ n in l, F₀ x (u₀ x) (fderiv ℝ φ x) / 2 <
      F₀ (y n) (u n (y n)) (fderiv ℝ ψ (y n)) :=
    hq.eventually <| (hopen.nhdsWithin_eq hq₀) ▸ hF₀ q₀ hq₀ _ (half_lt_self hpos)
  obtain ⟨n, hlen, hFn, hlscn⟩ := (hle.and (hFdist.and hlsc)).exists
  linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hFn)).2]

/-- **Stability of viscosity supersolutions.** Let `Fₙ → F` locally uniformly on `Ω × ℝ × V*` along
a nontrivial filter, with `F` upper semicontinuous on `Ω × ℝ × V*`, and let `uₙ → u` locally
uniformly on the open set `Ω`. If eventually along `l`, `uₙ` is lower semicontinuous on `Ω` and a
viscosity supersolution of `Fₙ = 0` in `Ω`, then `u` is a viscosity supersolution of `F = 0` in
`Ω`. -/
theorem IsOpen.isViscositySupersolution_of_tendstoLocallyUniformlyOn [l.NeBot] (hΩ : IsOpen Ω)
    {F : ι → V → ℝ → (V →L[ℝ] ℝ) → ℝ} {F₀ : V → ℝ → (V →L[ℝ] ℝ) → ℝ}
    (hF : TendstoLocallyUniformlyOn (fun n (q : V × ℝ × (V →L[ℝ] ℝ)) ↦ F n q.1 q.2.1 q.2.2)
      (fun q ↦ F₀ q.1 q.2.1 q.2.2) l (Ω ×ˢ univ))
    (hF₀ : UpperSemicontinuousOn (fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ F₀ q.1 q.2.1 q.2.2) (Ω ×ˢ univ))
    {u : ι → V → ℝ} {u₀ : V → ℝ} (hu : ∀ᶠ n in l, LowerSemicontinuousOn (u n) Ω)
    (hsup : ∀ᶠ n in l, IsViscositySupersolution (F n) Ω (u n))
    (hlim : TendstoLocallyUniformlyOn u u₀ l Ω) : IsViscositySupersolution F₀ Ω u₀ := by
  -- Pass to `-uₙ`, subsolutions of `-Fₙ(x, -r, -P) = 0`.
  let g : V × ℝ × (V →L[ℝ] ℝ) → V × ℝ × (V →L[ℝ] ℝ) := fun q ↦ (q.1, -q.2.1, -q.2.2)
  have hg : Continuous g := by fun_prop
  have hgm : MapsTo g (Ω ×ˢ univ) (Ω ×ˢ univ) := fun _ hq ↦ ⟨hq.1, mem_univ _⟩
  refine isViscositySubsolution_neg_iff.1 <| hΩ.isViscositySubsolution_of_tendstoLocallyUniformlyOn
    (u := fun n x ↦ -u n x) (hF.comp g hgm hg.continuousOn).neg (hF₀.comp hg.continuousOn hgm).neg
    (hu.mono fun _ h ↦ h.neg) (hsup.mono fun _ h ↦ isViscositySubsolution_neg_iff.2 h) hlim.neg

/-- **Stability of viscosity solutions.** Let `Fₙ → F` locally uniformly on `Ω × ℝ × V*` along a
nontrivial filter, with `F` continuous on `Ω × ℝ × V*`, and let `uₙ → u` locally uniformly on the
open set `Ω`. If eventually along `l`, `uₙ` is continuous on `Ω` and a viscosity solution of
`Fₙ = 0` in `Ω`, then `u` is a viscosity solution of `F = 0` in `Ω`. -/
theorem IsOpen.isViscositySolution_of_tendstoLocallyUniformlyOn [l.NeBot] (hΩ : IsOpen Ω)
    {F : ι → V → ℝ → (V →L[ℝ] ℝ) → ℝ} {F₀ : V → ℝ → (V →L[ℝ] ℝ) → ℝ}
    (hF : TendstoLocallyUniformlyOn (fun n (q : V × ℝ × (V →L[ℝ] ℝ)) ↦ F n q.1 q.2.1 q.2.2)
      (fun q ↦ F₀ q.1 q.2.1 q.2.2) l (Ω ×ˢ univ))
    (hF₀ : ContinuousOn (fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ F₀ q.1 q.2.1 q.2.2) (Ω ×ˢ univ))
    {u : ι → V → ℝ} {u₀ : V → ℝ} (hu : ∀ᶠ n in l, ContinuousOn (u n) Ω)
    (hsol : ∀ᶠ n in l, IsViscositySolution (F n) Ω (u n))
    (hlim : TendstoLocallyUniformlyOn u u₀ l Ω) : IsViscositySolution F₀ Ω u₀ :=
  ⟨hΩ.isViscositySubsolution_of_tendstoLocallyUniformlyOn hF hF₀.lowerSemicontinuousOn
      (hu.mono fun _ h ↦ h.upperSemicontinuousOn)
      (hsol.mono fun _ h ↦ h.toIsViscositySubsolution) hlim,
    hΩ.isViscositySupersolution_of_tendstoLocallyUniformlyOn hF hF₀.upperSemicontinuousOn
      (hu.mono fun _ h ↦ h.lowerSemicontinuousOn)
      (hsol.mono fun _ h ↦ h.toIsViscositySupersolution) hlim⟩
