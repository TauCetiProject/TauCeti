/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.Harnack.HopfLemma
import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.NormalEstimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.ConnectedComponents

/-!
# Uniqueness for the interior and exterior Neumann problems

Let `Ω` be a `C²` domain with outer unit normal `ν`. The classical Neumann problems of potential
theory ask for a harmonic function `u`, continuous up to the boundary, whose normal derivative is
prescribed as a limit along the normal: the derivative of `u` in the direction `ν(x)` at the point
`x - t ν(x)`, or `x + t ν(x)` for the exterior problem, tends to a given value as `t → 0⁺`. This
file proves that

* on a bounded connected `Ω`, a solution with zero normal derivative is constant, so two solutions
  with the same normal derivative differ by a constant;
* outside `Ω`, if the exterior is connected and unbounded, a solution with zero normal derivative
  which tends to `0` at infinity is zero, so two solutions with the same normal derivative and the
  same limit at infinity are equal.

Kress asks for the limits to be uniform on the boundary. Only the limit at each boundary point is
used here, so the theorems apply to uniform limits through `TendstoUniformlyOn.tendsto_at`. No
differentiability at the boundary is assumed. The normal derivative is written with `fderiv`, which
allows solutions with values in a normed space; for real-valued `u` it is `⟪∇ u, ν⟫` by
`inner_gradient_left`.

Both cases follow from the maximum principle, without Green's identities, by one argument on a
connected `C²` domain. A real-valued solution attains its maximum over the closure, or in the
exterior is nowhere positive. If the maximum is at a boundary point, then the domain contains a ball
touching the boundary there (`Set.IsC2Domain.exists_ball_subset`), and by Hopf's boundary-point
lemma the normal derivative at that point is positive unless the solution is constant
(`Set.IsC2Domain.eqOn_const_of_harmonicOnNhd_of_tendsto_fderiv_nonpos`). The exterior problem is the
same statement for the domain `(closure Ω)ᶜ`, whose outer unit normal is `-ν`. Solutions with values
in a normed space reduce to real ones by continuous linear functionals.

## Main results

* `Set.IsC2Domain.exists_eqOn_const_closure_of_harmonicOnNhd_of_tendsto_fderiv`: **uniqueness for
  the interior Neumann problem**, and
  `Set.IsC2Domain.exists_eqOn_add_const_closure_of_harmonicOnNhd_of_tendsto_fderiv` for two
  solutions.
* `Set.IsC2Domain.eqOn_zero_compl_of_harmonicOnNhd_of_tendsto_fderiv`: **uniqueness for the exterior
  Neumann problem**, and `Set.IsC2Domain.eqOn_compl_of_harmonicOnNhd_of_tendsto_fderiv` for two
  solutions.
* `Set.IsC2Domain.eqOn_zero_compl_of_isPreconnected_frontier`: the exterior theorem for a bounded
  domain with connected boundary.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Applied Mathematical Sciences **82**, Springer,
  2014, Theorem 6.13, p. 86.
* bjbraams, [Tau Ceti PR #62668](https://github.com/TauCetiProject/TauCeti/pull/62668), an earlier
  formalization of the two uniqueness theorems with the same overall strategy: the maximum
  principle, Hopf's lemma and an interior ball from the quadratic estimate for the normal. The code
  here is independent of it. It obtains the bound in Hopf's lemma from Harnack's inequality instead
  of a barrier, and derives the connectedness of the exterior from that of the boundary.
-/

public section

open Bornology Filter Function InnerProductSpace Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set (WithLp 2 (ℝ × E))}

namespace Set.IsC2Domain

/-- **Hopf's lemma on a `C²` domain, as a rigidity statement.** Let `u` be harmonic in a connected
`C²` domain `Ω`, continuous at a boundary point `x` from `Ω`, and at most `u x` in `Ω`. If the
derivative of `u` in the direction of the outer unit normal has a limit `ℓ ≤ 0` along the normal at
`x`, then `u` is constant in `Ω`. -/
theorem eqOn_const_of_harmonicOnNhd_of_tendsto_fderiv_nonpos (hΩ : Ω.IsC2Domain)
    (hc : IsPreconnected Ω) {u : WithLp 2 (ℝ × E) → ℝ} {x : WithLp 2 (ℝ × E)} {ℓ : ℝ}
    (hx : x ∈ frontier Ω) (hu : HarmonicOnNhd u Ω) (hcont : ContinuousWithinAt u Ω x)
    (hle : ∀ y ∈ Ω, u y ≤ u x) (hℓ : ℓ ≤ 0)
    (hν : Tendsto (fun t : ℝ ↦ fderiv ℝ u (x - t • Ω.outerUnitNormal x) (Ω.outerUnitNormal x))
      (𝓝[>] 0) (𝓝 ℓ)) : EqOn u (const _ (u x)) Ω := by
  obtain ⟨R, hR, hball⟩ := hΩ.exists_ball_subset hx
  exact TauCeti.eqOn_const_of_harmonicOnNhd_of_tendsto_fderiv_nonpos hΩ.isOpen hc
    (hΩ.norm_outerUnitNormal hx) hR hball hu hcont hle hℓ hν

/-- A harmonic function on a connected `C²` domain, continuous on the closure, with zero normal
derivative, which attains its maximum over the closure is constant. -/
private theorem eqOn_const_closure_of_isMaxOn (hΩ : Ω.IsC2Domain) (hc : IsPreconnected Ω)
    {u : WithLp 2 (ℝ × E) → ℝ} {a : WithLp 2 (ℝ × E)} (hcont : ContinuousOn u (closure Ω))
    (hu : HarmonicOnNhd u Ω)
    (hν : ∀ x ∈ frontier Ω, Tendsto (fun t : ℝ ↦ fderiv ℝ u (x - t • Ω.outerUnitNormal x)
      (Ω.outerUnitNormal x)) (𝓝[>] 0) (𝓝 0))
    (ha : a ∈ closure Ω) (hmax : IsMaxOn u (closure Ω) a) :
    EqOn u (const _ (u a)) (closure Ω) := by
  refine EqOn.of_subset_closure ?_ hcont continuousOn_const subset_closure Subset.rfl
  have hle : ∀ y ∈ Ω, u y ≤ u a := fun y hy ↦ hmax (subset_closure hy)
  by_cases haΩ : a ∈ Ω
  · exact TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen hΩ.isOpen haΩ hc hu hle
  · have hfr : a ∈ frontier Ω := by
      rw [hΩ.isOpen.frontier_eq]
      exact ⟨ha, haΩ⟩
    exact hΩ.eqOn_const_of_harmonicOnNhd_of_tendsto_fderiv_nonpos hc hfr hu
      ((hcont a ha).mono subset_closure) hle le_rfl (hν a hfr)

/-- Points on the inner normal at a boundary point eventually lie in the domain, so a function
harmonic there is differentiable at them. -/
private theorem eventually_differentiableAt_sub_smul (hΩ : Ω.IsC2Domain)
    {u : WithLp 2 (ℝ × E) → F} (hu : HarmonicOnNhd u Ω) {x : WithLp 2 (ℝ × E)}
    (hx : x ∈ frontier Ω) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ u (x - t • Ω.outerUnitNormal x) :=
  (hΩ.isOuterUnitNormalAt_outerUnitNormal hx).eventually_sub_smul_mem.mono fun _ ht ↦
    (hu _ ht).1.differentiableAt two_ne_zero

/-- The zero Neumann condition passes to the composition with a continuous linear functional. -/
private theorem tendsto_fderiv_clm_comp (hΩ : Ω.IsC2Domain) {u : WithLp 2 (ℝ × E) → F}
    (hu : HarmonicOnNhd u Ω) (φ : F →L[ℝ] ℝ) {x : WithLp 2 (ℝ × E)} (hx : x ∈ frontier Ω)
    (hν : Tendsto (fun t : ℝ ↦ fderiv ℝ u (x - t • Ω.outerUnitNormal x) (Ω.outerUnitNormal x))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ fderiv ℝ (φ ∘ u) (x - t • Ω.outerUnitNormal x) (Ω.outerUnitNormal x))
      (𝓝[>] 0) (𝓝 0) := by
  have h := (φ.continuous.tendsto 0).comp hν
  rw [map_zero] at h
  refine h.congr' ?_
  filter_upwards [hΩ.eventually_differentiableAt_sub_smul hu hx] with t ht
  rw [φ.fderiv_comp_left ht]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]

/-- Two harmonic functions with the same normal derivative differ by one with zero normal
derivative. -/
private theorem tendsto_fderiv_sub (hΩ : Ω.IsC2Domain) {f g : WithLp 2 (ℝ × E) → F}
    (hf : HarmonicOnNhd f Ω) (hg : HarmonicOnNhd g Ω) {x : WithLp 2 (ℝ × E)} {b : F}
    (hx : x ∈ frontier Ω)
    (hfν : Tendsto (fun t : ℝ ↦ fderiv ℝ f (x - t • Ω.outerUnitNormal x) (Ω.outerUnitNormal x))
      (𝓝[>] 0) (𝓝 b))
    (hgν : Tendsto (fun t : ℝ ↦ fderiv ℝ g (x - t • Ω.outerUnitNormal x) (Ω.outerUnitNormal x))
      (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun t : ℝ ↦ fderiv ℝ (f - g) (x - t • Ω.outerUnitNormal x) (Ω.outerUnitNormal x))
      (𝓝[>] 0) (𝓝 0) := by
  have h := hfν.sub hgν
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [hΩ.eventually_differentiableAt_sub_smul hf hx,
    hΩ.eventually_differentiableAt_sub_smul hg hx] with t htf htg
  rw [fderiv_sub htf htg]
  simp only [sub_apply]

/-- **Uniqueness for the interior Neumann problem** (Kress, Theorem 6.13). Let `Ω` be a bounded
connected `C²` domain with outer unit normal `ν`. A function `u` harmonic in `Ω` and continuous on
its closure, whose derivative in the direction `ν(x)` tends to `0` along the normal at every
boundary point `x`, is constant.

By `Set.IsLipschitzDomain.isPreconnected_of_isPreconnected_frontier`, a `C²` domain with connected
boundary is connected. On two disjoint balls `u` can take two values, and on a half-space a linear
function of the tangential variables has zero normal derivative. -/
theorem exists_eqOn_const_closure_of_harmonicOnNhd_of_tendsto_fderiv (hΩ : Ω.IsC2Domain)
    (hb : IsBounded Ω) (hc : IsPreconnected Ω) {u : WithLp 2 (ℝ × E) → F}
    (hcont : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω)
    (hν : ∀ x ∈ frontier Ω, Tendsto (fun t : ℝ ↦ fderiv ℝ u (x - t • Ω.outerUnitNormal x)
      (Ω.outerUnitNormal x)) (𝓝[>] 0) (𝓝 0)) :
    ∃ c, EqOn u (const _ c) (closure Ω) := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  refine ⟨u x₀, fun x hx ↦ (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_⟩
  have hφ : ContinuousOn (φ ∘ u) (closure Ω) := φ.continuous.comp_continuousOn hcont
  obtain ⟨a, ha, hmax⟩ := hb.isCompact_closure.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hφ
  have h := hΩ.eqOn_const_closure_of_isMaxOn hc hφ (hu.comp_CLM φ)
    (fun y hy ↦ hΩ.tendsto_fderiv_clm_comp hu φ hy (hν y hy)) ha hmax
  exact (h hx).trans (h (subset_closure hx₀)).symm

/-- **Two solutions of the interior Neumann problem differ by a constant.** On a bounded connected
`C²` domain, two functions harmonic in `Ω` and continuous on its closure whose derivatives in the
direction of the outer unit normal have the same limits `ψ` along the normal at every boundary point
differ by a constant. -/
theorem exists_eqOn_add_const_closure_of_harmonicOnNhd_of_tendsto_fderiv (hΩ : Ω.IsC2Domain)
    (hb : IsBounded Ω) (hc : IsPreconnected Ω) {f g ψ : WithLp 2 (ℝ × E) → F}
    (hfc : ContinuousOn f (closure Ω)) (hgc : ContinuousOn g (closure Ω))
    (hf : HarmonicOnNhd f Ω) (hg : HarmonicOnNhd g Ω)
    (hfν : ∀ x ∈ frontier Ω, Tendsto (fun t : ℝ ↦ fderiv ℝ f (x - t • Ω.outerUnitNormal x)
      (Ω.outerUnitNormal x)) (𝓝[>] 0) (𝓝 (ψ x)))
    (hgν : ∀ x ∈ frontier Ω, Tendsto (fun t : ℝ ↦ fderiv ℝ g (x - t • Ω.outerUnitNormal x)
      (Ω.outerUnitNormal x)) (𝓝[>] 0) (𝓝 (ψ x))) :
    ∃ c, EqOn f (fun x ↦ g x + c) (closure Ω) := by
  obtain ⟨c, h⟩ := hΩ.exists_eqOn_const_closure_of_harmonicOnNhd_of_tendsto_fderiv hb hc
    (hfc.sub hgc) (hf.sub hg) fun x hx ↦ hΩ.tendsto_fderiv_sub hf hg hx (hfν x hx) (hgν x hx)
  exact ⟨c, fun x hx ↦ eq_add_of_sub_eq' (h hx)⟩

/-- The Neumann condition of the exterior problem is that of the interior problem on the exterior
domain, whose outer unit normal is the opposite one. -/
private theorem tendsto_fderiv_compl_closure (hΩ : Ω.IsC2Domain) {u : WithLp 2 (ℝ × E) → F}
    {x : WithLp 2 (ℝ × E)} {b : F}
    (hν : Tendsto (fun t : ℝ ↦ fderiv ℝ u (x + t • Ω.outerUnitNormal x) (Ω.outerUnitNormal x))
      (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun t : ℝ ↦ fderiv ℝ u (x - t • (closure Ω)ᶜ.outerUnitNormal x)
      ((closure Ω)ᶜ.outerUnitNormal x)) (𝓝[>] 0) (𝓝 (-b)) := by
  simpa [hΩ] using hν.neg

/-- A real-valued solution of the homogeneous exterior Neumann problem which tends to `0` at
infinity is nowhere positive. -/
private theorem nonpos_of_mem_compl (hΩ : Ω.IsC2Domain) (hc : IsPreconnected (closure Ω)ᶜ)
    (hb : ¬IsBounded Ωᶜ) {u : WithLp 2 (ℝ × E) → ℝ} (hcont : ContinuousOn u Ωᶜ)
    (hu : HarmonicOnNhd u (closure Ω)ᶜ)
    (hν : ∀ x ∈ frontier (closure Ω)ᶜ, Tendsto (fun t : ℝ ↦
      fderiv ℝ u (x - t • (closure Ω)ᶜ.outerUnitNormal x) ((closure Ω)ᶜ.outerUnitNormal x))
      (𝓝[>] 0) (𝓝 0))
    (hlim : Tendsto u (cocompact _ ⊓ 𝓟 Ωᶜ) (𝓝 0)) {x : WithLp 2 (ℝ × E)} (hx : x ∈ Ωᶜ) :
    u x ≤ 0 := by
  by_contra! hpos
  have hcl : closure (closure Ω)ᶜ = Ωᶜ :=
    (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain.closure_compl_closure
  -- A positive value forces a maximum over `Ωᶜ`, so `u` is constant there.
  obtain ⟨a, ha, hmax⟩ := hcont.exists_isMaxOn' hΩ.isOpen.isClosed_compl hx
    (hlim.eventually_le_const hpos)
  have hconst := hΩ.compl_closure.eqOn_const_closure_of_isMaxOn hc (hcl.symm ▸ hcont) hu hν
    (hcl.symm ▸ ha) (hcl.symm ▸ hmax)
  rw [hcl] at hconst
  -- The constant is the limit `0` at infinity.
  have : (cocompact (WithLp 2 (ℝ × E)) ⊓ 𝓟 Ωᶜ).NeBot := by
    rwa [← cobounded_eq_cocompact, neBot_iff, ne_eq, inf_principal_eq_bot, ← isBounded_def]
  have h0 : u a = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (mem_inf_of_right fun y hy ↦ (hconst hy).symm)) hlim
  linarith [show u x ≤ u a from hmax hx]

/-- **Uniqueness for the exterior Neumann problem** (Kress, Theorem 6.13). Let `Ω` be a `C²` domain
with outer unit normal `ν` whose exterior is connected and unbounded. A function `u` harmonic
outside the closure of `Ω` and continuous on `Ωᶜ`, whose derivative in the direction `ν(x)` tends to
`0` along the normal at every boundary point `x`, and which tends to `0` at infinity, is zero on
`Ωᶜ`.

`Ω` itself may be unbounded or disconnected, for instance the union of finitely many disjoint balls.
For a bounded `Ω` with connected boundary see
`Set.IsC2Domain.eqOn_zero_compl_of_isPreconnected_frontier`. In the bounded component of the
exterior of an annulus, or if `Ω` is the exterior of a ball, a nonzero constant satisfies the other
conditions. -/
theorem eqOn_zero_compl_of_harmonicOnNhd_of_tendsto_fderiv (hΩ : Ω.IsC2Domain)
    (hc : IsPreconnected (closure Ω)ᶜ) (hb : ¬IsBounded Ωᶜ) {u : WithLp 2 (ℝ × E) → F}
    (hcont : ContinuousOn u Ωᶜ) (hu : HarmonicOnNhd u (closure Ω)ᶜ)
    (hν : ∀ x ∈ frontier Ω, Tendsto (fun t : ℝ ↦ fderiv ℝ u (x + t • Ω.outerUnitNormal x)
      (Ω.outerUnitNormal x)) (𝓝[>] 0) (𝓝 0))
    (hlim : Tendsto u (cocompact _ ⊓ 𝓟 Ωᶜ) (𝓝 0)) : EqOn u 0 Ωᶜ := by
  -- Every functional `φ` satisfies `φ (u x) ≤ 0`, and so does `-φ`.
  have key : ∀ φ : F →L[ℝ] ℝ, ∀ x ∈ Ωᶜ, φ (u x) ≤ 0 := fun φ x hx ↦
    hΩ.nonpos_of_mem_compl hc hb (φ.continuous.comp_continuousOn hcont) (hu.comp_CLM φ)
      (fun y hy ↦ by
        have hy' : y ∈ frontier Ω := by
          rw [frontier_compl] at hy
          exact frontier_closure_subset hy
        exact hΩ.compl_closure.tendsto_fderiv_clm_comp hu φ hy
          (by simpa using hΩ.tendsto_fderiv_compl_closure (hν y hy')))
      (by simpa using (φ.continuous.tendsto 0).comp hlim) hx
  refine fun x hx ↦ (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_
  rw [Pi.zero_apply, map_zero]
  exact (key φ x hx).antisymm (by simpa using key (-φ) x hx)

/-- **Two solutions of the exterior Neumann problem with the same limit at infinity are equal.** Let
`Ω` be a `C²` domain whose exterior is connected and unbounded. Two functions harmonic outside the
closure of `Ω` and continuous on `Ωᶜ`, whose derivatives in the direction of the outer unit normal
have the same limits `ψ` along the normal at every boundary point, and which have the same limit at
infinity, are equal on `Ωᶜ`. -/
theorem eqOn_compl_of_harmonicOnNhd_of_tendsto_fderiv (hΩ : Ω.IsC2Domain)
    (hc : IsPreconnected (closure Ω)ᶜ) (hb : ¬IsBounded Ωᶜ) {f g ψ : WithLp 2 (ℝ × E) → F} {c : F}
    (hfc : ContinuousOn f Ωᶜ) (hgc : ContinuousOn g Ωᶜ) (hf : HarmonicOnNhd f (closure Ω)ᶜ)
    (hg : HarmonicOnNhd g (closure Ω)ᶜ)
    (hfν : ∀ x ∈ frontier Ω, Tendsto (fun t : ℝ ↦ fderiv ℝ f (x + t • Ω.outerUnitNormal x)
      (Ω.outerUnitNormal x)) (𝓝[>] 0) (𝓝 (ψ x)))
    (hgν : ∀ x ∈ frontier Ω, Tendsto (fun t : ℝ ↦ fderiv ℝ g (x + t • Ω.outerUnitNormal x)
      (Ω.outerUnitNormal x)) (𝓝[>] 0) (𝓝 (ψ x)))
    (hfl : Tendsto f (cocompact _ ⊓ 𝓟 Ωᶜ) (𝓝 c)) (hgl : Tendsto g (cocompact _ ⊓ 𝓟 Ωᶜ) (𝓝 c)) :
    EqOn f g Ωᶜ := by
  have hfr : frontier (closure Ω)ᶜ = frontier Ω := by
    rw [frontier_compl,
      (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain.frontier_closure]
  have h := hΩ.eqOn_zero_compl_of_harmonicOnNhd_of_tendsto_fderiv hc hb (hfc.sub hgc) (hf.sub hg)
    (fun x hx ↦ by
      have := hΩ.compl_closure.tendsto_fderiv_sub hf hg (hfr ▸ hx)
        (hΩ.tendsto_fderiv_compl_closure (hfν x hx)) (hΩ.tendsto_fderiv_compl_closure (hgν x hx))
      simpa [hΩ] using this.neg)
    (by simpa [Pi.sub_def] using hfl.sub hgl)
  exact fun x hx ↦ sub_eq_zero.1 (h hx)

/-- **Uniqueness for the exterior Neumann problem outside a bounded domain with connected boundary**
(Kress, Theorem 6.13). Let `Ω` be a bounded `C²` domain with connected boundary and outer unit
normal `ν`. A function `u` harmonic outside the closure of `Ω` and continuous on `Ωᶜ`, whose
derivative in the direction `ν(x)` tends to `0` along the normal at every boundary point `x`, and
which tends to `0` at infinity, is zero on `Ωᶜ`. -/
theorem eqOn_zero_compl_of_isPreconnected_frontier (hΩ : Ω.IsC2Domain) (hb : IsBounded Ω)
    (hc : IsPreconnected (frontier Ω)) {u : WithLp 2 (ℝ × E) → F} (hcont : ContinuousOn u Ωᶜ)
    (hu : HarmonicOnNhd u (closure Ω)ᶜ)
    (hν : ∀ x ∈ frontier Ω, Tendsto (fun t : ℝ ↦ fderiv ℝ u (x + t • Ω.outerUnitNormal x)
      (Ω.outerUnitNormal x)) (𝓝[>] 0) (𝓝 0))
    (hlim : Tendsto u (cocompact _ ⊓ 𝓟 Ωᶜ) (𝓝 0)) : EqOn u 0 Ωᶜ :=
  hΩ.eqOn_zero_compl_of_harmonicOnNhd_of_tendsto_fderiv
    ((hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain.isPreconnected_compl_closure hc)
    (fun h ↦ NormedSpace.unbounded_univ ℝ (WithLp 2 (ℝ × E)) (union_compl_self Ω ▸ hb.union h))
    hcont hu hν hlim

end Set.IsC2Domain
