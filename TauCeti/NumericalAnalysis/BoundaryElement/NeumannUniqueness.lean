/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.NormalEstimate

/-!
# Uniqueness for the interior and exterior Neumann problems

Let `Ω ⊆ ℝ × E` be a `C²` domain with outer unit normal `ν`, `E` finite-dimensional. For a
function `u` harmonic off the boundary, the normal derivative at a boundary point `x` is taken as
the limit of `⟪ν(x), ∇u(x ∓ t ν(x))⟫ = fderiv ℝ u (x ∓ t • ν x) (ν x)` as `t → 0⁺` along the
normal, from inside (`-`) or from outside (`+`); `u` need not be differentiable at `x`. A uniform
limit is not needed: the limit is asked for at each boundary point separately.

* **Interior Neumann problem.** If `Ω` is bounded and connected, `u` is harmonic in `Ω`,
  continuous on `closure Ω`, and its inner normal derivative vanishes at every boundary point, then
  `u` is constant on `closure Ω`
  (`Set.IsC2Domain.exists_eqOn_const_of_harmonicOnNhd_of_tendsto_fderiv`).
* **Exterior Neumann problem.** If the exterior `(closure Ω)ᶜ` is connected and unbounded, for
  instance if `Ω` is bounded and its complement is connected, `u` is harmonic in `(closure Ω)ᶜ`,
  continuous on `Ωᶜ`, its outer normal derivative vanishes at every boundary point and `u → 0` at
  infinity in `Ωᶜ`, then `u = 0` on `Ωᶜ`
  (`Set.IsC2Domain.eqOn_zero_compl_of_harmonicOnNhd_of_tendsto_fderiv`).

Connectedness cannot be dropped: a function equal to different constants on two components of the
interior, or equal to `1` on a bounded component of the exterior and `0` on the rest, is a
counterexample. So cannot boundedness in the interior problem (on a half-space the coordinate
functions along the boundary are counterexamples), nor unboundedness of the exterior (if the
exterior is a ball, the condition at infinity is void and constants are counterexamples).

The proof follows Hopf rather than Green's theorem. A maximum of `u` over the closure that is
attained inside is spread over the connected domain by the strong maximum principle
(`TauCeti.eqOn_const_of_laplacian_nonneg_of_isMaxOn`); in the exterior problem the condition at
infinity makes that constant `0`. A maximum attained only at a boundary point `x` is excluded by
Hopf's boundary-point lemma: a `C²` domain has a ball inside `Ω` and a ball outside `closure Ω`
touching the boundary at `x` (`Set.IsC2Domain.exists_ball_subset`), and on such a ball the limit of
the derivatives along the normal is positive
(`TauCeti.pos_of_tendsto_fderiv_of_laplacian_nonneg_of_lt_ball`), contradicting the
Neumann condition. Applying this to `u` and `-u` gives the exterior result.

## Main results

* `Set.IsC2Domain.exists_eqOn_const_of_harmonicOnNhd_of_tendsto_fderiv`: uniqueness, up to
  constants, for the interior Neumann problem.
* `Set.IsC2Domain.eqOn_zero_compl_of_harmonicOnNhd_of_tendsto_fderiv`: uniqueness for the
  exterior Neumann problem.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Applied Mathematical Sciences **82**, Springer,
  2014, Theorem 6.13, p. 86 (by Green's theorem, with uniform convergence along the normal).
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 3.4 (Hopf's boundary-point lemma).
-/

public section

open Filter Metric Set TauCeti InnerProductSpace Laplacian
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set (WithLp 2 (ℝ × E))} {u : WithLp 2 (ℝ × E) → ℝ}

namespace Set.IsC2Domain

/-- A function harmonic on `U`, continuous at `x₀` relative to `U` and strictly below `u x₀` in
`U` cannot have vanishing inward derivative along `e` at `x₀` if the ball of radius `R` about
`x₀ - R • e` lies in `U`. -/
private theorem not_tendsto_fderiv_of_ball_subset {U : Set (WithLp 2 (ℝ × E))}
    {x₀ e : WithLp 2 (ℝ × E)} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (hball : ball (x₀ - R • e) R ⊆ U) (hu : HarmonicOnNhd u U) (hcont : ContinuousWithinAt u U x₀)
    (hlt : ∀ x ∈ U, u x < u x₀) :
    ¬Tendsto (fun t : ℝ ↦ fderiv ℝ u (x₀ - t • e) e) (𝓝[>] 0) (𝓝 0) := by
  intro hd
  have hx₀ : x₀ - R • e + R • e = x₀ := sub_add_cancel _ _
  refine lt_irrefl (0 : ℝ) (pos_of_tendsto_fderiv_of_laplacian_nonneg_of_lt_ball hR he
    (by simpa only [hx₀] using hcont.mono hball) (fun x hx ↦ (hu x (hball hx)).1)
    (fun x hx ↦ ((hu x (hball hx)).2.self_of_nhds).ge) (fun x hx ↦ ?_) ?_)
  · rw [hx₀]
    exact hlt x (hball hx)
  · simpa only [hx₀] using hd

/-- **Uniqueness for the interior Neumann problem.** Let `Ω ⊆ ℝ × E` be a bounded connected `C²`
domain with outer unit normal `ν`, `E` finite-dimensional. Let `u` be harmonic in `Ω` and
continuous on `closure Ω`, with vanishing normal derivative in the sense that
`fderiv ℝ u (x - t • ν x) (ν x) → 0` as `t → 0⁺` at every boundary point `x`. Then `u` is constant
on `closure Ω`. -/
theorem exists_eqOn_const_of_harmonicOnNhd_of_tendsto_fderiv (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hc : IsPreconnected Ω) (hu : HarmonicOnNhd u Ω)
    (hcont : ContinuousOn u (closure Ω))
    (hN : ∀ x ∈ frontier Ω, Tendsto (fun t : ℝ ↦ fderiv ℝ u (x - t • Ω.outerUnitNormal x)
      (Ω.outerUnitNormal x)) (𝓝[>] 0) (𝓝 0)) :
    ∃ c, EqOn u (fun _ ↦ c) (closure Ω) := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨a, ha, hmax⟩ := hb.isCompact_closure.exists_isMaxOn hne.closure hcont
  refine ⟨u a, ?_⟩
  by_cases hint : ∃ b ∈ Ω, u b = u a
  · -- The maximum is attained inside: the strong maximum principle.
    obtain ⟨b, hbΩ, hba⟩ := hint
    have h := eqOn_const_of_laplacian_nonneg_of_isMaxOn hΩ.isOpen hbΩ hc (fun x hx ↦ (hu x hx).1)
      (fun x hx ↦ ((hu x hx).2.self_of_nhds).ge)
      (isMaxOn_iff.2 fun x hx ↦ hba ▸ hmax (subset_closure hx))
    rw [hba] at h
    exact h.of_subset_closure hcont continuousOn_const subset_closure subset_rfl
  · -- The maximum is attained only on the boundary: Hopf's lemma on an interior ball.
    push Not at hint
    have haf : a ∈ frontier Ω := by
      rw [hΩ.isOpen.frontier_eq]
      exact ⟨ha, fun h ↦ hint a h rfl⟩
    obtain ⟨R, hR, hin, -⟩ := hΩ.exists_ball_subset haf
    exact (not_tendsto_fderiv_of_ball_subset hR (hΩ.norm_outerUnitNormal haf) hin hu
      ((hcont a ha).mono subset_closure)
      (fun x hx ↦ (hmax (subset_closure hx)).lt_of_ne (hint x hx)) (hN a haf)).elim

/-- The one-sided step of the exterior Neumann problem: under its hypotheses `u ≤ 0` on `Ωᶜ`. -/
private theorem le_zero_of_harmonicOnNhd_of_tendsto_fderiv (hΩ : Ω.IsC2Domain)
    (hb : ¬Bornology.IsBounded (closure Ω)ᶜ) (hc : IsPreconnected (closure Ω)ᶜ)
    (hu : HarmonicOnNhd u (closure Ω)ᶜ) (hcont : ContinuousOn u Ωᶜ)
    (hN : ∀ x ∈ frontier Ω, Tendsto (fun t : ℝ ↦ fderiv ℝ u (x + t • Ω.outerUnitNormal x)
      (Ω.outerUnitNormal x)) (𝓝[>] 0) (𝓝 0))
    (hlim : Tendsto u (cocompact _ ⊓ 𝓟 Ωᶜ) (𝓝 0)) {z : WithLp 2 (ℝ × E)} (hz : z ∈ Ωᶜ) :
    u z ≤ 0 := by
  by_contra! hpos
  have hcl : IsClosed Ωᶜ := hΩ.isOpen.isClosed_compl
  -- `u` tends to `0 < u z` at infinity, so it attains its maximum over `Ωᶜ`.
  obtain ⟨a, ha, hmax⟩ := hcont.exists_isMaxOn' hcl hz
    ((hlim.eventually (gt_mem_nhds hpos)).mono fun _ h ↦ h.le)
  have hDΩ : (closure Ω)ᶜ ⊆ Ωᶜ := compl_subset_compl.2 subset_closure
  by_cases hint : ∃ b ∈ (closure Ω)ᶜ, u b = u a
  · -- The maximum is attained in the exterior, where `u` is then constant by the strong maximum
    -- principle; the exterior is unbounded, so the constant is the limit `0` at infinity.
    obtain ⟨b, hbD, hba⟩ := hint
    have h := eqOn_const_of_laplacian_nonneg_of_isMaxOn isClosed_closure.isOpen_compl hbD hc
      (fun x hx ↦ (hu x hx).1) (fun x hx ↦ ((hu x hx).2.self_of_nhds).ge)
      (isMaxOn_iff.2 fun x hx ↦ hba ▸ hmax (hDΩ hx))
    have hne : (cocompact _ ⊓ 𝓟 (closure Ω)ᶜ).NeBot := by
      refine neBot_iff.2 fun h ↦ hb ?_
      obtain ⟨K, hK, hsub⟩ := mem_cocompact'.1 (inf_principal_eq_bot.1 h)
      exact hK.isBounded.subset (by simpa only [compl_compl] using hsub)
    have hconst : Tendsto u (cocompact _ ⊓ 𝓟 (closure Ω)ᶜ) (𝓝 (u b)) :=
      tendsto_const_nhds.congr' (eventuallyEq_of_mem (mem_inf_of_right (mem_principal_self _))
        fun x hx ↦ (h hx).symm)
    have h0 := tendsto_nhds_unique hconst (hlim.mono_left (inf_le_inf_left _
      (principal_mono.2 hDΩ)))
    linarith [isMaxOn_iff.1 hmax z hz]
  · -- The maximum is attained only on the boundary: Hopf's lemma on an exterior ball.
    push Not at hint
    have haf : a ∈ frontier Ω := by
      rw [hΩ.isOpen.frontier_eq]
      exact ⟨not_not.1 fun h ↦ hint a h rfl, ha⟩
    obtain ⟨R, hR, -, hout⟩ := hΩ.exists_ball_subset haf
    refine not_tendsto_fderiv_of_ball_subset (e := -Ω.outerUnitNormal a) hR
      (by rw [norm_neg, hΩ.norm_outerUnitNormal haf]) (by rwa [smul_neg, sub_neg_eq_add])
      hu ((hcont a ha).mono hDΩ) (fun x hx ↦ (hmax (hDΩ hx)).lt_of_ne (hint x hx)) ?_
    simpa only [smul_neg, sub_neg_eq_add, map_neg, neg_zero] using (hN a haf).neg

/-- **Uniqueness for the exterior Neumann problem.** Let `Ω ⊆ ℝ × E` be a `C²` domain with outer
unit normal `ν`, `E` finite-dimensional, whose exterior `(closure Ω)ᶜ` is connected and unbounded;
for instance a bounded `C²` domain with connected exterior. Let `u` be harmonic in `(closure Ω)ᶜ`
and continuous on `Ωᶜ`, with vanishing normal derivative in the sense that
`fderiv ℝ u (x + t • ν x) (ν x) → 0` as `t → 0⁺` at every boundary point `x`, and let `u → 0` at
infinity in `Ωᶜ`. Then `u = 0` on `Ωᶜ`. -/
theorem eqOn_zero_compl_of_harmonicOnNhd_of_tendsto_fderiv (hΩ : Ω.IsC2Domain)
    (hb : ¬Bornology.IsBounded (closure Ω)ᶜ) (hc : IsPreconnected (closure Ω)ᶜ)
    (hu : HarmonicOnNhd u (closure Ω)ᶜ) (hcont : ContinuousOn u Ωᶜ)
    (hN : ∀ x ∈ frontier Ω, Tendsto (fun t : ℝ ↦ fderiv ℝ u (x + t • Ω.outerUnitNormal x)
      (Ω.outerUnitNormal x)) (𝓝[>] 0) (𝓝 0))
    (hlim : Tendsto u (cocompact _ ⊓ 𝓟 Ωᶜ) (𝓝 0)) :
    EqOn u 0 Ωᶜ := by
  intro z hz
  refine le_antisymm (le_zero_of_harmonicOnNhd_of_tendsto_fderiv hΩ hb hc hu hcont hN hlim hz) ?_
  have h := le_zero_of_harmonicOnNhd_of_tendsto_fderiv (u := -u) hΩ hb hc hu.neg hcont.neg
    (fun x hx ↦ by simpa only [fderiv_neg, neg_apply, neg_zero] using (hN x hx).neg)
    (by simpa only [Pi.neg_def, neg_zero] using hlim.neg) hz
  simpa only [Pi.neg_apply, neg_nonpos, Pi.zero_apply] using h

end Set.IsC2Domain
