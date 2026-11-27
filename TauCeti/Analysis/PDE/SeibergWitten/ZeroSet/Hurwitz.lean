/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.HolomorphicGauge
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Hurwitz's theorem for the sections of flat abelian Higgs pairs

Let `V` be a finite-dimensional complex normed space, such as `ℂ_base × ℂ_normal`, and let
`(a, α)` be a flat abelian Higgs pair on the trivial line over `V`, with `a = i b` for a smooth
real one-form `b` whose curvature is invariant under the complex structure and `∂bar_a α = 0`.
The limits of Taubes's rescaled large-parameter Seiberg–Witten solutions near a pseudoholomorphic
curve are such pairs. This file proves the Hurwitz alternative for their sections: if `α` is the
locally uniform limit, on a connected open set `U`, of continuous functions without zeros on `U`,
then `α` is nowhere zero on `U` or vanishes identically there
(`TauCeti.SeibergWitten.forall_ne_zero_or_forall_eq_zero_of_tendstoLocallyUniformlyOn`).

The approximants are only assumed continuous: they are the sections of the rescaled solutions,
which solve the large-parameter equations of a curved metric rather than the flat ones. This is the
step of Taubes's zero localization that excludes a zero of a rescaled limit at a point that stays a
fixed rescaled distance away from the zeros of the solutions: unless the limit section vanishes on
the whole ball, it has no zero there.

The proof reduces to one complex variable. In a complex gauge `α = e^(-γ) f` with `f` holomorphic
on `V` (`TauCeti.SeibergWitten.exists_contDiff_differentiable_exp_mul_of_covariantDBar_eq_zero`).
On each complex line `λ ↦ x₀ + λ (y - x₀)` through a zero `x₀` of `α` and a point `y` of a ball
about `x₀` in `U`, the restriction of `α` is a continuous function without zeros times a
holomorphic one, and the restrictions of the approximants converge to it locally uniformly. By
Hurwitz's theorem for continuous approximants (`TauCeti.hurwitz_of_continuousOn_of_eq_mul`) it
vanishes on the whole line segment, in particular at `y`. So the zeros of `α` in `U` form an open
set; they also form a relatively closed one, and `U` is connected.

## Main results

* `TauCeti.SeibergWitten.forall_ne_zero_or_forall_eq_zero_of_tendstoLocallyUniformlyOn`: a
  section with `∂bar_a α = 0` that is a locally uniform limit of continuous functions without zeros
  on a connected open set is nowhere zero or identically zero there.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (rescaled limits and Proposition 4.4).
-/

public section

open ContinuousAlternatingMap Complex Filter Metric Set
open scoped ContDiff Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {ι : Type*} {l : Filter ι}

/-- **Hurwitz's theorem for a flat abelian Higgs pair.** Let `b` be a smooth connection form on a
finite-dimensional complex space whose curvature is invariant under the complex structure,
`db(i v, i w) = db(v, w)`, and let `α` be a real-differentiable section with `∂bar_a α = 0` for
`a = i b`. If `α` is the locally uniform limit, on a connected open set `U`, of functions `F i`
that, for infinitely many `i` (frequently along `l`), are continuous and without zeros on `U`,
then `α` is nowhere zero on `U` or identically zero on `U`. -/
theorem forall_ne_zero_or_forall_eq_zero_of_tendstoLocallyUniformlyOn
    {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} (hb : ContDiff ℝ ∞ b)
    (hJ : ∀ x v w, extDeriv b x ![I • v, I • w] = extDeriv b x ![v, w])
    {α : V → ℂ} (hα : Differentiable ℝ α)
    (hdbar : ∀ x, covariantDBar (AlmostComplexStructure.ofComplexModule V) b α x = 0)
    {U : Set V} (hUo : IsOpen U) (hUc : IsPreconnected U) {F : ι → V → ℂ}
    (hconv : TendstoLocallyUniformlyOn F α l U)
    (hF : ∃ᶠ i in l, ContinuousOn (F i) U ∧ ∀ x ∈ U, F i x ≠ 0) :
    (∀ x ∈ U, α x ≠ 0) ∨ ∀ x ∈ U, α x = 0 := by
  obtain ⟨g, hg, -, hf⟩ := exists_contDiff_differentiable_exp_mul_of_covariantDBar_eq_zero hb hJ hα
    hdbar
  -- a zero of `α` in `U` has a ball of zeros about it
  have hopen : ∀ x₀ ∈ U, α x₀ = 0 → ∃ δ > 0, ∀ y ∈ ball x₀ δ, α y = 0 := by
    intro x₀ hx₀ hαx₀
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hUo x₀ hx₀
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rcases eq_or_ne y x₀ with rfl | hyx
    · exact hαx₀
    set v := y - x₀
    have hv : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    -- the complex line through `x₀` in the direction of `y`, over the disc of parameters that
    -- keep it in the ball
    set L : ℂ → V := fun t ↦ x₀ + t • v
    have hLc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have hmaps : MapsTo L (ball 0 (δ / ‖v‖)) U := fun t ht ↦ hδU <| by
      rw [mem_ball_zero_iff, lt_div_iff₀ hv] at ht
      simpa [L, dist_eq_norm, norm_smul] using ht
    have h1 : (1 : ℂ) ∈ ball 0 (δ / ‖v‖) := by
      rw [mem_ball_zero_iff, norm_one, one_lt_div hv]
      simpa [v, dist_eq_norm] using hy
    have hline := TauCeti.hurwitz_of_continuousOn_of_eq_mul isOpen_ball
      (convex_ball (0 : ℂ) _).isPreconnected (g := α ∘ L) (u := fun t ↦ cexp (-g (L t)))
      (h := fun t ↦ cexp (g (L t)) * α (L t)) (F := fun i ↦ F i ∘ L)
      ((continuous_exp.comp ((hg.continuous.comp hLc).neg)).continuousOn)
      (fun _ _ ↦ exp_ne_zero _)
      ((hf.comp ((differentiable_const _).add (differentiable_id.smul_const v))).differentiableOn)
      (fun t _ ↦ by simp [← mul_assoc, ← Complex.exp_add])
      (hconv.comp L hmaps hLc.continuousOn)
      (hF.mono fun i ⟨hc, h₀⟩ ↦ ⟨hc.comp hLc.continuousOn hmaps, fun t ht ↦ h₀ _ (hmaps ht)⟩)
    rcases hline with hne | hzero
    · exact absurd (by simpa [L] using hαx₀) (hne 0 (mem_ball_self (div_pos hδ hv)))
    · simpa [L, v] using hzero 1 h1
  -- the zeros of `α` and its nonzeros split `U` into two disjoint open sets
  have hcover : U ⊆ interior {x | α x = 0} ∪ {x | α x ≠ 0} := fun x hx ↦ by
    by_cases hαx : α x = 0
    · obtain ⟨δ, hδ, hball⟩ := hopen x hx hαx
      exact Or.inl (mem_interior_iff_mem_nhds.2 (mem_of_superset (ball_mem_nhds x hδ) hball))
    · exact Or.inr hαx
  rcases hUc.subset_or_subset isOpen_interior (isOpen_ne_fun hα.continuous continuous_const)
    (disjoint_left.2 fun x hx hx' ↦ hx' (interior_subset hx)) hcover with h | h
  · exact Or.inr fun x hx ↦ interior_subset (h hx)
  · exact Or.inl fun x hx ↦ h hx

end TauCeti.SeibergWitten
