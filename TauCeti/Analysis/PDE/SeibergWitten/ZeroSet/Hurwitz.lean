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

In a complex gauge, `α = e^(-γ) f` with `f` holomorphic on `V`
(`TauCeti.SeibergWitten.exists_contDiff_differentiable_exp_mul_of_covariantDBar_eq_zero`): a
continuous function without zeros times a holomorphic one. Hurwitz's theorem for continuous
approximants on a complex normed space (`TauCeti.hurwitz_of_continuousOn_of_eq_mul`), which
restricts to complex lines through a zero, then gives the alternative.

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
  obtain ⟨γ, hγ, -, hf⟩ := exists_contDiff_differentiable_exp_mul_of_covariantDBar_eq_zero hb hJ hα
    hdbar
  -- in the complex gauge, `α = e^(-γ) f` with `f = e^γ α` holomorphic
  exact TauCeti.hurwitz_of_continuousOn_of_eq_mul hUo hUc (u := fun x ↦ cexp (-γ x))
    (continuous_exp.comp hγ.continuous.neg).continuousOn (fun _ _ ↦ exp_ne_zero _)
    hf.differentiableOn (fun _ _ ↦ by simp [← mul_assoc, ← Complex.exp_add]) hconv hF

end TauCeti.SeibergWitten
