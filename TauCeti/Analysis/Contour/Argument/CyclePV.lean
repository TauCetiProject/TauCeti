/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.HungerbuhlerWasem
public import TauCeti.Analysis.Contour.Residue.LogDeriv

/-!
# The argument principle for a cycle running through the zeros

The argument principle in the form that tolerates zeros and poles **on** the contour. For `f`
whose zeros and poles in an open `U` all lie in a finite `S`, and a closed curve `γ` in `U`,
null-homologous there and based off `S`, the Cauchy principal value of the logarithmic integral is

`p.v. ∮_γ f'/f = 2πi · Σ_{z ∈ S} n_z(γ) · ord_z f`,

with the generalized (non-integer) winding numbers as weights. The curve is a piecewise-`C¹`
*immersion*, in either orientation, or, on `[a, b]` with `a ≤ b`, a piecewise-`C¹` curve that
*stops*: its derivative vanishes at only finitely many `t`, among them every point where it is not
differentiable, and at each of these its unit tangent `‖γ'‖⁻¹ • γ'` has a limit from the right
unless `t = b`, and from the left unless `t = a`. Where
`TauCeti.Contour.argumentPrinciple_nullHomologous` requires `γ` to avoid `S` and produces an
ordinary integral, here `γ` may run through the points of `S` — a zero on the contour is a pole
of `f'/f` on the contour, so the integral exists only as a principal value, and the point
contributes its order weighted by a winding number that need not be an integer. In the standard
configuration — a positively oriented curve with a single smooth branch through the point — that
weight is `1/2`; in general the generalized winding number at such a point is the average of the
two ordinary winding numbers on either side of the branch, so any `k ± 1/2` occurs.

The proof is the Hungerbühler–Wasem residue theorem in its simple-pole regime
(`TauCeti.Contour.hungerbuhlerWasem_residueTheorem_of_simple_poles`, and
`TauCeti.Contour.hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On_of_simple_poles` for a curve
that stops) applied to `logDeriv f`, whose residues, weighted by the winding numbers, sum to the
order count (`TauCeti.Contour.sum_mul_residue_logDeriv`). What that regime asks for is that
`logDeriv f` have at worst a simple pole at each point of `S` on the curve, which
`TauCeti.Contour.neg_one_le_meromorphicOrderAt_logDeriv` gives at every point of `S`: HW's
conditions (A′) and (B) are then automatic, so no regularity hypothesis beyond that of the curve
survives into the statement. That bound is not an extra assumption on `f` but a fact about
logarithmic derivatives — `f'/f` has a simple pole at a zero or pole of `f` whatever the order
there — which is why the hypotheses below are those of the classical statement with the avoidance
dropped.

A curve that stops, also at a point of `S`, is covered through its arclength parametrization, a
piecewise-`C¹` immersion with the same trace
(`TauCeti.IsPiecewiseC1On.isPwC1ImmersionOn_naturalParameterization`), along which conditions (A′)
and (B) hold at simple poles too.

## Main results

* `TauCeti.Contour.hasCauchyPV_logDeriv_nullHomologous` — the principal-value argument principle
  for a closed immersion through the zeros.
* `TauCeti.Contour.hasCauchyPV_logDeriv_nullHomologous_of_isPiecewiseC1On` — the same for a
  closed piecewise-`C¹` curve that stops finitely often, with limiting directions.

## Provenance

Adapted from the AINTLIB [`LeanModularForms`](https://github.com/CBirkbeck/AINTLIB) valence-formula
development, whose `ForMathlib/GeneralizedResidueTheory/Residue.lean` and
`.../Residue/GeneralizedTheoremBase.lean` apply the generalized residue theorem to `logDeriv f`;
here stated against Mathlib's `meromorphicOrderAt` and curves given as raw functions
`γ : ℝ → ℂ`.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997.
-/

public section

open Filter Set Topology

namespace TauCeti.Contour

/-- **The argument principle for a cycle running through the zeros.** For `f` analytic and
non-vanishing on `U` off a finite `S`, meromorphic of order `ord` at each point of `S` lying in
`U`, and a closed piecewise-`C¹` immersion `γ` in `U`, null-homologous there and based off `S`,

`p.v. ∮_γ f'/f = 2πi · Σ_{z ∈ S} n_z(γ) · ord z`.

Unlike `TauCeti.Contour.argumentPrinciple_nullHomologous`, the curve is free to pass through the
points of `S`: where the order is nonzero `f'/f` then has a pole on the contour, the integral
exists only as a principal value, and the generalized winding number supplies the weight, which
need not be an integer — `1/2` in the standard configuration of a positively oriented curve with
a single smooth branch through the point. Of the curve, only the endpoint `γ a` is required to
avoid `S`; that restriction is inherited from the Hungerbühler–Wasem theorem, not from the
principal value, which excises symmetrically about each singularity.

Nothing is asked of `f` at a point of `S` outside `U`: null-homology forces the winding number
there to vanish, so such a term drops out whatever `ord` says. `S` may equally list regular
non-vanishing points of `f`, whose order is `0`. For a curve that stops, see
`TauCeti.Contour.hasCauchyPV_logDeriv_nullHomologous_of_isPiecewiseC1On`. -/
theorem hasCauchyPV_logDeriv_nullHomologous {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} {ord : ℂ → ℤ}
    (hU : IsOpen U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    {γ : ℝ → ℂ} {a b : ℝ} (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous γ a b U) :
    HasCauchyPV γ a b (logDeriv f)
      (2 * (Real.pi : ℂ) * Complex.I * ∑ z ∈ S, windingNumber γ a b z * (ord z : ℂ)) := by
  rw [← sum_mul_residue_logDeriv hmero hord fun s _ ↦ isNullHomologous_iff.mp hnull s]
  exact hungerbuhlerWasem_residueTheorem_of_simple_poles hU S γ a b hγ_imm hclosed hγa hγU
    (fun z hz ↦ ((hoff z hz.1 hz.2).1.logDeriv
      (hoff z hz.1 hz.2).2).differentiableAt.differentiableWithinAt)
    (fun s hs ⟨t, ht, hts⟩ ↦ (hmero s hs (hts ▸ hγU t ht)).logDeriv) hnull
    fun s hs ⟨t, ht, hts⟩ ↦ neg_one_le_meromorphicOrderAt_logDeriv (hmero s hs (hts ▸ hγU t ht))

/-- **The argument principle for a curve that stops, running through the zeros.** For `f` analytic
and non-vanishing on `U` off a finite `S`, meromorphic of order `ord` at each point of `S` lying
in `U`, and a closed piecewise-`C¹` curve `γ` on `[a, b]`, `a ≤ b`, in `U`, null-homologous there
and based off `S`, with `deriv γ t = 0` for only finitely many `t ∈ [a, b]`, among them every
point where `γ` is not differentiable, at each of which the unit tangent `‖γ'‖⁻¹ • γ'` has a limit
from the right if `t < b`, and from the left if `a < t`,

`p.v. ∮_γ f'/f = 2πi · Σ_{z ∈ S} n_z(γ) · ord z`.

The curve may stop also at the points of `S`. The immersion form, in either orientation, is
`TauCeti.Contour.hasCauchyPV_logDeriv_nullHomologous`. -/
theorem hasCauchyPV_logDeriv_nullHomologous_of_isPiecewiseC1On {f : ℂ → ℂ} {S : Finset ℂ}
    {U : Set ℂ} {ord : ℂ → ℤ} (hU : IsOpen U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : IsPiecewiseC1On γ a b)
    (hZ : {t ∈ Icc a b | deriv γ t = 0}.Finite)
    (hright : ∀ t ∈ Ico a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] t) (𝓝 v))
    (hleft : ∀ t ∈ Ioc a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] t) (𝓝 v))
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous γ a b U) :
    HasCauchyPV γ a b (logDeriv f)
      (2 * (Real.pi : ℂ) * Complex.I * ∑ z ∈ S, windingNumber γ a b z * (ord z : ℂ)) := by
  rw [← sum_mul_residue_logDeriv hmero hord fun s _ ↦ isNullHomologous_iff.mp hnull s]
  exact hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On_of_simple_poles hU S γ hab hγ hZ
    hright hleft hclosed hγa hγU
    (fun z hz ↦ ((hoff z hz.1 hz.2).1.logDeriv
      (hoff z hz.1 hz.2).2).differentiableAt.differentiableWithinAt)
    (fun s hs ⟨t, ht, hts⟩ ↦ (hmero s hs (hts ▸ hγU t ht)).logDeriv) hnull
    fun s hs ⟨t, ht, hts⟩ ↦ neg_one_le_meromorphicOrderAt_logDeriv (hmero s hs (hts ▸ hγU t ht))

end TauCeti.Contour

end
