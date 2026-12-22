/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Cycle.HungerbuhlerWasem
import TauCeti.Analysis.Contour.Residue.LogDeriv

/-!
# The argument principle for a contour cycle running through the zeros

For `f` whose zeros and poles in an open `U` all lie in a finite `S`, and a contour cycle `C` in
`U`, **null-homologous** there, the Cauchy principal value of the logarithmic integral along `C` is

`p.v. ∮_C f'/f = 2πi · ∑_{z ∈ S} n_z(C) · ord_z f`,

each zero or pole weighted by the generalized, possibly non-integer, winding number of `C` about
it, so that the curves of `C` may run through the zeros and poles of `f`. Each curve of `C` is a
closed piecewise-`C¹` curve `γ`, parametrized with `γ.a ≤ γ.b` and based off `S`, which may stop
(`deriv γ t = 0`) at finitely many `t`, also on `S`, provided its unit tangent `‖γ'‖⁻¹ • γ'` has a
limit there from each side inside `[γ.a, γ.b]`; in particular each may be a piecewise-`C¹`
immersion.

This is the cycle form of the single-curve statement
`TauCeti.Contour.hasCauchyPV_logDeriv_nullHomologous_of_isPiecewiseC1On`. Like the residue
theorems for cycles, it is not that statement applied generator by generator: null-homology is
asked of `C` only, and its curves may each wind around the holes of `U`. It is the
Hungerbühler–Wasem theorem for such cycles in its simple-pole regime
(`TauCeti.Contour.Cycle.hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On_of_simple_poles`) for
`logDeriv f`, which has at worst simple poles, and whose residues, weighted by the winding
numbers of `C`, sum to the order count (`TauCeti.Contour.sum_mul_residue_logDeriv`).

## Main results

* `TauCeti.Contour.Cycle.hasCauchyPV_logDeriv_nullHomologous_of_isPiecewiseC1On` — the
  principal-value argument principle for a null-homologous cycle of curves that stop.

## Provenance

No formal source is vendored: the statement is assembled here from this repository's
Hungerbühler–Wasem theorem for cycles and the residues of logarithmic derivatives, which are
themselves migrated from the AINTLIB `LeanModularForms` development.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 (2018), Thm 3.3 — there stated for a cycle.
-/

public section

open Filter Set Topology

namespace TauCeti.Contour.Cycle

/-- **The argument principle for a contour cycle running through the zeros.** Let `f` be analytic
and non-vanishing on an open `U` off a finite `S`, and meromorphic of order `ord` at each point of
`S` lying in `U`. Let `C` be a contour cycle in `U`, **null-homologous** in `U`, each of whose
curves `γ` is closed, based off `S` and piecewise `C¹` on `[γ.a, γ.b]`, `γ.a ≤ γ.b`, with
`deriv γ t = 0` for only finitely many `t ∈ [γ.a, γ.b]`, among them every point where `γ` is not
differentiable, at each of which the unit tangent `‖γ'‖⁻¹ • γ'` has a limit from the right if
`t < γ.b`, and from the left if `γ.a < t`. Then

`p.v. ∮_C f'/f = 2πi · ∑_{z ∈ S} n_z(C) · ord z`.

The curves may pass through the zeros and poles of `f`, and stop there. Nothing is asked of `f` at
a point of `S` outside `U`, whose winding number vanishes by null-homology. Its one-generator case
is `TauCeti.Contour.hasCauchyPV_logDeriv_nullHomologous_of_isPiecewiseC1On`. -/
theorem hasCauchyPV_logDeriv_nullHomologous_of_isPiecewiseC1On {f : ℂ → ℂ} {S : Finset ℂ}
    {U : Set ℂ} {ord : ℂ → ℤ} {C : Cycle} (hU : IsOpen U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ)) (hCU : IsIn C U)
    (hab : ∀ γ ∈ FreeAddCommGroup.support C, γ.a ≤ γ.b)
    (hγ : ∀ γ ∈ FreeAddCommGroup.support C, IsPiecewiseC1On (⇑γ) γ.a γ.b)
    (hZ : ∀ γ ∈ FreeAddCommGroup.support C, {t ∈ Icc γ.a γ.b | deriv (⇑γ) t = 0}.Finite)
    (hright : ∀ γ ∈ FreeAddCommGroup.support C, ∀ t ∈ Ico γ.a γ.b, deriv (⇑γ) t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv (⇑γ) t‖⁻¹ • deriv (⇑γ) t) (𝓝[>] t) (𝓝 v))
    (hleft : ∀ γ ∈ FreeAddCommGroup.support C, ∀ t ∈ Ioc γ.a γ.b, deriv (⇑γ) t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv (⇑γ) t‖⁻¹ • deriv (⇑γ) t) (𝓝[<] t) (𝓝 v))
    (hbase : ∀ γ ∈ FreeAddCommGroup.support C, γ γ.a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous C U) :
    HasCauchyPV C (logDeriv f)
      (2 * (Real.pi : ℂ) * Complex.I * ∑ z ∈ S, windingNumber z C * (ord z : ℂ)) := by
  rw [← sum_mul_residue_logDeriv hmero hord fun s _ ↦ isNullHomologous_iff.mp hnull s]
  exact hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On_of_simple_poles hU S
    (fun z hz ↦ ((hoff z hz.1 hz.2).1.logDeriv
      (hoff z hz.1 hz.2).2).differentiableAt.differentiableWithinAt)
    (fun s hs hsC ↦ (hmero s hs (isIn_iff.mp hCU hsC)).logDeriv) hCU hab hγ hZ hright hleft hbase
    hnull fun s hs hsC ↦ neg_one_le_meromorphicOrderAt_logDeriv (hmero s hs (isIn_iff.mp hCU hsC))

end TauCeti.Contour.Cycle

end
