/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Projection.Lazard.Lifting
import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Root.Basic

/-!
# Lazard cells described by root data

Let `F` be a finite family of real polynomials in one distinguished variable over
`MvPolynomial (Fin n) ℝ`, let `B` be a squarefree basis of `F`, and let `S ⊆ ℝⁿ` be a preconnected
analytic submanifold on which every element of the Lazard projection of `F` with respect to `B` has
constant Lazard valuation. By Lazard's lifting theorem the family has a Lazard delineation over
`S`. This file draws the consequence for cells described by the roots of the Lazard evaluations of
the members, with no delineation in the statement: every member of `F` is sign-invariant on the
set of points over `S` at which every Lazard evaluation has given root data
(`TauCeti.lazard_cell`).

The root data of a univariate polynomial at a height `s` are whether `s` is one of its distinct
real roots and how many of them lie below `s`; see `TauCeti.rootDataSet`. They are those of the
Lazard evaluations, which are nonzero for every nonzero member, even over base points where its
ordinary fibre vanishes identically.

The hypothesis that `B` is a basis of `F` is needed. For `F = {T² - y}` and `B = ∅` the Lazard
projection is `{1}`, which is valuation-invariant on `ℝ`. But the points that are not roots and have
exactly one root below them include `(0, 1)`, where `T² - y` is positive, and `(1, 0)`, where it is
negative.

## References

* S. McCallum, A. Parusiński, L. Paunescu, *Validity proof of Lazard's method for CAD
  construction*, Journal of Symbolic Computation 92 (2019), 52–69, Theorem 5.1 and Section 5.3.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {n d : ℕ} [NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ)]
  {F B : Finset (MvPolynomial (Fin n) ℝ)[X]} {S : Set (Fin n → ℝ)}

/-- **Lazard cells.** Let `B` be a squarefree basis of a finite family `F` of real polynomials in
one distinguished variable, for instance an irreducible basis
(`Finset.IsIrreducibleBasis.isSquarefreeBasis`), and let `S ⊆ ℝⁿ` be a preconnected analytic
submanifold on which every element of the Lazard projection of `F` with respect to `B` is
valuation-invariant. Write `L f y` for the Lazard evaluation of `f` over `y`. For every point `x`,
in `S` or not, and every height `t`, every member of `F` is sign-invariant on the set of `(y, s)`
with `y ∈ S` at which every `L f` has the root data that `L f` has over `x` at `t`. -/
theorem lazard_cell (hB : F.IsSquarefreeBasis B) (hS : IsAnalyticSubmanifold d S)
    (hconn : IsPreconnected S)
    (hproj : ∀ q ∈ F.lazardProjection B, ∀ x ∈ S, ∀ y ∈ S,
      q.lazardValuation x = q.lazardValuation y)
    (x : Fin n → ℝ) (t : ℝ) :
    let L : (MvPolynomial (Fin n) ℝ)[X] → (Fin n → ℝ) → ℝ[X] := fun f y ↦
      (MvPolynomial.optionEquivRight ℝ (Fin n)
        ((MvPolynomial.optionEquivLeft ℝ (Fin n)).symm f)).lazardEval (Polynomial.C ∘ y)
    let E : Set ((Fin n → ℝ) × ℝ) := {z | z.1 ∈ S ∧ ∀ f ∈ F,
      (z.2 ∈ (L f z.1).roots.toFinset ↔ t ∈ (L f x).roots.toFinset) ∧
      #{r ∈ (L f z.1).roots.toFinset | r < z.2} = #{r ∈ (L f x).roots.toFinset | r < t}}
    ∀ f ∈ F, SignInvariant (fun z ↦ (f.map (MvPolynomial.eval z.1)).eval z.2) E := by
  intro L E f hf
  obtain ⟨D⟩ := nonempty_lazardDelineation_of_lazardProjection hB hS hconn hproj
  refine signInvariant_def.2 fun z hz w hw ↦ ?_
  have hsign := signInvariant_def.1 (D.signInvariant_rootDataSet hconn ⟨f, hf⟩ (⟨z.1, hz.1⟩, z.2))
    (⟨z.1, hz.1⟩, z.2) (mem_rootDataSet_self _) (⟨w.1, hw.1⟩, w.2) ?_
  · simpa only [← MvPolynomial.polynomial_eval_map_optionEquivLeft_rename_finSuccEquivLast,
      MvPolynomial.rename_rename, Equiv.self_comp_symm, MvPolynomial.rename_id_apply,
      AlgEquiv.apply_symm_apply] using hsign
  · -- both points have the root data prescribed by `x` and `t`
    refine mem_rootDataSet.2 fun ⟨g, hg⟩ ↦ ?_
    simp only [MvPolynomial.lazardFiber, MvPolynomial.rename_rename, Equiv.self_comp_symm,
      MvPolynomial.rename_id_apply]
    exact ⟨((hw.2 g hg).1).trans (hz.2 g hg).1.symm, (hw.2 g hg).2.trans (hz.2 g hg).2.symm⟩

end TauCeti
