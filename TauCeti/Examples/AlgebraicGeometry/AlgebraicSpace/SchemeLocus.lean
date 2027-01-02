/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.SchemeLocus
public import TauCeti.Examples.AlgebraicGeometry.AlgebraicSpace.Separated
import TauCeti.Examples.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Space

/-!
# Examples for the largest open subscheme of an algebraic space

* The largest open subscheme of a scheme is the scheme itself.
* The folded line over a field of characteristic different from `2`, the quotient of the affine line
  identifying `x` with `-x` for `x ≠ 0` (Stacks, Example 65.14.1 (02Z1)), is an algebraic space that
  is not a scheme, so its largest open subscheme is not everything, and it cannot be covered by open
  subschemes.

## References

* [Stacks Project, Example 65.14.1](https://stacks.math.columbia.edu/tag/02Z1)
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry TauCeti.AlgebraicGeometry Spaces

universe u

-- The largest open subscheme of a scheme is the scheme itself.
example (X : Scheme.{u}) : schemeLocus (yoneda.obj X) = ⊤ := schemeLocus_eq_top

namespace TauCeti.AlgebraicGeometry.Spaces.SchemeLocusExample

open SeparatedExample

variable {k : Type u} [Field k]

/-- The folded line is not a scheme: an isomorphism from it to a scheme would be locally
separated. -/
theorem not_isRepresentable_foldedLine (h2 : (2 : k) ≠ 0) : ¬ (foldedLine k).IsRepresentable :=
  fun _ ↦ not_locallySeparatedSpace_foldedLine h2 (foldedLine k).reprW.inv (.of_mono _)

/-- The largest open subscheme of the folded line is not everything. -/
theorem schemeLocus_foldedLine_ne_top (h2 : (2 : k) ≠ 0) : schemeLocus (foldedLine k) ≠ ⊤ :=
  have hF := QuotientSpaceExample.isAlgebraicSpace_coprodDesc_gmToAffineLine h2.isUnit
  fun h ↦ not_isRepresentable_foldedLine h2 (hF.schemeLocus_eq_top_iff.1 h)

-- So the folded line is not covered by open subspaces that are schemes.
example (h2 : (2 : k) ≠ 0) {ι : Type*} {W : ι → Opens (pointSet (foldedLine k))}
    (hW : ∀ i, (opensSubfunctor (W i)).toFunctor.IsRepresentable) : ⨆ i, W i ≠ ⊤ :=
  have hF := QuotientSpaceExample.isAlgebraicSpace_coprodDesc_gmToAffineLine h2.isUnit
  fun h ↦ not_isRepresentable_foldedLine h2 (hF.isRepresentable_of_iSup_eq_top hW h)

end TauCeti.AlgebraicGeometry.Spaces.SchemeLocusExample
