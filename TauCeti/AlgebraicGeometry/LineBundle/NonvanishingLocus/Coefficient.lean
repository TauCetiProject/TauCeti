/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Coefficients of sections over a nonvanishing locus

A section `s` of a line bundle is a frame over its nonvanishing locus. Hence over every open
contained in that locus each section is a regular multiple of the restriction of `s`. This is the
form of `AlgebraicGeometry.Scheme.Modules.surjective_smul_of_le_nonvanishingLocus` for a section
that is defined on a larger open.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_smul_map_eq_of_le_nonvanishingLocus`
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

/-- Over an open `W` contained in the nonvanishing locus of `s`, every section is a regular multiple
of the restriction of `s`. -/
theorem exists_smul_map_eq_of_le_nonvanishingLocus {U W : X.Opens} {s : Γ(M, U)}
    (h : W ≤ M.nonvanishingLocus s) (i : W ⟶ U) (t : Γ(M, W)) :
    ∃ r : Γ(X, W), r • M.presheaf.map i.op s = t :=
  surjective_smul_of_le_nonvanishingLocus (by rw [nonvanishingLocus_map]; exact le_inf le_rfl h) t

end AlgebraicGeometry.Scheme.Modules
