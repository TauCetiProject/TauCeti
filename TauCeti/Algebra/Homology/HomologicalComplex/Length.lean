/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.CategoryTheory.Abelian.Length
import TauCeti.Algebra.Homology.ShortComplex.Length

/-!
# The length of the homology of a complex

In an abelian category, the homology of a homological complex in a degree is at most as long as the
term of the complex. If this term has finite length, equality holds exactly when the differentials
into and out of it vanish. Both statements are deduced from those on short complexes in
`TauCeti.Algebra.Homology.ShortComplex.Length`.

## Main results

* `HomologicalComplex.length_homology_le_length_X`: the inequality.
* `HomologicalComplex.length_homology_eq_length_X_iff`: the case of equality.
-/

public section

open CategoryTheory

variable {C : Type*} [Category* C] [Abelian C]

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c) (i : ι)

/-- The homology of a complex is at most as long as the term of the complex. -/
theorem length_homology_le_length_X : length (K.homology i) ≤ length (K.X i) :=
  (K.sc i).length_homology_le_length_X₂

/-- The homology of a complex is as long as a term of finite length exactly when the differentials
into and out of this term vanish. -/
theorem length_homology_eq_length_X_iff (hK : length (K.X i) ≠ ⊤) :
    length (K.homology i) = length (K.X i) ↔ K.dTo i = 0 ∧ K.dFrom i = 0 :=
  -- the maps of `K.sc i` are by definition `K.dTo i` and `K.dFrom i`
  (K.sc i).length_homology_eq_length_X₂_iff hK

end HomologicalComplex
