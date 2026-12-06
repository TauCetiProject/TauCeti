/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Exactness of a mapping cone in a given degree

For a morphism `φ : K ⟶ L` of cochain complexes in an abelian category, the mapping cone sits in
the degreewise split short exact sequence `L ⟶ cone φ ⟶ K⟦1⟧`
(`CochainComplex.mappingCone.triangleRotateShortComplex`). Its long exact cohomology sequence
shows that the mapping cone is exact in degree `i` as soon as `L` is exact in degree `i` and `K`
is exact in degree `i + 1` (`CochainComplex.exactAt_mappingCone`). This is how a lower bound on
the degrees in which `K` and `L` have cohomology passes to the mapping cone, lowered by one.
-/

public section

open CategoryTheory HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- The mapping cone of `φ : K ⟶ L` is exact in degree `i` if `L` is exact in degree `i` and `K`
is exact in degree `j = i + 1`. -/
theorem exactAt_mappingCone {K L : CochainComplex C ℤ} (φ : K ⟶ L) {i j : ℤ} (hij : i + 1 = j)
    (hL : L.ExactAt i) (hK : K.ExactAt j) : (mappingCone φ).ExactAt i :=
  (shortExact_of_degreewise_shortExact (mappingCone.triangleRotateShortComplex φ)
    fun n ↦ (mappingCone.triangleRotateShortComplexSplitting φ n).shortExact).exactAt_X₂ i hL
    ((K.exactAt_shift_iff 1 i j (by omega)).2 hK)

end CochainComplex
