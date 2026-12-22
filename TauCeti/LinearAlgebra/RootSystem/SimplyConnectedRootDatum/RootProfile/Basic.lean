/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.AdjointRootProfile
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient

/-!
# Adjoint root profiles

The root profile of a labelled Dynkin diagram counts roots by the value of the corresponding
linear functional, and adds the rank in degree zero for the Cartan subalgebra. It is a finitely
supported function on the integers, retaining graded multiplicities rather than cumulative
filtration dimensions. It is the general profile `RootPairing.Base.adjointRootProfile` of the pinned
base, with the labels read in the Bourbaki numbering of the simple roots, so that its values are
given by the Bourbaki-numbered simple-root coefficients. It applies to every valid Dynkin type,
including the exceptional types.

The profile is symmetric, has total mass equal to the rank plus the number of roots, and at the
zero diagram is concentrated in degree zero; these are the general laws of
`RootPairing.Base.adjointRootProfile` read in the numbering. They are independent of whether the
labels are the characteristic of an sl₂ triple. In particular, no orbit classification is assumed.

## References

* W. A. de Graaf, *Computing with nilpotent orbits in simple Lie algebras of exceptional type*,
  §2: dimensions of the graded pieces from the root values.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1, Appendix, Lemma 10.9 and Tables 2–4.
-/

public noncomputable section

open scoped BigOperators

namespace TauCeti.DynkinType

variable (t : DynkinType) (ht : t.Valid)

/-- The graded adjoint root multiplicities of an integral labelled diagram: the adjoint root
profile `RootPairing.Base.adjointRootProfile` of the pinned base, with the labels read in the
Bourbaki numbering. The rank term in degree zero accounts for the Cartan subalgebra. -/
def adjointRootProfile (a : Fin t.rank → ℤ) : ℤ →₀ ℕ :=
  (t.simplyConnectedBase ht).adjointRootProfile
    (a ∘ (t.simpleSupportEquivSimplyConnectedBase ht).symm)

/-- The Dynkin-type profile is the general profile of the pinned base, with labels transported
from the Bourbaki numbering. -/
theorem adjointRootProfile_def (a : Fin t.rank → ℤ) :
    t.adjointRootProfile ht a = (t.simplyConnectedBase ht).adjointRootProfile
      (a ∘ (t.simpleSupportEquivSimplyConnectedBase ht).symm) :=
  (rfl)

/-- A profile coefficient is the Cartan contribution plus the number of roots taking that value. -/
theorem adjointRootProfile_apply (a : Fin t.rank → ℤ) (m : ℤ) :
    t.adjointRootProfile ht a m = (if m = 0 then t.rank else 0) +
      (Finset.univ.filter fun k : Fin t.numRoots ↦
        ∑ i, t.simpleRootCoefficients ht k i * a i = m).card := by
  rw [adjointRootProfile_def, RootPairing.Base.adjointRootProfile_apply,
    card_support_simplyConnectedBase]
  simp only [simpleRootCoefficients_apply, Function.comp_apply,
    ← (t.simpleSupportEquivSimplyConnectedBase ht).sum_comp, Equiv.symm_apply_apply]

/-- The total graded multiplicity is the rank plus the number of roots. -/
@[simp]
theorem degree_adjointRootProfile (a : Fin t.rank → ℤ) :
    (t.adjointRootProfile ht a).degree = t.rank + t.numRoots := by
  rw [adjointRootProfile_def, RootPairing.Base.degree_adjointRootProfile,
    card_support_simplyConnectedBase, Fintype.card_fin]

/-- The zero diagram has the whole adjoint dimension in degree zero. -/
@[simp]
theorem adjointRootProfile_zero :
    t.adjointRootProfile ht 0 = Finsupp.single 0 (t.rank + t.numRoots) := by
  rw [adjointRootProfile_def, Pi.zero_comp, RootPairing.Base.adjointRootProfile_zero,
    card_support_simplyConnectedBase, Fintype.card_fin]

/-- Negating the labels reverses the grading. -/
@[simp]
theorem adjointRootProfile_neg_apply (a : Fin t.rank → ℤ) (m : ℤ) :
    t.adjointRootProfile ht (-a) m = t.adjointRootProfile ht a (-m) := by
  rw [adjointRootProfile_def, adjointRootProfile_def, Pi.neg_comp,
    RootPairing.Base.adjointRootProfile_neg,
    RootPairing.Base.adjointRootProfile_apply_neg]

/-- Opposite degrees have equal graded adjoint root multiplicities. -/
@[simp]
theorem adjointRootProfile_apply_neg (a : Fin t.rank → ℤ) (m : ℤ) :
    t.adjointRootProfile ht a (-m) = t.adjointRootProfile ht a m := by
  rw [adjointRootProfile_def, RootPairing.Base.adjointRootProfile_apply_neg]

end TauCeti.DynkinType
