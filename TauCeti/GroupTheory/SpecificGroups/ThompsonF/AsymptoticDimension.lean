/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.AsymptoticDimension
public import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Generation
import TauCeti.GroupTheory.SpecificGroups.ThompsonF.FreeAbelian

/-!
# Thompson's group `F` has infinite asymptotic dimension

Thompson's group `F` is finitely generated and contains free abelian groups of every finite rank.
The group `ℤⁿ` has asymptotic dimension `n`, and asymptotic dimension is monotone in finitely
generated subgroups, so `F` has infinite asymptotic dimension.

## Main results

* `TauCeti.ThompsonF.asdim_eq_top`: the asymptotic dimension of `F` is infinite.

## References

* G. Bell and A. Dranishnikov, *Asymptotic dimension*, Topology Appl. 155 (2008), 1265–1296.
* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hours 11 (G. Bell, *Asymptotic dimension*) and 16 (S. Cleary,
  *Thompson's group*).
-/

public section

namespace TauCeti.ThompsonF

/-- **Thompson's group `F` has infinite asymptotic dimension.** -/
@[simp]
theorem asdim_eq_top : Group.asdim ThompsonF = ⊤ :=
  Group.asdim_eq_top_of_forall_exists_injective fun n ↦ exists_injective_pi_int_hom (Fin n)

end TauCeti.ThompsonF
