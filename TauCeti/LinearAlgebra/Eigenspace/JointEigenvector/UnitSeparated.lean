/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Invariant

/-!
# Joint eigenspaces for eigenvalues that are separated by units

Let `f` be a family of endomorphisms of a module over a commutative ring, and let `g j` be
eigenvalue functions such that any two of them differ by a unit at some member of the family. Then
the joint eigenspaces of `f` for the `g j` are independent, and a submodule that is invariant under
`f` meets their sum in the sum of its intersections with each of them. Over a field the condition
says that the `g j` are distinct, and these are `TauCeti.iSupIndep_iInf_eigenspace` and
`Submodule.inf_iSup_iInf_eigenspace`.

## Main results

* `TauCeti.iSupIndep_iInf_eigenspace_of_isUnit_sub`: the joint eigenspaces are independent.
* `Submodule.inf_iSup_iInf_eigenspace_of_isUnit_sub`: invariant submodules are graded by them.
-/

public section

variable {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] {f : ι → Module.End R M}
  {g : κ → ι → R}

namespace TauCeti

variable (f) in
/-- **Joint eigenspaces for eigenvalues that are separated by units are independent.** -/
theorem iSupIndep_iInf_eigenspace_of_isUnit_sub
    (hg : Pairwise fun j l => ∃ i, IsUnit (g j i - g l i)) :
    iSupIndep fun j => ⨅ i, (f i).eigenspace (g j i) := by
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s v hv hs j hj => ?_
  exact (Submodule.mem_bot R).1 ((⊥ : Submodule R M).mem_of_sum_mem_iInf_eigenspace_of_isUnit_sub
    (fun i m hm => by simp_all) (hg.set_pairwise _) hv ((Submodule.mem_bot R).2 hs) hj)

end TauCeti

namespace Submodule

/-- **Invariant submodules are graded by joint eigenspaces**, for eigenvalues that are separated by
units: if `p` is mapped into itself by every member of the family `f`, then the part of `p` in the
sum of the joint eigenspaces is the sum of the parts of `p` in each of them. -/
theorem inf_iSup_iInf_eigenspace_of_isUnit_sub (p : Submodule R M)
    (hp : ∀ i, Set.MapsTo (f i) p p) (hg : Pairwise fun j l => ∃ i, IsUnit (g j i - g l i)) :
    p ⊓ ⨆ j, ⨅ i, (f i).eigenspace (g j i) = ⨆ j, p ⊓ ⨅ i, (f i).eigenspace (g j i) := by
  refine le_antisymm (fun m ⟨hmp, hm⟩ => ?_) (iSup_inf_le_inf_iSup ..)
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hm
  exact sum_mem fun j hj => Submodule.mem_iSup_of_mem j
    ⟨p.mem_of_sum_mem_iInf_eigenspace_of_isUnit_sub hp (hg.set_pairwise _) (fun l _ => hv l) hmp hj,
      hv j⟩

end Submodule
