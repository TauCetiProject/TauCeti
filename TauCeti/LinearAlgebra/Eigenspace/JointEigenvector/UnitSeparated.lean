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
eigenvalue functions. If `g j` and `g l` differ by a unit at some member of the family whenever
`j ≠ l`, then the joint eigenspaces of `f` for the `g j` are independent. If this holds whenever
`g j ≠ g l`, then the intersection of an `f`-invariant submodule with the sum of the joint
eigenspaces is the sum of its intersections with each of them. In the second statement the `g j` may
repeat, and over a field it has no condition on them. Over a field the two statements are
`TauCeti.iSupIndep_iInf_eigenspace` and `Submodule.inf_iSup_iInf_eigenspace`.

## Main results

* `TauCeti.iSupIndep_iInf_eigenspace_of_isUnit_sub`: the joint eigenspaces are independent.
* `Submodule.inf_iSup_iInf_eigenspace_of_isUnit_sub`: the intersection of an invariant submodule
  with the sum of the joint eigenspaces is graded by them.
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

/-- **The intersection of an invariant submodule with the sum of the joint eigenspaces is graded by
them**, if any two different eigenvalue functions are separated by a unit: if `p` is mapped into
itself by every member of the family `f`, then the part of `p` in the sum of the joint eigenspaces
is the sum of the parts of `p` in each of them. The functions `g j` may repeat. -/
theorem inf_iSup_iInf_eigenspace_of_isUnit_sub (p : Submodule R M)
    (hp : ∀ i, Set.MapsTo (f i) p p) (hg : ∀ j l, g j ≠ g l → ∃ i, IsUnit (g j i - g l i)) :
    p ⊓ ⨆ j, ⨅ i, (f i).eigenspace (g j i) = ⨆ j, p ⊓ ⨅ i, (f i).eigenspace (g j i) := by
  -- Repeated eigenvalue functions change neither supremum: reindex both by the range of `g`.
  rw [← iSup_range' (fun c : ι → R => ⨅ i, (f i).eigenspace (c i)) g,
    ← iSup_range' (fun c : ι → R => p ⊓ ⨅ i, (f i).eigenspace (c i)) g]
  have hg' : Pairwise fun c d : Set.range g => ∃ i, IsUnit ((c : ι → R) i - (d : ι → R) i) := by
    rintro ⟨_, j, rfl⟩ ⟨_, l, rfl⟩ h
    exact hg j l fun e => h (Subtype.ext e)
  refine le_antisymm (fun m ⟨hmp, hm⟩ => ?_) (iSup_inf_le_inf_iSup ..)
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hm
  exact sum_mem fun c hc => Submodule.mem_iSup_of_mem c
    ⟨p.mem_of_sum_mem_iInf_eigenspace_of_isUnit_sub hp (hg'.set_pairwise _) (fun d _ => hv d) hmp
      hc, hv c⟩

end Submodule
