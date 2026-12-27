/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Components of sums of joint eigenvectors

Over a commutative ring, unit differences of eigenvalues suffice to isolate
components in an arbitrary invariant submodule by scalar division. The separating
endomorphism may depend on the pair of components. Over a field, distinct eigenvalues
differ by a unit, giving `Submodule.mem_of_sum_mem_iInf_eigenspace`. Over a general
commutative ring, distinct eigenvalues alone need not separate the components.
-/

public section

namespace Submodule

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- If each pair of labels is separated by a unit difference for some operator,
an invariant submodule containing a sum of joint eigenvectors contains each summand. -/
theorem mem_of_sum_mem_iInf_eigenspace_of_isUnit_sub {ι κ : Type*}
    {f : ι → Module.End K V} (p : Submodule K V) (hp : ∀ i, Set.MapsTo (f i) p p)
    {g : κ → ι → K} {s : Finset κ}
    (hg : (s : Set κ).Pairwise fun j l ↦ ∃ i, IsUnit (g j i - g l i)) {v : κ → V}
    (hv : ∀ j ∈ s, v j ∈ ⨅ i, (f i).eigenspace (g j i)) (hs : ∑ j ∈ s, v j ∈ p) {k : κ}
    (hk : k ∈ s) : v k ∈ p := by
  classical
  induction s using Finset.induction_on generalizing v k with
  | empty => simp at hk
  | insert a s ha ih =>
    have hvi (j : κ) (hj : j ∈ insert a s) (i : ι) : f i (v j) = g j i • v j :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (hv j hj) i)
    rw [Finset.sum_insert ha] at hs
    have hrest : ∀ j ∈ s, v j ∈ p := by
      intro j hj
      obtain ⟨i, hi⟩ := hg (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self a s)
        (fun h ↦ ha (h ▸ hj))
      -- `f i - g a i` kills the `a`-component and scales the `j'`-component by `g j' i - g a i`.
      have hsum : ∑ j' ∈ s, (g j' i - g a i) • v j' =
          f i (v a + ∑ j' ∈ s, v j') - g a i • (v a + ∑ j' ∈ s, v j') := by
        rw [map_add, map_sum, hvi a (Finset.mem_insert_self a s),
          Finset.sum_congr rfl fun j' hj' => hvi j' (Finset.mem_insert_of_mem hj') i, smul_add,
          Finset.smul_sum]
        simp only [sub_smul, Finset.sum_sub_distrib]
        abel
      have hmem := ih (v := fun j' => (g j' i - g a i) • v j')
        (hg.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        (fun j' hj' => Submodule.smul_mem _ _ (hv j' (Finset.mem_insert_of_mem hj')))
        (hsum ▸ p.sub_mem (hp i hs) (p.smul_mem _ hs)) hj
      exact (p.smul_mem_iff_of_isUnit hi).mp hmem
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simpa using p.sub_mem hs (p.sum_mem hrest)
    · exact hrest k hk

end Submodule
