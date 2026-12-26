/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension.Basic

/-!
# Supports of barycentric linear extensions

A convex combination of realization points has support equal to the union of the supports of
its positive-weight terms. There is no cancellation, since all barycentric coordinates are
nonnegative. This identifies the carrier of a point read through a map affine on simplices,
and lets conditions determined by carrier vertices pass through subdivisions.
-/

public section

namespace AbstractSimplicialComplex

/-- The support of a barycentric linear extension of realization points is the union of the
supports of the points at vertices of positive weight. -/
theorem support_linearExtension {ι κ : Type*} {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ} (p : ι → Realization L) (x : Realization K)
    [DecidableEq κ] :
    (K.linearExtension (fun v => (p v).val) x).support =
      x.val.support.biUnion (fun v => (p v).val.support) := by
  classical
  apply Finset.Subset.antisymm
  · intro v hv
    by_contra hnot
    have hzero (u) (hu : u ∈ x.val.support) : (p u).val v = 0 :=
      Finsupp.notMem_support_iff.mp fun hv => hnot (Finset.mem_biUnion.mpr ⟨u, hu, hv⟩)
    apply (Finsupp.mem_support_iff.mp hv)
    rw [linearExtension_apply, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun u hu => by rw [hzero u hu, mul_zero]
  · intro v hv
    obtain ⟨u, hu, hv⟩ := Finset.mem_biUnion.mp hv
    exact support_subset_support_linearExtension p hu hv

end AbstractSimplicialComplex
