/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Global coordinate frames on a compact manifold

A compact manifold `M` need not have a global frame, but it has finitely many smooth functions `uₖ`
and vector fields `Xₖ` that reproduce every tangent vector: `v = ∑ₖ duₖ(v) Xₖ(x)` for all `x : M`
and `v : T_xM` (`TauCeti.Manifold.exists_fin_sum_mvfderiv_smul_eq`). In other words, the
differentials `duₖ` and the fields `Xₖ` are a finite dual basis of the vector fields on `M`, in
which the covectors are exact. Near each point the coordinate functions and the coordinate frame of
a chart, cut off away from the point, have this property
(`TauCeti.Manifold.exists_eventually_sum_smul_mvfderiv_eq`), and a partition of unity multiplying
the fields adds these up. The manifold may have boundary and corners.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §3.
-/

public section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

variable (I M) in
/-- **A global frame with exact dual coframe.** On a compact manifold there are finitely many smooth
functions `u k` and smooth vector fields `X k` such that `v = ∑ k, du_k(v) X_k(x)` for every point
`x` and every tangent vector `v` at `x`. -/
theorem exists_fin_sum_mvfderiv_smul_eq :
    ∃ (m : ℕ) (u : Fin m → C^∞⟮I, M; ℝ⟯) (X : Fin m → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      ∀ (x : M) (v : TangentSpace I x), ∑ k, mvfderiv I (u k) x v • X k x = v := by
  choose u X hu using fun x : M ↦ exists_eventually_sum_smul_mvfderiv_eq (I := I) x
  obtain ⟨ι, _, f, hf⟩ := (isCompact_univ (X := M)).exists_smoothBumpCovering_isSubordinate I
    (U := fun x ↦ {y | ∀ ξ : TangentSpace I y →L[ℝ] ℝ,
      ∑ j, ξ (X x j y) • mvfderiv I (u x j) y = ξ}) fun x _ ↦ hu x
  set ρ := f.toSmoothPartitionOfUnity
  let q := Fintype.equivFin (ι × Fin (Module.finrank ℝ E))
  refine ⟨_, fun k ↦ u (f.c (q.symm k).1) (q.symm k).2,
    fun k ↦ (ρ (q.symm k).1 : C^∞⟮I, M; ℝ⟯) • X (f.c (q.symm k).1) (q.symm k).2, fun x v ↦ ?_⟩
  -- The `i`-th block of the sum is `ρᵢ(x) v`: test it against covectors.
  have key (i : ι) : ∑ j, mvfderiv I (u (f.c i) j) x v •
      ((ρ i : C^∞⟮I, M; ℝ⟯) • X (f.c i) j) x = ρ i x • v := by
    by_cases hx : ρ i x = 0
    · simp [hx]
    · have hmem := hf.toSmoothPartitionOfUnity i (subset_tsupport _ hx)
      have : SeparatingDual ℝ (TangentSpace I x) := inferInstanceAs (SeparatingDual ℝ E)
      refine SeparatingDual.eq_iff_forall_dual_eq.2 fun ξ : TangentSpace I x →L[ℝ] ℝ ↦ ?_
      have h := DFunLike.congr_fun (hmem ξ) v
      simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul] at h
      simp only [map_sum, map_smul, ContMDiffSection.smul_apply, smul_eq_mul, ← h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← Equiv.sum_comp q]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, key]
  rw [← Finset.sum_smul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ x), one_smul]

end TauCeti.Manifold
