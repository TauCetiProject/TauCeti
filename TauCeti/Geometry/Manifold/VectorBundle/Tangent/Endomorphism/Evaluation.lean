/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.Field
import TauCeti.Geometry.Manifold.VectorBundle.Section.Evaluation

/-!
# Evaluation of tangent endomorphism fields

On a compact boundaryless manifold `M` the `C^k` tangent endomorphism fields, `k` finite, form a
Banach algebra (`TauCeti.EndomorphismField.normedRing`). This file proves that the evaluation
`(A, x) ↦ A x` is `C^k` on the product of this Banach space with `M`
(`TauCeti.EndomorphismField.contMDiff_totalSpace_eval`), with values in the total space of
`End(TM)`.

It is the case of `End(TM)` of the evaluation theorem
`ContMDiffSection.contMDiff_totalSpace_eval_of_continuous` for sections of vector bundles.

## References

* R. Abraham and J. Robbin, *Transversal mappings and flows*, W. A. Benjamin, 1967, Chapter II
  (the evaluation map of a space of `C^k` sections is `C^k`).
-/

public section

open Bundle TopologicalSpace
open scoped Manifold ContDiff TauCeti.EndomorphismField

namespace TauCeti.EndomorphismField

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {k : ℕ}

/-- **Evaluation of tangent endomorphism fields is `C^k`** on the product of the Banach space of
`C^k` fields with the manifold. -/
theorem contMDiff_totalSpace_eval :
    ContMDiff (𝓘(ℝ, EndomorphismField I (k : ℕ∞) M).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) k
      (fun p : EndomorphismField I (k : ℕ∞) M × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (p.1 p.2)) := by
  have : IsManifold I k M := .of_le (n := ∞) (by exact_mod_cast le_top)
  -- The normed ring and normed algebra structures `normedRingOfNormable` and
  -- `normedAlgebraOfNormable` keep the given module structure and topology definitionally, so the
  -- identity is linear by `rfl`, and it is continuous from the normed topology to the frame
  -- topology.
  refine ContMDiffSection.contMDiff_totalSpace_eval_of_continuous (𝕜 := ℝ) (I := I)
    (N := EndomorphismField I (k : ℕ∞) M) k
    (fun x : M ↦ trivializationAt (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x)
    (fun x ↦ ⟨_, (trivializationAt (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x).open_baseSet⟩)
    (fun _ ↦ subset_rfl) (exists_mem_baseSet_trivializationAt I)
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } ?_
  rw [← topology_eq_frameTopology_trivializationAt]
  exact continuous_id_iff_le.2 (topologicalSpace_normedRingOfNormable ℝ _).le

end TauCeti.EndomorphismField
