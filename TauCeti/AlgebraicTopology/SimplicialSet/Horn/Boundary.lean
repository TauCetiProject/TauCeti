/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Horns and boundaries

The horn `Λ[n + 1, i]` is the boundary `∂Δ[n + 1]` without its face opposite to the vertex `i`. It
meets this missing face in the boundary of the face, and together with it covers `∂Δ[n + 1]`.

## Main definitions

* `SSet.horn.vertex n i`: the vertex `i` of the horn `Λ[n + 1, i]`.

## Main results

* `SSet.horn_le_boundary`: a horn is contained in the boundary.
* `SSet.preimage_horn_δ`: the preimage of a horn in its missing face is the boundary of the face.
* `SSet.range_δ_sup_horn`: the union of a horn and its missing face is the boundary.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

/-- The horn `Λ[n, i]` is contained in the boundary of `Δ[n]`. -/
lemma horn_le_boundary {n : ℕ} (i : Fin (n + 1)) : (Λ[n, i] : Δ[n].Subcomplex) ≤ ∂Δ[n] := by
  rw [horn_eq_iSup]
  exact iSup_le fun j ↦ face_singleton_compl_le_boundary j.val

/-- The preimage of the horn `Λ[n + 1, i]` in its missing face is the boundary of that face. -/
lemma preimage_horn_δ {n : ℕ} (i : Fin (n + 2)) :
    Λ[n + 1, i].preimage (stdSimplex.{u}.δ i) = ∂Δ[n] := by
  ext ⟨⟨d⟩⟩ x
  have hx (k : Fin (d + 1)) : (stdSimplex.{u}.δ i).app _ x k = i.succAbove (x k) := by
    rw [stdSimplex.hom_app_apply, CosimplicialObject.δ, yonedaEquiv_map,
      stdSimplex.objEquiv_symm_δ_apply]
  rw [Subcomplex.preimage_obj, Set.mem_preimage, mem_horn_iff_notMem_range,
    mem_boundary_iff_notMem_range]
  simp [Fin.exists_iff_succAbove i, Fin.succAbove_ne, hx]

/-- The boundary of `Δ[n + 1]` is the union of its face opposite to the vertex `i` and of the horn
`Λ[n + 1, i]`. -/
lemma range_δ_sup_horn {n : ℕ} (i : Fin (n + 2)) :
    Subcomplex.range (stdSimplex.{u}.δ i) ⊔ Λ[n + 1, i] = ∂Δ[n + 1] := by
  rw [stdSimplex.range_δ]
  refine le_antisymm (sup_le (face_singleton_compl_le_boundary i) (horn_le_boundary i)) ?_
  rw [boundary_eq_iSup]
  refine iSup_le fun j ↦ ?_
  obtain rfl | hj := eq_or_ne j i
  · exact le_sup_left
  · exact le_sup_of_le_right (face_le_horn j i hj)

/-- The vertex `i` of the horn `Λ[n + 1, i]`. -/
def horn.vertex (n : ℕ) (i : Fin (n + 2)) : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by
    obtain ⟨j, hj⟩ := exists_ne i
    rw [mem_horn_iff_notMem_range]
    refine ⟨j, hj, ?_⟩
    rintro ⟨k, hk⟩
    rw [stdSimplex.obj₀Equiv_symm_apply, stdSimplex.const_apply] at hk
    exact hj hk.symm⟩

/-- The underlying vertex of `SSet.horn.vertex n i` is the vertex `i` of `Δ[n + 1]`. -/
@[simp]
lemma horn.vertex_val (n : ℕ) (i : Fin (n + 2)) :
    (horn.vertex.{u} n i).val = stdSimplex.obj₀Equiv.symm i :=
  (rfl)

end SSet
