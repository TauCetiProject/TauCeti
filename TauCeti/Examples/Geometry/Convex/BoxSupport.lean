/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.BoxSupport
import TauCeti.LinearAlgebra.Basis.IntSpan

/-!
# Examples: box supports of lattice simplices

The box support (`Submodule.boxSupport`) of a lattice simplex is its smallest face of the same
index. Three simplices with vertices in `ℤ³` or `ℤ²` show how it depends on the simplex.

* The tetrahedron with vertices `(0, 0, 0)`, `(1, 0, 0)`, `(0, 1, 0)`, `(1, 1, 3)` is its own box
  support (`TauCeti.Examples.BoxSupport.boxSupport_eq_self`).
* The box support of the tetrahedron with vertices `(0, 0, 0)`, `(2, 0, 0)`, `(0, 1, 0)`,
  `(0, 0, 1)` is the edge from `(0, 0, 0)` to `(2, 0, 0)`
  (`TauCeti.Examples.BoxSupport.boxSupport_eq_edge`).
* The triangle with vertices `(0, 0)`, `(2, 0)`, `(0, 2)` has a lattice point with barycentric
  coordinates `1 / 2`, `1 / 2`, `0`, although `(0, 2)` lies in its box support. So the primality of
  the index cannot be dropped from `Submodule.ne_intCast_of_mem_boxSupport_of_prime`
  (`TauCeti.Examples.BoxSupport.exists_mem_boxSupport_eq_zero`).
-/

public section

open Submodule

namespace TauCeti.Examples.BoxSupport

private theorem half_ne_intCast (n : ℤ) : (1 / 2 : ℝ) ≠ n := fun h ↦ by
  have : n * 2 = 1 := by exact_mod_cast (by linarith : (n : ℝ) * 2 = 1)
  omega

/-- The tetrahedron with vertices `(0, 0, 0)`, `(1, 0, 0)`, `(0, 1, 0)`, `(1, 1, 3)` is its own box
support. -/
theorem boxSupport_eq_self :
    (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).boxSupport
      {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 3]} =
      {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 3]} := by
  refine (boxSupport_subset _ _).antisymm fun v hv ↦ mem_boxSupport.2 ⟨hv,
    -- These weights, with values `4 / 3`, `-1 / 3`, `-1 / 3`, `1 / 3`, give the point `(0, 0, 1)`.
    fun x ↦ 4 / 3 - 5 / 3 * x 0 - 5 / 3 * x 1 + 7 / 9 * x 2, ?_, ?_, fun n h ↦ ?_⟩
  · norm_num [funext_iff, Fin.forall_fin_succ, Finset.sum_insert]
  · rw [← SetLike.mem_coe, Pi.coe_span_int_basisFun]
    refine ⟨![0, 0, 1], ?_⟩
    norm_num [funext_iff, Fin.forall_fin_succ, Finset.sum_insert]
  · have h3 : 3 * n = 4 ∨ 3 * n = -1 ∨ 3 * n = 1 := by
      have h' : (3 * n : ℝ) = 4 ∨ (3 * n : ℝ) = -1 ∨ (3 * n : ℝ) = 1 := by
        rw [← h]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        obtain rfl | rfl | rfl | rfl := hv <;> norm_num
      exact_mod_cast h'
    omega

/-- A tetrahedron whose box support is an edge. The box point is the midpoint of the edge. -/
theorem boxSupport_eq_edge :
    (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).boxSupport
      {![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 0, 1]} = {![0, 0, 0], ![2, 0, 0]} := by
  ext v
  rw [mem_boxSupport]
  constructor
  · rintro ⟨hv, a, -, haL, hav⟩
    rw [← SetLike.mem_coe, Pi.coe_span_int_basisFun] at haL
    obtain ⟨n, hn⟩ := haL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    obtain rfl | rfl | rfl | rfl := hv
    · exact Or.inl rfl
    · exact Or.inr rfl
    · refine absurd ?_ (hav (n 1))
      simpa [funext_iff, Fin.forall_fin_succ, Finset.sum_insert] using (congrFun hn 1).symm
    · refine absurd ?_ (hav (n 2))
      simpa [funext_iff, Fin.forall_fin_succ, Finset.sum_insert] using (congrFun hn 2).symm
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    refine ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      fun x ↦ 1 / 2 - x 1 / 2 - x 2 / 2, ?_, ?_, ?_⟩
    · norm_num [funext_iff, Fin.forall_fin_succ, Finset.sum_insert]
    · rw [← SetLike.mem_coe, Pi.coe_span_int_basisFun]
      refine ⟨![1, 0, 0], ?_⟩
      norm_num [funext_iff, Fin.forall_fin_succ, Finset.sum_insert]
    · obtain rfl | rfl := hv <;> simpa using half_ne_intCast

/-- Without primality of the index, a box point with a coordinate that is not an integer can have an
integer coordinate on the box support. -/
theorem exists_mem_boxSupport_eq_zero : ∃ a : (Fin 2 → ℝ) → ℝ,
    ∑ x ∈ {![0, 0], ![2, 0], ![0, 2]}, a x = 1 ∧
      ∑ x ∈ {![0, 0], ![2, 0], ![0, 2]}, a x • x ∈ span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) ∧
      (∀ n : ℤ, a ![0, 0] ≠ n) ∧ a ![0, 2] = 0 ∧
      ![0, 2] ∈ (span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))).boxSupport
        {![0, 0], ![2, 0], ![0, 2]} := by
  refine ⟨fun x ↦ 1 / 2 - x 1 / 4, ?_, ?_, by simpa using half_ne_intCast, by norm_num,
    mem_boxSupport.2 ⟨by simp, fun x ↦ 1 / 2 - x 0 / 4, ?_, ?_, by simpa using half_ne_intCast⟩⟩
  · norm_num [funext_iff, Fin.forall_fin_succ, Finset.sum_insert]
  · rw [← SetLike.mem_coe, Pi.coe_span_int_basisFun]
    refine ⟨![1, 0], ?_⟩
    norm_num [funext_iff, Fin.forall_fin_succ, Finset.sum_insert]
  · norm_num [funext_iff, Fin.forall_fin_succ, Finset.sum_insert]
  · rw [← SetLike.mem_coe, Pi.coe_span_int_basisFun]
    refine ⟨![0, 1], ?_⟩
    norm_num [funext_iff, Fin.forall_fin_succ, Finset.sum_insert]

end TauCeti.Examples.BoxSupport
