/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible
import TauCeti.Analysis.VonNeumannAlgebra.Kaplansky

/-!
# Density of an irreducible representation

An irreducible representation `π` of a unital C⋆-algebra `A` on a Hilbert space `H` is unital
(`NonUnitalStarAlgHom.IsIrreducible.map_one`), and the double commutant of its range is
`H →L[ℂ] H`. By the Kaplansky density theorem, every self-adjoint operator on `H` is approximated on
finitely many vectors by `π c` for a self-adjoint `c : A`
(`NonUnitalStarAlgHom.IsIrreducible.exists_isSelfAdjoint_forall_norm_sub_apply_lt`).

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.1.12.
-/

public section

namespace NonUnitalStarAlgHom

variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- An irreducible representation of a unital C⋆-algebra is unital. -/
theorem IsIrreducible.map_one (hπ : π.IsIrreducible) : π 1 = 1 := by
  refine (hπ.eq_zero_or_eq_one_of_isIdempotentElem (p := π 1) ?_ fun a ↦ ?_).resolve_left fun h ↦ ?_
  · rw [IsIdempotentElem, ← map_mul, one_mul]
  · rw [commute_iff_eq, ← map_mul, ← map_mul, mul_one, one_mul]
  · obtain ⟨a, ha⟩ := hπ.exists_apply_ne_zero
    exact ha (by rw [← one_mul a, map_mul, h, zero_mul])

/-- **Density of irreducible representations.** For an irreducible representation `π` of a unital
C⋆-algebra on a Hilbert space `H`, a self-adjoint operator `x` on `H` and finitely many vectors
`v i`, there is a self-adjoint element `c` such that every `π c (v i)` is close to `x (v i)`. -/
theorem IsIrreducible.exists_isSelfAdjoint_forall_norm_sub_apply_lt (hπ : π.IsIrreducible)
    {x : H →L[ℂ] H} (hx : IsSelfAdjoint x) {ι : Type*} [Finite ι] (v : ι → H) {ε : ℝ}
    (hε : 0 < ε) : ∃ c : A, IsSelfAdjoint c ∧ ∀ i, ‖x (v i) - π c (v i)‖ < ε := by
  have hone : (1 : H →L[ℂ] H) ∈ π.range := ⟨1, hπ.map_one⟩
  have hmem : x ∈ ((π.range.toStarSubalgebra hone : StarSubalgebra ℂ (H →L[ℂ] H)) :
      Set (H →L[ℂ] H)).centralizer.centralizer := by
    change x ∈ (Set.range π).centralizer.centralizer
    rw [hπ.centralizer_range]
    rintro _ ⟨c, rfl⟩
    exact Algebra.commutes c x
  obtain ⟨_, ⟨a, rfl⟩, ha, -, hlt⟩ :=
    StarSubalgebra.exists_isSelfAdjoint_norm_le_forall_norm_sub_apply_lt _ hmem hx v hε
  -- replace `a` by its real part
  refine ⟨(2 : ℂ)⁻¹ • (a + star a), ?_, fun i ↦ ?_⟩
  · rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    simp
  · have ha' : star (π a) = π a := ha.star_eq
    have h : π ((2 : ℂ)⁻¹ • (a + star a)) = π a := by
      rw [map_smul, map_add, map_star, ha', ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
    rw [h]
    exact hlt i

end NonUnitalStarAlgHom
