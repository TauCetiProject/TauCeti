/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Basic
import TauCeti.Analysis.CStarAlgebra.Representation.Density
import TauCeti.Analysis.VonNeumannAlgebra.Kaplansky

/-!
# Density of an irreducible representation

An irreducible representation `π` of a unital star algebra `D` on a Hilbert space `H` is unital
(`NonUnitalStarAlgHom.IsIrreducible.map_one`), and the double commutant of its range is
`H →L[ℂ] H`. By the Kaplansky density theorem, every self-adjoint operator on `H` is approximated on
finitely many vectors by `π c` for a self-adjoint `c : D`
(`NonUnitalStarAlgHom.IsIrreducible.exists_isSelfAdjoint_forall_norm_sub_apply_lt`).

For a C⋆-algebra `A`, the approximation holds with norm control and without self-adjointness:
an irreducible representation is nondegenerate and, by Schur's lemma, generates `H →L[ℂ] H` as a
von Neumann algebra, so Kaplansky density for nondegenerate representations (in
`TauCeti.Analysis.CStarAlgebra.Representation.Density`) approximates every bounded operator `x`
on `H`, together with its adjoint, on finitely many vectors by `π a` for some `a : A` with
`‖a‖ ≤ ‖x‖`, in the namespace `NonUnitalStarAlgHom`
(`IsIrreducible.exists_norm_le_forall_norm_sub_apply_lt_and_norm_star_sub_apply_lt`).
This is the starting point of Kadison's transitivity theorem.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.1.12.
* R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras I*,
  Theorem 5.3.5.
-/

public section

open scoped ComplexStarModule

namespace NonUnitalStarAlgHom

section StarAlgebra

variable {D H : Type*} [NonAssocRing D] [StarRing D] [Module ℂ D] [StarModule ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : D →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- **Density of irreducible representations.** For an irreducible representation `π` of a unital
star algebra on a Hilbert space `H`, a self-adjoint operator `x` on `H` and finitely many vectors
`v i`, there is a self-adjoint element `c` such that every `π c (v i)` is close to `x (v i)`. -/
theorem IsIrreducible.exists_isSelfAdjoint_forall_norm_sub_apply_lt (hπ : π.IsIrreducible)
    {x : H →L[ℂ] H} (hx : IsSelfAdjoint x) {ι : Type*} [Finite ι] (v : ι → H) {ε : ℝ}
    (hε : 0 < ε) : ∃ c : D, IsSelfAdjoint c ∧ ∀ i, ‖x (v i) - π c (v i)‖ < ε := by
  have hone : (1 : H →L[ℂ] H) ∈ π.range := (mem_range π).mpr ⟨1, hπ.map_one⟩
  have hcoe : ((π.range.toStarSubalgebra hone : StarSubalgebra ℂ (H →L[ℂ] H)) :
      Set (H →L[ℂ] H)) = Set.range π := by
    ext T
    rw [SetLike.mem_coe, ← StarSubalgebra.mem_toNonUnitalStarSubalgebra,
      NonUnitalStarSubalgebra.toStarSubalgebra_toNonUnitalStarSubalgebra, ← SetLike.mem_coe,
      coe_range]
  have hmem : x ∈ ((π.range.toStarSubalgebra hone : StarSubalgebra ℂ (H →L[ℂ] H)) :
      Set (H →L[ℂ] H)).centralizer.centralizer := by
    rw [hcoe, hπ.centralizer_range]
    rintro _ ⟨c, rfl⟩
    exact Algebra.commutes c x
  obtain ⟨T, hT, ha, -, hlt⟩ :=
    StarSubalgebra.exists_isSelfAdjoint_norm_le_forall_norm_sub_apply_lt _ hmem hx v hε
  rw [← SetLike.mem_coe, hcoe] at hT
  obtain ⟨a, rfl⟩ := hT
  refine ⟨ℜ a, (ℜ a).property, fun i ↦ ?_⟩
  rw [map_realPart, ha.coe_realPart]
  exact hlt i

end StarAlgebra

section CStarAlgebra

variable {A H : Type*} [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- **Kaplansky density for irreducible representations of C⋆-algebras.** For an irreducible
representation `π` of a C⋆-algebra on `H`, every bounded operator `x` on `H` is approximated,
together with its adjoint, on finitely many vectors by `π a` for some `a` with `‖a‖ ≤ ‖x‖`. -/
theorem IsIrreducible.exists_norm_le_forall_norm_sub_apply_lt_and_norm_star_sub_apply_lt
    (hπ : π.IsIrreducible) (x : H →L[ℂ] H) {ι : Type*} [Finite ι] (v : ι → H) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ a : A, ‖a‖ ≤ ‖x‖ ∧
      ∀ i, ‖x (v i) - π a (v i)‖ < ε ∧ ‖star x (v i) - π (star a) (v i)‖ < ε :=
  hπ.isNondegenerate.exists_norm_le_forall_norm_sub_apply_lt_and_norm_star_sub_apply_lt
    (hπ.adjoin_range_eq_top ▸ VonNeumannAlgebra.mem_top) v hε

end CStarAlgebra

end NonUnitalStarAlgHom
