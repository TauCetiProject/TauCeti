/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell

/-!
# The Bruhat decomposition of `GL_n` of a local ring

Let `R` be a local ring. The Bruhat decomposition of `GL_n` of the residue field lifts to `R`: every
element of `GL_n(R)` is the product of an element of the pro-`p` Iwahori subgroup, a permutation
matrix and an upper triangular matrix over `R`. The diagonal matrices are part of the third factor,
so that the first one can be taken unipotent modulo the maximal ideal.

## Main result

* `Matrix.GeneralLinearGroup.exists_mem_iwahoriOne_eq_mul_permutationGL_mul`
-/

public section

open TauCeti

namespace Matrix.GeneralLinearGroup

/-- **The Bruhat decomposition of `GL_n` of a local ring.** Every `g ∈ GL_n(R)` is `x * σ * b` with
`x` in the pro-`p` Iwahori subgroup, `σ` a permutation matrix and `b` upper triangular. -/
theorem exists_mem_iwahoriOne_eq_mul_permutationGL_mul {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} (g : GL (Fin n) R) :
    ∃ x ∈ iwahoriOne (Fin n) R, ∃ σ : Equiv.Perm (Fin n), ∃ b ∈ upperTriangularGroup (Fin n) R,
      g = x * permutationGL σ * b := by
  obtain ⟨σ, hσ⟩ := exists_mem_doubleCoset_permutationGL (map (IsLocalRing.residue R) g)
  obtain ⟨j, hj, b₂, hb₂, h⟩ := (mem_doubleCoset_permutationGL_iff σ).1 hσ
  obtain ⟨b, hb⟩ := UpperTriangularGroup.map_surjective (n := Fin n) (IsLocalRing.residue R)
    IsLocalRing.residue_surjective ⟨b₂, hb₂⟩
  have hb' : map (IsLocalRing.residue R) (b : GL (Fin n) R) = b₂ :=
    (UpperTriangularGroup.coe_map _ _).symm.trans (congrArg Subtype.val hb)
  refine ⟨g * (b : GL (Fin n) R)⁻¹ * (permutationGL σ)⁻¹, ?_, σ, b, b.property, by group⟩
  rw [← comap_generalLinearGroupMap_residue_upperUnitriangularGroup, Subgroup.mem_comap]
  convert unitriangularInversionGroup_le_upperUnitriangularGroup σ hj using 1
  rw [map_mul, map_mul, map_inv, map_inv, map_permutationGL, h, hb']
  group

end Matrix.GeneralLinearGroup
