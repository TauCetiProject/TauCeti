/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Lift

/-!
# The Bruhat decomposition of `GL_n` of a local ring

Let `R` be a local ring. The Bruhat decomposition of `GL_n` of the residue field lifts to `R`: every
element of `GL_n(R)` is the product of an element of the pro-`p` Iwahori subgroup, a permutation
matrix and an upper triangular matrix over `R`. The diagonal matrices are part of the third factor,
so that the first one can be taken unipotent modulo the maximal ideal.

## Main result

* `TauCeti.exists_mem_iwahoriOne_eq_mul_permutationGL_mul`
-/

public section

open Matrix

namespace TauCeti

/-- **The Bruhat decomposition of `GL_n` of a local ring.** Every `g ∈ GL_n(R)` is `x * σ * b` with
`x` in the pro-`p` Iwahori subgroup, `σ` a permutation matrix and `b` upper triangular. -/
theorem exists_mem_iwahoriOne_eq_mul_permutationGL_mul {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} (g : GL (Fin n) R) :
    ∃ x ∈ iwahoriOne (Fin n) R, ∃ σ : Equiv.Perm (Fin n), ∃ b ∈ upperTriangularGroup (Fin n) R,
      g = x * permutationGL σ * b := by
  obtain ⟨σ, hσ⟩ := exists_mem_doubleCoset_permutationGL
    (GeneralLinearGroup.map (IsLocalRing.residue R) g)
  obtain ⟨b₁, hb₁, b₂, hb₂, h⟩ := DoubleCoset.mem_doubleCoset.1 hσ
  -- over the residue field, move the diagonal part of `b₁` to the right of the permutation matrix
  set t := GeneralLinearGroup.diagonal (UpperTriangularGroup.diag ⟨b₁, hb₁⟩)
  have hu : b₁ * t⁻¹ ∈ upperUnitriangularGroup (Fin n) (IsLocalRing.ResidueField R) :=
    (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff ⟨b₁, hb₁⟩ _).2 rfl
  have ht : (permutationGL σ)⁻¹ * t * permutationGL σ ∈
      upperTriangularGroup (Fin n) (IsLocalRing.ResidueField R) := by
    have := permutationGL_mul_diagGL_mul_inv σ⁻¹ (UpperTriangularGroup.diag ⟨b₁, hb₁⟩)
    rw [map_inv, inv_inv] at this
    rw [this]
    exact diagGL_mem_upperTriangularGroup _
  obtain ⟨b, hb⟩ := UpperTriangularGroup.map_surjective (n := Fin n) (IsLocalRing.residue R)
    IsLocalRing.residue_surjective ⟨_, mul_mem ht hb₂⟩
  have hb' : GeneralLinearGroup.map (IsLocalRing.residue R) (b : GL (Fin n) R) =
      (permutationGL σ)⁻¹ * t * permutationGL σ * b₂ :=
    (UpperTriangularGroup.coe_map _ _).symm.trans (congrArg Subtype.val hb)
  refine ⟨g * (b : GL (Fin n) R)⁻¹ * (permutationGL σ)⁻¹, ?_, σ, b, b.property, by group⟩
  rw [← comap_generalLinearGroupMap_residue_upperUnitriangularGroup, Subgroup.mem_comap]
  convert hu using 1
  rw [map_mul, map_mul, map_inv, map_inv, map_permutationGL, h, hb']
  group

end TauCeti
