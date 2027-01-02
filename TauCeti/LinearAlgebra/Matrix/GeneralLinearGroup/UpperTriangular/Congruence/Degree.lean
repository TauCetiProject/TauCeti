/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence

import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Diagonal double-coset degrees for triangular congruence subgroups

Let `I` be an ideal in the Jacobson radical of a commutative ring `R`, and let `f : R →+* S`
be a homomorphism to a commutative ring. For a finite linearly ordered index type `m`, write
`B` and `U` for the images in `GL m S` of the upper-triangular and upper-unitriangular
congruence subgroups modulo `I`. For every invertible diagonal matrix `t` in `GL m S`:

`RingHom.map_upperTriangularCongruenceSubgroup_subset_map_upperUnitriangularCongruenceSubgroup_mul`
gives `B ⊆ U * (t B t⁻¹)`. The same holds for an invertible monomial matrix in place of `t`, by
`RingHom.map_upperTriangularCongruenceSubgroup_subset_mul_of_apply_eq_zero`.

`RingHom.map_upperUnitriangularCongruenceSubgroup_inf_toConjAct_diagGL_smul` gives
`U ∩ t B t⁻¹ = U ∩ t U t⁻¹`.

`RingHom.relIndex_toConjAct_diagGL_smul_map_upperTriangularCongruenceSubgroup` gives
`[B : B ∩ t B t⁻¹] = [U : U ∩ t U t⁻¹]`.

The last equality transfers diagonal double-coset degrees from the upper-unitriangular
level to the upper-triangular level.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §2.
-/

public section

namespace RingHom

open Matrix TauCeti
open scoped Pointwise

variable {m : Type*} [Fintype m] [LinearOrder m] {R S : Type*} [CommRing R] [CommRing S]
  (f : R →+* S) (t : m → Sˣ) {I : Ideal R}

/-- For an ideal in the Jacobson radical, the image of the upper-triangular congruence
subgroup lies in the product of the upper-unitriangular congruence image and the conjugate
of the upper-triangular congruence image by any invertible monomial matrix `w`: for some permutation
`σ` the entry of `w` at `(i, j)` vanishes unless `i = σ j`. -/
theorem map_upperTriangularCongruenceSubgroup_subset_mul_of_apply_eq_zero (hI : I ≤ Ring.jacobson R)
    {w : GL m S} {σ : Equiv.Perm m} (hw : ∀ i j, i ≠ σ j → (w : Matrix m m S) i j = 0) :
    ((upperTriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f) : Set (GL m S)) ⊆
      ((upperUnitriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f) : Set (GL m S)) *
        (↑(ConjAct.toConjAct w •
          (upperTriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f)) :
          Set (GL m S)) := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨u, hu, d, rfl⟩ := exists_eq_mul_diagGL_of_mem_upperTriangularCongruenceSubgroup hI hg
  refine ⟨_, ⟨u, hu, rfl⟩, _, Subgroup.mem_conjAct_smul_iff.2
    ⟨_, diagGL_mem_upperTriangularCongruenceSubgroup (d ∘ σ), ?_⟩, (map_mul _ _ _).symm⟩
  -- Moving a diagonal matrix past `w` permutes the diagonal entries.
  rw [mul_assoc, eq_inv_mul_iff_mul_eq, map_diagGL, map_diagGL]
  ext i j
  rcases eq_or_ne i (σ j) with rfl | hij
  · simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  · simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hw i j hij]

/-- For an ideal in the Jacobson radical, the image of the upper-triangular congruence
subgroup lies in the product of the upper-unitriangular congruence image and the conjugate
of the upper-triangular congruence image by any invertible diagonal matrix. -/
theorem map_upperTriangularCongruenceSubgroup_subset_map_upperUnitriangularCongruenceSubgroup_mul
    (hI : I ≤ Ring.jacobson R) :
    ((upperTriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f) : Set (GL m S)) ⊆
      ((upperUnitriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f) : Set (GL m S)) *
        (↑(ConjAct.toConjAct (GeneralLinearGroup.diagonal t) •
          (upperTriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f)) :
          Set (GL m S)) :=
  f.map_upperTriangularCongruenceSubgroup_subset_mul_of_apply_eq_zero hI (σ := 1) fun i j hij ↦ by
    rw [GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_apply_ne _ (by simpa using hij)]

/-- For an ideal in the Jacobson radical, the diagonal conjugates of the upper-triangular and
upper-unitriangular congruence images cut out the same subgroup inside the latter image. -/
theorem map_upperUnitriangularCongruenceSubgroup_inf_toConjAct_diagGL_smul
    (hI : I ≤ Ring.jacobson R) :
    (upperUnitriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f) ⊓
        ConjAct.toConjAct (GeneralLinearGroup.diagonal t) •
          (upperTriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f) =
      (upperUnitriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f) ⊓
        ConjAct.toConjAct (GeneralLinearGroup.diagonal t) •
          (upperUnitriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f) := by
  refine le_antisymm ?_ (inf_le_inf_left _ (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr
    (Subgroup.map_mono upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup)))
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := Subgroup.mem_inf.mp hx
  refine Subgroup.mem_inf.mpr ⟨hx₁, ?_⟩
  rw [Subgroup.mem_conjAct_smul_iff] at hx₂ ⊢
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hx₁
  obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp hx₂
  -- The diagonal of g gives the required congruence without changing the image of y.
  let M := Matrix.of fun i j ↦ if i = j then g i i else y i j
  obtain ⟨z, hz, hzM⟩ := exists_mem_upperUnitriangularCongruenceSubgroup_coe_eq hI (M := M)
    (fun i j hji ↦ by
      simpa [M, hji.ne'] using
        mem_upperTriangularCongruenceSubgroup_iff.mp hy hji)
    (fun i ↦ by
      simpa [M] using
        (mem_upperUnitriangularCongruenceSubgroup_iff.mp hg).2 i)
  refine Subgroup.mem_map.mpr ⟨z, hz, Eq.trans ?_ he⟩
  ext i j
  rw [GeneralLinearGroup.map_apply, hzM]
  simp only [M, Matrix.of_apply]
  split_ifs with hij
  · subst j
    rw [he, diagGL_inv_mul_mul_apply_self, GeneralLinearGroup.map_apply]
  · rw [GeneralLinearGroup.map_apply]

/-- For an ideal in the Jacobson radical, the images of the upper-triangular and
upper-unitriangular congruence subgroups under any ring homomorphism have equal double-coset
degrees for every invertible diagonal matrix. -/
theorem relIndex_toConjAct_diagGL_smul_map_upperTriangularCongruenceSubgroup
    (hI : I ≤ Ring.jacobson R) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal t) •
          (upperTriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f)).relIndex
        ((upperTriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f)) =
      (ConjAct.toConjAct (GeneralLinearGroup.diagonal t) •
          (upperUnitriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f)).relIndex
        ((upperUnitriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f)) := by
  rw [Subgroup.relIndex_eq_relIndex_of_subset_mul
    (Subgroup.map_mono upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup)
    (f.map_upperTriangularCongruenceSubgroup_subset_map_upperUnitriangularCongruenceSubgroup_mul
      t hI)]
  rw [← Subgroup.inf_relIndex_left,
    f.map_upperUnitriangularCongruenceSubgroup_inf_toConjAct_diagGL_smul t hI,
    Subgroup.inf_relIndex_left]

end RingHom
