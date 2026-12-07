/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MaximalMinor

/-!
# Kernel coordinates from an invertible maximal minor

If the columns selected by an injection `s` form an invertible square matrix `B`, restriction
to the other columns identifies the kernel of `A` with a coordinate module. The inverse
extends the free coordinates by zero and subtracts the basic solution of their image under `A`.
The resulting basis consists of the vectors `e_j - extend s (B⁻¹ *ᵥ A.col j) 0`.

Over `ℤ`, invertibility means determinant `±1`, so this is a basis of the entire integer
kernel, rather than only a basis after extending scalars. It supplies the lattice directions
at basic solutions of vector-partition polyhedra. No positivity or nondegeneracy of the
basic solution is needed for the kernel coordinate construction.

## References

* M. Beck, C. Haase, and F. Sottile, *Formulas of Brion, Lawrence, and Varchenko on rational
  generating functions for cones*, Math. Intelligencer **31** (2009), 9–17.
-/

public section

open Function

namespace Matrix

variable {κ ι R : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [CommRing R]

/-- Restriction to the columns outside an invertible maximal minor identifies the kernel with
the module of free coordinates. -/
noncomputable def kerEquivOfIsUnitDetSubmatrix (A : Matrix κ ι R) (s : κ ↪ ι)
    (hA : IsUnit (A.submatrix id s).det) :
    LinearMap.ker A.mulVecLin ≃ₗ[R] (↥(Set.range s)ᶜ → R) := by
  classical
  let f := (LinearMap.funLeft R R (Subtype.val : ↥(Set.range s)ᶜ → ι)).comp
    (LinearMap.ker A.mulVecLin).subtype
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact (Submodule.disjoint_def.mp (A.isCompl_ker_mulVecLin_ker_funLeft s.injective hA).disjoint)
      (x - y).val (x - y).property (by
        rw [LinearMap.mem_ker]
        exact sub_eq_zero.mpr hxy)
  · intro t
    let v : ι → R := extend Subtype.val t 0
    let w : ι → R := extend s ((A.submatrix id s)⁻¹ *ᵥ (A *ᵥ v)) 0
    have hw : A *ᵥ w = A *ᵥ v := mulVec_extend_zero_nonsing_inv_mulVec A s.injective hA _
    refine ⟨⟨v - w, by simp [LinearMap.mem_ker, mulVec_sub, hw]⟩, ?_⟩
    ext j
    simp [f, v, w, extend_apply' _ _ _ j.property]

/-- Kernel coordinates are the original entries in the nonbasic columns. -/
@[simp]
theorem kerEquivOfIsUnitDetSubmatrix_apply (A : Matrix κ ι R) (s : κ ↪ ι)
    (hA : IsUnit (A.submatrix id s).det)
    (x : LinearMap.ker A.mulVecLin) (j : ↥(Set.range s)ᶜ) :
    A.kerEquivOfIsUnitDetSubmatrix s hA x j = x.val j := (rfl)

/-- The inverse coordinate map subtracts the basic solution from the zero extension of the free
coordinates. -/
theorem coe_kerEquivOfIsUnitDetSubmatrix_symm (A : Matrix κ ι R) (s : κ ↪ ι)
    (hA : IsUnit (A.submatrix id s).det) (t : ↥(Set.range s)ᶜ → R) :
    ((A.kerEquivOfIsUnitDetSubmatrix s hA).symm t : ι → R) =
      extend Subtype.val t 0 -
        extend s ((A.submatrix id s)⁻¹ *ᵥ (A *ᵥ extend Subtype.val t 0)) 0 := by
  classical
  have hx : A *ᵥ (extend Subtype.val t 0 -
      extend s ((A.submatrix id s)⁻¹ *ᵥ (A *ᵥ extend Subtype.val t 0)) 0) = 0 := by
    rw [mulVec_sub, mulVec_extend_zero_nonsing_inv_mulVec A s.injective hA, sub_self]
  have h := (A.kerEquivOfIsUnitDetSubmatrix s hA).injective (a₁ :=
    (A.kerEquivOfIsUnitDetSubmatrix s hA).symm t) (a₂ := ⟨_, hx⟩) (by
      ext j
      simpa [extend_apply' _ _ _ j.property] using
        congrFun ((A.kerEquivOfIsUnitDetSubmatrix s hA).apply_symm_apply t) j)
  exact congrArg Subtype.val h

/-- An invertible maximal minor determines a basis of the kernel, indexed by its nonbasic
columns. For integer matrices this is an integral lattice basis. -/
noncomputable def kernelBasisOfIsUnitDetSubmatrix (A : Matrix κ ι R) (s : κ ↪ ι)
    (hA : IsUnit (A.submatrix id s).det) :
    Module.Basis ↥(Set.range s)ᶜ R (LinearMap.ker A.mulVecLin) :=
  Module.Basis.ofEquivFun (A.kerEquivOfIsUnitDetSubmatrix s hA)

/-- The coefficients in the kernel basis are the entries in the nonbasic columns. -/
@[simp]
theorem kernelBasisOfIsUnitDetSubmatrix_repr (A : Matrix κ ι R) (s : κ ↪ ι)
    (hA : IsUnit (A.submatrix id s).det)
    (x : LinearMap.ker A.mulVecLin) (j : ↥(Set.range s)ᶜ) :
    (A.kernelBasisOfIsUnitDetSubmatrix s hA).repr x j = x.val j :=
  Module.Basis.ofEquivFun_repr_apply _ _ _

/-- The kernel basis vector associated to column `j` is the standard basis vector at `j` minus
the basic solution of that column of `A`. -/
@[simp]
theorem coe_kernelBasisOfIsUnitDetSubmatrix [DecidableEq ι] (A : Matrix κ ι R) (s : κ ↪ ι)
    (hA : IsUnit (A.submatrix id s).det) (j : ↥(Set.range s)ᶜ) :
    (A.kernelBasisOfIsUnitDetSubmatrix s hA j : ι → R) =
      Pi.single j.val 1 - extend s ((A.submatrix id s)⁻¹ *ᵥ A.col j.val) 0 := by
  classical
  rw [kernelBasisOfIsUnitDetSubmatrix, Module.Basis.coe_ofEquivFun,
    coe_kerEquivOfIsUnitDetSubmatrix_symm]
  have hext : extend Subtype.val (Pi.single j 1) (0 : ι → R) = Pi.single j.val 1 := by
    ext i
    by_cases hi : i ∈ (Set.range s)ᶜ
    · simp [Pi.single_apply]
    · have hij : i ≠ j.val := fun h => hi (h.symm ▸ j.property)
      rw [extend_apply' _ _ _ (fun ⟨k, hk⟩ => hi (hk ▸ k.property))]
      simp [hij]
  rw [hext, mulVec_single_one]

open Classical in
/-- Every solution is the basic solution plus the unique kernel combination whose coefficients
are its nonbasic entries. In particular this formula parametrizes all integer solutions when
the chosen minor is unimodular. -/
theorem mulVec_eq_iff_eq_add_sum_kernelBasis (A : Matrix κ ι R) (s : κ ↪ ι)
    (hA : IsUnit (A.submatrix id s).det) (b : κ → R) (x : ι → R) :
    A *ᵥ x = b ↔ x = extend s ((A.submatrix id s)⁻¹ *ᵥ b) 0 +
      ∑ j : ↥(Set.range s)ᶜ, x j.val • (A.kernelBasisOfIsUnitDetSubmatrix s hA j : ι → R) := by
  classical
  let v : ι → R := extend s ((A.submatrix id s)⁻¹ *ᵥ b) 0
  have hv : A *ᵥ v = b := mulVec_extend_zero_nonsing_inv_mulVec A s.injective hA b
  constructor
  · intro hx
    let z : LinearMap.ker A.mulVecLin := ⟨x - v, by
      simp [LinearMap.mem_ker, mulVec_sub, hx, hv]⟩
    have hz := congrArg (fun z : LinearMap.ker A.mulVecLin => (z : ι → R))
      ((A.kernelBasisOfIsUnitDetSubmatrix s hA).sum_repr z)
    have hvj (j : ↥(Set.range s)ᶜ) : v j = 0 := extend_apply' _ _ _ j.property
    simp only [Submodule.coe_sum, Submodule.coe_smul,
      kernelBasisOfIsUnitDetSubmatrix_repr, z, Pi.sub_apply, hvj, sub_zero] at hz
    exact (sub_eq_iff_eq_add'.mp hz.symm)
  · intro hx
    rw [hx, mulVec_add, hv]
    have hzero (j : ↥(Set.range s)ᶜ) :
        A *ᵥ (A.kernelBasisOfIsUnitDetSubmatrix s hA j : ι → R) = 0 :=
      (A.kernelBasisOfIsUnitDetSubmatrix s hA j).property
    simp only [mulVec_sum, mulVec_smul, hzero, smul_zero, Finset.sum_const_zero, add_zero]

end Matrix
