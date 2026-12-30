/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.LatticeSeed
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.AdaptedBasis

import Mathlib.LinearAlgebra.Reflection

/-!
# Signed mutation of adapted bases

For an adapted basis of a skew lattice datum, the full exchange matrix
`εᵢⱼ = {eᵢ, eⱼ} dⱼ` can have fractional entries between frozen indices. Each mutable
column is integral and governs the change of basis in the ambient lattice. The
corresponding row governs the change of the weighted basis of the dual sublattice.

We construct both changes with Mathlib's `Module.reflection`. Forgetting the frozen
vectors then intertwines this operation with signed mutation of lattice seeds.
The full matrix undergoes matrix mutation for either choice of sign. The dual
basis formulas describe the resulting change of characters on the cluster torus.

## References

* M. Gross, P. Hacking and S. Keel, *Birational geometry of cluster algebras*,
  §2, (2.3)–(2.4).
* M. Gross, P. Hacking, S. Keel and M. Kontsevich, *Canonical bases for cluster
  algebras*, §1.3 and Appendix A.
-/

public section

noncomputable section

namespace TauCeti.SkewLatticeDatum.AdaptedBasis

variable {N I : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  {d : SkewLatticeDatum N} (B : d.AdaptedBasis I)

/-- The lattice seed obtained by retaining just the unfrozen basis vectors. -/
def toLatticeSeed : d.LatticeSeed B.unfrozenIndex where
  vec := B.unfrozenBasis
  weight i := B.weight i
  weight_pos i := B.weight_pos i
  weight_smul_mem i := by rw [unfrozenBasis_apply]; exact B.weight_smul_basis_mem i

@[simp]
theorem toLatticeSeed_vec (i : B.unfrozenIndex) :
    B.toLatticeSeed.vec i = B.unfrozenBasis i := (rfl)

@[simp]
theorem toLatticeSeed_weight (i : B.unfrozenIndex) :
    B.toLatticeSeed.weight i = B.weight i := (rfl)

/-- The full rational matrix in lattice convention, including the frozen block. -/
def exchangeMatrix : Matrix I I ℚ :=
  Matrix.of fun i j ↦ d.form (B.basis i) (B.basis j) * B.weight j

theorem exchangeMatrix_apply (i j : I) :
    B.exchangeMatrix i j = d.form (B.basis i) (B.basis j) * B.weight j := (rfl)

/-- Pairing the ambient basis with the weighted basis gives the exchange matrix. -/
theorem form_basis_dualSublatticeBasis (i j : I) :
    d.form (B.basis i) (B.dualSublatticeBasis j) = B.exchangeMatrix i j := by
  simp [exchangeMatrix_apply, mul_comm]

/-- The weights skew-symmetrize the full exchange matrix. -/
theorem isSkewSymmetrizer_exchangeMatrix :
    B.exchangeMatrix.IsSkewSymmetrizer (fun i ↦ (B.weight i : ℚ)) where
  pos i := Nat.cast_pos.mpr (B.weight_pos i)
  mul_apply i j := by
    rw [exchangeMatrix_apply, exchangeMatrix_apply, d.form_skew (B.basis i)]
    ring

@[simp]
theorem exchangeMatrix_apply_self (i : I) : B.exchangeMatrix i i = 0 :=
  B.isSkewSymmetrizer_exchangeMatrix.apply_self i

/-- Entries incident to a mutable index are integral. -/
theorem intCast_num_exchangeMatrix {i j : I} (h : i ∈ B.unfrozenIndex ∨ j ∈ B.unfrozenIndex) :
    ((B.exchangeMatrix i j).num : ℚ) = B.exchangeMatrix i j := by
  rw [exchangeMatrix_apply, Rat.intCast_num_of_den_eq_one (B.form_basis_mul_weight_den_eq_one h)]

/-- The mutable block is the exchange matrix of the underlying lattice seed. -/
theorem intCast_toLatticeSeed_exchangeMatrix_apply (i j : B.unfrozenIndex) :
    (B.toLatticeSeed.exchangeMatrix i j : ℚ) = B.exchangeMatrix i j := by
  rw [LatticeSeed.intCast_exchangeMatrix_apply]
  simp [exchangeMatrix_apply]

variable (k : B.unfrozenIndex) (σ : ℤˣ)

/-- Weighted column coefficients for mutation are the corresponding row coefficients
with the opposite sign, including at frozen indices. -/
private theorem weight_mul_posPart_num_exchangeMatrix (i : I) :
    (B.weight i : ℤ) * ((σ : ℤ) * (B.exchangeMatrix i k).num)⁺ =
      B.weight k * (-((σ : ℤ) * (B.exchangeMatrix k i).num))⁺ := by
  apply Int.cast_injective (α := ℚ)
  simp only [posPart_def, Int.cast_mul, Int.cast_natCast, Int.cast_max, Int.cast_zero,
    Int.cast_neg, B.intCast_num_exchangeMatrix (.inr k.property),
    B.intCast_num_exchangeMatrix (.inl k.property)]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa [posPart_def, negPart_def] using B.isSkewSymmetrizer_exchangeMatrix.mul_posPart i k
  · simpa [posPart_def, negPart_def] using B.isSkewSymmetrizer_exchangeMatrix.mul_negPart i k

section Mutation

variable [DecidableEq I]

/-- The change of basis at a fixed seed as an involutive linear map on the ambient
lattice. It need not preserve the skew form. -/
def mutationEquiv : N ≃ₗ[ℤ] N :=
  Module.reflection (x := B.basis k)
    (f := B.basis.constr ℤ fun i ↦
      if i = k.val then 2 else -((σ : ℤ) * (B.exchangeMatrix i k).num)⁺)
    (by simp [Module.Basis.constr_basis])

@[simp]
theorem mutationEquiv_symm : (B.mutationEquiv k σ).symm = B.mutationEquiv k σ :=
  Module.reflection_symm _

@[simp]
theorem mutationEquiv_basis_self : B.mutationEquiv k σ (B.basis k) = -B.basis k :=
  Module.reflection_apply_self _

/-- On every other basis vector the reflection adds a multiple of the pivot vector. -/
theorem mutationEquiv_basis_of_ne {i : I} (hi : i ≠ k.val) :
    B.mutationEquiv k σ (B.basis i) =
      B.basis i + ((σ : ℤ) * (B.exchangeMatrix i k).num)⁺ • B.basis k := by
  simp [mutationEquiv, Module.reflection_apply, Module.Basis.constr_basis, hi]

private theorem weight_smul_mutationEquiv_basis_of_ne {i : I} (hi : i ≠ k.val) :
    B.weight i • B.mutationEquiv k σ (B.basis i) =
      B.weight i • B.basis i +
        (-((σ : ℤ) * (B.exchangeMatrix k i).num))⁺ • (B.weight k • B.basis k) := by
  rw [B.mutationEquiv_basis_of_ne k σ hi, smul_add]
  congr 1
  rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul,
    B.weight_mul_posPart_num_exchangeMatrix k σ i, mul_comm]

private theorem map_mutationEquiv_eq {P : Submodule ℤ N}
    (h : P.map (B.mutationEquiv k σ).toLinearMap ≤ P) :
    P.map (B.mutationEquiv k σ).toLinearMap = P := by
  refine le_antisymm h ?_
  rwa [Submodule.map_le_iff_le_comap, Submodule.comap_equiv_eq_map_symm,
    mutationEquiv_symm] at h

private theorem span_mutation_unfrozen :
    Submodule.span ℤ (B.basis.map (B.mutationEquiv k σ) '' B.unfrozenIndex) = d.unfrozen := by
  rw [Module.Basis.coe_map, Set.image_comp, ← LinearEquiv.coe_toLinearMap,
    ← Submodule.map_span, B.span_unfrozen]
  apply B.map_mutationEquiv_eq
  rw [mutationEquiv, ← Module.End.mem_invtSubmodule_iff_map_le]
  exact Submodule.mem_invtSubmodule_reflection_of_mem _ _
    ((B.basis_mem_unfrozen_iff k).mpr k.property)

private theorem span_mutation_dualSublattice :
    Submodule.span ℤ (Set.range fun i ↦ B.weight i • B.basis.map (B.mutationEquiv k σ) i) =
      d.dualSublattice := by
  simp_rw [Module.Basis.map_apply, ← map_nsmul]
  rw [← LinearEquiv.coe_toLinearMap,
    Set.range_comp' (B.mutationEquiv k σ).toLinearMap (fun i ↦ B.weight i • B.basis i),
    ← Submodule.map_span, B.span_dualSublattice]
  apply B.map_mutationEquiv_eq
  rw [← B.span_dualSublattice, Submodule.map_span_le, B.span_dualSublattice]
  rintro _ ⟨i, rfl⟩
  rw [LinearEquiv.coe_toLinearMap, map_nsmul]
  obtain rfl | hi := eq_or_ne i k.val
  · simp
  rw [B.weight_smul_mutationEquiv_basis_of_ne k σ hi]
  exact add_mem (B.weight_smul_basis_mem i)
    (d.dualSublattice.smul_mem _ (B.weight_smul_basis_mem k))

/-- Signed mutation acts on the entire basis, preserving the unfrozen index set
and all weights. The index set stays definitionally the same for successive mutations. -/
@[expose, implicit_reducible]
def mutation : d.AdaptedBasis I where
  basis := B.basis.map (B.mutationEquiv k σ)
  unfrozenIndex := B.unfrozenIndex
  span_unfrozen := by exact B.span_mutation_unfrozen k σ
  weight := B.weight
  weight_pos := B.weight_pos
  span_dualSublattice := by exact B.span_mutation_dualSublattice k σ

@[simp]
theorem mutation_unfrozenIndex : (B.mutation k σ).unfrozenIndex = B.unfrozenIndex := (rfl)

@[simp]
theorem mutation_weight : (B.mutation k σ).weight = B.weight := (rfl)

theorem mutation_basis : (B.mutation k σ).basis = B.basis.map (B.mutationEquiv k σ) := (rfl)

@[simp]
theorem mutation_basis_self : (B.mutation k σ).basis k = -B.basis k := by
  rw [mutation_basis, Module.Basis.map_apply, mutationEquiv_basis_self]

/-- The signed column rule for a nonpivot vector, including any frozen vector. -/
theorem mutation_basis_of_ne {i : I} (hi : i ≠ k.val) :
    (B.mutation k σ).basis i =
      B.basis i + ((σ : ℤ) * (B.exchangeMatrix i k).num)⁺ • B.basis k := by
  rw [mutation_basis, Module.Basis.map_apply, B.mutationEquiv_basis_of_ne k σ hi]

/-- The weighted vector in the mutated direction changes sign. -/
@[simp]
theorem mutation_dualSublatticeBasis_self :
    (B.mutation k σ).dualSublatticeBasis k = -B.dualSublatticeBasis k := by
  apply Subtype.ext
  simp

/-- Off the pivot the weighted basis changes by the signed positive part of the
pivot row, with the opposite sign to that used on the ambient basis. -/
theorem mutation_dualSublatticeBasis_of_ne {i : I} (hi : i ≠ k.val) :
    (B.mutation k σ).dualSublatticeBasis i = B.dualSublatticeBasis i +
      (-((σ : ℤ) * (B.exchangeMatrix k i).num))⁺ • B.dualSublatticeBasis k := by
  apply Subtype.ext
  simp only [dualSublatticeBasis_apply, mutation_weight, mutation_basis, Module.Basis.map_apply,
    Submodule.coe_add, Submodule.coe_smul, B.weight_smul_mutationEquiv_basis_of_ne k σ hi]

/-- Forgetting the frozen vectors commutes with signed mutation. -/
@[simp]
theorem toLatticeSeed_mutation :
    (B.mutation k σ).toLatticeSeed = B.toLatticeSeed.mutation k σ := by
  refine LatticeSeed.ext (funext fun (i : B.unfrozenIndex) ↦ Subtype.ext ?_) (by funext i; simp)
  obtain rfl | hi := eq_or_ne i k
  · simp
  have hnum : (B.exchangeMatrix i k).num = B.toLatticeSeed.exchangeMatrix i k := by
    rw [← B.intCast_toLatticeSeed_exchangeMatrix_apply i k, Rat.num_intCast]
  rw [LatticeSeed.mutation_vec_of_ne _ _ _ hi]
  simp [B.mutation_basis_of_ne k σ (Subtype.val_injective.ne hi), hnum]

/-- The full exchange matrix mutates by the same rule as the mutable block, for
either sign, even at pairs of frozen indices. -/
theorem exchangeMatrix_mutation :
    (B.mutation k σ).exchangeMatrix =
      matrixMutation (Function.Embedding.refl I) B.exchangeMatrix k.val := by
  ext i j
  obtain rfl | hi := eq_or_ne i k.val
  · obtain rfl | hj := eq_or_ne j k.val
    · simp
    simp [exchangeMatrix_apply, B.mutation_basis_of_ne k σ hj]
  obtain rfl | hj := eq_or_ne j k.val
  · simp [exchangeMatrix_apply, B.mutation_basis_of_ne k σ hi]
  have hσ : -((σ : ℤ) : ℚ) = 1 ∨ -((σ : ℤ) : ℚ) = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rw [matrixMutation_apply_of_ne_eq_signed (by simpa using hi) hj hσ,
    ← form_basis_dualSublatticeBasis, B.mutation_basis_of_ne k σ hi,
    B.mutation_dualSublatticeBasis_of_ne k σ hj]
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_zsmul, LinearMap.add_apply,
    LinearMap.smul_apply, zsmul_eq_mul, form_basis_dualSublatticeBasis, exchangeMatrix_apply_self,
    mul_zero, add_zero, posPart_def, Int.cast_max, Int.cast_mul, Int.cast_zero, Int.cast_neg,
    B.intCast_num_exchangeMatrix (.inr k.property), B.intCast_num_exchangeMatrix (.inl k.property),
    Function.Embedding.refl_apply, neg_neg, neg_mul]
  ring

/-- Mutation negates the entire pivot column, including frozen rows. -/
@[simp]
theorem exchangeMatrix_mutation_apply_right_self (i : I) :
    (B.mutation k σ).exchangeMatrix i k = -B.exchangeMatrix i k := by
  rw [exchangeMatrix_mutation, matrixMutation_apply_col]

/-- Mutation negates the entire pivot row, including frozen columns. -/
@[simp]
theorem exchangeMatrix_mutation_apply_left_self (j : I) :
    (B.mutation k σ).exchangeMatrix k j = -B.exchangeMatrix k j := by
  rw [exchangeMatrix_mutation]
  exact matrixMutation_apply_row (row := Function.Embedding.refl I) j

/-- Signed mutations with opposite signs are inverse on the entire adapted basis. -/
@[simp]
theorem mutation_mutation_neg : (B.mutation k σ).mutation k (-σ) = B := by
  refine AdaptedBasis.ext (Module.Basis.eq_of_apply_eq fun i ↦ ?_)
  obtain rfl | hi := eq_or_ne i k.val
  · simp
  rw [(B.mutation k σ).mutation_basis_of_ne k (-σ) hi, exchangeMatrix_mutation_apply_right_self,
    B.mutation_basis_of_ne k σ hi, mutation_basis_self]
  simp

/-- Mutation fixes each character of the dual basis away from the pivot. -/
@[simp]
theorem mutation_dualBasis_dualSublatticeBasis_of_ne {i : I} (hi : i ≠ k.val) :
    letI := B.finite_index
    (B.mutation k σ).dualSublatticeBasis.dualBasis i = B.dualSublatticeBasis.dualBasis i := by
  have := B.finite_index
  refine (B.mutation k σ).dualSublatticeBasis.ext fun j ↦ ?_
  rw [Module.Basis.dualBasis_apply_self]
  obtain rfl | hj := eq_or_ne j k.val
  · simp [hi.symm]
  rw [B.mutation_dualSublatticeBasis_of_ne k σ hj]
  simp [Finsupp.single_apply, hi.symm, eq_comm]

/-- The new pivot character is the negative of the old one plus the other
characters weighted by the opposite signed part of the pivot row. -/
theorem mutation_dualBasis_dualSublatticeBasis_self :
    letI := B.finite_index
    letI := Fintype.ofFinite I
    (B.mutation k σ).dualSublatticeBasis.dualBasis k =
      -B.dualSublatticeBasis.dualBasis k +
        ∑ i, (-((σ : ℤ) * (B.exchangeMatrix k i).num))⁺ • B.dualSublatticeBasis.dualBasis i := by
  refine (B.mutation k σ).dualSublatticeBasis.ext fun j ↦ ?_
  rw [Module.Basis.dualBasis_apply_self]
  obtain rfl | hj := eq_or_ne j k.val
  · simp [LinearMap.sum_apply, Finsupp.single_apply]
  rw [B.mutation_dualSublatticeBasis_of_ne k σ hj, map_add, map_zsmul]
  simp [LinearMap.sum_apply, Finsupp.single_apply, hj]

end Mutation

end TauCeti.SkewLatticeDatum.AdaptedBasis
