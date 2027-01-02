/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.MeasureTheory.Measure.Haar.AffineCoordinate
import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
import TauCeti.NumberTheory.LocalField.Haar.Character
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The conjugation modulus of the intersection of two unipotent radicals

Let `F` be a nonarchimedean local field, and let `N` and `N'` be the groups of block upper
unitriangular matrices in `GL m F` for two rankings `b` and `c` of the indices. This file computes
the factor by which conjugation by a diagonal matrix `t = diag(d)` scales Haar measure on `N ∩ N'`:

`mod_{N ∩ N'}(t) = |∏_{b i < b j, c i < c j} dᵢ / dⱼ|`.

If `b` is the identity of an ordered type of indices and `c = w⁻¹` for a permutation `w`, then `N`
is the group of upper unitriangular matrices and `N'` is `w N w⁻¹`, for the permutation matrix of
`w`. In this case `TauCeti.borelModulusChar_mul_borelModulusChar_comp_perm` compares the product
with the modulus characters of `t` and of `w⁻¹ t w` for the group of upper triangular matrices.

The coordinate `u ↦ u - 1` identifies `N ∩ N'` with the matrices that are strictly block upper
triangular for both rankings. In it, left translation by `u` is the affine map `X ↦ u X + (u - 1)`,
whose linear part has determinant `1` because `u` is unipotent. So additive Haar measure is a Haar
measure on `N ∩ N'`. Conjugation by `t` is the linear map `X ↦ t X t⁻¹` that multiplies the entry at
`(i, j)` by `dᵢ / dⱼ`, and it scales the measure by the absolute value of its determinant.

The unipotent group is given as a subgroup `U` of a subgroup `P` of `GL m F`, so that the result
applies to the subgroups of a parabolic subgroup.

## Main results

* `TauCeti.conjModulus_diagonal_of_mem_iff_mem_inf_unitriangularSubgroup`: the conjugation modulus
  of `N ∩ N'` at a diagonal matrix.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and §6.3.
-/

public section

open MeasureTheory MeasureTheory.Measure Matrix ValuativeRel

namespace TauCeti

variable {m α β : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] [LinearOrder β]

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {b : m → α} {c : m → β}

/-- **The conjugation modulus of `N ∩ N'` at a diagonal matrix.** Let `N` and `N'` be the groups of
block upper unitriangular matrices for two rankings `b` and `c` of the indices, and let `U` be the
subgroup `N ∩ N'` of a group `P` of invertible matrices. Then conjugation by `diag(d)` scales Haar
measure on `U` by `|∏ dᵢ / dⱼ|`, for the product over the pairs with `b i < b j` and `c i < c j`. -/
theorem conjModulus_diagonal_of_mem_iff_mem_inf_unitriangularSubgroup
    {P : Subgroup (GL m F)} {U : Subgroup P} [NonarchimedeanGroup U] [WeaklyLocallyCompactSpace U]
    (hU : ∀ x : P, x ∈ U ↔ (x : GL m F) ∈ unitriangularSubgroup b F ⊓ unitriangularSubgroup c F)
    (hP : unitriangularSubgroup b F ⊓ unitriangularSubgroup c F ≤ P) (d : m → Fˣ)
    {n : Subgroup.normalizer (U : Set P)}
    (hn : ((n : P) : GL m F) = GeneralLinearGroup.diagonal d) :
    U.conjModulus n = normalizedAbsoluteValue F
      ((∏ p : m × m with b p.1 < b p.2 ∧ c p.1 < c p.2, d p.1 * (d p.2)⁻¹ : Fˣ) : F) := by
  let J := strictBlockTriangularSubmodule F b ⊓ strictBlockTriangularSubmodule F c
  let N := unitriangularSubgroup b F ⊓ unitriangularSubgroup c F
  obtain rfl : U = N.subgroupOf P := Subgroup.ext fun x ↦ (hU x).trans Subgroup.mem_subgroupOf.symm
  let e := (Subgroup.subgroupOfContinuousMulEquivOfLe hP).toHomeomorph.trans
    (unitriangularInfHomeomorph F b c)
  have he (u) : (e u : Matrix m m F) = (u : GL m F).val - 1 :=
    coe_unitriangularInfHomeomorph_apply _
  let T (u : N.subgroupOf P) : J →ₗ[F] J :=
    (LinearMap.mulLeft F (u : GL m F).val).restrict fun _ hX ↦
      (Subgroup.mem_subgroupOf.1 u.property).imp
        (fun h ↦ mem_strictBlockTriangularSubmodule.2 <|
          ((mem_unitriangularSubgroup b).1 h).blockTriangular.mul_strictBlockTriangular
            (mem_strictBlockTriangularSubmodule.1 hX.1))
        fun h ↦ mem_strictBlockTriangularSubmodule.2 <|
          ((mem_unitriangularSubgroup c).1 h).blockTriangular.mul_strictBlockTriangular
            (mem_strictBlockTriangularSubmodule.1 hX.2)
  let f : J →ₗ[F] J := (LinearMap.mulLeftRight F ((GeneralLinearGroup.diagonal d).val,
    (GeneralLinearGroup.diagonal d)⁻¹.val)).restrict fun X hX ↦ by
      refine hX.imp (fun hX ↦ ?_) fun hX ↦ ?_ <;>
        exact mem_strictBlockTriangularSubmodule.2 fun i j h ↦ by
          rw [LinearMap.mulLeftRight_apply, coe_diagGL_mul_mul_inv_apply,
            mem_strictBlockTriangularSubmodule.1 hX h, mul_zero, zero_mul]
  have hTX (u) (X : J) : (T u X).val = (u : GL m F).val * X.val :=
    (LinearMap.coe_restrict_apply _ _).trans (LinearMap.mulLeft_apply _ _ _)
  have hfX (X : J) : (f X).val =
      (GeneralLinearGroup.diagonal d).val * X.val * (GeneralLinearGroup.diagonal d)⁻¹.val :=
    (LinearMap.coe_restrict_apply _ _).trans (LinearMap.mulLeftRight_apply _ _ _)
  have hT (u : N.subgroupOf P) : IsNilpotent (LinearMap.mulLeft F (u : GL m F).val - 1) := by
    have h := (isNilpotent_of_apply_eq_zero_of_le (b := b) fun _ _ h ↦
      mem_strictBlockTriangularSubmodule.1 (e u).property.1 h).map (Algebra.lmul F (Matrix m m F))
    rwa [he, map_sub, map_one] at h
  borelize ↥(N.subgroupOf P)
  have h : mulEquivHaarChar ((N.subgroupOf P).normalizerConj n) = distribHaarChar F
      (∏ p : m × m with b p.1 < b p.2 ∧ c p.1 < c p.2, d p.1 * (d p.2)⁻¹ : Fˣ) := by
    refine mulEquivHaarChar_eq_distribHaarChar_of_forall_mul e T
      (fun u ↦ LinearMap.det_eq_one_of_isNilpotent_sub_one
        (Module.End.isNilpotent_restrict_sub_one _ (hT u))) (fun u v ↦ Subtype.ext ?_)
      ((det_strictBlockTriangularInf_eq_prod_of_forall_apply_eq_mul
        (fun i j ↦ ↑(d i * (d j)⁻¹)) fun X i j ↦ by
          rw [hfX, coe_diagGL_mul_mul_inv_apply, Units.val_mul, mul_right_comm]).trans
          (Units.coe_prod _ _).symm)
      fun u ↦ Subtype.ext ?_
    · rw [Submodule.coe_add, hTX]
      simp [he, Matrix.mul_sub]
    · rw [hfX, he, he, ← hn, Subgroup.coe_normalizerConj_apply]
      simp [Matrix.mul_sub, Matrix.sub_mul, -coe_units_inv]
  rw [← Subgroup.conjHaarChar_eq_mulEquivHaarChar, Subgroup.conjHaarChar_eq_conjModulus,
    distribHaarChar_eq_normalizedAbsoluteValue] at h
  exact_mod_cast h

end TauCeti
