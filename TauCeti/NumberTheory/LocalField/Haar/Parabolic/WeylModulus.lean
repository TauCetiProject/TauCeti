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

section Determinant

variable {R : Type*} [CommRing R]

/-- The coordinates of a matrix that is strictly block upper triangular for two rankings `b` and
`c`: the entries at the pairs `(i, j)` with `b i < b j` and `c i < c j`. -/
private noncomputable def infStrictBlockTriangularEquiv (b : m → α) (c : m → β) :
    ↥(strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c) ≃ₗ[R]
      ({p : m × m // b p.1 < b p.2 ∧ c p.1 < c p.2} → R) :=
  let e : Matrix m m R ≃ₗ[R] (m × m → R) :=
    (Matrix.ofLinearEquiv R).symm.trans (LinearEquiv.curry R R m m).symm
  let I : Set (m × m) := {p | b p.1 < b p.2 ∧ c p.1 < c p.2}
  have h : strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c =
      (⨅ p ∈ Iᶜ, LinearMap.ker (LinearMap.proj p : (m × m → R) →ₗ[R] R)).comap e.toLinearMap := by
    ext X
    simp only [Submodule.mem_inf, mem_strictBlockTriangularSubmodule, Submodule.mem_comap,
      Submodule.mem_iInf, LinearMap.mem_ker]
    refine ⟨fun h p hp ↦ ?_, fun h ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
    · obtain hp | hp := not_and_or.1 hp
      · exact h.1 (not_lt.1 hp)
      · exact h.2 (not_lt.1 hp)
    · exact h (i, j) fun h' ↦ hij.not_gt h'.1
    · exact h (i, j) fun h' ↦ hij.not_gt h'.2
  have : DecidablePred (· ∈ I) := fun p ↦ inferInstanceAs (Decidable (_ ∧ _))
  (LinearEquiv.ofEq _ _ h).trans <| (e.ofSubmodule' _).trans <|
    LinearMap.iInfKerProjEquiv R (fun _ ↦ R) disjoint_compl_right (Set.union_compl_self I).ge

omit [Fintype m] [DecidableEq m] in
/-- The coordinates of a matrix are its entries. -/
private theorem infStrictBlockTriangularEquiv_apply {b : m → α} {c : m → β}
    (X : ↥(strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c))
    (p : {p : m × m // b p.1 < b p.2 ∧ c p.1 < c p.2}) :
    infStrictBlockTriangularEquiv b c X p = X.val p.val.1 p.val.2 :=
  -- Mathlib defines `LinearMap.iInfKerProjEquiv` as the restriction of a function to `I`, but it
  -- has no lemma for its values.
  rfl

omit [DecidableEq m] in
/-- The determinant of `X ↦ diag(d) X diag(d)⁻¹` on the matrices that are strictly block upper
triangular for both `b` and `c`. -/
private theorem det_eq_prod_of_forall_apply_eq {b : m → α} {c : m → β} (d : m → Rˣ)
    {f : Module.End R ↥(strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c)}
    (hf : ∀ X i j, (f X).val i j = d i * X.val i j * ↑(d j)⁻¹) :
    LinearMap.det f =
      ((∏ p : m × m with b p.1 < b p.2 ∧ c p.1 < c p.2, d p.1 * (d p.2)⁻¹ : Rˣ) : R) := by
  classical
  let e := infStrictBlockTriangularEquiv (R := R) b c
  have h : e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap =
      (Matrix.diagonal fun p : {p : m × m // b p.1 < b p.2 ∧ c p.1 < c p.2} ↦
        ((d p.val.1 * (d p.val.2)⁻¹ : Rˣ) : R)).mulVecLin := by
    refine LinearMap.ext fun x ↦ funext fun p ↦ ?_
    obtain ⟨X, rfl⟩ := e.surjective x
    simp only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      infStrictBlockTriangularEquiv_apply, hf, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal,
      Units.val_mul]
    ring
  rw [← LinearMap.det_conj f e, h, Matrix.det_mulVecLin, Matrix.det_diagonal, Units.coe_prod]
  exact (Finset.prod_subtype (Finset.univ.filter fun p : m × m ↦ b p.1 < b p.2 ∧ c p.1 < c p.2)
    (fun p ↦ Finset.mem_filter_univ p) fun p ↦ ((d p.1 * (d p.2)⁻¹ : Rˣ) : R)).symm

/-- Left multiplication by a matrix that is block upper unitriangular for both `b` and `c` preserves
the matrices that are strictly block upper triangular for both. -/
private theorem mul_mem_strictBlockTriangularSubmodule_inf {b : m → α} {c : m → β}
    {g : GL m R} (hg : g ∈ unitriangularSubgroup b R ⊓ unitriangularSubgroup c R) {X : Matrix m m R}
    (hX : X ∈ strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c) :
    g.val * X ∈ strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c :=
  ⟨mem_strictBlockTriangularSubmodule.2 <|
      ((mem_unitriangularSubgroup _).1 hg.1).blockTriangular.mul_strictBlockTriangular
        (mem_strictBlockTriangularSubmodule.1 hX.1),
    mem_strictBlockTriangularSubmodule.2 <|
      ((mem_unitriangularSubgroup _).1 hg.2).blockTriangular.mul_strictBlockTriangular
        (mem_strictBlockTriangularSubmodule.1 hX.2)⟩

end Determinant

section Modulus

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {b : m → α} {c : m → β}

private theorem sub_one_mem {g : GL m F} (hg : g ∈ unitriangularSubgroup b F) :
    g.val - 1 ∈ strictBlockTriangularSubmodule F b := by
  simpa using (unitriangularHomeomorph F b ⟨g, hg⟩).property

/-- The coordinate `u ↦ u - 1` on the matrices that are block upper unitriangular for two rankings
`b` and `c`, in a subgroup `P` of `GL m F`. -/
private def infUnitriangularHomeomorph {P : Subgroup (GL m F)} {U : Subgroup P}
    (hU : ∀ x : P, x ∈ U ↔ (x : GL m F) ∈ unitriangularSubgroup b F ⊓ unitriangularSubgroup c F)
    (hP : unitriangularSubgroup b F ⊓ unitriangularSubgroup c F ≤ P) :
    U ≃ₜ ↥(strictBlockTriangularSubmodule F b ⊓ strictBlockTriangularSubmodule F c) where
  toFun u := ⟨(u : GL m F).val - 1, sub_one_mem ((hU u).1 u.property).1,
    sub_one_mem ((hU u).1 u.property).2⟩
  invFun X :=
    have h : ((unitriangularHomeomorph F b).symm ⟨X, X.property.1⟩ : GL m F) ∈
        unitriangularSubgroup b F ⊓ unitriangularSubgroup c F :=
      ⟨Subtype.property _, by
        rw [show ((unitriangularHomeomorph F b).symm ⟨X, X.property.1⟩ : GL m F) =
          (unitriangularHomeomorph F c).symm ⟨X, X.property.2⟩ from Units.ext (by simp)]
        exact Subtype.property _⟩
    ⟨⟨_, hP h⟩, (hU _).2 h⟩
  left_inv u := Subtype.ext <| Subtype.ext <| Units.ext <| by simp
  right_inv X := Subtype.ext <| by simp
  continuous_toFun := ((Units.continuous_val.comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).sub continuous_const).subtype_mk _
  continuous_invFun := ((continuous_subtypeVal.comp
    ((unitriangularHomeomorph F b).symm.continuous.comp
      (continuous_subtypeVal.subtype_mk _))).subtype_mk _).subtype_mk _

/-- The coordinate of a matrix `u` is `u - 1`. -/
private theorem coe_infUnitriangularHomeomorph_apply {P : Subgroup (GL m F)} {U : Subgroup P}
    (hU : ∀ x : P, x ∈ U ↔ (x : GL m F) ∈ unitriangularSubgroup b F ⊓ unitriangularSubgroup c F)
    (hP : unitriangularSubgroup b F ⊓ unitriangularSubgroup c F ≤ P) (u : U) :
    (infUnitriangularHomeomorph hU hP u : Matrix m m F) = (u : GL m F).val - 1 :=
  -- This is the definition of `infUnitriangularHomeomorph`.
  rfl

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
  let T (u : U) : J →ₗ[F] J :=
    (LinearMap.mulLeft F (u : GL m F).val).restrict fun _ hX ↦
      mul_mem_strictBlockTriangularSubmodule_inf ((hU u).1 u.property) hX
  let f : J →ₗ[F] J := (LinearMap.mulLeftRight F ((GeneralLinearGroup.diagonal d).val,
    (GeneralLinearGroup.diagonal d)⁻¹.val)).restrict fun X hX ↦
      ⟨mem_strictBlockTriangularSubmodule.2 fun i j h ↦ by
          rw [LinearMap.mulLeftRight_apply, coe_diagGL_mul_mul_inv_apply,
            mem_strictBlockTriangularSubmodule.1 hX.1 h, mul_zero, zero_mul],
        mem_strictBlockTriangularSubmodule.2 fun i j h ↦ by
          rw [LinearMap.mulLeftRight_apply, coe_diagGL_mul_mul_inv_apply,
            mem_strictBlockTriangularSubmodule.1 hX.2 h, mul_zero, zero_mul]⟩
  have hTX (u : U) (X : J) : (T u X).val = (u : GL m F).val * X.val :=
    (LinearMap.coe_restrict_apply _ _).trans (LinearMap.mulLeft_apply _ _ _)
  have hfX (X : J) : (f X).val =
      (GeneralLinearGroup.diagonal d).val * X.val * (GeneralLinearGroup.diagonal d)⁻¹.val :=
    (LinearMap.coe_restrict_apply _ _).trans (LinearMap.mulLeftRight_apply _ _ _)
  have hT (u : U) : IsNilpotent (LinearMap.mulLeft F (u : GL m F).val - 1) := by
    have h := (isNilpotent_of_apply_eq_zero_of_le (b := b) (M := (u : GL m F).val - 1)
      fun i j h ↦ mem_strictBlockTriangularSubmodule.1
        (sub_one_mem ((hU u).1 u.property).1) h).map (Algebra.lmul F (Matrix m m F))
    rwa [map_sub, map_one] at h
  borelize ↥U
  have h : mulEquivHaarChar (U.normalizerConj n) = distribHaarChar F
      (∏ p : m × m with b p.1 < b p.2 ∧ c p.1 < c p.2, d p.1 * (d p.2)⁻¹ : Fˣ) := by
    refine mulEquivHaarChar_eq_distribHaarChar_of_forall_mul (infUnitriangularHomeomorph hU hP) T
      (fun u ↦ LinearMap.det_eq_one_of_isNilpotent_sub_one
        (Module.End.isNilpotent_restrict_sub_one _ (hT u))) (fun u v ↦ Subtype.ext ?_)
      (det_eq_prod_of_forall_apply_eq d fun X i j ↦ by rw [hfX, coe_diagGL_mul_mul_inv_apply])
      fun u ↦ Subtype.ext ?_
    · rw [Submodule.coe_add, hTX]
      simp [coe_infUnitriangularHomeomorph_apply, Matrix.mul_sub]
    · rw [hfX, coe_infUnitriangularHomeomorph_apply, coe_infUnitriangularHomeomorph_apply, ← hn,
        Subgroup.coe_normalizerConj_apply]
      simp [Matrix.mul_sub, Matrix.sub_mul, -coe_units_inv]
  rw [← Subgroup.conjHaarChar_eq_mulEquivHaarChar, Subgroup.conjHaarChar_eq_conjModulus,
    distribHaarChar_eq_normalizedAbsoluteValue] at h
  exact_mod_cast h

end Modulus

end TauCeti
