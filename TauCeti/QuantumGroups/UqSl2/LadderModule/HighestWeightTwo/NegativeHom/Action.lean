/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.LadderModule.HighestWeightTwo.NegativeHom.Basic
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Module.RingHom

import Mathlib.Tactic

/-! # The actual opposite source-End action on negative-character Hom -/

public noncomputable section
namespace TauCeti.UqSl2.LadderModule.HighestWeightTwo.NegativeHom

variable (q : ℂ) [Fact (q ≠ 0)]

/-- Every actual native source endomorphism is scalar when the middle K weight is distinct. -/
theorem source_end_scalar (hq : q ^ 2 ≠ 1)
    (φ : Module.End (UqSl2 q) (LadderModule q 2 1)) : ∃ c : ℂ, φ = c • 1 := by
  let b := LadderModule.basis q 2 1
  let a (i j : Fin 3) := b.repr (φ (b j)) i
  have hd : q - q⁻¹ ≠ 0 := by
    intro h
    have hm := congrArg (fun z : ℂ => z * q) (sub_eq_zero.mp h)
    rw [inv_mul_cancel₀ Fact.out] at hm
    exact hq (by simpa only [pow_two] using hm)
  have h1 : quantumInteger q 1 = 1 := quantumInteger_one hd
  have hv1 : LadderModule.vec q 2 1 1 = LadderModule.basis q 2 1 1 :=
    LadderModule.vec_coe (1 : Fin 3)
  have hact (x : UqSl2 q) (j : Fin 3) :
      (φ.restrictScalars ℂ) (x • b j) = ∑ i : Fin 3, a i j • (x • b i) := by
    rw [LinearMap.restrictScalars_apply, φ.map_smul, ← b.sum_repr (φ (b j)),
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    exact smul_comm x (a i j) (b i)
  have he (i j : Fin 3) := congrArg (fun v => b.repr v i) (hact (e q) j)
  have hf (i j : Fin 3) := congrArg (fun v => b.repr v i) (hact (f q) j)
  have hk (i j : Fin 3) := congrArg (fun v => b.repr v i) (hact (k q) j)
  have h20 : a 2 0 = 0 := by
    simpa [b, a, h1, hv1, LadderModule.e_smul_basis, map_smul, map_sum,
      Fin.sum_univ_succ, LadderModule.basis_repr_vec] using (he 1 0).symm
  have h02 : a 0 2 = 0 := by
    simpa [b, a, h1, hv1, LadderModule.f_smul_basis, map_smul, map_sum,
      Fin.sum_univ_succ, LadderModule.basis_repr_vec] using (hf 1 2).symm
  have h01 : a 0 1 = 0 := by
    simpa [b, a, h1, hv1, LadderModule.f_smul_basis, map_smul, map_sum,
      Fin.sum_univ_succ, LadderModule.basis_repr_vec] using hf 0 0
  have h21 : a 2 1 = 0 := by
    simpa [b, a, h1, hv1, LadderModule.e_smul_basis, map_smul, map_sum,
      Fin.sum_univ_succ, LadderModule.basis_repr_vec] using he 2 2
  have h11 : a 1 1 = a 0 0 := by
    simpa [b, a, h1, hv1, LadderModule.f_smul_basis, map_smul, map_sum,
      Fin.sum_univ_succ, LadderModule.basis_repr_vec] using hf 1 0
  have h22 : a 2 2 = a 0 0 := by
    have h : a 1 1 = a 2 2 := by
      simpa [b, a, h1, hv1, LadderModule.e_smul_basis, map_smul, map_sum,
        Fin.sum_univ_succ, LadderModule.basis_repr_vec] using he 1 2
    exact h.symm.trans h11
  have h10eq : q ^ 2 * a 1 0 = a 1 0 := by
    simpa [b, a, LadderModule.k_smul_basis, map_smul, map_sum,
      Fin.sum_univ_succ] using hk 1 0
  have h12eq : q⁻¹ ^ 2 * a 1 2 = a 1 2 := by
    simpa [b, a, LadderModule.k_smul_basis, map_smul, map_sum,
      Fin.sum_univ_succ, inv_pow] using hk 1 2
  have h10 : a 1 0 = 0 := by
    have hz : (q ^ 2 - 1) * a 1 0 = 0 := by
      rw [sub_mul, one_mul, h10eq, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hq)
  have hqi : q⁻¹ ^ 2 ≠ 1 := by
    intro h
    exact hq (by simpa only [inv_pow, inv_inv, inv_one] using congrArg (fun z : ℂ => z⁻¹) h)
  have h12 : a 1 2 = 0 := by
    have hz : (q⁻¹ ^ 2 - 1) * a 1 2 = 0 := by
      rw [sub_mul, one_mul, h12eq, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hqi)
  refine ⟨a 0 0, ?_⟩
  apply LinearMap.restrictScalars_injective ℂ
  apply b.ext
  intro j
  apply b.repr.injective
  ext i
  change a i j = _
  simp only [LinearMap.restrictScalars_apply, LinearMap.smul_apply,
    one_apply_eq_self, map_smul, smul_apply, smul_eq_mul]
  rw [Module.Basis.repr_self]
  fin_cases i <;> fin_cases j <;>
    simp [h01, h02, h10, h11, h12, h20, h21, h22]

/-- The scalar native source End has the same scalar matrix in the existing ladder basis. -/
theorem source_end_toMatrix_scalar (hq : q ^ 2 ≠ 1)
    (φ : Module.End (UqSl2 q) (LadderModule q 2 1)) :
    let A := LinearMap.toMatrix (LadderModule.basis q 2 1) (LadderModule.basis q 2 1)
      (φ.restrictScalars ℂ)
    A = A 0 0 • 1 := by
  obtain ⟨c, rfl⟩ := source_end_scalar q hq φ
  let b := LadderModule.basis q 2 1
  change LinearMap.toMatrix b b (c • (LinearMap.id : Module.End ℂ (LadderModule q 2 1))) =
    (LinearMap.toMatrix b b (c • (LinearMap.id : Module.End ℂ (LadderModule q 2 1))) 0 0) • 1
  simp [map_smul]

/-- The canonical scalar map is bijective for the actual native source End algebra. -/
theorem source_scalarAlgHom_bijective (hq : q ^ 2 ≠ 1) :
    Function.Bijective (Algebra.ofId ℂ (Module.End (UqSl2 q) (LadderModule q 2 1))) := by
  constructor
  · intro a b hab
    have h := congrArg (fun T : Module.End (UqSl2 q) (LadderModule q 2 1) =>
      (LadderModule.basis q 2 1).repr (T (LadderModule.basis q 2 1 0)) 0) hab
    simpa [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self, Module.Basis.repr_self] using h
  · intro φ
    obtain ⟨c, hc⟩ := source_end_scalar q hq φ
    refine ⟨c, ?_⟩
    simpa only [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one] using hc.symm

/-- The actual source End algebra has its unique scalar algebra coordinate. -/
@[expose] def sourceScalarEquiv (hq : q ^ 2 ≠ 1) :
    Module.End (UqSl2 q) (LadderModule q 2 1) ≃ₐ[ℂ] ℂ :=
  (AlgEquiv.ofBijective (Algebra.ofId ℂ (Module.End (UqSl2 q) (LadderModule q 2 1)))
    (source_scalarAlgHom_bijective q hq)).symm

/-- Actual scalar identities have their exact scalar source coordinate. -/
theorem sourceScalarEquiv_smul_one (hq : q ^ 2 ≠ 1) (c : ℂ) :
    sourceScalarEquiv q hq (c • 1) = c := by
  simpa only [sourceScalarEquiv, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one] using
    AlgEquiv.ofBijective_symm_apply_apply
      (Algebra.ofId ℂ (Module.End (UqSl2 q) (LadderModule q 2 1)))
      (source_scalarAlgHom_bijective q hq) c

/-- Native source reconstruction uses the actual algebra coordinate. -/
theorem source_scalar_coordinate (hq : q ^ 2 ≠ 1)
    (φ : Module.End (UqSl2 q) (LadderModule q 2 1)) : φ = sourceScalarEquiv q hq φ • 1 := by
  apply (sourceScalarEquiv q hq).injective
  rw [sourceScalarEquiv_smul_one]

/-- Precomposition is complex-linear on the complete actual negative Hom space. -/
@[expose] def precomp (φ : Module.End (UqSl2 q) (LadderModule q 2 1)) :
    Module.End ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) where
  toFun h := h.comp φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual precomposition reverses the order of arbitrary source products. -/
theorem precomp_mul (φ ψ : Module.End (UqSl2 q) (LadderModule q 2 1)) :
    precomp q (φ * ψ) = (precomp q ψ).comp (precomp q φ) := by
  ext h v
  rfl

/-- Every actual source End acts by its scalar coordinate on every actual Hom. -/
theorem precomp_scalar (hq : q ^ 2 ≠ 1)
    (φ : Module.End (UqSl2 q) (LadderModule q 2 1))
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    h.comp φ = sourceScalarEquiv q hq φ • h := by
  rw [source_scalar_coordinate q hq φ, sourceScalarEquiv_smul_one]
  ext v
  change (h.restrictScalars ℂ) (sourceScalarEquiv q hq φ • v) =
    sourceScalarEquiv q hq φ • (h.restrictScalars ℂ) v
  exact (h.restrictScalars ℂ).map_smul _ v

/-- Precomposition is an algebra action of opposite actual source End, with reversed products. -/
@[expose] def oppositeAction :
    (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ →ₐ[ℂ]
      Module.End ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) where
  toFun x := precomp q x.unop
  map_zero' := by
    ext h _v
    exact h.map_zero
  map_one' := by
    ext h
    rfl
  map_add' x y := by
    ext h v
    exact h.map_add _ _
  map_mul' x y := by
    change precomp q (x * y).unop =
      (precomp q x.unop).comp
        (precomp q y.unop)
    rw [MulOpposite.unop_mul]
    exact precomp_mul q y.unop x.unop
  commutes' c := by
    ext h v
    change (h.restrictScalars ℂ) (c • v) = c • (h.restrictScalars ℂ) v
    exact (h.restrictScalars ℂ).map_smul c v

/-- Every opposite actual source End acts by precomposition on every actual native Hom. -/
theorem oppositeAction_apply
    (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ)
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    oppositeAction q x h = h.comp x.unop := rfl

/-- Arbitrary opposite input acts as its actual scalar End coefficient, not only scalar input. -/
theorem oppositeAction_scalar (hq : q ^ 2 ≠ 1)
    (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ) :
    oppositeAction q x =
      sourceScalarEquiv q hq x.unop • 1 := by
  apply LinearMap.ext
  intro h
  exact precomp_scalar q hq x.unop h

/-- A genuine nonzero negative-target Hom detects every source endomorphism. -/
theorem precomp_nonzero_hom_faithful (hq : q ^ 2 ≠ 1)
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) (hh : h ≠ 0)
    (φ ψ : Module.End (UqSl2 q) (LadderModule q 2 1))
    (heq : h.comp φ = h.comp ψ) : φ = ψ := by
  rw [precomp_scalar q hq φ,
    precomp_scalar q hq ψ] at heq
  have hz : (sourceScalarEquiv q hq φ -
      sourceScalarEquiv q hq ψ) • h = 0 := by
    rw [sub_smul, heq, sub_self]
  have hc := (smul_eq_zero.mp hz).resolve_right hh
  exact (sourceScalarEquiv q hq).injective (sub_eq_zero.mp hc)

/-- The first coordinate vector realizes a nonzero actual Hom, so the action is faithful. -/
theorem precomp_faithful (hr : q ^ 2 = -1)
    (hq : q ^ 2 ≠ 1) : Function.Injective (precomp q) := by
  let h := (linearEquiv q hr).symm (1, 0)
  have hh : h ≠ 0 := by
    intro hz
    have he := congrArg (linearEquiv q hr) hz
    have hf := congrArg Prod.fst he
    simp [h] at hf
  intro φ ψ heq
  exact precomp_nonzero_hom_faithful q hq h hh φ ψ
    (congrArg (fun T => T h) heq)

/-- At a primitive fourth root, the actual opposite algebra action is faithful. -/
theorem oppositeAction_injective (hr : q ^ 2 = -1) :
    Function.Injective (oppositeAction q) := by
  intro x y heq
  apply MulOpposite.unop_injective
  exact precomp_faithful q hr (by rw [hr]; norm_num) heq

/-- The image is exactly the canonical scalar subalgebra, the range of Algebra.ofId. -/
theorem oppositeAction_range (hq : q ^ 2 ≠ 1) :
    (oppositeAction q).range =
      (Algebra.ofId ℂ
        (Module.End ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)))).range := by
  ext T
  constructor
  · intro hT
    obtain ⟨x, rfl⟩ := (oppositeAction q).mem_range.mp hT
    apply (Algebra.ofId ℂ
      (Module.End ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)))).mem_range.mpr
    refine ⟨sourceScalarEquiv q hq x.unop, ?_⟩
    rw [oppositeAction_scalar q hq]
    simp only [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  · intro hT
    obtain ⟨c, rfl⟩ := (Algebra.ofId ℂ
      (Module.End ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)))).mem_range.mp hT
    apply (oppositeAction q).mem_range.mpr
    refine ⟨MulOpposite.op (c • (1 : Module.End (UqSl2 q) (LadderModule q 2 1))), ?_⟩
    rw [oppositeAction_scalar q hq]
    simp only [MulOpposite.unop_op, sourceScalarEquiv_smul_one,
      Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- Image membership is precisely a scalar identity on the actual full negative Hom space. -/
theorem oppositeAction_mem_range_iff (hq : q ^ 2 ≠ 1)
    (T : Module.End ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))) :
    T ∈ (oppositeAction q).range ↔ ∃ c : ℂ, T = c • 1 := by
  rw [oppositeAction_range q hq]
  constructor
  · intro hT
    obtain ⟨c, hc⟩ := (Algebra.ofId ℂ
      (Module.End ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)))).mem_range.mp hT
    have hc' : c • (1 : Module.End ℂ
        (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))) = T := by
      simpa only [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one] using hc
    exact ⟨c, hc'.symm⟩
  · rintro ⟨c, rfl⟩
    apply (Algebra.ofId ℂ
      (Module.End ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)))).mem_range.mpr
    exact ⟨c, by simp only [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]⟩

/-- Every opposite source End scales the full actual native Hom coordinates. -/
theorem oppositeAction_coordinates (hr : q ^ 2 = -1) (hq : q ^ 2 ≠ 1)
    (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ)
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    linearEquiv q hr (oppositeAction q x h) =
      sourceScalarEquiv q hq x.unop • linearEquiv q hr h := by
  rw [oppositeAction_apply, precomp_scalar q hq]
  exact (linearEquiv q hr).map_smul _ h

/-- The actual negative Hom carrier with the accepted opposite precomposition action. -/
@[instance_reducible, expose] def oppositeModule :
    Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  Module.compHom _ (oppositeAction q).toRingHom

/-- Scalar character of every opposite source End; reversing products is harmless in ℂ. -/
@[expose] def scalarCharacter (hq : q ^ 2 ≠ 1) :
    (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ →+* ℂ where
  toFun x := sourceScalarEquiv q hq x.unop
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := by simp [MulOpposite.unop_mul, mul_comm]

/-- Each one-dimensional component is the scalar character pulled back to opposite End. -/
@[instance_reducible, expose] def characterModule (hq : q ^ 2 ≠ 1) :
    Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ ℂ :=
  (scalarCharacter q hq).toModule

section Decomposition

/-- Local actual Hom module used by the producer declarations. -/
local instance actionModuleStructure :
    Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
    (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  oppositeModule q
variable [Fact (q ^ 2 ≠ 1)]

/-- Local scalar character module used by the producer declarations. -/
local instance actionCharacterStructure :
    Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ ℂ :=
  characterModule q Fact.out

omit [Fact (q ^ 2 ≠ 1)] in
/-- The named module action on every actual Hom is actual native precomposition. -/
theorem opposite_smul_apply
    (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ)
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    x • h = h.comp x.unop := rfl

/-- Both scalar components use the coefficient of an arbitrary actual source End. -/
theorem character_smul
    (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ) (z : ℂ) :
    x • z = sourceScalarEquiv q Fact.out x.unop * z := rfl

/-- The existing actual Hom coordinates give a genuine opposite-End linear equivalence. -/
@[expose] def oppositeDecomposition (hr : q ^ 2 = -1) :
    (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) ≃ₗ[
      (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ] (ℂ × ℂ) where
  toFun := linearEquiv q hr
  invFun := (linearEquiv q hr).symm
  left_inv := (linearEquiv q hr).left_inv
  right_inv := (linearEquiv q hr).right_inv
  map_add' := (linearEquiv q hr).map_add
  map_smul' x h := by
    change linearEquiv q hr
      (oppositeAction q x h) = _
    exact oppositeAction_coordinates q hr Fact.out x h

/-- The first character projection is opposite-End linear on the actual Hom carrier. -/
@[expose] def firstProjection (hr : q ^ 2 = -1) :
    (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) →ₗ[
      (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ] ℂ :=
  (LinearMap.fst _ ℂ ℂ).comp (oppositeDecomposition q hr).toLinearMap

/-- The second character projection is opposite-End linear on the actual Hom carrier. -/
@[expose] def secondProjection (hr : q ^ 2 = -1) :
    (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) →ₗ[
      (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ] ℂ :=
  (LinearMap.snd _ ℂ ℂ).comp (oppositeDecomposition q hr).toLinearMap

/-- Projection values are exactly the original complete actual-Hom coordinates. -/
theorem projections_apply (hr : q ^ 2 = -1)
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    (firstProjection q hr h,
      secondProjection q hr h) = linearEquiv q hr h :=
  rfl

omit [Fact (q ^ 2 ≠ 1)] in
/-- Multiplication of arbitrary opposite inputs has the actual precomposition order. -/
theorem opposite_action_order
    (x y : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ)
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    (x * y) • h = x • (y • h) ∧ (x * y) • h = (h.comp y.unop).comp x.unop := by
  exact ⟨mul_smul x y h, rfl⟩

end Decomposition

/-- The actual algebra action supplies the complex/opposite-source/Hom scalar tower. -/
theorem oppositeScalarTower :
    letI := oppositeModule q
    IsScalarTower ℂ (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) := by
  let := oppositeModule q
  constructor
  intro c x h
  change oppositeAction q (c • x) h = c • oppositeAction q x h
  rw [map_smul]
  rfl

/-- Full native coordinates expressed as the standard Fin 2 vector. -/
@[expose] def pairEquiv : (ℂ × ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun z := ![z.1, z.2]
  invFun z := (z 0, z 1)
  left_inv z := rfl
  right_inv z := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' c z := by ext i; fin_cases i <;> rfl

/-- All two-coordinate vectors are genuine native negative Hom maps. -/
@[expose] def coordinateEquiv (hr : q ^ 2 = -1) :
    (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  (linearEquiv q hr).trans pairEquiv

end TauCeti.UqSl2.LadderModule.HighestWeightTwo.NegativeHom
