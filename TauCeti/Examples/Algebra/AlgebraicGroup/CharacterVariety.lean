/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.Algebra.AlgebraicGroup.CharacterVariety.Basic
public import TauCeti.Algebra.AlgebraicGroup.CharacterVariety.Matrix
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology

/-!
# Examples of reductive homomorphisms and character varieties

Let `k` be a field. A homomorphism from the infinite cyclic group is given by the image of a
generator.

* `TauCeti.CharacterVarietyExample.not_isReductiveRep_unipotentGL` and
  `TauCeti.CharacterVarietyExample.not_isReductiveRep_unipotentSL`: the homomorphisms
  `ℤ → GL₂(k)` and `ℤ → SL₂(k)` with generator mapped to `!![1, 1; 0, 1]` are not reductive.
* `TauCeti.CharacterVarietyExample.conjugacyClass_unipotentSL_notMem_range`: so the conjugacy class
  of `!![1, 1; 0, 1]` in `SL₂(k)` is not a point of the character variety, while the class of the
  identity is (`TauCeti.CharacterVarietyExample.conjugacyClass_one_mem_range`).
* `TauCeti.CharacterVarietyExample.isReductiveRep_diagonalGL`: the homomorphism `ℤ → GLₙ(k)` with
  generator mapped to a diagonal matrix, for example `diag(2, 3)` over `ℝ`, is reductive.
* `TauCeti.CharacterVarietyExample.multiplicativeGroupHomeomorph`: the character variety of `Γ` with
  values in the multiplicative group is the space of characters `Γ →* kˣ`.
-/

public section

open Matrix WithConv
open scoped LaurentPolynomial MatrixGroups TauCeti.PointTopology TauCeti.PointwiseTopology

namespace TauCeti.CharacterVarietyExample

universe u

variable {k : Type u} [Field k]

/-! ### A unipotent element of `GL₂` -/

variable (k) in
/-- The homomorphism `m ↦ !![1, m; 0, 1]` from `ℤ` to the `k`-points of `GL₂`. -/
noncomputable def unipotentGL : Multiplicative ℤ →*
    (⊤ : Subgroup (WithConv (GeneralLinear.coordinateHopfAlgebra k 2 →ₐ[k] k))) :=
  Subgroup.topEquiv.symm.toMonoidHom.comp <|
    (GeneralLinear.pointsMulEquiv (R := k) (A := k) 2).symm.toMonoidHom.comp <|
      zpowersHom _ (GeneralLinearGroup.upperRightHom 1)

theorem pointsMulEquiv_unipotentGL (m : Multiplicative ℤ) :
    (GeneralLinear.pointsMulEquiv 2 (unipotentGL k m :
      WithConv (GeneralLinear.coordinateHopfAlgebra k 2 →ₐ[k] k)) : Matrix (Fin 2) (Fin 2) k) =
      !![1, (m.toAdd : k); 0, 1] := by
  have h : GeneralLinear.pointsMulEquiv 2 (unipotentGL k m :
      WithConv (GeneralLinear.coordinateHopfAlgebra k 2 →ₐ[k] k)) =
        GeneralLinearGroup.upperRightHom (1 : k) ^ m.toAdd :=
    MulEquiv.apply_symm_apply _ _
  rw [h, ← AddChar.map_zsmul_eq_zpow, zsmul_one, GeneralLinearGroup.upperRightHom_apply]

/-- **The homomorphism `ℤ → GL₂(k)` through `!![1, 1; 0, 1]` is not reductive**, over every
field. -/
theorem not_isReductiveRep_unipotentGL : ¬ IsReductiveRep ⊤ (unipotentGL k) := by
  rw [GeneralLinear.isReductiveRep_iff_eq_one_of_isUnipotent fun m ↦ ⟨2, by
    rw [pointsMulEquiv_unipotentGL, sq, one_fin_two]; simp⟩]
  intro h
  have h1 := pointsMulEquiv_unipotentGL (k := k) (.ofAdd 1)
  rw [h] at h1
  simpa using congr_fun (congr_fun h1 0) 1

/-! ### A unipotent element of `SL₂` -/

variable (k) in
/-- The homomorphism `m ↦ !![1, m; 0, 1]` from `ℤ` to the `k`-points of `SL₂`. -/
noncomputable def unipotentSL : Multiplicative ℤ →*
    (⊤ : Subgroup (WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k))) :=
  Subgroup.topEquiv.symm.toMonoidHom.comp <|
    (SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm.toMonoidHom.comp <|
      (SpecialLinearGroup.map (Int.castRingHom k)).comp (zpowersHom SL(2, ℤ) ModularGroup.T)

theorem pointsMulEquiv_unipotentSL (m : Multiplicative ℤ) :
    (SpecialLinear.pointsMulEquiv (R := k) (A := k) 2 (unipotentSL k m :
      WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k)) : Matrix (Fin 2) (Fin 2) k) =
      !![1, (m.toAdd : k); 0, 1] := by
  have h : SpecialLinear.pointsMulEquiv (R := k) (A := k) 2 (unipotentSL k m :
      WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k)) =
        SpecialLinearGroup.map (Int.castRingHom k) (ModularGroup.T ^ m.toAdd) :=
    MulEquiv.apply_symm_apply _ _
  rw [h, SpecialLinearGroup.map_apply_coe, ModularGroup.coe_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The homomorphism `ℤ → SL₂(k)` through `!![1, 1; 0, 1]` is not reductive**, over every
field. -/
theorem not_isReductiveRep_unipotentSL : ¬ IsReductiveRep ⊤ (unipotentSL k) := by
  rw [SpecialLinear.isReductiveRep_iff_eq_one_of_isUnipotent fun m ↦ ⟨2, by
    rw [pointsMulEquiv_unipotentSL, sq, one_fin_two]; simp⟩]
  intro h
  have h1 := pointsMulEquiv_unipotentSL (k := k) (.ofAdd 1)
  rw [h] at h1
  simpa using congr_fun (congr_fun h1 0) 1

/-- The conjugacy class of `!![1, 1; 0, 1]` is not a point of the character variety of `ℤ` with
values in `SL₂(k)`. -/
theorem conjugacyClass_unipotentSL_notMem_range :
    (unipotentSL k).conjugacyClass ∉ Set.range CharacterVariety.toConjugacyClass := by
  rw [CharacterVariety.conjugacyClass_mem_range_toConjugacyClass]
  exact not_isReductiveRep_unipotentSL

variable (k) in
/-- The conjugacy class of the identity is a point of the character variety of `ℤ` with values in
`SL₂(k)`. -/
theorem conjugacyClass_one_mem_range :
    (1 : Multiplicative ℤ →* (⊤ : Subgroup (WithConv
      (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k)))).conjugacyClass ∈
      Set.range CharacterVariety.toConjugacyClass := by
  rw [CharacterVariety.conjugacyClass_mem_range_toConjugacyClass]
  exact isReductiveRep_one

/-! ### Diagonal elements -/

/-- The homomorphism from `ℤ` to the `k`-points of `GLₙ` through a diagonal matrix. -/
noncomputable def diagonalGL {n : ℕ} (t : Fin n → kˣ) : Multiplicative ℤ →*
    (⊤ : Subgroup (WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] k))) :=
  Subgroup.topEquiv.symm.toMonoidHom.comp <|
    (GeneralLinear.pointsMulEquiv (R := k) (A := k) n).symm.toMonoidHom.comp <|
      zpowersHom _ (GeneralLinearGroup.diagonal t)

/-- **The homomorphism `ℤ → GLₙ(k)` through a diagonal matrix is reductive.** -/
theorem isReductiveRep_diagonalGL {n : ℕ} (t : Fin n → kˣ) : IsReductiveRep ⊤ (diagonalGL t) :=
  GeneralLinear.isReductiveRep_of_isDiag fun m ↦ by
    have h : GeneralLinear.pointsMulEquiv n (diagonalGL t m :
        WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] k)) =
          GeneralLinearGroup.diagonal t ^ m.toAdd := MulEquiv.apply_symm_apply _ _
    rw [h, ← map_zpow, GeneralLinearGroup.coe_diagonal_apply]
    exact isDiag_diagonal _

/-- The matrix `diag(2, 3)` over `ℝ`. -/
example : IsReductiveRep ⊤ (diagonalGL
    ![Units.mk0 (2 : ℝ) two_ne_zero, Units.mk0 (3 : ℝ) three_ne_zero]) :=
  isReductiveRep_diagonalGL _

/-! ### The multiplicative group -/

variable (k) in
/-- **The character variety with values in the multiplicative group** is the space of characters
`Γ →* kˣ`, with the topology of pointwise convergence. -/
noncomputable def multiplicativeGroupHomeomorph [TopologicalSpace k] [IsTopologicalSemiring k]
    (Γ : Type*) [Group Γ] :
    CharacterVariety Γ (⊤ : Subgroup (WithConv (k[T;T⁻¹] →ₐ[k] k))) ≃ₜ (Γ →* kˣ) :=
  let e := MultiplicativeGroup.pointsContinuousMulEquiv k k
  (CharacterVariety.homeomorphOfIsCocomm Γ _).trans
    { toFun ρ := (e : WithConv (k[T;T⁻¹] →ₐ[k] k) →* kˣ).comp ((Subgroup.subtype _).comp ρ)
      invFun χ := Subgroup.topEquiv.symm.toMonoidHom.comp
        ((e.symm : kˣ →* WithConv (k[T;T⁻¹] →ₐ[k] k)).comp χ)
      left_inv ρ := by ext1 γ; exact Subtype.ext (e.symm_apply_apply _)
      right_inv χ := by ext1 γ; exact e.apply_symm_apply _
      continuous_toFun := (MonoidHom.continuous_postcomp _ e.continuous).comp
        (MonoidHom.continuous_postcomp _ continuous_subtypeVal)
      continuous_invFun := (MonoidHom.continuous_postcomp _ (continuous_id.subtype_mk _)).comp
        (MonoidHom.continuous_postcomp _ e.symm.continuous) }

@[simp]
theorem multiplicativeGroupHomeomorph_mk_apply [TopologicalSpace k] [IsTopologicalSemiring k]
    {Γ : Type*} [Group Γ]
    (ρ : reductiveHoms Γ (⊤ : Subgroup (WithConv (k[T;T⁻¹] →ₐ[k] k)))) (γ : Γ) :
    multiplicativeGroupHomeomorph k Γ (.mk ρ) γ =
      MultiplicativeGroup.pointsMulEquiv (ρ.val γ : WithConv (k[T;T⁻¹] →ₐ[k] k)) := by
  rw [multiplicativeGroupHomeomorph, Homeomorph.trans_apply,
    CharacterVariety.homeomorphOfIsCocomm_mk, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
    MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_ofClass,
    MultiplicativeGroup.pointsContinuousMulEquiv_apply]

end TauCeti.CharacterVarietyExample
