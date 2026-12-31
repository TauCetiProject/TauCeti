/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Topology
public import TauCeti.Algebra.AlgebraicGroup.CharacterVariety.Basic
public import TauCeti.Algebra.AlgebraicGroup.CharacterVariety.Matrix
public import TauCeti.Algebra.AlgebraicGroup.CharacterVariety.OuterAction
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
import TauCeti.Topology.Algebra.Group.Subgroup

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
* `TauCeti.CharacterVarietyExample.multiplicativeGroupHomeomorph_mulEquivInv_smul_apply_ofAdd_one`
  and `TauCeti.CharacterVarietyExample.additiveGroupHomeomorph_mulEquivInv_smul_apply_ofAdd_one`:
  the class of `-1 ∈ Aut(ℤ)` acts on the character variety `kˣ` of `ℤ` for the multiplicative group
  by inversion, and on the character variety `k` for the additive group by negation.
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
        GeneralLinearGroup.upperRightHom (1 : k) ^ m.toAdd := by
    simp [unipotentGL]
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
        SpecialLinearGroup.map (Int.castRingHom k) (ModularGroup.T ^ m.toAdd) := by
    simp [unipotentSL]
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
          GeneralLinearGroup.diagonal t ^ m.toAdd := by simp [diagonalGL]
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
  (CharacterVariety.homeomorphOfIsCocomm Γ _).trans
    (Subgroup.topContinuousMulEquiv.trans
      (MultiplicativeGroup.pointsContinuousMulEquiv k k)).monoidHomCongrRightHomeomorph

@[simp]
theorem multiplicativeGroupHomeomorph_mk_apply [TopologicalSpace k] [IsTopologicalSemiring k]
    {Γ : Type*} [Group Γ]
    (ρ : reductiveHoms Γ (⊤ : Subgroup (WithConv (k[T;T⁻¹] →ₐ[k] k)))) (γ : Γ) :
    multiplicativeGroupHomeomorph k Γ (.mk ρ) γ =
      MultiplicativeGroup.pointsMulEquiv (ρ.val γ : WithConv (k[T;T⁻¹] →ₐ[k] k)) := by
  simp [multiplicativeGroupHomeomorph]

/-! ### The outer action -/

/-- The identification of the character variety for the multiplicative group with the characters
of `Γ` is equivariant for automorphisms of `Γ`, for example for `Γ` free of infinite rank. -/
theorem multiplicativeGroupHomeomorph_mulAut_smul [TopologicalSpace k] [IsTopologicalSemiring k]
    {Γ : Type*} [Group Γ] (φ : MulAut Γ)
    (x : CharacterVariety Γ (⊤ : Subgroup (WithConv (k[T;T⁻¹] →ₐ[k] k)))) :
    multiplicativeGroupHomeomorph k Γ (φ • x) = φ • multiplicativeGroupHomeomorph k Γ x := by
  induction x with | _ ρ
  ext1 γ
  rw [CharacterVariety.mulAut_smul_mk, MonoidHom.mulAut_smul_apply,
    multiplicativeGroupHomeomorph_mk_apply, multiplicativeGroupHomeomorph_mk_apply,
    coe_mulAut_smul_reductiveHoms, MonoidHom.mulAut_smul_apply]

/-- **On `𝒳(ℤ, 𝔾ₘ) = kˣ` the class of `-1 ∈ Aut(ℤ)` acts by inversion.** -/
theorem multiplicativeGroupHomeomorph_mulEquivInv_smul_apply_ofAdd_one [TopologicalSpace k]
    [IsTopologicalSemiring k]
    (x : CharacterVariety (Multiplicative ℤ) (⊤ : Subgroup (WithConv (k[T;T⁻¹] →ₐ[k] k)))) :
    multiplicativeGroupHomeomorph k _
        (((MulEquiv.inv (Multiplicative ℤ) : MulAut _) : OuterAut (Multiplicative ℤ)) • x)
          (.ofAdd 1) =
      (multiplicativeGroupHomeomorph k _ x (.ofAdd 1))⁻¹ := by
  rw [CharacterVariety.outerAut_coe_smul, multiplicativeGroupHomeomorph_mulAut_smul,
    MonoidHom.mulAut_smul_apply, MulEquiv.inv_symm, MulEquiv.inv_apply, map_inv]

/-- **The points of `𝒳(ℤ, 𝔾ₘ) = kˣ` fixed by `-1 ∈ Aut(ℤ)` are `±1`.** -/
theorem mulEquivInv_smul_eq_self_iff_eq_one_or_eq_neg_one [TopologicalSpace k]
    [IsTopologicalSemiring k]
    (x : CharacterVariety (Multiplicative ℤ) (⊤ : Subgroup (WithConv (k[T;T⁻¹] →ₐ[k] k)))) :
    ((MulEquiv.inv (Multiplicative ℤ) : MulAut _) : OuterAut (Multiplicative ℤ)) • x = x ↔
      multiplicativeGroupHomeomorph k _ x (.ofAdd 1) = 1 ∨
        multiplicativeGroupHomeomorph k _ x (.ofAdd 1) = -1 := by
  rw [← Units.inv_eq_self_iff, ← multiplicativeGroupHomeomorph_mulEquivInv_smul_apply_ofAdd_one]
  exact ⟨fun h ↦ by rw [h], fun h ↦
    (multiplicativeGroupHomeomorph k _).injective (MonoidHom.ext_mint h)⟩

variable (k) in
/-- **The character variety with values in the additive group**, a unipotent group, is the space
of additive characters of `Γ`. -/
noncomputable def additiveGroupHomeomorph [TopologicalSpace k] [IsTopologicalSemiring k]
    (Γ : Type*) [Group Γ] :
    CharacterVariety Γ (⊤ : Subgroup (WithConv (SymmetricAlgebra k k →ₐ[k] k))) ≃ₜ
      (Γ →* Multiplicative k) :=
  (CharacterVariety.homeomorphOfIsCocomm Γ _).trans
    (Subgroup.topContinuousMulEquiv.trans
      (AdditiveGroup.gaPointsContinuousMulEquiv k k)).monoidHomCongrRightHomeomorph

@[simp]
theorem additiveGroupHomeomorph_mk_apply [TopologicalSpace k] [IsTopologicalSemiring k]
    {Γ : Type*} [Group Γ]
    (ρ : reductiveHoms Γ (⊤ : Subgroup (WithConv (SymmetricAlgebra k k →ₐ[k] k)))) (γ : Γ) :
    additiveGroupHomeomorph k Γ (.mk ρ) γ =
      AdditiveGroup.gaPointsMulEquiv (ρ.val γ : WithConv (SymmetricAlgebra k k →ₐ[k] k)) := by
  simp [additiveGroupHomeomorph]

/-- The identification of the character variety for the additive group with the additive characters
of `Γ` is equivariant for automorphisms of `Γ`. -/
theorem additiveGroupHomeomorph_mulAut_smul [TopologicalSpace k] [IsTopologicalSemiring k]
    {Γ : Type*} [Group Γ] (φ : MulAut Γ)
    (x : CharacterVariety Γ (⊤ : Subgroup (WithConv (SymmetricAlgebra k k →ₐ[k] k)))) :
    additiveGroupHomeomorph k Γ (φ • x) = φ • additiveGroupHomeomorph k Γ x := by
  induction x with | _ ρ
  ext1 γ
  rw [CharacterVariety.mulAut_smul_mk, MonoidHom.mulAut_smul_apply,
    additiveGroupHomeomorph_mk_apply, additiveGroupHomeomorph_mk_apply,
    coe_mulAut_smul_reductiveHoms, MonoidHom.mulAut_smul_apply]

/-- **On `𝒳(ℤ, 𝔾ₐ) = k` the class of `-1 ∈ Aut(ℤ)` acts by `t ↦ -t`.** -/
theorem additiveGroupHomeomorph_mulEquivInv_smul_apply_ofAdd_one [TopologicalSpace k]
    [IsTopologicalSemiring k]
    (x : CharacterVariety (Multiplicative ℤ)
      (⊤ : Subgroup (WithConv (SymmetricAlgebra k k →ₐ[k] k)))) :
    (additiveGroupHomeomorph k _
        (((MulEquiv.inv (Multiplicative ℤ) : MulAut _) : OuterAut (Multiplicative ℤ)) • x)
          (.ofAdd 1)).toAdd =
      -(additiveGroupHomeomorph k _ x (.ofAdd 1)).toAdd := by
  rw [CharacterVariety.outerAut_coe_smul, additiveGroupHomeomorph_mulAut_smul,
    MonoidHom.mulAut_smul_apply, MulEquiv.inv_symm, MulEquiv.inv_apply, map_inv, toAdd_inv]

/-- The outer automorphisms of `ℤ` keep the class of `!![1, 1; 0, 1]` outside the character
variety with values in `SL₂(k)`. -/
theorem outerAut_smul_conjugacyClass_unipotentSL_notMem_range (a : OuterAut (Multiplicative ℤ)) :
    a • (unipotentSL k).conjugacyClass ∉ Set.range CharacterVariety.toConjugacyClass := by
  rw [CharacterVariety.outerAut_smul_mem_range_toConjugacyClass_iff]
  exact conjugacyClass_unipotentSL_notMem_range

end TauCeti.CharacterVarietyExample
