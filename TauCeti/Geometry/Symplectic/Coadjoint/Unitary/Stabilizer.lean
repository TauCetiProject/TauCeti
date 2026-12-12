/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.Orbit
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# The coadjoint stabilizers of the Lie group `U(n)` at diagonal covectors

Let `U(n) = unitary (Matrix ι ι ℂ)` be the unitary group with its native Lie-group structure, and
read a covector `ν` on the matrix model `𝔲(n)` on the Lie algebra of `U(n)` through
`TauCeti.unitaryLieAlgebraEquiv`. Every coadjoint orbit of `U(n)` passes through a diagonal
covector `ν_s = ⟨diag(s), ·⟩` (`TauCeti.unitaryTorusDualInclusion`), the covector of the element
`X = i diag(s)` of `𝔲(n)` under the invariant form `⟨X, Y⟩ = -Re tr(X Y)`. This file describes the
stabilizer `U(n)_s` of `ν_s` under the coadjoint action, that is the centralizer of `X`.

* **Block-diagonal matrices.** A unitary matrix `U` stabilizes `ν_s` exactly when its entries
  `U_(j k)` vanish whenever `s_j ≠ s_k`
  (`TauCeti.mem_stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_iff`): `U` is
  block diagonal for the eigenspaces of `diag(s)`. The Lie algebra of `U(n)_s` has dimension the
  number of ordered pairs `(j, k)` with `s_j = s_k`
  (`TauCeti.finrank_lieSubalgebraOfSubgroup_stabilizer_unitaryTorusDualInclusion_comp_eq_card`).
  The same condition says that `U` fixes `X = i diag(s)` under the adjoint action
  (`TauCeti.mem_stabilizer_adjointRepresentation_symm_unitaryTorusLieMap_iff`), so the coadjoint
  stabilizer of `ν_s` is the adjoint stabilizer of `X`
  (`TauCeti.stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_eq`).
* **Two eigenvalues.** If `s` takes two distinct values `a ≠ b`, on the images of `n` and `m`
  under an equivalence `e : n ⊕ m ≃ ι`, then `U(n)_s` is the image of the block-diagonal embedding
  `(A, B) ↦ diag(A, B)` of `U(n) × U(m)`, reindexed along `e`
  (`TauCeti.stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_eq_range`). So
  `U(n)_s ≅ U(n) × U(m)` as topological groups
  (`TauCeti.unitaryBlockStabilizerContinuousMulEquiv`), and its Lie algebra has dimension
  `|n|² + |m|²`
  (`TauCeti.finrank_lieSubalgebraOfSubgroup_stabilizer_unitaryTorusDualInclusion_comp`).

These stabilizers are connected, as every coadjoint stabilizer of a compact connected Lie group is
(`TauCeti.Lie.isConnected_stabilizer_coadjointRepresentation`); for two eigenvalues this is also
visible from the product decomposition.

## Main results

* `TauCeti.mem_stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_iff`: the
  stabilizer of `ν_s` consists of the unitary matrices with `U_(j k) = 0` whenever `s_j ≠ s_k`.
* `TauCeti.mem_stabilizer_adjointRepresentation_symm_unitaryTorusLieMap_iff`,
  `TauCeti.stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_eq`: these are also
  the matrices fixing `i diag(s)` under the adjoint action.
* `TauCeti.stabilizer_adjointRepresentation_symm_unitaryTorusLieMap_eq_unitaryTorus`: for `s`
  with distinct entries this stabilizer is the diagonal torus.
* `TauCeti.finrank_lieSubalgebraOfSubgroup_stabilizer_unitaryTorusDualInclusion_comp_eq_card`:
  its Lie algebra has dimension the number of ordered pairs `(j, k)` with `s_j = s_k`.
* `TauCeti.stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_eq_range`,
  `TauCeti.unitaryBlockStabilizerContinuousMulEquiv`: for two eigenvalues the stabilizer is
  `U(n) × U(m)`, block diagonally embedded.
* `TauCeti.finrank_lieSubalgebraOfSubgroup_stabilizer_unitaryTorusDualInclusion_comp`: its Lie
  algebra has dimension `|n|² + |m|²`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, § 2 (centralizers of tori).
* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Chapter 1 (coadjoint orbits of `U(n)`).
-/

public section

noncomputable section

open Manifold Module Matrix
open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The coadjoint stabilizer of a diagonal covector of `U(n)`.** Reading `⟨diag(s), ·⟩` on the
Lie algebra of `U(n)` through `TauCeti.unitaryLieAlgebraEquiv`, a unitary matrix `U` fixes it under
the coadjoint action exactly when `U_(j k) = 0` whenever `s_j ≠ s_k`. -/
theorem mem_stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_iff {s : ι → ℝ}
    {U : unitary (Matrix ι ι ℂ)} :
    U ∈ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
        (unitary (Matrix ι ι ℂ))).stabilizer
        (unitaryTorusDualInclusion ι s ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap) ↔
      ∀ j k, s j ≠ s k → (U : Matrix ι ι ℂ) j k = 0 := by
  rw [unitaryTorusDualInclusion_apply,
    mem_stabilizer_coadjointRepresentation_unitaryTracePairing_comp_iff, ← commute_iff_eq,
    Commute.symm_iff]
  exact commute_diagonal_iff.trans (by simp only [ne_eq, Complex.ofReal_inj])

/-- **The adjoint stabilizer of `i diag(s)` in `U(n)`.** A unitary matrix `U` fixes the element
of the Lie algebra of `U(n)` corresponding to `i diag(s)` under the adjoint action exactly when
`U_(j k) = 0` whenever `s_j ≠ s_k`. -/
theorem mem_stabilizer_adjointRepresentation_symm_unitaryTorusLieMap_iff {s : ι → ℝ}
    {U : unitary (Matrix ι ι ℂ)} :
    U ∈ (Lie.adjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
        (unitary (Matrix ι ι ℂ))).stabilizer
        ((unitaryLieAlgebraEquiv ι).symm (unitaryTorusLieMap ι s)) ↔
      ∀ j k, s j ≠ s k → (U : Matrix ι ι ℂ) j k = 0 := by
  rw [Representation.mem_stabilizer, ← EquivLike.apply_eq_iff_eq (unitaryLieAlgebraEquiv ι),
    unitaryLieAlgebraEquiv_adjointRepresentation, LieEquiv.apply_symm_apply, Subtype.ext_iff,
    coe_unitaryAdjointRepresentation_apply, coe_unitaryTorusLieMap_apply,
    ← commute_unitary_iff_star_right_conjugate U.property, ← Commute.symm_iff,
    commute_diagonal_iff]
  simp only [ne_eq, mul_right_inj' Complex.I_ne_zero, Complex.ofReal_inj]

/-- **The coadjoint stabilizer of `⟨diag(s), ·⟩` is the adjoint stabilizer of `i diag(s)`** in the
Lie group `U(n)`. -/
theorem stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_eq (s : ι → ℝ) :
    (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
        (unitary (Matrix ι ι ℂ))).stabilizer
        (unitaryTorusDualInclusion ι s ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap) =
      (Lie.adjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
        (unitary (Matrix ι ι ℂ))).stabilizer
        ((unitaryLieAlgebraEquiv ι).symm (unitaryTorusLieMap ι s)) := by
  ext U
  rw [mem_stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_iff,
    mem_stabilizer_adjointRepresentation_symm_unitaryTorusLieMap_iff]

/-- **The centralizer of a regular element of the diagonal torus.** If `s ∈ ℝⁿ` has distinct
entries, the unitary matrices fixing `i diag(s)` under the adjoint action are exactly the diagonal
ones. -/
theorem stabilizer_adjointRepresentation_symm_unitaryTorusLieMap_eq_unitaryTorus
    {s : ι → ℝ} (hs : Function.Injective s) :
    (Lie.adjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
        (unitary (Matrix ι ι ℂ))).stabilizer
        ((unitaryLieAlgebraEquiv ι).symm (unitaryTorusLieMap ι s)) =
      unitaryTorus ι := by
  ext U
  rw [mem_stabilizer_adjointRepresentation_symm_unitaryTorusLieMap_iff, mem_unitaryTorus_iff]
  exact ⟨fun h j k hjk ↦ h j k (hs.ne hjk), fun h j k hjk ↦ h (ne_of_apply_ne s hjk)⟩

/-- **The dimension of a coadjoint stabilizer of `U(n)`.** The Lie algebra of the stabilizer of
`⟨diag(s), ·⟩` in the Lie group `U(n)` has dimension the number of ordered pairs `(j, k)` with
`s_j = s_k`. -/
theorem finrank_lieSubalgebraOfSubgroup_stabilizer_unitaryTorusDualInclusion_comp_eq_card
    (s : ι → ℝ) :
    finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix ι ι ℂ))
        ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).stabilizer
          (unitaryTorusDualInclusion ι s ∘ₗ
            (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap))) =
      Fintype.card {p : ι × ι // s p.1 = s p.2} := by
  rw [Lie.finrank_lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation
    BoundarylessManifold.isInteriorPoint, ← finrank_lieAnnihilator_unitaryTorusDualInclusion]
  -- The identification of the Lie algebras carries one annihilator onto the other.
  rw [Module.Dual.lieAnnihilator_eq_comap (ν' := unitaryTorusDualInclusion ι s)
    (f := (unitaryLieAlgebraEquiv ι).toLieHom) (unitaryLieAlgebraEquiv ι).surjective
    (by ext; simp)]
  let e := (unitaryLieAlgebraEquiv ι).toLinearEquiv
  exact (e.ofSubmodules _ _ (Submodule.map_comap_eq_of_surjective e.surjective _)).finrank_eq

/-! ### Two eigenvalues -/

section TwoBlocks

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **The coadjoint stabilizer of `U(n)` at a diagonal covector with two eigenvalues.** Let
`e : n ⊕ m ≃ ι` and let `s` take the value `a` on the image of `n` and the value `b ≠ a` on the
image of `m`. Then the stabilizer of `⟨diag(s), ·⟩` is the image of the block-diagonal embedding
`(A, B) ↦ diag(A, B)` of `U(n) × U(m)`, reindexed along `e`. -/
theorem stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_eq_range
    (e : n ⊕ m ≃ ι) {s : ι → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hs : ∀ x, s (e x) = Sum.elim (fun _ ↦ a) (fun _ ↦ b) x) :
    (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
        (unitary (Matrix ι ι ℂ))).stabilizer
        (unitaryTorusDualInclusion ι s ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap) =
      ((unitaryReindexContinuousMulEquiv ℂ e).toMulEquiv.toMonoidHom.comp
        UnitaryGroup.sum).range := by
  ext U
  rw [mem_stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_iff]
  -- Reindexing along `e` moves the question to the block decomposition of `n ⊕ m`.
  have hsymm : (unitaryReindexContinuousMulEquiv ℂ e).toMulEquiv.symm U =
      (unitaryReindexContinuousMulEquiv ℂ e).symm U := by
    rw [MulEquiv.symm_apply_eq]
    exact ((unitaryReindexContinuousMulEquiv ℂ e).apply_symm_apply U).symm
  rw [← MonoidHom.map_range, Subgroup.mem_map_equiv, hsymm, UnitaryGroup.mem_range_sum_iff,
    symm_unitaryReindexContinuousMulEquiv, coe_unitaryReindexContinuousMulEquiv_apply]
  -- The entries of the reindexed matrix are `U (e x) (e y)`; `s (e x) = s (e y)` exactly when
  -- `x` and `y` lie in the same summand.
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁₂, h₂₁⟩ j k hjk ↦ ?_⟩
  · ext i j
    exact h _ _ (by simp [hs, hab])
  · ext i j
    exact h _ _ (by simp [hs, Ne.symm hab])
  obtain ⟨x, rfl⟩ := e.surjective j
  obtain ⟨y, rfl⟩ := e.surjective k
  rcases x with i | i <;> rcases y with j | j
  · simp [hs] at hjk
  · simpa [toBlocks₁₂] using congr_fun₂ h₁₂ i j
  · simpa [toBlocks₂₁] using congr_fun₂ h₂₁ i j
  · simp [hs] at hjk

/-- **The coadjoint stabilizer of `U(n)` at a covector with two eigenvalues is `U(n) × U(m)`**, as a
topological group, through the block-diagonal embedding `(A, B) ↦ diag(A, B)` reindexed along
`e : n ⊕ m ≃ ι`, when `s` takes the value `a` on the image of `n` and `b ≠ a` on that of `m`. -/
def unitaryBlockStabilizerContinuousMulEquiv (e : n ⊕ m ≃ ι) {s : ι → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hs : ∀ x, s (e x) = Sum.elim (fun _ ↦ a) (fun _ ↦ b) x) :
    unitary (Matrix n n ℂ) × unitary (Matrix m m ℂ) ≃ₜ*
      (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
        (unitary (Matrix ι ι ℂ))).stabilizer
        (unitaryTorusDualInclusion ι s ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap) :=
  let φ := (unitaryReindexContinuousMulEquiv ℂ e).toMulEquiv.toMonoidHom.comp
    (UnitaryGroup.sum : unitaryGroup n ℂ × unitaryGroup m ℂ →* _)
  have hφ : Function.Injective φ := by
    simpa [φ] using (unitaryReindexContinuousMulEquiv ℂ e).injective.comp UnitaryGroup.sum_injective
  let f := (MonoidHom.ofInjective hφ).trans (MulEquiv.subgroupCongr
    (stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_eq_range e hab hs).symm)
  -- `f` is `φ` with restricted codomain, and `φ` is continuous since its matrix is `e(diag(A, B))`.
  have hf : Continuous f := continuous_induced_rng.2 <|
    ((unitaryReindexContinuousMulEquiv ℂ e).continuous.comp UnitaryGroup.continuous_sum).congr
      fun p ↦ by
        simp only [Function.comp_apply, f]
        rw [MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply]
        simp [φ]
  { toMulEquiv := f
    continuous_toFun := hf
    continuous_invFun := hf.continuous_symm_of_equiv_compact_to_t2 (f := f.toEquiv) }

/-- `unitaryBlockStabilizerContinuousMulEquiv` sends `(A, B)` to the matrix `diag(A, B)` reindexed
along `e`. -/
@[simp]
theorem coe_unitaryBlockStabilizerContinuousMulEquiv_apply (e : n ⊕ m ≃ ι) {s : ι → ℝ} {a b : ℝ}
    (hab : a ≠ b) (hs : ∀ x, s (e x) = Sum.elim (fun _ ↦ a) (fun _ ↦ b) x)
    (p : unitary (Matrix n n ℂ) × unitary (Matrix m m ℂ)) :
    ((unitaryBlockStabilizerContinuousMulEquiv e hab hs p : unitary (Matrix ι ι ℂ)) :
        Matrix ι ι ℂ) =
      reindex e e (fromBlocks (p.1 : Matrix n n ℂ) 0 0 p.2) := by
  rw [unitaryBlockStabilizerContinuousMulEquiv, ContinuousMulEquiv.coe_mk, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply]
  simp [coe_unitaryReindexContinuousMulEquiv_apply]

/-- The first component of the inverse of `unitaryBlockStabilizerContinuousMulEquiv` is the upper
left block of the matrix reindexed along `e.symm`. -/
@[simp]
theorem coe_fst_unitaryBlockStabilizerContinuousMulEquiv_symm_apply (e : n ⊕ m ≃ ι) {s : ι → ℝ}
    {a b : ℝ} (hab : a ≠ b) (hs : ∀ x, s (e x) = Sum.elim (fun _ ↦ a) (fun _ ↦ b) x)
    (U : (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
      (unitary (Matrix ι ι ℂ))).stabilizer
      (unitaryTorusDualInclusion ι s ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap)) :
    (((unitaryBlockStabilizerContinuousMulEquiv e hab hs).symm U).1 : Matrix n n ℂ) =
      (reindex e.symm e.symm ((U : unitary (Matrix ι ι ℂ)) : Matrix ι ι ℂ)).toBlocks₁₁ := by
  obtain ⟨p, rfl⟩ := (unitaryBlockStabilizerContinuousMulEquiv e hab hs).surjective U
  simp

/-- The second component of the inverse of `unitaryBlockStabilizerContinuousMulEquiv` is the lower
right block of the matrix reindexed along `e.symm`. -/
@[simp]
theorem coe_snd_unitaryBlockStabilizerContinuousMulEquiv_symm_apply (e : n ⊕ m ≃ ι) {s : ι → ℝ}
    {a b : ℝ} (hab : a ≠ b) (hs : ∀ x, s (e x) = Sum.elim (fun _ ↦ a) (fun _ ↦ b) x)
    (U : (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
      (unitary (Matrix ι ι ℂ))).stabilizer
      (unitaryTorusDualInclusion ι s ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap)) :
    (((unitaryBlockStabilizerContinuousMulEquiv e hab hs).symm U).2 : Matrix m m ℂ) =
      (reindex e.symm e.symm ((U : unitary (Matrix ι ι ℂ)) : Matrix ι ι ℂ)).toBlocks₂₂ := by
  obtain ⟨p, rfl⟩ := (unitaryBlockStabilizerContinuousMulEquiv e hab hs).surjective U
  simp

omit [DecidableEq n] [DecidableEq m] in
/-- **The dimension of a coadjoint stabilizer of `U(n)` with two eigenvalues.** When `s` takes
the value `a` on the image of `n` and `b ≠ a` on that of `m`, under `e : n ⊕ m ≃ ι`, the Lie
algebra of the stabilizer of `⟨diag(s), ·⟩` has dimension `|n|² + |m|²`, that of `U(n) × U(m)`. -/
theorem finrank_lieSubalgebraOfSubgroup_stabilizer_unitaryTorusDualInclusion_comp
    (e : n ⊕ m ≃ ι) {s : ι → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hs : ∀ x, s (e x) = Sum.elim (fun _ ↦ a) (fun _ ↦ b) x) :
    finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix ι ι ℂ))
        ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).stabilizer
          (unitaryTorusDualInclusion ι s ∘ₗ
            (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap))) =
      Fintype.card n ^ 2 + Fintype.card m ^ 2 := by
  rw [finrank_lieSubalgebraOfSubgroup_stabilizer_unitaryTorusDualInclusion_comp_eq_card,
    Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, ← e.sum_comp]
  refine (Finset.sum_congr rfl fun x _ ↦
    (e.sum_comp fun y ↦ if s (e x) = s y then 1 else 0).symm).trans ?_
  simp only [Fintype.sum_sum_type, hs, Sum.elim_inl, Sum.elim_inr, hab, Ne.symm hab,
    ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, sq]

end TwoBlocks

end TauCeti
