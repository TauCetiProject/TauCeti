/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.LinearAlgebra.Matrix.RowCol

/-!
# Sums over the rational vectors of one norm

Let `E` be a CM field and `G_f` the finite adelic unitary group of the standard definite form of
rank `n′`. For a function `Φ₀` on `𝔸_f^{n′}` and `α ∈ E`, the **sum over the rational vectors of
norm `α`** is the function `σ(g) = ∑_{x ∈ E^{n′}, x* x = α} Φ₀(g⁻¹ x)` on `G_f`, the function
whose class sum Siegel's formula computes. This file defines it, with its analogue for `n′ × p`
matrices with `ξ* ξ = B`, for a `p × p` matrix `B`, and shows that both are left invariant under the
rational points and right invariant under the elements fixing `Φ₀`.

## Main definitions

* `TauCeti.normVectorSum`: `σ(g) = ∑_{x* x = α} Φ₀(g⁻¹ x)`.
* `TauCeti.gramMatrixSum`: `g ↦ ∑_{ξ* ξ = B} Φ₀(g⁻¹ ξ)` over the rational `n′ × p` matrices.

## Main results

* `TauCeti.gramMatrixSum_mul_left`, `TauCeti.gramMatrixSum_mul_right`: the invariances.
* `TauCeti.normVectorSum_eq_gramMatrixSum`: vectors are `n′ × 1` matrices.
* `TauCeti.normVectorSum_mul_left`, `TauCeti.normVectorSum_mul_right`: the invariances of the
  sum over vectors.

## Attribution

Adapted from the vector sums of `classSum_eq_mul_normDensity` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing
open TauCeti.GlobalNumberFields

namespace TauCeti

open FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

section Matrices

variable {n' p : Type*} [Fintype n'] [DecidableEq n']

open Classical in
variable (n' p) in
/-- The **sum over the rational matrices of Gram matrix `B`**: on `G_f`, the function
`g ↦ ∑_{ξ ∈ E^{n′ × p}, ξ* ξ = B} Φ₀(g⁻¹ ξ)`. -/
def gramMatrixSum (Φ₀ : (n' × p → 𝔸ᶠ[E]) → ℂ) (B : Matrix p p E)
    (g : finiteAdelicUnitaryGroup E n') : ℂ :=
  ∑' ξ : Matrix n' p E, if ξᴴ * ξ = B then
    Φ₀ (fun ij ↦ ((((g : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
      ξ.map (algebraMap E 𝔸ᶠ[E])) ij.1 ij.2) else 0

open Classical in
/-- The defining formula of `gramMatrixSum`. -/
theorem gramMatrixSum_def (Φ₀ : (n' × p → 𝔸ᶠ[E]) → ℂ) (B : Matrix p p E)
    (g : finiteAdelicUnitaryGroup E n') :
    gramMatrixSum n' p Φ₀ B g = ∑' ξ : Matrix n' p E, if ξᴴ * ξ = B then
      Φ₀ (fun ij ↦ ((((g : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
        ξ.map (algebraMap E 𝔸ᶠ[E])) ij.1 ij.2) else 0 :=
  (rfl)

/-- The sum over the rational matrices of Gram matrix `B` is left invariant under the rational
points of the standard space. -/
theorem gramMatrixSum_mul_left (Φ₀ : (n' × p → 𝔸ᶠ[E]) → ℂ) (B : Matrix p p E)
    {γ : finiteAdelicUnitaryGroup E n'}
    (hγ : γ ∈ (FramedHermitianSpace.standard E n').finiteRationalPoints)
    (g : finiteAdelicUnitaryGroup E n') :
    gramMatrixSum n' p Φ₀ B (γ * g) = gramMatrixSum n' p Φ₀ B g := by
  rw [finiteRationalPoints_def, MonoidHom.mem_range] at hγ
  obtain ⟨γ₀, rfl⟩ := hγ
  classical
  -- reindex by `ξ ↦ γ₀ ξ`
  let e := MulAction.toPerm (β := Matrix n' p E) (γ₀ : GL n' E)
  rw [gramMatrixSum_def, gramMatrixSum_def, ← e.tsum_eq]
  refine tsum_congr fun ξ ↦ ?_
  have hn : (e ξ)ᴴ * e ξ = ξᴴ * ξ := by
    simpa [e, GeneralLinearGroup.smul_def, Matrix.mul_assoc] using
      unitaryGroupOf.conjTranspose_mul_mul_mul_self γ₀ ξ
  have hX : (((((FramedHermitianSpace.standard E n').finiteRationalEmbedding γ₀ * g :
      finiteAdelicUnitaryGroup E n') : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
        (e ξ).map (algebraMap E 𝔸ᶠ[E]) =
      (((g : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
        ξ.map (algebraMap E 𝔸ᶠ[E]) := by
    simp only [e, MulAction.toPerm_apply, GeneralLinearGroup.smul_def, Subgroup.coe_mul,
      _root_.mul_inv_rev, Units.val_mul, coe_finiteRationalEmbedding, frame_standard, Prod.snd_one,
      inv_one, one_mul, mul_one, Matrix.map_mul, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, ← GeneralLinearGroup.val_map_apply, Units.inv_mul, Matrix.one_mul]
  rw [hn, hX]

/-- The sum over the rational matrices of Gram matrix `B` is right invariant under every element
fixing `Φ₀`. -/
theorem gramMatrixSum_mul_right (Φ₀ : (n' × p → 𝔸ᶠ[E]) → ℂ) (B : Matrix p p E)
    {k : finiteAdelicUnitaryGroup E n'}
    (hk : ∀ X : Matrix n' p 𝔸ᶠ[E],
      Φ₀ (fun ij ↦ ((((k : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) * X) ij.1 ij.2) =
        Φ₀ (fun ij ↦ X ij.1 ij.2))
    (g : finiteAdelicUnitaryGroup E n') :
    gramMatrixSum n' p Φ₀ B (g * k) = gramMatrixSum n' p Φ₀ B g := by
  classical
  rw [gramMatrixSum_def, gramMatrixSum_def]
  refine tsum_congr fun ξ ↦ ?_
  simp only [Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, hk]

end Matrices

section Vectors

variable {n' : Type*} [Fintype n'] [DecidableEq n']

open Classical in
variable (n') in
/-- The **sum over the rational vectors of norm `α`**: on `G_f`, the function
`g ↦ ∑_{x ∈ E^{n′}, x* x = α} Φ₀(g⁻¹ x)`. -/
def normVectorSum (Φ₀ : (n' → 𝔸ᶠ[E]) → ℂ) (α : E) (g : finiteAdelicUnitaryGroup E n') : ℂ :=
  ∑' x : n' → E, if star x ⬝ᵥ x = α then
    Φ₀ ((((g : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *ᵥ
      fun i ↦ algebraMap E 𝔸ᶠ[E] (x i)) else 0

open Classical in
/-- The defining formula of `normVectorSum`. -/
theorem normVectorSum_def (Φ₀ : (n' → 𝔸ᶠ[E]) → ℂ) (α : E)
    (g : finiteAdelicUnitaryGroup E n') :
    normVectorSum n' Φ₀ α g = ∑' x : n' → E, if star x ⬝ᵥ x = α then
      Φ₀ ((((g : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *ᵥ
        fun i ↦ algebraMap E 𝔸ᶠ[E] (x i)) else 0 :=
  (rfl)

/-- The sum over the rational vectors of norm `α` is the sum over the rational `n′ × 1` matrices
whose Gram matrix is the scalar `α`. -/
theorem normVectorSum_eq_gramMatrixSum (Φ₀ : (n' → 𝔸ᶠ[E]) → ℂ) (α : E)
    (g : finiteAdelicUnitaryGroup E n') :
    normVectorSum n' Φ₀ α g =
      gramMatrixSum n' Unit (fun y ↦ Φ₀ fun i ↦ y (i, ())) (α • 1) g := by
  classical
  let e : (n' → E) ≃ Matrix n' Unit E :=
    ((Matrix.colEquiv n' Unit E).trans (Equiv.funUnique Unit (n' → E))).symm
  have he (x : n' → E) : e x = replicateCol Unit x :=
    (Equiv.symm_apply_eq _).2 (by simp [col_replicateCol])
  rw [normVectorSum_def, gramMatrixSum_def, ← e.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  simp only [he, conjTranspose_replicateCol_mul_replicateCol, smul_left_inj one_ne_zero]
  split_ifs
  · refine congrArg Φ₀ (funext fun i ↦ ?_)
    have h := congrFun (col_mul_eq_mulVec_col
      (M := (((g : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]))
      (N := (replicateCol Unit x).map (algebraMap E 𝔸ᶠ[E])) (i := ())) i
    simpa only [col_apply, col_map, col_replicateCol, Function.comp_def] using h.symm
  · rfl

/-- The sum over the rational vectors of norm `α` is left invariant under the rational points of
the standard space. -/
theorem normVectorSum_mul_left (Φ₀ : (n' → 𝔸ᶠ[E]) → ℂ) (α : E)
    {γ : finiteAdelicUnitaryGroup E n'}
    (hγ : γ ∈ (FramedHermitianSpace.standard E n').finiteRationalPoints)
    (g : finiteAdelicUnitaryGroup E n') :
    normVectorSum n' Φ₀ α (γ * g) = normVectorSum n' Φ₀ α g := by
  rw [normVectorSum_eq_gramMatrixSum, normVectorSum_eq_gramMatrixSum, gramMatrixSum_mul_left _ _ hγ]

/-- The sum over the rational vectors of norm `α` is right invariant under every element
fixing `Φ₀`. -/
theorem normVectorSum_mul_right (Φ₀ : (n' → 𝔸ᶠ[E]) → ℂ) (α : E)
    {k : finiteAdelicUnitaryGroup E n'}
    (hk : ∀ x : n' → 𝔸ᶠ[E], Φ₀ ((((k : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *ᵥ x) =
      Φ₀ x)
    (g : finiteAdelicUnitaryGroup E n') :
    normVectorSum n' Φ₀ α (g * k) = normVectorSum n' Φ₀ α g := by
  classical
  rw [normVectorSum_def, normVectorSum_def]
  refine tsum_congr fun x ↦ ?_
  simp only [Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec, hk]

end Vectors

end TauCeti
