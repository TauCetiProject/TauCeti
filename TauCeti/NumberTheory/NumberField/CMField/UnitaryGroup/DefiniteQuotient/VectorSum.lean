/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import Mathlib.Algebra.FiniteSupport.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.NormOneVectors
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.Topology.Algebra.Support.LeftInverse

/-!
# Sums over the rational vectors of one norm

Let `E` be a CM field and `G_f` the finite adelic unitary group of the standard definite form of
rank `n′`. For a function `Φ₀` on `𝔸_f^{n′}` and `α ∈ E`, the **sum over the rational vectors of
norm `α`** is the function `σ(g) = ∑_{x ∈ E^{n′}, x* x = α} Φ₀(g⁻¹ x)` on `G_f`, the function
whose class sum Siegel's formula computes. This file defines it, with its analogue for `n′ × p`
matrices with `ξ* ξ = B`, for a `p × p` matrix `B`, and shows that both are left invariant under the
rational points and right invariant under the elements fixing `Φ₀`. For compactly supported
`Φ₀`, both sums at each unitary point have only finitely many nonzero terms.

## Main definitions

* `TauCeti.normVectorSum`: `σ(g) = ∑_{x* x = α} Φ₀(g⁻¹ x)`.
* `TauCeti.gramMatrixSum`: `g ↦ ∑_{ξ* ξ = B} Φ₀(g⁻¹ ξ)` over the rational `n′ × p` matrices.

## Main results

* `TauCeti.gramMatrixSum_mul_left`, `TauCeti.gramMatrixSum_mul_right`: the invariances.
* `TauCeti.normVectorSum_eq_gramMatrixSum`: vectors are `n′ × 1` matrices.
* `TauCeti.normVectorSum_mul_left`, `TauCeti.normVectorSum_mul_right`: the invariances of the
  sum over vectors.
* `TauCeti.finite_setOf_star_dotProduct_eq_of_isCompact`: a fixed rational norm shell meets a
  compact condition at the finite places in only finitely many vectors.
* `TauCeti.hasFiniteSupport_normVectorSum_term`: the summands of the norm-shell sum are finitely
  supported after any invertible finite adelic change of coordinates.
* `TauCeti.hasSum_normVectorSum`: the vector sum of a compactly supported function converges.
* `TauCeti.finite_setOf_conjTranspose_mul_eq_of_isCompact` gives finiteness of a fixed Gram shell
  under a compact condition at finite places.
* `TauCeti.hasFiniteSupport_gramMatrixSum_term` and `TauCeti.hasSum_gramMatrixSum` give finite
  support and convergence for the Gram-matrix sum.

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

/-- The summand of `normVectorSum` at `x` is the summand of `gramMatrixSum` at the matrix with the
single column `x`, for the Gram matrix with the single entry `α`. -/
private theorem normVectorSum_term_eq_gramMatrixSum_term {A : Type*} [Zero A]
    (Φ₀ : (n' → 𝔸ᶠ[E]) → A) (α : E) (g : GL n' 𝔸ᶠ[E]) (x : n' → E)
    {_ : Decidable (star x ⬝ᵥ x = α)}
    {_ : Decidable ((replicateCol Unit x)ᴴ * replicateCol Unit x = α • (1 : Matrix Unit Unit E))} :
    (if star x ⬝ᵥ x = α then
      Φ₀ ((↑g⁻¹ : Matrix n' n' 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (x i)) else 0) =
    if (replicateCol Unit x)ᴴ * replicateCol Unit x = α • (1 : Matrix Unit Unit E) then
      Φ₀ (fun i ↦ ((↑g⁻¹ : Matrix n' n' 𝔸ᶠ[E]) *
        (replicateCol Unit x).map (algebraMap E 𝔸ᶠ[E])) i ()) else 0 := by
  refine if_congr ?_ (congrArg Φ₀ (funext fun i ↦ ?_)) rfl
  · simp only [conjTranspose_replicateCol_mul_replicateCol, smul_left_inj one_ne_zero]
  · have h := congrFun (col_mul_eq_mulVec_col (M := (↑g⁻¹ : Matrix n' n' 𝔸ᶠ[E]))
      (N := (replicateCol Unit x).map (algebraMap E 𝔸ᶠ[E])) (i := ())) i
    simpa only [col_apply, col_map, col_replicateCol, Function.comp_def] using h.symm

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
  rw [he]
  exact normVectorSum_term_eq_gramMatrixSum_term Φ₀ α (g : GL n' 𝔸ᶠ[E]) x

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

omit [DecidableEq n'] in
/-- At fixed Hermitian norm, only finitely many rational vectors have their finite adelic image
in a given compact set. -/
theorem finite_setOf_star_dotProduct_eq_of_isCompact (α : E) {C : Set (n' → 𝔸ᶠ[E])}
    (hC : IsCompact C) :
    {x : n' → E | star x ⬝ᵥ x = α ∧ algebraMap E 𝔸ᶠ[E] ∘ x ∈ C}.Finite := by
  classical
  simpa only [gram_standard, one_mulVec] using
    (standard E n').finite_setOf_star_dotProduct_gram_mulVec_eq_of_isCompact α hC

section GramConvergence

variable {p : Type*} [Finite p]

omit [DecidableEq n'] in
/-- A fixed Gram shell has only finitely many rational matrices satisfying a compact condition at
finite places. Each diagonal entry of the Gram matrix fixes the norm of the corresponding column.
-/
theorem finite_setOf_conjTranspose_mul_eq_of_isCompact (B : Matrix p p E)
    {C : Set (n' × p → 𝔸ᶠ[E])} (hC : IsCompact C) :
    {ξ : Matrix n' p E | ξᴴ * ξ = B ∧ (fun ij ↦ algebraMap E 𝔸ᶠ[E] (ξ ij.1 ij.2)) ∈ C}.Finite := by
  let column (j : p) (x : n' × p → 𝔸ᶠ[E]) (i : n') := x (i, j)
  let S (j : p) := {y : n' → E | star y ⬝ᵥ y = B j j ∧
    algebraMap E 𝔸ᶠ[E] ∘ y ∈ column j '' C}
  have hS (j : p) : (S j).Finite :=
    finite_setOf_star_dotProduct_eq_of_isCompact (B j j)
      (hC.image (continuous_pi fun i ↦ continuous_apply (i, j)))
  refine ((Set.Finite.pi' hS).preimage (colEquiv n' p E).injective.injOn).subset ?_
  intro ξ hξ j
  refine ⟨?_, ⟨_, hξ.2, ?_⟩⟩
  · simpa only [coe_colEquiv, col_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
      Pi.star_apply] using congrArg (fun U : Matrix p p E ↦ U j j) hξ.1
  · funext i
    simp only [column, coe_colEquiv, Function.comp_apply, col_apply]

open Classical in
/-- A compactly supported function yields finitely many nonzero summands on a fixed Gram shell
under an invertible finite-adelic change of coordinates. -/
theorem hasFiniteSupport_gramMatrixSum_term {A : Type*} [Zero A] {Φ₀ : (n' × p → 𝔸ᶠ[E]) → A}
    (hΦ₀ : HasCompactSupport Φ₀) (B : Matrix p p E) (g : GL n' 𝔸ᶠ[E]) :
    Function.HasFiniteSupport (fun ξ : Matrix n' p E ↦ if ξᴴ * ξ = B then
      Φ₀ (fun ij ↦ ((↑g⁻¹ : Matrix n' n' 𝔸ᶠ[E]) * ξ.map (algebraMap E 𝔸ᶠ[E])) ij.1 ij.2)
      else 0) := by
  let act (x : n' × p → 𝔸ᶠ[E]) (ij : n' × p) :=
    ((↑g : Matrix n' n' 𝔸ᶠ[E]) * Matrix.of (Function.curry x)) ij.1 ij.2
  have hmat : Continuous (fun x : n' × p → 𝔸ᶠ[E] ↦ Matrix.of (Function.curry x)) :=
    continuous_matrix fun i j ↦ continuous_apply (i, j)
  have hact : Continuous act := continuous_pi fun ij ↦
    (continuous_const.matrix_mul hmat).matrix_elem ij.1 ij.2
  refine (finite_setOf_conjTranspose_mul_eq_of_isCompact B (hΦ₀.image hact)).subset fun ξ hξ ↦ ?_
  rw [Function.mem_support] at hξ
  split at hξ
  next hB =>
    refine ⟨hB, _, subset_tsupport Φ₀ hξ, ?_⟩
    let X := (↑g⁻¹ : Matrix n' n' 𝔸ᶠ[E]) * ξ.map (algebraMap E 𝔸ᶠ[E])
    have heq : Matrix.of (Function.curry fun ij : n' × p ↦ X ij.1 ij.2) = X :=
      Matrix.ext fun i j ↦ by simp only [Matrix.of_apply, Function.curry_apply]
    funext ij
    simp only [act, heq, X, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Matrix.map_apply]
  next => exact (hξ rfl).elim

open Classical in
/-- The Gram-matrix sum against a compactly supported function converges at every finite unitary
point. -/
theorem hasSum_gramMatrixSum {Φ₀ : (n' × p → 𝔸ᶠ[E]) → ℂ} (hΦ₀ : HasCompactSupport Φ₀)
    (B : Matrix p p E) (g : finiteAdelicUnitaryGroup E n') :
    HasSum (fun ξ : Matrix n' p E ↦ if ξᴴ * ξ = B then
      Φ₀ (fun ij ↦ ((↑(g : GL n' 𝔸ᶠ[E])⁻¹ : Matrix n' n' 𝔸ᶠ[E]) *
        ξ.map (algebraMap E 𝔸ᶠ[E])) ij.1 ij.2) else 0) (gramMatrixSum n' p Φ₀ B g) := by
  rw [gramMatrixSum_def]
  exact (summable_of_hasFiniteSupport
    (hasFiniteSupport_gramMatrixSum_term hΦ₀ B (g : GL n' 𝔸ᶠ[E]))).hasSum

end GramConvergence

open Classical in
/-- For an invertible finite adelic matrix and a compactly supported function, only finitely many
rational vectors of a fixed Hermitian norm give nonzero values after the change of coordinates. -/
theorem hasFiniteSupport_normVectorSum_term {A : Type*} [Zero A] {Φ₀ : (n' → 𝔸ᶠ[E]) → A}
    (hΦ₀ : HasCompactSupport Φ₀) (α : E) (g : GL n' 𝔸ᶠ[E]) :
    Function.HasFiniteSupport (fun x : n' → E ↦ if star x ⬝ᵥ x = α then
      Φ₀ ((↑g⁻¹ : Matrix n' n' 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (x i)) else 0) := by
  have hΦ : HasCompactSupport (fun y : n' × Unit → 𝔸ᶠ[E] ↦ Φ₀ (fun i ↦ y (i, ()))) :=
    hΦ₀.comp_of_leftInverse (f' := fun x ij ↦ x ij.1)
      (continuous_pi fun i ↦ continuous_apply (i, ()))
      (continuous_pi fun ij ↦ continuous_apply ij.1)
      (fun y ↦ funext fun ij ↦ congrArg y (Prod.ext rfl (Subsingleton.elim _ _)))
  have hfin := (hasFiniteSupport_gramMatrixSum_term hΦ (α • 1) g).fun_comp_of_injective
    (Matrix.replicateCol_injective (ι := Unit))
  convert hfin using 1
  funext x
  exact normVectorSum_term_eq_gramMatrixSum_term Φ₀ α g x

open Classical in
/-- The sum over rational vectors of fixed Hermitian norm against a compactly supported function
converges at every finite unitary point. -/
theorem hasSum_normVectorSum {Φ₀ : (n' → 𝔸ᶠ[E]) → ℂ} (hΦ₀ : HasCompactSupport Φ₀)
    (α : E) (g : finiteAdelicUnitaryGroup E n') :
    HasSum (fun x : n' → E ↦ if star x ⬝ᵥ x = α then
      Φ₀ ((((g : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *ᵥ
        fun i ↦ algebraMap E 𝔸ᶠ[E] (x i)) else 0) (normVectorSum n' Φ₀ α g) := by
  rw [normVectorSum_def]
  exact (summable_of_hasFiniteSupport
    (hasFiniteSupport_normVectorSum_term hΦ₀ α (g : GL n' 𝔸ᶠ[E]))).hasSum

end Vectors

end TauCeti
