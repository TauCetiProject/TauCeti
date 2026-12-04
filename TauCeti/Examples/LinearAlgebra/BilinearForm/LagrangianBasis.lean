/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Symplectic bases and Lagrangian complements in dimension two

Checks for symplectic bases adapted to a Lagrangian, in the smallest cases.

* On `K²` with `ω((a, b), (c, d)) = a d - b c`, the standard vectors `e₁ = (1, 0)` and
  `f₁ = (0, 1)` satisfy `ω(e₁, e₁) = ω(f₁, f₁) = 0` and `ω(e₁, f₁) = 1`. Since `Matrix.J` pairs
  `inl i` with `inr i` to `-1`, the basis with Gram matrix `Matrix.J` is `e₁, -f₁`. The line
  `X = K e₁` is Lagrangian, with the Lagrangian complement `Y = K f₁`.
* A one-dimensional space carries no nondegenerate alternating form, since `ω(v, v) = 0` forces
  `ω = 0`: the smallest odd-dimensional case.
* Over `𝔽₂`, the form `a d + b c` on `𝔽₂²` is alternating and nondegenerate, and `e₁, f₁` is a
  basis with Gram matrix `Matrix.J`, as `-1 = 1`.
  The symmetric form `a c + b d` is not alternating, as `e₁` pairs to `1` with itself, and it has
  no symplectic basis: over `𝔽₂` its diagonal `v ↦ a² + b² = a + b` is linear, so it cannot vanish
  on a basis.
-/

public section

open LinearMap (BilinForm)
open Module Submodule

namespace TauCeti.LagrangianBasisExamples

/-! ### The standard symplectic plane -/

section Plane

variable {K : Type*} [Field K]

/-- The standard symplectic form `ω((a, b), (c, d)) = a d - b c` on `K²`. -/
noncomputable abbrev ω : BilinForm K (Fin 2 → K) := Matrix.toBilin' !![0, 1; -1, 0]

/-- The vector `e₁ = (1, 0)`. -/
abbrev e₁ : Fin 2 → K := Pi.single 0 1

/-- The vector `f₁ = (0, 1)`. -/
abbrev f₁ : Fin 2 → K := Pi.single 1 1

/-- `ω((a, b), (c, d)) = a d - b c`. -/
theorem ω_apply (x y : Fin 2 → K) : ω x y = x 0 * y 1 - x 1 * y 0 := by
  simp [Matrix.toBilin'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- `ω` is alternating. -/
theorem isAlt_ω : (ω (K := K)).IsAlt := fun x ↦ by
  rw [ω_apply]
  ring

/-- `ω` is nondegenerate: its matrix has determinant `1`. -/
theorem nondegenerate_ω : (ω (K := K)).Nondegenerate := by
  rw [BilinForm.nondegenerate_toBilin'_iff_det_ne_zero, Matrix.det_fin_two_of]
  simp

/-- `ω(e₁, e₁) = 0`. -/
theorem ω_e₁_e₁ : ω (e₁ (K := K)) e₁ = 0 := by simp

/-- `ω(f₁, f₁) = 0`. -/
theorem ω_f₁_f₁ : ω (f₁ (K := K)) f₁ = 0 := by simp

/-- `ω(e₁, f₁) = 1`. -/
theorem ω_e₁_f₁ : ω (e₁ (K := K)) f₁ = 1 := by simp

/-- `e₁, -f₁` is a symplectic basis of `ω`: its Gram matrix is `Matrix.J`, which pairs `inl 0`
with `inr 0` to `-1`. -/
theorem exists_basis_toMatrix_ω_eq_J : ∃ b : Basis (Fin 1 ⊕ Fin 1) K (Fin 2 → K),
    b (.inl 0) = e₁ ∧ b (.inr 0) = -f₁ ∧ BilinForm.toMatrix b ω = Matrix.J (Fin 1) K := by
  set b := ((Pi.basisFun K (Fin 2)).reindex (finSumFinEquiv (m := 1) (n := 1)).symm).unitsSMul
    (Sum.elim 1 (-1))
  have h₁ : b (.inl 0) = e₁ := by
    rw [Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_symm, finSumFinEquiv_apply_left]
    simp
  have h₂ : b (.inr 0) = -f₁ := by
    rw [Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_symm, finSumFinEquiv_apply_right]
    simp
  refine ⟨b, h₁, h₂, ?_⟩
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [h₁, h₂, Matrix.J]

/-- A vector lies on the line `K e₁` exactly when its second coordinate vanishes. -/
theorem mem_span_e₁_iff {x : Fin 2 → K} : x ∈ K ∙ e₁ ↔ x 1 = 0 := by
  rw [mem_span_singleton]
  refine ⟨fun ⟨a, ha⟩ ↦ by simp [← ha], fun hx ↦ ⟨x 0, funext fun i ↦ ?_⟩⟩
  fin_cases i <;> simp [hx]

/-- A vector lies on the line `K f₁` exactly when its first coordinate vanishes. -/
theorem mem_span_f₁_iff {x : Fin 2 → K} : x ∈ K ∙ f₁ ↔ x 0 = 0 := by
  rw [mem_span_singleton]
  refine ⟨fun ⟨a, ha⟩ ↦ by simp [← ha], fun hx ↦ ⟨x 1, funext fun i ↦ ?_⟩⟩
  fin_cases i <;> simp [hx]

/-- The line `X = K e₁` is Lagrangian: it is its own orthogonal. -/
theorem orthogonal_span_e₁ : (ω (K := K)).orthogonal (K ∙ e₁) = K ∙ e₁ := by
  ext x
  rw [BilinForm.mem_orthogonal_iff, mem_span_e₁_iff]
  refine ⟨fun h ↦ by simpa [ω_apply] using h e₁ (mem_span_singleton_self _), fun hx n hn ↦ ?_⟩
  rw [mem_span_e₁_iff] at hn
  simp [ω_apply, hx, hn]

/-- The line `Y = K f₁` is Lagrangian. -/
theorem orthogonal_span_f₁ : (ω (K := K)).orthogonal (K ∙ f₁) = K ∙ f₁ := by
  ext x
  rw [BilinForm.mem_orthogonal_iff, mem_span_f₁_iff]
  refine ⟨fun h ↦ by simpa [ω_apply] using h f₁ (mem_span_singleton_self _), fun hx n hn ↦ ?_⟩
  rw [mem_span_f₁_iff] at hn
  simp [ω_apply, hx, hn]

/-- The lines `K e₁` and `K f₁` are complementary; with `orthogonal_span_f₁`, `K f₁` is a
Lagrangian complement of `K e₁`. -/
theorem isCompl_span_e₁_f₁ : IsCompl (K ∙ (e₁ : Fin 2 → K)) (K ∙ f₁) := by
  refine ⟨disjoint_def.2 fun x hx hy ↦ ?_, _root_.codisjoint_iff.2 (eq_top_iff.2 fun x _ ↦ ?_)⟩
  · rw [mem_span_e₁_iff] at hx
    rw [mem_span_f₁_iff] at hy
    funext i
    fin_cases i <;> simp [hx, hy]
  · refine mem_sup.2 ⟨x 0 • e₁, mem_span_e₁_iff.2 (by simp), x 1 • f₁,
      mem_span_f₁_iff.2 (by simp), funext fun i ↦ ?_⟩
    fin_cases i <;> simp

end Plane

/-! ### Odd dimension -/

/-- A one-dimensional space carries no nondegenerate alternating form. -/
theorem not_nondegenerate_of_isAlt_of_finrank_eq_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (hV : finrank K V = 1) {B : BilinForm K V} (hB : B.IsAlt) :
    ¬ B.Nondegenerate := fun hnd ↦ by
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hV
  simpa [hV] using hB.even_finrank hnd

/-! ### Characteristic two -/

section CharTwo

/-- The form `a d + b c` on `𝔽₂²`. -/
noncomputable abbrev ω₂ : BilinForm (ZMod 2) (Fin 2 → ZMod 2) := Matrix.toBilin' !![0, 1; 1, 0]

/-- `ω₂((a, b), (c, d)) = a d + b c`. -/
theorem ω₂_apply (x y : Fin 2 → ZMod 2) : ω₂ x y = x 0 * y 1 + x 1 * y 0 := by
  simp [Matrix.toBilin'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Over `𝔽₂`, the form `a d + b c` is alternating. -/
theorem isAlt_ω₂ : ω₂.IsAlt := fun x ↦ by
  rw [ω₂_apply, mul_comm (x 1)]
  exact CharTwo.add_self_eq_zero _

/-- Over `𝔽₂`, the form `a d + b c` is nondegenerate: its determinant is `-1 = 1`. -/
theorem nondegenerate_ω₂ : ω₂.Nondegenerate := by
  rw [BilinForm.nondegenerate_toBilin'_iff_det_ne_zero, Matrix.det_fin_two_of]
  decide

/-- `ω₂(e₁, e₁) = 0`. -/
theorem ω₂_e₁_e₁ : ω₂ e₁ e₁ = 0 := by simp

/-- `ω₂(f₁, f₁) = 0`. -/
theorem ω₂_f₁_f₁ : ω₂ f₁ f₁ = 0 := by simp

/-- `ω₂(e₁, f₁) = 1`. -/
theorem ω₂_e₁_f₁ : ω₂ e₁ f₁ = 1 := by simp

/-- Over `𝔽₂`, `e₁, f₁` is a symplectic basis of `a d + b c`: its Gram matrix is `Matrix.J`, since
`ω₂(e₁, f₁) = 1 = -1`. -/
theorem exists_basis_toMatrix_ω₂_eq_J : ∃ b : Basis (Fin 1 ⊕ Fin 1) (ZMod 2) (Fin 2 → ZMod 2),
    b (.inl 0) = e₁ ∧ b (.inr 0) = f₁ ∧ BilinForm.toMatrix b ω₂ = Matrix.J (Fin 1) (ZMod 2) := by
  set b := (Pi.basisFun (ZMod 2) (Fin 2)).reindex (finSumFinEquiv (m := 1) (n := 1)).symm
  have h₁ : b (.inl 0) = e₁ := by
    rw [Basis.reindex_apply, Equiv.symm_symm, finSumFinEquiv_apply_left]
    simp
  have h₂ : b (.inr 0) = f₁ := by
    rw [Basis.reindex_apply, Equiv.symm_symm, finSumFinEquiv_apply_right]
    simp
  refine ⟨b, h₁, h₂, ?_⟩
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [h₁, h₂, Matrix.J]

/-- The symmetric form `a c + b d` on `𝔽₂²`. -/
noncomputable abbrev dot₂ : BilinForm (ZMod 2) (Fin 2 → ZMod 2) := Matrix.toBilin' 1

/-- `dot₂((a, b), (c, d)) = a c + b d`. -/
theorem dot₂_apply (x y : Fin 2 → ZMod 2) : dot₂ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [Matrix.toBilin'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

/-- `e₁` pairs to `1` with itself under the symmetric form `a c + b d`. -/
theorem dot₂_e₁_e₁ : dot₂ e₁ e₁ = 1 := by simp

/-- The symmetric form `a c + b d` on `𝔽₂²` is not alternating. -/
theorem not_isAlt_dot₂ : ¬ dot₂.IsAlt := fun h ↦ by
  simpa [dot₂_e₁_e₁] using h e₁

/-- The symmetric form `a c + b d` on `𝔽₂²` has no symplectic basis. -/
theorem dot₂_toMatrix_ne_J {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis (ι ⊕ ι) (ZMod 2) (Fin 2 → ZMod 2)) :
    BilinForm.toMatrix b dot₂ ≠ Matrix.J ι (ZMod 2) := fun h ↦ by
  let L : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 ↦ ZMod 2) 0 + LinearMap.proj 1
  have hL (v : Fin 2 → ZMod 2) : dot₂ v v = L v := by
    simp only [dot₂_apply, ← pow_two, ZMod.pow_card, L, LinearMap.add_apply, LinearMap.proj_apply]
  have hb (i : ι ⊕ ι) : L (b i) = 0 := by
    rw [← hL, ← BilinForm.toMatrix_apply, h]
    rcases i with _ | _ <;> simp [Matrix.J]
  have hL0 : L = 0 := b.ext fun i ↦ by simpa using hb i
  simpa [L] using LinearMap.congr_fun hL0 e₁

end CharTwo

end TauCeti.LagrangianBasisExamples
