/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.InformationTheory.Coding.Quantum.KnillLaflamme
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Bipartite detectability and no-cloning for quantum codes

For a quantum code `Q : Submodule ℂ (α × β → ℂ)` on a bipartite system, each state `ψ ∈ Q`
corresponds to the coefficient matrix `M_ψ = Matrix.of (Function.curry ψ) : Matrix α β ℂ`. An
operator `O ⊗ₖ 1` acting solely on the first factor pairs two codewords via the reduced matrix
`M_φ * M_ψᴴ`, and symmetrically `1 ⊗ₖ O` on the second factor pairs them via `M_ψᴴ * M_φ`.

This file characterizes when every operator on one factor is detectable by `Q`
(`Submodule.isDetectable_kronecker_one_iff` and `Submodule.isDetectable_one_kronecker_iff`), and
deduces the bipartite no-cloning bound (`Submodule.finrank_le_one_of_isDetectable_kronecker`): if
every operator on `α` and every operator on `β` is detectable by `Q`, then `finrank ℂ Q ≤ 1`.

## Main results

* `Submodule.isDetectable_kronecker_one_iff`: every `O ⊗ₖ 1` is detectable by `Q` iff the reduced
  matrices `M_φ * M_ψᴴ` are a fixed `ρ` scaled by `⟨ψ, φ⟩`.
* `Submodule.isDetectable_one_kronecker_iff`: every `1 ⊗ₖ O` is detectable by `Q` iff the reduced
  matrices `M_ψᴴ * M_φ` are a fixed `ρ` scaled by `⟨ψ, φ⟩`.
* `Submodule.finrank_le_one_of_isDetectable_kronecker`: if every `O ⊗ₖ 1` and every `1 ⊗ₖ O` is
  detectable by `Q`, then `Module.finrank ℂ Q ≤ 1`.

## References

* S. Bravyi, D. Poulin, B. Terhal, *Tradeoffs for reliable quantum information storage in 2D
  systems*, Phys. Rev. Lett. 104 (2010), 050503; arXiv:0909.5200v1, proof of Lemma 1
  (the no-cloning step).
-/

public section

open Matrix
open scoped Kronecker ComplexOrder

namespace Submodule

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Matrix element of `O ⊗ₖ 1` as a trace against the reduced matrix `M_φ * M_ψᴴ`. -/
private theorem dotProduct_kronecker_one_mulVec [DecidableEq β] (O : Matrix α α ℂ)
    (ψ φ : α × β → ℂ) :
    star ψ ⬝ᵥ ((O ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ φ) =
      (O * (Matrix.of (Function.curry φ) * (Matrix.of (Function.curry ψ))ᴴ)).trace := by
  let Mψ : Matrix α β ℂ := Matrix.of (Function.curry ψ)
  let Mφ : Matrix α β ℂ := Matrix.of (Function.curry φ)
  have h := Matrix.star_vec_dotProduct_kronecker_mulVec_vec Mψᵀ (1 : Matrix β β ℂ) Mφᵀ O
  have hψT : (Mψᵀ)ᴴᵀ = Mψᴴ := by ext a b; rfl
  change star (Mψᵀ).vec ⬝ᵥ ((O ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ (Mφᵀ).vec) = (O * (Mφ * Mψᴴ)).trace
  rw [h, Matrix.mul_one, ← trace_transpose, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, hψT]

/-- Matrix element of `1 ⊗ₖ O` as a trace against the reduced matrix `M_ψᴴ * M_φ`. -/
private theorem dotProduct_one_kronecker_mulVec [DecidableEq α] (O : Matrix β β ℂ)
    (ψ φ : α × β → ℂ) :
    star ψ ⬝ᵥ (((1 : Matrix α α ℂ) ⊗ₖ O) *ᵥ φ) =
      (((Matrix.of (Function.curry ψ))ᴴ * Matrix.of (Function.curry φ)) * Oᵀ).trace := by
  let Mψ : Matrix α β ℂ := Matrix.of (Function.curry ψ)
  let Mφ : Matrix α β ℂ := Matrix.of (Function.curry φ)
  have h := Matrix.star_vec_dotProduct_kronecker_mulVec_vec Mψᵀ O Mφᵀ (1 : Matrix α α ℂ)
  have hψT : (Mψᵀ)ᴴᵀ = Mψᴴ := by ext a b; rfl
  change star (Mψᵀ).vec ⬝ᵥ (((1 : Matrix α α ℂ) ⊗ₖ O) *ᵥ (Mφᵀ).vec) = ((Mψᴴ * Mφ) * Oᵀ).trace
  rw [h, transpose_one, Matrix.mul_one, ← trace_transpose, transpose_mul, transpose_mul,
    transpose_transpose, hψT, trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]

/-- Every operator `O ⊗ₖ 1` on the first factor is detectable by `Q` if and only if there is a
fixed matrix `ρ` such that `M_φ * M_ψᴴ = ⟨ψ, φ⟩ • ρ` for all `ψ, φ ∈ Q`. -/
theorem isDetectable_kronecker_one_iff [DecidableEq β] (Q : Submodule ℂ (α × β → ℂ)) :
    (∀ O : Matrix α α ℂ, Q.IsDetectable (O ⊗ₖ (1 : Matrix β β ℂ))) ↔
      ∃ ρ : Matrix α α ℂ, ∀ ψ ∈ Q, ∀ φ ∈ Q,
        Matrix.of (Function.curry φ) * (Matrix.of (Function.curry ψ))ᴴ = (star ψ ⬝ᵥ φ) • ρ := by
  classical
  constructor
  · intro h
    simp only [isDetectable_iff] at h
    choose c hc using fun a₁ a₂ : α => h (Matrix.single a₂ a₁ (1 : ℂ))
    refine ⟨Matrix.of c, fun ψ hψ φ hφ => ?_⟩
    ext a₁ a₂
    have htr := hc a₁ a₂ ψ hψ φ hφ
    rw [dotProduct_kronecker_one_mulVec, trace_mul_comm, trace_mul_single] at htr
    simpa [Matrix.smul_apply, smul_eq_mul, mul_comm] using htr
  · rintro ⟨ρ, hρ⟩ O
    refine isDetectable_iff.2 ⟨(O * ρ).trace, fun ψ hψ φ hφ => ?_⟩
    rw [dotProduct_kronecker_one_mulVec, hρ ψ hψ φ hφ, Matrix.mul_smul, trace_smul, smul_eq_mul,
      mul_comm]

/-- Every operator `1 ⊗ₖ O` on the second factor is detectable by `Q` if and only if there is a
fixed matrix `ρ` such that `M_ψᴴ * M_φ = ⟨ψ, φ⟩ • ρ` for all `ψ, φ ∈ Q`. -/
theorem isDetectable_one_kronecker_iff [DecidableEq α] (Q : Submodule ℂ (α × β → ℂ)) :
    (∀ O : Matrix β β ℂ, Q.IsDetectable ((1 : Matrix α α ℂ) ⊗ₖ O)) ↔
      ∃ ρ : Matrix β β ℂ, ∀ ψ ∈ Q, ∀ φ ∈ Q,
        (Matrix.of (Function.curry ψ))ᴴ * Matrix.of (Function.curry φ) = (star ψ ⬝ᵥ φ) • ρ := by
  classical
  constructor
  · intro h
    simp only [isDetectable_iff] at h
    choose c hc using fun b₁ b₂ : β => h (Matrix.single b₁ b₂ (1 : ℂ))
    refine ⟨Matrix.of c, fun ψ hψ φ hφ => ?_⟩
    ext b₁ b₂
    have htr := hc b₁ b₂ ψ hψ φ hφ
    rw [dotProduct_one_kronecker_mulVec, transpose_single, trace_mul_single] at htr
    simpa [Matrix.smul_apply, smul_eq_mul, mul_comm] using htr
  · rintro ⟨ρ, hρ⟩ O
    refine isDetectable_iff.2 ⟨(ρ * Oᵀ).trace, fun ψ hψ φ hφ => ?_⟩
    rw [dotProduct_one_kronecker_mulVec, hρ ψ hψ φ hφ, Matrix.smul_mul, trace_smul, smul_eq_mul,
      mul_comm]

/-- **Bipartite no-cloning**: if a quantum code `Q` on `α × β` detects every operator `O ⊗ₖ 1` on
the first factor and every operator `1 ⊗ₖ O` on the second factor, then `dim Q ≤ 1`. -/
theorem finrank_le_one_of_isDetectable_kronecker [DecidableEq α] [DecidableEq β]
    {Q : Submodule ℂ (α × β → ℂ)}
    (hα : ∀ O : Matrix α α ℂ, Q.IsDetectable (O ⊗ₖ (1 : Matrix β β ℂ)))
    (hβ : ∀ O : Matrix β β ℂ, Q.IsDetectable ((1 : Matrix α α ℂ) ⊗ₖ O)) :
    Module.finrank ℂ Q ≤ 1 := by
  obtain ⟨ρA, hρA⟩ := (isDetectable_kronecker_one_iff Q).1 hα
  obtain ⟨ρB, hρB⟩ := (isDetectable_one_kronecker_iff Q).1 hβ
  by_contra hgt
  obtain ⟨w, hw, hwo, -⟩ := Q.exists_orthonormal_expansion
  let i₀ : Fin (Module.finrank ℂ Q) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℂ Q) := ⟨1, by omega⟩
  let ψ₀ := w i₀; let ψ₁ := w i₁
  have hmem₀ : ψ₀ ∈ Q := hw i₀; have hmem₁ : ψ₁ ∈ Q := hw i₁
  have h00 : star ψ₀ ⬝ᵥ ψ₀ = 1 := by simpa [ψ₀] using hwo i₀ i₀
  have h11 : star ψ₁ ⬝ᵥ ψ₁ = 1 := by simpa [ψ₁] using hwo i₁ i₁
  have h01 : star ψ₀ ⬝ᵥ ψ₁ = 0 := by simpa [ψ₀, ψ₁, i₀, i₁, Fin.ext_iff] using hwo i₀ i₁
  let M₀ := Matrix.of (Function.curry ψ₀)
  let M₁ := Matrix.of (Function.curry ψ₁)
  have hMM : M₁ * M₁ᴴ = M₀ * M₀ᴴ := by
    have h1 := hρA ψ₁ hmem₁ ψ₁ hmem₁; have h0 := hρA ψ₀ hmem₀ ψ₀ hmem₀
    rw [h11, one_smul] at h1; rw [h00, one_smul] at h0; exact h1.trans h0.symm
  have hM01 : M₀ᴴ * M₁ = 0 := by simpa [M₀, M₁, h01] using hρB ψ₀ hmem₀ ψ₁ hmem₁
  have hM11 : M₁ᴴ * M₁ = 0 := (Matrix.self_mul_conjTranspose_mul_eq_zero M₁ M₁).mp
    (by rw [hMM, Matrix.mul_assoc, hM01, Matrix.mul_zero])
  have hM₁T : (M₁ᵀ)ᴴᵀ = M₁ᴴ := by ext a b; rfl
  have htr : (M₁ᴴ * M₁).trace = star ψ₁ ⬝ᵥ ψ₁ := by
    change (M₁ᴴ * M₁).trace = star (M₁ᵀ).vec ⬝ᵥ (M₁ᵀ).vec
    symm
    rw [Matrix.star_vec_dotProduct_vec, ← trace_transpose, transpose_mul, transpose_transpose,
      hM₁T, trace_mul_comm]
  rw [hM11, trace_zero, h11] at htr
  exact one_ne_zero htr.symm

end Submodule
