/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.InformationTheory.Coding.Quantum.KnillLaflamme
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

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
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, trace, diag_apply, Matrix.mul_apply, of_apply,
    Function.curry_apply, conjTranspose_apply, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  calc ∑ b : β, ∑ a₂ : α, ∑ b₂ : β,
        star (ψ (a₁, b)) * ((if b = b₂ then O a₁ a₂ else 0) * φ (a₂, b₂))
      = ∑ b : β, ∑ a₂ : α, star (ψ (a₁, b)) * (O a₁ a₂ * φ (a₂, b)) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_eq_single b] <;> simp +contextual [eq_comm]
    _ = ∑ a₂ : α, ∑ b : β, O a₁ a₂ * (φ (a₂, b) * star (ψ (a₁, b))) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b _ => by ring

/-- Matrix element of `1 ⊗ₖ O` as a trace against the reduced matrix `M_ψᴴ * M_φ`. -/
private theorem dotProduct_one_kronecker_mulVec [DecidableEq α] (O : Matrix β β ℂ)
    (ψ φ : α × β → ℂ) :
    star ψ ⬝ᵥ (((1 : Matrix α α ℂ) ⊗ₖ O) *ᵥ φ) =
      (((Matrix.of (Function.curry ψ))ᴴ * Matrix.of (Function.curry φ)) * Oᵀ).trace := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, trace, diag_apply, Matrix.mul_apply, of_apply,
    Function.curry_apply, conjTranspose_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul,
    Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  calc ∑ a : α, ∑ a₂ : α, ∑ b₂ : β, star (ψ (a, b₁)) * (if a = a₂ then O b₁ b₂ * φ (a₂, b₂) else 0)
      = ∑ a : α, ∑ b₂ : β, star (ψ (a, b₁)) * (O b₁ b₂ * φ (a, b₂)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a] <;> simp +contextual [eq_comm]
    _ = ∑ b₂ : β, ∑ a : α, star (ψ (a, b₁)) * φ (a, b₂) * O b₁ b₂ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a _ => by ring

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

private theorem exists_orthonormal_pair_of_two_le_finrank
    {α β : Type*} [Fintype α] [Fintype β] {Q : Submodule ℂ (α × β → ℂ)}
    (hQ : 2 ≤ Module.finrank ℂ Q) :
    ∃ ψ₀ ∈ Q, ∃ ψ₁ ∈ Q, star ψ₀ ⬝ᵥ ψ₀ = 1 ∧ star ψ₁ ⬝ᵥ ψ₁ = 1 ∧ star ψ₀ ⬝ᵥ ψ₁ = 0 := by
  let Q' : Submodule ℂ (EuclideanSpace ℂ (α × β)) :=
    Q.comap (WithLp.linearEquiv 2 ℂ (α × β → ℂ)).toLinearMap
  have hdim : 2 ≤ Module.finrank ℂ Q' := by
    rwa [← (WithLp.linearEquiv 2 ℂ (α × β → ℂ)).finrank_map_eq,
      show Q'.map (WithLp.linearEquiv 2 ℂ (α × β → ℂ)).toLinearMap = Q from by ext x; simp [Q']]
  let b := stdOrthonormalBasis ℂ Q'
  let i₀ : Fin (Module.finrank ℂ Q') := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℂ Q') := ⟨1, by omega⟩
  have hinner (i j : Fin (Module.finrank ℂ Q')) :
      star ((b i : Q') : EuclideanSpace ℂ (α × β)).ofLp ⬝ᵥ
        ((b j : Q') : EuclideanSpace ℂ (α × β)).ofLp = if i = j then 1 else 0 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, ← Submodule.coe_inner]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  exact ⟨((b i₀ : Q') : EuclideanSpace ℂ (α × β)).ofLp, Submodule.mem_comap.mp (b i₀).property,
    ((b i₁ : Q') : EuclideanSpace ℂ (α × β)).ofLp, Submodule.mem_comap.mp (b i₁).property,
    by simpa using hinner i₀ i₀, by simpa using hinner i₁ i₁,
    by simpa [i₀, i₁, Fin.ext_iff] using hinner i₀ i₁⟩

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
  obtain ⟨ψ₀, hmem₀, ψ₁, hmem₁, h00, h11, h01⟩ :=
    exists_orthonormal_pair_of_two_le_finrank (by omega : 2 ≤ Module.finrank ℂ Q)
  let M₀ := Matrix.of (Function.curry ψ₀)
  let M₁ := Matrix.of (Function.curry ψ₁)
  have hMM : M₁ * M₁ᴴ = M₀ * M₀ᴴ := by
    have := hρA ψ₁ hmem₁ ψ₁ hmem₁; have h0 := hρA ψ₀ hmem₀ ψ₀ hmem₀
    rw [h11, one_smul] at this; rw [h00, one_smul] at h0; exact this.trans h0.symm
  have hM01 : M₀ᴴ * M₁ = 0 := by simpa [M₀, M₁, h01] using hρB ψ₀ hmem₀ ψ₁ hmem₁
  have hsq : (M₁ᴴ * M₁)ᴴ * (M₁ᴴ * M₁) = 0 := by
    calc (M₁ᴴ * M₁)ᴴ * (M₁ᴴ * M₁)
        = M₁ᴴ * (M₁ * M₁ᴴ) * M₁ := by simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = M₁ᴴ * (M₀ * M₀ᴴ) * M₁ := by rw [hMM]
      _ = (M₀ᴴ * M₁)ᴴ * (M₀ᴴ * M₁) := by simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by simp [hM01]
  have hM11 : M₁ᴴ * M₁ = 0 := conjTranspose_mul_self_eq_zero.1 hsq
  have htr : (M₁ᴴ * M₁).trace = star ψ₁ ⬝ᵥ ψ₁ := by
    simp only [M₁, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Function.curry_apply, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
    exact Finset.sum_comm
  rw [hM11, trace_zero, h11] at htr
  exact one_ne_zero htr.symm

end Submodule
