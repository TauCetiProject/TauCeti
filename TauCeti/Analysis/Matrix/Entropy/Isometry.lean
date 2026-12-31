/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Kernel
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Kronecker

/-!
# Isometric invariance and additivity of the relative entropy

For an isometry `V` (a rectangular matrix with `Vᴴ * V = 1`) the relative entropy and the
von Neumann entropy are invariant under the conjugation `X ↦ V * X * Vᴴ`, and on Kronecker
products the relative entropy is additive, with the trace of the other factor as weight.

The isometric invariance holds for arbitrary square matrices, with no Hermitian or positivity
hypothesis: conjugation by `V` preserves the support condition (the kernel inclusion) in both
directions, it commutes with the functional calculus of `log` and `negMulLog` since both vanish at
`0` (`Matrix.cfc_mul_mul_conjTranspose`), and the trace is cyclic. The kernel criteria
`Matrix.ker_mulVecLin_mul_mul_conjTranspose_le_iff` and `Matrix.ker_mulVecLin_diagonal_le_iff`
are general linear algebra (`TauCeti.LinearAlgebra.Matrix.MulVec.Kernel`).

The Kronecker formula is reduced, by conjugating with the eigenvector unitaries of `σ₁` and `σ₂`,
to diagonal references, where the support condition splits column by column. Under that condition it
is a case of the formula for `D(ρ ‖ σ ⊗ τ)` with a bipartite `ρ`, which rests on
`Matrix.IsHermitian.mul_cfc_log_kronecker`. The value `⊤` and vanishing factors are included, with
the `EReal` convention `0 · ⊤ = 0`.

## Main results

* `Matrix.relativeEntropy_mul_mul_conjTranspose`, `Matrix.vonNeumannEntropy_mul_mul_conjTranspose`
  — invariance under an isometric conjugation; `Matrix.relativeEntropy_conj_isometry` combines
  them;
* `Matrix.IsHermitian.vonNeumannEntropy_kronecker` —
  `S(ρ₁ ⊗ ρ₂) = Tr ρ₂ · S(ρ₁) + Tr ρ₁ · S(ρ₂)`;
* `Matrix.IsHermitian.relativeEntropy_kronecker_of_ker_le` —
  `D(ρ ‖ σ ⊗ τ) = -S(ρ) - Tr (ρ_A log σ) - Tr (ρ_B log τ)` for a bipartite `ρ` with partial traces
  `ρ_A` and `ρ_B`, under the support condition;
* `Matrix.relativeEntropy_kronecker` —
  `D(ρ₁ ⊗ ρ₂ ‖ σ₁ ⊗ σ₂) = Tr ρ₂ · D(ρ₁ ‖ σ₁) + Tr ρ₁ · D(ρ₂ ‖ σ₂)`.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Propositions 5.19 and 5.21 (isometric invariance and additivity of quantum relative entropy).
-/

public section

open scoped Kronecker ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- **Isometric invariance of the relative entropy.** For `V` with `Vᴴ * V = 1`,
`D(V ρ Vᴴ ‖ V σ Vᴴ) = D(ρ ‖ σ)` for all square `ρ`, `σ`, including the value `⊤`. -/
theorem relativeEntropy_mul_mul_conjTranspose {V : Matrix κ ι 𝕜} (hV : Vᴴ * V = 1)
    (ρ σ : Matrix ι ι 𝕜) :
    relativeEntropy (V * ρ * Vᴴ) (V * σ * Vᴴ) = relativeEntropy ρ σ := by
  by_cases h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [relativeEntropy_of_ker_le h, relativeEntropy_of_ker_le
      ((ker_mulVecLin_mul_mul_conjTranspose_le_iff hV).2 h), cfc_mul_mul_conjTranspose hV
      Real.log_zero, cfc_mul_mul_conjTranspose hV Real.log_zero]
    congr 3
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (V * ρ) Vᴴ V, hV, Matrix.mul_one, Matrix.mul_assoc V ρ,
      trace_mul_mul_of_mul_eq_one hV]
  · rw [relativeEntropy_of_not_ker_le h, relativeEntropy_of_not_ker_le
      (mt (ker_mulVecLin_mul_mul_conjTranspose_le_iff hV).1 h)]

/-- **Isometric invariance of the von Neumann entropy.** For `V` with `Vᴴ * V = 1`,
`S(V ρ Vᴴ) = S(ρ)` for every square `ρ`. -/
theorem vonNeumannEntropy_mul_mul_conjTranspose {V : Matrix κ ι 𝕜} (hV : Vᴴ * V = 1)
    (ρ : Matrix ι ι 𝕜) : (V * ρ * Vᴴ).vonNeumannEntropy = ρ.vonNeumannEntropy := by
  rw [vonNeumannEntropy_def, vonNeumannEntropy_def,
    cfc_mul_mul_conjTranspose hV Real.negMulLog_zero, trace_mul_mul_of_mul_eq_one hV]

/-- **Isometric invariance** of the relative entropy and of the von Neumann entropy: for `V` with
`Vᴴ * V = 1`, `D(V ρ Vᴴ ‖ V σ Vᴴ) = D(ρ ‖ σ)` and `S(V ρ Vᴴ) = S(ρ)`. -/
theorem relativeEntropy_conj_isometry {V : Matrix κ ι 𝕜} (hV : Vᴴ * V = 1)
    (ρ σ : Matrix ι ι 𝕜) :
    relativeEntropy (V * ρ * Vᴴ) (V * σ * Vᴴ) = relativeEntropy ρ σ ∧
      vonNeumannEntropy (V * ρ * Vᴴ) = vonNeumannEntropy ρ :=
  ⟨relativeEntropy_mul_mul_conjTranspose hV ρ σ, vonNeumannEntropy_mul_mul_conjTranspose hV ρ⟩

/-- **The von Neumann entropy of a Kronecker product** of Hermitian matrices:
`S(ρ₁ ⊗ ρ₂) = Tr ρ₂ · S(ρ₁) + Tr ρ₁ · S(ρ₂)`. For density matrices this is the additivity of the
entropy on product states. -/
theorem IsHermitian.vonNeumannEntropy_kronecker {ρ₁ : Matrix ι ι 𝕜} {ρ₂ : Matrix κ κ 𝕜}
    (h₁ : ρ₁.IsHermitian) (h₂ : ρ₂.IsHermitian) :
    (ρ₁ ⊗ₖ ρ₂).vonNeumannEntropy =
      RCLike.re ρ₂.trace * ρ₁.vonNeumannEntropy + RCLike.re ρ₁.trace * ρ₂.vonNeumannEntropy := by
  let U₁ := h₁.eigenvectorUnitary.val
  let U₂ := h₂.eigenvectorUnitary.val
  have hV : (star (U₁ ⊗ₖ U₂))ᴴ * star (U₁ ⊗ₖ U₂) = 1 := by
    rw [← star_eq_conjTranspose, star_star]
    exact (kronecker_mem_unitary h₁.eigenvectorUnitary.property h₂.eigenvectorUnitary.property).2
  rw [← vonNeumannEntropy_mul_mul_conjTranspose hV, ← star_eq_conjTranspose, star_star,
    star_kronecker_mul_kronecker_mul_kronecker,
    h₁.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary,
    h₂.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary, diagonal_kronecker_diagonal]
  simp only [Function.comp_def, ← RCLike.ofReal_mul]
  rw [vonNeumannEntropy_def, cfc_diagonal_ofReal,
    trace_diagonal, map_sum, Fintype.sum_prod_type, h₁.vonNeumannEntropy_eq_sum_negMulLog,
    h₂.vonNeumannEntropy_eq_sum_negMulLog, h₁.trace_eq_sum_eigenvalues,
    h₂.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_re, map_sum, Real.negMulLog_mul, Finset.sum_add_distrib,
    Finset.sum_mul_sum]
  exact congrArg (· + _) Finset.sum_comm

/-- A nonnegative multiple of a relative entropy is never `⊥`. -/
private theorem coe_mul_relativeEntropy_ne_bot {t : ℝ} (ht : 0 ≤ t) (ρ σ : Matrix ι ι 𝕜) :
    (t : EReal) * relativeEntropy ρ σ ≠ ⊥ :=
  (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr (relativeEntropy_ne_bot ρ σ),
    .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.mpr ht)⟩

/-- **The relative entropy with respect to a Kronecker product.** For a matrix `ρ` on `ι × κ` and
Hermitian `σ` and `τ` with the kernel of `σ ⊗ τ` contained in that of `ρ`,
`D(ρ ‖ σ ⊗ τ) = -S(ρ) - Tr (ρ_A log σ) - Tr (ρ_B log τ)`, where `ρ_A = Tr₂ ρ` and `ρ_B = Tr₁ ρ`. -/
theorem IsHermitian.relativeEntropy_kronecker_of_ker_le {σ : Matrix ι ι 𝕜} {τ : Matrix κ κ 𝕜}
    (hσ : σ.IsHermitian) (hτ : τ.IsHermitian) {ρ : Matrix (ι × κ) (ι × κ) 𝕜}
    (h : LinearMap.ker (σ ⊗ₖ τ).mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    relativeEntropy ρ (σ ⊗ₖ τ) =
      ((-ρ.vonNeumannEntropy - RCLike.re (ρ.partialTraceRight * cfc Real.log σ).trace -
        RCLike.re (ρ.partialTraceLeft * cfc Real.log τ).trace : ℝ) : EReal) := by
  have hD : relativeEntropy ρ (σ ⊗ₖ τ) =
      ((-ρ.vonNeumannEntropy - RCLike.re (ρ * cfc Real.log (σ ⊗ₖ τ)).trace : ℝ) : EReal) := by
    by_cases hρ : ρ.IsHermitian
    · exact hρ.relativeEntropy_eq_neg_vonNeumannEntropy_sub h
    · -- The functional calculus of a non-Hermitian matrix is zero.
      have hρ' : ¬IsSelfAdjoint ρ := hρ
      rw [relativeEntropy_of_ker_le h, vonNeumannEntropy_def, cfc_apply_of_not_predicate _ hρ',
        cfc_apply_of_not_predicate _ hρ']
      simp
  rw [hD, hσ.mul_cfc_log_kronecker hτ h, Matrix.mul_add, trace_add, map_add,
    ← trace_partialTraceRight (ρ * _), partialTraceRight_mul_kronecker_one,
    ← trace_partialTraceLeft (ρ * _), partialTraceLeft_mul_one_kronecker, sub_sub]

/-- The Kronecker product formula against a pair of real diagonal matrices. -/
private theorem relativeEntropy_kronecker_diagonal {ρ₁ : Matrix ι ι 𝕜} {ρ₂ : Matrix κ κ 𝕜}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) (d₁ : ι → ℝ) (d₂ : κ → ℝ) :
    relativeEntropy (ρ₁ ⊗ₖ ρ₂)
        ((diagonal fun i ↦ (d₁ i : 𝕜)) ⊗ₖ diagonal fun j ↦ (d₂ j : 𝕜)) =
      (RCLike.re ρ₂.trace : EReal) * relativeEntropy ρ₁ (diagonal fun i ↦ (d₁ i : 𝕜)) +
        (RCLike.re ρ₁.trace : EReal) * relativeEntropy ρ₂ (diagonal fun j ↦ (d₂ j : 𝕜)) := by
  rcases eq_or_ne ρ₁ 0 with rfl | h₁
  · simp
  rcases eq_or_ne ρ₂ 0 with rfl | h₂
  · simp
  have hK := ker_mulVecLin_diagonal_kronecker_le_iff h₁ h₂
    (fun i ↦ (d₁ i : 𝕜)) (fun j ↦ (d₂ j : 𝕜))
  by_cases k₁ : LinearMap.ker (diagonal fun i ↦ (d₁ i : 𝕜)).mulVecLin ≤ LinearMap.ker ρ₁.mulVecLin
  swap
  · rw [relativeEntropy_of_not_ker_le (fun h ↦ k₁ (hK.1 h).1), relativeEntropy_of_not_ker_le k₁,
      EReal.coe_mul_top_of_pos (hρ₂.re_trace_pos h₂),
      EReal.top_add_of_ne_bot (coe_mul_relativeEntropy_ne_bot (hρ₁.re_trace_pos h₁).le _ _)]
  by_cases k₂ : LinearMap.ker (diagonal fun j ↦ (d₂ j : 𝕜)).mulVecLin ≤ LinearMap.ker ρ₂.mulVecLin
  swap
  · rw [relativeEntropy_of_not_ker_le (fun h ↦ k₂ (hK.1 h).2), relativeEntropy_of_not_ker_le k₂,
      EReal.coe_mul_top_of_pos (hρ₁.re_trace_pos h₁),
      EReal.add_top_of_ne_bot (coe_mul_relativeEntropy_ne_bot (hρ₂.re_trace_pos h₂).le _ _)]
  rw [hρ₁.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub k₁,
    hρ₂.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub k₂,
    (isHermitian_diagonal_ofReal d₁).relativeEntropy_kronecker_of_ker_le
      (isHermitian_diagonal_ofReal d₂) (hK.2 ⟨k₁, k₂⟩),
    partialTraceRight_kronecker, partialTraceLeft_kronecker, Matrix.smul_mul, Matrix.smul_mul,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, RCLike.mul_re, RCLike.mul_re,
    (RCLike.nonneg_iff.1 hρ₁.trace_nonneg).2, (RCLike.nonneg_iff.1 hρ₂.trace_nonneg).2,
    hρ₁.isHermitian.vonNeumannEntropy_kronecker hρ₂.isHermitian, ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  ring

/-- **Additivity of the relative entropy on Kronecker products**: for positive semidefinite `ρ₁`,
`ρ₂` and Hermitian `σ₁`, `σ₂`,
`D(ρ₁ ⊗ ρ₂ ‖ σ₁ ⊗ σ₂) = Tr ρ₂ · D(ρ₁ ‖ σ₁) + Tr ρ₁ · D(ρ₂ ‖ σ₂)` in `EReal`, including the value
`⊤` and with no nonvanishing hypothesis (with `0 · ⊤ = 0`). -/
theorem relativeEntropy_kronecker {ρ₁ σ₁ : Matrix ι ι 𝕜} {ρ₂ σ₂ : Matrix κ κ 𝕜}
    (hρ₁ : ρ₁.PosSemidef) (hσ₁ : σ₁.IsHermitian) (hρ₂ : ρ₂.PosSemidef) (hσ₂ : σ₂.IsHermitian) :
    relativeEntropy (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) =
      (RCLike.re ρ₂.trace : EReal) * relativeEntropy ρ₁ σ₁ +
        (RCLike.re ρ₁.trace : EReal) * relativeEntropy ρ₂ σ₂ := by
  -- Conjugate by the eigenvector unitaries of `σ₁` and `σ₂`, which makes them diagonal.
  let U₁ := hσ₁.eigenvectorUnitary.val
  let U₂ := hσ₂.eigenvectorUnitary.val
  have hV : (star (U₁ ⊗ₖ U₂))ᴴ * star (U₁ ⊗ₖ U₂) = 1 := by
    rw [← star_eq_conjTranspose, star_star]
    exact (kronecker_mem_unitary hσ₁.eigenvectorUnitary.property hσ₂.eigenvectorUnitary.property).2
  have hU₁ : (U₁ᴴ)ᴴ * U₁ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact hσ₁.eigenvectorUnitary.property.2
  have hU₂ : (U₂ᴴ)ᴴ * U₂ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact hσ₂.eigenvectorUnitary.property.2
  rw [← relativeEntropy_mul_mul_conjTranspose hV,
    ← relativeEntropy_mul_mul_conjTranspose hU₁ ρ₁ σ₁,
    ← relativeEntropy_mul_mul_conjTranspose hU₂ ρ₂ σ₂,
    ← trace_mul_mul_of_mul_eq_one hU₁ ρ₁, ← trace_mul_mul_of_mul_eq_one hU₂ ρ₂]
  simp only [U₁, U₂, ← star_eq_conjTranspose, star_star,
    star_kronecker_mul_kronecker_mul_kronecker,
    hσ₁.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary,
    hσ₂.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary]
  exact relativeEntropy_kronecker_diagonal (hρ₁.conjTranspose_mul_mul_same U₁)
    (hρ₂.conjTranspose_mul_mul_same U₂) _ _

end Matrix
