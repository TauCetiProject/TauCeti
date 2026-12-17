/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Data.Matrix.Mul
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
to diagonal references, where the support condition splits column by column and
`log (a b) = log a + log b` on the support. The value `⊤` and vanishing factors are included, with
the `EReal` convention `0 · ⊤ = 0`.

## Main results

* `Matrix.relativeEntropy_mul_mul_conjTranspose`, `Matrix.vonNeumannEntropy_mul_mul_conjTranspose`
  — invariance under an isometric conjugation; `Matrix.relativeEntropy_conj_isometry` combines
  them;
* `Matrix.IsHermitian.vonNeumannEntropy_kronecker` —
  `S(ρ₁ ⊗ ρ₂) = Tr ρ₂ · S(ρ₁) + Tr ρ₁ · S(ρ₂)`;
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
  set U₁ : Matrix ι ι 𝕜 := h₁.eigenvectorUnitary.val
  have hU₁ : U₁ ∈ unitary (Matrix ι ι 𝕜) := h₁.eigenvectorUnitary.property
  have e₁ : ρ₁ = U₁ * diagonal (fun i ↦ (h₁.eigenvalues i : 𝕜)) * U₁ᴴ := by
    conv_lhs => rw [h₁.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  set U₂ : Matrix κ κ 𝕜 := h₂.eigenvectorUnitary.val
  have hU₂ : U₂ ∈ unitary (Matrix κ κ 𝕜) := h₂.eigenvectorUnitary.property
  have e₂ : ρ₂ = U₂ * diagonal (fun i ↦ (h₂.eigenvalues i : 𝕜)) * U₂ᴴ := by
    conv_lhs => rw [h₂.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  have hV : (U₁ ⊗ₖ U₂)ᴴ * (U₁ ⊗ₖ U₂) = 1 :=
    (kronecker_mem_unitary hU₁ hU₂).1
  have hρ : ρ₁ ⊗ₖ ρ₂ = (U₁ ⊗ₖ U₂) *
      diagonal (fun p : ι × κ ↦ ((h₁.eigenvalues p.1 * h₂.eigenvalues p.2 : ℝ) : 𝕜)) *
        (U₁ ⊗ₖ U₂)ᴴ := by
    conv_lhs => rw [e₁, e₂]
    simp only [mul_mul_conjTranspose_kronecker_mul_mul_conjTranspose, diagonal_kronecker_diagonal,
      RCLike.ofReal_mul]
  rw [hρ, vonNeumannEntropy_mul_mul_conjTranspose hV, vonNeumannEntropy_def, cfc_diagonal_ofReal,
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

/-- The cross term `Tr (ρ log σ)` of a Kronecker product against real diagonal matrices splits,
when both support conditions hold. -/
private theorem re_trace_kronecker_mul_log_diagonal {ρ₁ : Matrix ι ι 𝕜} {ρ₂ : Matrix κ κ 𝕜}
    (hρ₂ : ρ₂.IsHermitian) {d₁ : ι → ℝ} {d₂ : κ → ℝ}
    (k₁ : LinearMap.ker (diagonal fun i ↦ (d₁ i : 𝕜)).mulVecLin ≤ LinearMap.ker ρ₁.mulVecLin)
    (k₂ : LinearMap.ker (diagonal fun j ↦ (d₂ j : 𝕜)).mulVecLin ≤ LinearMap.ker ρ₂.mulVecLin) :
    RCLike.re ((ρ₁ ⊗ₖ ρ₂) * cfc Real.log
        (diagonal fun p : ι × κ ↦ ((d₁ p.1 * d₂ p.2 : ℝ) : 𝕜))).trace =
      RCLike.re ρ₂.trace * RCLike.re (ρ₁ * cfc Real.log (diagonal fun i ↦ (d₁ i : 𝕜))).trace +
        RCLike.re ρ₁.trace * RCLike.re (ρ₂ * cfc Real.log (diagonal fun j ↦ (d₂ j : 𝕜))).trace := by
  simp only [cfc_diagonal_ofReal, trace_mul_diagonal, map_sum, RCLike.re_mul_ofReal]
  -- On the support, `log (d₁ i * d₂ j) = log (d₁ i) + log (d₂ j)`.
  have hterm (i : ι) (j : κ) : RCLike.re ((ρ₁ ⊗ₖ ρ₂) (i, j) (i, j)) * Real.log (d₁ i * d₂ j) =
      RCLike.re (ρ₁ i i) * Real.log (d₁ i) * RCLike.re (ρ₂ j j) +
        RCLike.re (ρ₁ i i) * (RCLike.re (ρ₂ j j) * Real.log (d₂ j)) := by
    rw [kronecker_apply, ← hρ₂.coe_re_apply_self, RCLike.re_mul_ofReal, RCLike.ofReal_re]
    rcases eq_or_ne (d₁ i) 0 with hi | hi
    · simp [ker_mulVecLin_diagonal_le_iff.1 k₁ i (by simp [hi]) i]
    rcases eq_or_ne (d₂ j) 0 with hj | hj
    · simp [ker_mulVecLin_diagonal_le_iff.1 k₂ j (by simp [hj]) j]
    rw [Real.log_mul hi hj]
    ring
  simp only [Fintype.sum_prod_type, hterm, Finset.sum_add_distrib, ← Finset.sum_mul_sum, trace,
    diag, map_sum]
  ring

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
  have hD : (diagonal fun i ↦ (d₁ i : 𝕜)) ⊗ₖ (diagonal fun j ↦ (d₂ j : 𝕜)) =
      diagonal fun p : ι × κ ↦ ((d₁ p.1 * d₂ p.2 : ℝ) : 𝕜) := by
    rw [diagonal_kronecker_diagonal]
    simp only [RCLike.ofReal_mul]
  have hK := ker_mulVecLin_diagonal_kronecker_le_iff h₁ h₂
    (fun i ↦ (d₁ i : 𝕜)) (fun j ↦ (d₂ j : 𝕜))
  rw [hD] at hK ⊢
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
    (hρ₁.kronecker hρ₂).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub (hK.2 ⟨k₁, k₂⟩),
    re_trace_kronecker_mul_log_diagonal hρ₂.isHermitian k₁ k₂,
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
  set U₁ : Matrix ι ι 𝕜 := hσ₁.eigenvectorUnitary.val
  have hU₁m : U₁ ∈ unitary (Matrix ι ι 𝕜) := hσ₁.eigenvectorUnitary.property
  have e₁ : σ₁ = U₁ * diagonal (fun i ↦ (hσ₁.eigenvalues i : 𝕜)) * U₁ᴴ := by
    conv_lhs => rw [hσ₁.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  set U₂ : Matrix κ κ 𝕜 := hσ₂.eigenvectorUnitary.val
  have hU₂m : U₂ ∈ unitary (Matrix κ κ 𝕜) := hσ₂.eigenvectorUnitary.property
  have e₂ : σ₂ = U₂ * diagonal (fun i ↦ (hσ₂.eigenvalues i : 𝕜)) * U₂ᴴ := by
    conv_lhs => rw [hσ₂.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  have hU₁ : U₁ᴴ * U₁ = 1 := hU₁m.1
  have hU₂ : U₂ᴴ * U₂ = 1 := hU₂m.1
  have hρ₁e : ρ₁ = U₁ * (U₁ᴴ * ρ₁ * U₁) * U₁ᴴ :=
    (mul_mul_mul_mul_of_mul_eq_one hU₁m.2 ρ₁).symm
  have hρ₂e : ρ₂ = U₂ * (U₂ᴴ * ρ₂ * U₂) * U₂ᴴ :=
    (mul_mul_mul_mul_of_mul_eq_one hU₂m.2 ρ₂).symm
  have hV : (U₁ ⊗ₖ U₂)ᴴ * (U₁ ⊗ₖ U₂) = 1 :=
    (kronecker_mem_unitary hU₁m hU₂m).1
  rw [hρ₁e, hρ₂e, e₁, e₂, mul_mul_conjTranspose_kronecker_mul_mul_conjTranspose,
    mul_mul_conjTranspose_kronecker_mul_mul_conjTranspose, relativeEntropy_mul_mul_conjTranspose hV,
    relativeEntropy_mul_mul_conjTranspose hU₁,
    relativeEntropy_mul_mul_conjTranspose hU₂,
    trace_mul_mul_of_mul_eq_one hU₁, trace_mul_mul_of_mul_eq_one hU₂]
  exact relativeEntropy_kronecker_diagonal (hρ₁.conjTranspose_mul_mul_same U₁)
    (hρ₂.conjTranspose_mul_mul_same U₂) _ _

end Matrix
