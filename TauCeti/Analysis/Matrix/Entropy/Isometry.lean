/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Matrix.MulVec.Kernel
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Trace.Positive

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
    -- `V ρ Vᴴ (V log ρ Vᴴ - V log σ Vᴴ) = V (ρ (log ρ - log σ)) Vᴴ`, and the trace is cyclic.
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, trace_mul_comm V]
    simp only [Matrix.mul_assoc]
    rw [hV, Matrix.mul_one]
  · rw [relativeEntropy_of_not_ker_le h, relativeEntropy_of_not_ker_le
      (mt (ker_mulVecLin_mul_mul_conjTranspose_le_iff hV).1 h)]

/-- **Isometric invariance of the von Neumann entropy.** For `V` with `Vᴴ * V = 1`,
`S(V ρ Vᴴ) = S(ρ)` for every square `ρ`. -/
theorem vonNeumannEntropy_mul_mul_conjTranspose {V : Matrix κ ι 𝕜} (hV : Vᴴ * V = 1)
    (ρ : Matrix ι ι 𝕜) : (V * ρ * Vᴴ).vonNeumannEntropy = ρ.vonNeumannEntropy := by
  rw [vonNeumannEntropy_def, vonNeumannEntropy_def,
    cfc_mul_mul_conjTranspose hV Real.negMulLog_zero, trace_mul_cycle, hV, Matrix.one_mul]

/-- **Isometric invariance** of the relative entropy and of the von Neumann entropy: for `V` with
`Vᴴ * V = 1`, `D(V ρ Vᴴ ‖ V σ Vᴴ) = D(ρ ‖ σ)` and `S(V ρ Vᴴ) = S(ρ)`. -/
theorem relativeEntropy_conj_isometry {V : Matrix κ ι 𝕜} (hV : Vᴴ * V = 1)
    (ρ σ : Matrix ι ι 𝕜) :
    relativeEntropy (V * ρ * Vᴴ) (V * σ * Vᴴ) = relativeEntropy ρ σ ∧
      vonNeumannEntropy (V * ρ * Vᴴ) = vonNeumannEntropy ρ :=
  ⟨relativeEntropy_mul_mul_conjTranspose hV ρ σ, vonNeumannEntropy_mul_mul_conjTranspose hV ρ⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- A Kronecker product of conjugates is the conjugate by the Kronecker product. -/
private theorem kronecker_mul_mul_conjTranspose (U₁ A : Matrix ι ι 𝕜) (U₂ B : Matrix κ κ 𝕜) :
    (U₁ * A * U₁ᴴ) ⊗ₖ (U₂ * B * U₂ᴴ) = (U₁ ⊗ₖ U₂) * (A ⊗ₖ B) * (U₁ ⊗ₖ U₂)ᴴ := by
  simp only [conjTranspose_kronecker, mul_kronecker_mul]

/-- **The von Neumann entropy of a Kronecker product** of Hermitian matrices:
`S(ρ₁ ⊗ ρ₂) = Tr ρ₂ · S(ρ₁) + Tr ρ₁ · S(ρ₂)`. For density matrices this is the additivity of the
entropy on product states. -/
theorem IsHermitian.vonNeumannEntropy_kronecker {ρ₁ : Matrix ι ι 𝕜} {ρ₂ : Matrix κ κ 𝕜}
    (h₁ : ρ₁.IsHermitian) (h₂ : ρ₂.IsHermitian) :
    (ρ₁ ⊗ₖ ρ₂).vonNeumannEntropy =
      RCLike.re ρ₂.trace * ρ₁.vonNeumannEntropy + RCLike.re ρ₁.trace * ρ₂.vonNeumannEntropy := by
  obtain ⟨U₁, hU₁, e₁⟩ := h₁.exists_unitary_eq_mul_diagonal_mul
  obtain ⟨U₂, hU₂, e₂⟩ := h₂.exists_unitary_eq_mul_diagonal_mul
  have hV : (U₁ ⊗ₖ U₂)ᴴ * (U₁ ⊗ₖ U₂) = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem (kronecker_mem_unitary hU₁ hU₂)
  have hρ : ρ₁ ⊗ₖ ρ₂ = (U₁ ⊗ₖ U₂) *
      diagonal (fun p : ι × κ ↦ ((h₁.eigenvalues p.1 * h₂.eigenvalues p.2 : ℝ) : 𝕜)) *
        (U₁ ⊗ₖ U₂)ᴴ := by
    conv_lhs => rw [e₁, e₂]
    simp only [kronecker_mul_mul_conjTranspose, diagonal_kronecker_diagonal, RCLike.ofReal_mul]
  rw [hρ, vonNeumannEntropy_mul_mul_conjTranspose hV, vonNeumannEntropy_def, cfc_diagonal_ofReal,
    trace_diagonal, map_sum, Fintype.sum_prod_type, h₁.vonNeumannEntropy_eq_sum_negMulLog,
    h₂.vonNeumannEntropy_eq_sum_negMulLog, h₁.trace_eq_sum_eigenvalues,
    h₂.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_re, map_sum, Real.negMulLog_mul, Finset.sum_add_distrib,
    Finset.sum_mul_sum]
  exact congrArg (· + _) Finset.sum_comm

/-- A positive multiple of a relative entropy is never `⊥`. -/
private theorem coe_mul_relativeEntropy_ne_bot {t : ℝ} (ht : 0 < t) (ρ σ : Matrix ι ι 𝕜) :
    (t : EReal) * relativeEntropy ρ σ ≠ ⊥ := by
  by_cases h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [relativeEntropy_of_ker_le h, ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  · rw [relativeEntropy_of_not_ker_le h, EReal.coe_mul_top_of_pos ht]
    exact top_ne_bot

/-- The support condition for a Kronecker product against a diagonal product is the pair of
support conditions of the nonzero factors. -/
private theorem ker_diagonal_kronecker_le_iff {ρ₁ : Matrix ι ι 𝕜} {ρ₂ : Matrix κ κ 𝕜}
    (h₁ : ρ₁ ≠ 0) (h₂ : ρ₂ ≠ 0) (d₁ : ι → ℝ) (d₂ : κ → ℝ) :
    LinearMap.ker (diagonal fun p : ι × κ ↦ ((d₁ p.1 * d₂ p.2 : ℝ) : 𝕜)).mulVecLin ≤
        LinearMap.ker (ρ₁ ⊗ₖ ρ₂).mulVecLin ↔
      LinearMap.ker (diagonal fun i ↦ (d₁ i : 𝕜)).mulVecLin ≤ LinearMap.ker ρ₁.mulVecLin ∧
        LinearMap.ker (diagonal fun j ↦ (d₂ j : 𝕜)).mulVecLin ≤ LinearMap.ker ρ₂.mulVecLin := by
  obtain ⟨a₁, i₁, ha₁⟩ : ∃ a i, ρ₁ a i ≠ 0 := by
    by_contra! h
    exact h₁ (ext h)
  obtain ⟨a₂, i₂, ha₂⟩ : ∃ a i, ρ₂ a i ≠ 0 := by
    by_contra! h
    exact h₂ (ext h)
  simp only [ker_mulVecLin_diagonal_le_iff, RCLike.ofReal_eq_zero, Prod.forall, kronecker_apply,
    mul_eq_zero]
  refine ⟨fun h ↦ ⟨fun i hi a ↦ ?_, fun j hj b ↦ ?_⟩, ?_⟩
  · exact (h i i₂ (.inl hi) a a₂).resolve_right ha₂
  · exact (h i₁ j (.inr hj) a₁ b).resolve_left ha₁
  · rintro ⟨k₁, k₂⟩ i j (hi | hj) a b
    exacts [.inl (k₁ i hi a), .inr (k₂ j hj b)]

/-- The cross term `Tr (ρ log σ)` of a Kronecker product against real diagonal matrices splits,
when both support conditions hold. -/
private theorem re_trace_kronecker_mul_log_diagonal {ρ₁ : Matrix ι ι 𝕜} {ρ₂ : Matrix κ κ 𝕜}
    (hρ₁ : ρ₁.IsHermitian) (hρ₂ : ρ₂.IsHermitian) {d₁ : ι → ℝ} {d₂ : κ → ℝ}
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
    rw [kronecker_apply, ← hρ₁.coe_re_apply_self, ← hρ₂.coe_re_apply_self, ← RCLike.ofReal_mul]
    simp only [RCLike.ofReal_re]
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
  rw [hD]
  have hK := ker_diagonal_kronecker_le_iff (𝕜 := 𝕜) h₁ h₂ d₁ d₂
  by_cases k₁ : LinearMap.ker (diagonal fun i ↦ (d₁ i : 𝕜)).mulVecLin ≤ LinearMap.ker ρ₁.mulVecLin
  swap
  · rw [relativeEntropy_of_not_ker_le (fun h ↦ k₁ (hK.1 h).1), relativeEntropy_of_not_ker_le k₁,
      EReal.coe_mul_top_of_pos (hρ₂.re_trace_pos h₂),
      EReal.top_add_of_ne_bot (coe_mul_relativeEntropy_ne_bot (hρ₁.re_trace_pos h₁) _ _)]
  by_cases k₂ : LinearMap.ker (diagonal fun j ↦ (d₂ j : 𝕜)).mulVecLin ≤ LinearMap.ker ρ₂.mulVecLin
  swap
  · rw [relativeEntropy_of_not_ker_le (fun h ↦ k₂ (hK.1 h).2), relativeEntropy_of_not_ker_le k₂,
      EReal.coe_mul_top_of_pos (hρ₁.re_trace_pos h₁),
      EReal.add_top_of_ne_bot (coe_mul_relativeEntropy_ne_bot (hρ₂.re_trace_pos h₂) _ _)]
  rw [hρ₁.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub k₁,
    hρ₂.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub k₂,
    (hρ₁.kronecker hρ₂).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub (hK.2 ⟨k₁, k₂⟩),
    re_trace_kronecker_mul_log_diagonal hρ₁.isHermitian hρ₂.isHermitian k₁ k₂,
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
  obtain ⟨U₁, hU₁m, e₁⟩ := hσ₁.exists_unitary_eq_mul_diagonal_mul
  obtain ⟨U₂, hU₂m, e₂⟩ := hσ₂.exists_unitary_eq_mul_diagonal_mul
  have hU₁ : U₁ᴴ * U₁ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hU₁m
  have hU₁' : U₁ * U₁ᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hU₁m
  have hU₂ : U₂ᴴ * U₂ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hU₂m
  have hU₂' : U₂ * U₂ᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hU₂m
  have hρ₁e : ρ₁ = U₁ * (U₁ᴴ * ρ₁ * U₁) * U₁ᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₁', Matrix.one_mul, Matrix.mul_assoc, hU₁',
      Matrix.mul_one]
  have hρ₂e : ρ₂ = U₂ * (U₂ᴴ * ρ₂ * U₂) * U₂ᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₂', Matrix.one_mul, Matrix.mul_assoc, hU₂',
      Matrix.mul_one]
  have hV : (U₁ ⊗ₖ U₂)ᴴ * (U₁ ⊗ₖ U₂) = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem (kronecker_mem_unitary hU₁m hU₂m)
  rw [hρ₁e, hρ₂e, e₁, e₂, kronecker_mul_mul_conjTranspose, kronecker_mul_mul_conjTranspose,
    relativeEntropy_mul_mul_conjTranspose hV, relativeEntropy_mul_mul_conjTranspose hU₁,
    relativeEntropy_mul_mul_conjTranspose hU₂,
    trace_mul_cycle U₁, trace_mul_cycle U₂, hU₁, hU₂, Matrix.one_mul, Matrix.one_mul]
  exact relativeEntropy_kronecker_diagonal (hρ₁.conjTranspose_mul_mul_same U₁)
    (hρ₂.conjTranspose_mul_mul_same U₂) _ _

end Matrix
