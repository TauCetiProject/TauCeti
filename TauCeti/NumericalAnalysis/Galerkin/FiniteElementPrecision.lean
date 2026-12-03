/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.GraphDistance

/-!
# Precision matrices of finite-element approximations

Let `C` be a mass matrix and `K` a stiffness-type matrix; in the finite-element approximation of
the stochastic partial differential equation `(κ² - Δ)^{α/2} x = 𝒲` with hat functions `ψ_i`,
`C_{ij} = ⟨ψ_i, ψ_j⟩`, `G_{ij} = ⟨∇ψ_i, ∇ψ_j⟩` and `K = κ² C + G`. The precision matrices of the
approximating Gaussian Markov random fields are

`Q_0 = C`, `Q_1 = K`, `Q_{α+2} = K C⁻¹ Q_α C⁻¹ K`,

defined here for any square matrices over a commutative ring, with Mathlib's junk inverse of a
singular `C` (Lindgren, Rue and Lindström 2011, Result 2, (10), p. 431).

## Main definitions

* `TauCeti.femPrecision K C α`: the precision matrix `Q_α`.

## Main results

* `TauCeti.femPrecision_two`: `Q_2 = K C⁻¹ K`.
* `TauCeti.femPrecision_posDef_of_posDef`: for positive definite `K` and `C`, every `Q_α` is
  positive definite.
* `TauCeti.femPrecision_posDef`: for positive definite `C`, positive semidefinite `G` and
  `κ ≠ 0`, every `Q_α` built from `K = κ² C + G` is positive definite.
* `TauCeti.femPrecision_eq_zero_of_lt_edist`: for diagonal (lumped) `C` and `K` supported on the
  edges of a graph, `Q_α` vanishes between vertices at graph distance greater than `α`, so the
  approximation is a Gaussian Markov random field with respect to the `α`th power of the graph
  (Lindgren, Rue and Lindström 2011, Appendix C.5, p. 453).

## References

* F. Lindgren, H. Rue and J. Lindström, An explicit link between Gaussian fields and Gaussian
  Markov random fields: the stochastic partial differential equation approach, *J. R. Stat.
  Soc. Ser. B* 73 (2011), 423–498.

The definition and proofs follow `MSSS/Lattice/SPDE.lean` of https://github.com/bjbraams/lean-MSSS
(`femPrecision`, `femPrecision_posDef`, `femPrecision_eq_zero_of_lt_edist`).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder

namespace TauCeti

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The **finite-element precision matrices** `Q_0 = C`, `Q_1 = K`,
`Q_{α+2} = K C⁻¹ Q_α C⁻¹ K`, so that `Q_2 = K C⁻¹ K`. -/
@[expose]
def femPrecision (K C : Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => C
  | 1 => K
  | α + 2 => K * C⁻¹ * femPrecision K C α * C⁻¹ * K

@[simp]
theorem femPrecision_zero (K C : Matrix ι ι R) : femPrecision K C 0 = C :=
  rfl

@[simp]
theorem femPrecision_one (K C : Matrix ι ι R) : femPrecision K C 1 = K :=
  rfl

theorem femPrecision_add_two (K C : Matrix ι ι R) (α : ℕ) :
    femPrecision K C (α + 2) = K * C⁻¹ * femPrecision K C α * C⁻¹ * K :=
  rfl

/-- `Q_2 = K C⁻¹ K`; for singular `C` both sides are `0`, by Mathlib's junk inverse. -/
theorem femPrecision_two (K C : Matrix ι ι R) : femPrecision K C 2 = K * C⁻¹ * K := by
  rw [femPrecision_add_two, femPrecision_zero]
  by_cases hC : IsUnit C.det
  · rw [nonsing_inv_mul_cancel_right (A := C) K hC]
  · simp [nonsing_inv_apply_not_isUnit C hC]

/-- **The precisions are positive definite** for positive definite `K` and `C`:
`Q_{α+2} = (C⁻¹ K)ᴴ Q_α (C⁻¹ K)` with `C⁻¹ K` invertible. -/
theorem femPrecision_posDef_of_posDef {𝕜 : Type*} [RCLike 𝕜] {K C : Matrix ι ι 𝕜} (hK : K.PosDef)
    (hC : C.PosDef) (α : ℕ) : (femPrecision K C α).PosDef := by
  have hinj : Function.Injective (C⁻¹ * K).mulVec :=
    mulVec_injective_of_isUnit (hC.inv.isUnit.mul hK.isUnit)
  induction α using Nat.twoStepInduction with
  | zero => simpa using hC
  | one => simpa using hK
  | more a ih _ =>
    simpa only [femPrecision_add_two, conjTranspose_mul, hK.isHermitian.eq,
      hC.inv.isHermitian.eq, Matrix.mul_assoc] using ih.conjTranspose_mul_mul_same hinj

/-- **The finite-element precisions are positive definite**: for positive definite `C`, positive
semidefinite `G` and `κ ≠ 0`, every `Q_α` built from `K = κ² C + G` is positive definite. -/
theorem femPrecision_posDef {C G : Matrix ι ι ℝ} (hC : C.PosDef) (hG : G.PosSemidef) {κ : ℝ}
    (hκ : κ ≠ 0) (α : ℕ) : (femPrecision (κ ^ 2 • C + G) C α).PosDef :=
  femPrecision_posDef_of_posDef ((hC.smul (sq_pos_of_ne_zero hκ)).add_posSemidef hG) hC α

/-- **Markov structure of the lumped approximation**: if `C` vanishes off the diagonal and `K`
vanishes between distinct non-adjacent vertices of a graph, then `Q_α` vanishes between vertices
at graph distance greater than `α`. No invertibility of `C` is needed: the inverse of a diagonal
matrix is diagonal, Mathlib's junk inverse included. -/
theorem femPrecision_eq_zero_of_lt_edist (Gr : SimpleGraph ι) {K C : Matrix ι ι R}
    (hC : ∀ i j, i ≠ j → C i j = 0)
    (hK : ∀ i j, i ≠ j → ¬ Gr.Adj i j → K i j = 0) (α : ℕ) {i j : ι}
    (hij : (α : ℕ∞) < Gr.edist i j) : femPrecision K C α i j = 0 := by
  have hCdiag : C = diagonal fun u ↦ C u u := by
    ext u v
    rcases eq_or_ne u v with rfl | h
    · simp
    · rw [diagonal_apply_ne _ h, hC u v h]
  have hzero (u v : ι) (huv : (0 : ℕ∞) < Gr.edist u v) : u ≠ v := by
    rintro rfl
    simp at huv
  have hInv (u v : ι) (huv : (0 : ℕ∞) < Gr.edist u v) : C⁻¹ u v = 0 := by
    rw [hCdiag, inv_diagonal, diagonal_apply_ne _ (hzero u v huv)]
  have hOne (u v : ι) (huv : (1 : ℕ∞) < Gr.edist u v) : K u v = 0 := by
    have hn := mt Gr.edist_le_one_iff_adj_or_eq.mpr (not_le_of_gt huv)
    exact hK u v (fun h ↦ hn (Or.inr h)) (fun h ↦ hn (Or.inl h))
  induction α using Nat.twoStepInduction generalizing i j with
  | zero => exact hC i j (hzero i j hij)
  | one => exact hOne i j hij
  | more n ih _ =>
    have hn : ((n + 2 : ℕ) : ℕ∞) = 1 + 0 + n + 0 + 1 := by
      push_cast
      ring
    rw [femPrecision_add_two]
    refine mul_apply_eq_zero_of_lt_edist Gr (fun u v ↦ ?_) hOne (hn ▸ hij)
    refine mul_apply_eq_zero_of_lt_edist Gr (fun u v ↦ ?_) hInv
    refine mul_apply_eq_zero_of_lt_edist Gr (fun u v ↦ ?_) (fun u v h ↦ ih h)
    exact mul_apply_eq_zero_of_lt_edist Gr hOne hInv

end TauCeti
