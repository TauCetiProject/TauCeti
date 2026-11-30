/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Operator
public import TauCeti.LinearAlgebra.BilinearForm.NegativeIndex
import TauCeti.Analysis.InnerProductSpace.Variational.MinMax

/-!
# The index of a form coercive after a shift

Let `J : V → H` be compact with dense range and `Q` a symmetric bounded form on `V` with
`B = Q + c ⟪J·, J·⟫` coercive, so that `Q` is represented by the self-adjoint operator
`A = IsCoercive.formOperator` with a Hilbert basis of eigenvectors. Only finitely many of its
eigenvalues are negative. This file proves the **index statement**
(`IsCoercive.exists_hilbertBasis_formOperator_negativeIndex_eq_card`): the largest dimension of a
subspace of `V` on which `Q` is negative definite is the number of negative eigenvalues of `A`,
counted with multiplicity, and it is attained on the span of the corresponding eigenfunctions.

For the form of the normal Jacobi operator on `V = W¹,²₀(D)` this is the Morse index of a
minimal submanifold on a domain `D`: the number of negative Dirichlet eigenvalues of its Jacobi
operator.

The index bound for an arbitrary supplied Hilbert basis is
`TauCeti.negativeIndex_eq_card_of_hilbertBasis`. Its algebraic form only requires that the shifted
form is nonnegative and that the set of negative modes is finite.

## The argument

Let `(J uₓ)` be the Hilbert basis of eigenvectors, `B uₓ v = κₓ ⟪J uₓ, J v⟫`, with eigenvalues
`μₓ = κₓ - c` of `A`.

* On the span of the `uₓ` with `μₓ < 0`, `Q(∑ aₓ uₓ, ∑ aₓ uₓ) = ∑ μₓ aₓ²`, which is negative for
  nonzero coefficients.
* **Bessel's inequality for `B`**: `∑_{x ∈ G} κₓ ⟪J uₓ, J w⟫² ≤ B(w, w)` for every finite `G`,
  from `0 ≤ B(w - z, w - z)` with `z = ∑_{x ∈ G} ⟪J uₓ, J w⟫ uₓ`
  (`TauCeti.sum_mul_inner_sq_le_apply_self`). With Parseval's identity it gives
  `Q(w, w) ≥ 0` whenever `J w` is orthogonal to the eigenvectors with negative eigenvalue.
* A subspace of larger dimension contains such a nonzero `w`, since only finitely many linear
  conditions are imposed.

## References

* R. Courant and D. Hilbert, *Methods of Mathematical Physics*, Vol. I, Chapter VI, §1.
* T. H. Colding and W. P. Minicozzi II, *A Course in Minimal Surfaces*, Chapter 1, §8.
-/

public section

noncomputable section

open Module Submodule
open scoped InnerProductSpace

namespace TauCeti

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {J : V →ₗ[ℝ] H} {c : ℝ}

/-- **`Q` is nonnegative off the negative eigenvectors.** Suppose `B` is symmetric and
nonnegative, with `B = Q + c ⟪J·, J·⟫`. If `J w` is orthogonal to the basis eigenvectors with
`κₓ < c`, that is with negative eigenvalue `κₓ - c` for `Q`, then `Q(w, w) ≥ 0`. -/
theorem apply_self_nonneg_of_forall_inner_eq_zero (hnonneg : ∀ v, 0 ≤ B v v)
    (hBQ : ∀ u v, B u v = Q u v + c * ⟪J u, J v⟫_ℝ) (hsymmB : ∀ u v, B u v = B v u)
    {ι : Type*} (b : HilbertBasis ι ℝ H) {κ : ι → ℝ} {u : ι → V}
    (hJu : ∀ x, J (u x) = b x) (heq : ∀ x v, B (u x) v = κ x * ⟪J (u x), J v⟫_ℝ) {w : V}
    (hw : ∀ x, κ x < c → ⟪b x, J w⟫_ℝ = 0) : 0 ≤ Q w w := by
  have hQ : Q w w = B w w - c * ‖J w‖ ^ 2 := by
    rw [hBQ, real_inner_self_eq_norm_sq]
    ring
  rw [hQ]
  have hpars : HasSum (fun x ↦ ⟪b x, J w⟫_ℝ ^ 2) (‖J w‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using b.hasSum_norm_inner_sq (J w)
  refine sub_nonneg.2 (hasSum_le_of_sum_le (hpars.mul_left c) fun G ↦ ?_)
  calc ∑ x ∈ G, c * ⟪b x, J w⟫_ℝ ^ 2 ≤ ∑ x ∈ G, κ x * ⟪b x, J w⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun x _ ↦ by
          rcases lt_or_ge (κ x) c with hx | hx
          · rw [hw x hx]
            simp
          · exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    _ ≤ B w w := sum_mul_inner_sq_le_apply_self hsymmB hnonneg b.orthonormal hJu heq w G

/-- **The index bound for a given eigenbasis.** Suppose `B = Q + c ⟪J·, J·⟫` is symmetric and
nonnegative and `J uᵢ` is a Hilbert basis diagonalizing `Q` with eigenvalues `μᵢ`. If only finitely
many eigenvalues are negative, `LinearMap.BilinForm.negativeIndex Q` is their number. Their
eigenvectors span a negative definite space of that dimension, and every negative definite
subspace is finite dimensional with dimension at most that number. -/
theorem negativeIndex_eq_card_of_hilbertBasis (hnonneg : ∀ v, 0 ≤ B v v)
    (hBQ : ∀ u v, B u v = Q u v + c * ⟪J u, J v⟫_ℝ) (hsymmB : ∀ u v, B u v = B v u)
    {ι : Type*} (b : HilbertBasis ι ℝ H) {μ : ι → ℝ} {u : ι → V}
    (hJu : ∀ x, J (u x) = b x) (heq : ∀ x v, Q (u x) v = μ x * ⟪J (u x), J v⟫_ℝ)
    (hfin : {x | μ x < 0}.Finite) :
    LinearMap.BilinForm.negativeIndex Q = Nat.card {x | μ x < 0} ∧
      finrank ℝ (span ℝ (u '' {x | μ x < 0})) = Nat.card {x | μ x < 0} ∧
      (∀ w ∈ span ℝ (u '' {x | μ x < 0}), w ≠ 0 → Q w w < 0) ∧
      ∀ W : Submodule ℝ V, (∀ w ∈ W, w ≠ 0 → Q w w < 0) →
        FiniteDimensional ℝ W ∧ finrank ℝ W ≤ Nat.card {x | μ x < 0} := by
  have hu : Orthonormal ℝ fun x ↦ J (u x) := by simpa only [hJu] using b.orthonormal
  set N := {x | μ x < 0}
  have := hfin.fintype
  have hdim : finrank ℝ (span ℝ (u '' N)) = Nat.card N := by
    have hli : LinearIndependent ℝ (u ∘ ((↑) : N → ι)) :=
      (hu.linearIndependent.of_comp J).comp _ Subtype.val_injective
    rw [Nat.card_eq_fintype_card, ← finrank_span_eq_card hli, Set.range_comp,
      Subtype.range_coe]
  have hneg : ∀ w ∈ span ℝ (u '' N), w ≠ 0 → Q w w < 0 := by
    intro w hw hw0
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 hw
    rw [Finsupp.linearCombination_apply, Finsupp.sum,
      apply_sum_smul_sum_smul_eq_sum_mul_sq b.orthonormal hJu heq]
    have hne : l.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h ↦ hw0 (by simp [h])
    refine (Finset.sum_lt_sum_of_nonempty hne fun x hx ↦ ?_).trans_eq Finset.sum_const_zero
    exact mul_neg_of_neg_of_pos (hl hx) (pow_pos (abs_pos.2 (Finsupp.mem_support_iff.1 hx)) 2
      |>.trans_eq (sq_abs _))
  have hbound (W : Submodule ℝ V) (hW : ∀ w ∈ W, w ≠ 0 → Q w w < 0) :
      FiniteDimensional ℝ W ∧ finrank ℝ W ≤ Nat.card N := by
    let T : W →ₗ[ℝ] (N → ℝ) := LinearMap.pi fun x ↦
      (innerₛₗ ℝ (b x)).comp (J.comp W.subtype)
    have heqB (x : ι) (v : V) : B (u x) v = (μ x + c) * ⟪J (u x), J v⟫_ℝ := by
      rw [hBQ, heq, add_mul]
    have hT : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      by_contra hw0
      have h0 := apply_self_nonneg_of_forall_inner_eq_zero hnonneg hBQ hsymmB b hJu heqB
        (w := w) fun x hx ↦ congrFun (LinearMap.mem_ker.1 hw) ⟨x, by
          simp only [N, Set.mem_ofPred_eq]; linarith⟩
      exact (hW w w.property (fun h ↦ hw0 (Subtype.ext h))).not_ge h0
    have : FiniteDimensional ℝ W := Module.Finite.of_injective T hT
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card ℝ]
    exact LinearMap.finrank_le_finrank_of_injective hT
  have : FiniteDimensional ℝ (span ℝ (u '' N)) := (hbound _ hneg).1
  refine ⟨?_, hdim, hneg, hbound⟩
  rw [LinearMap.BilinForm.negativeIndex_def]
  apply le_antisymm
  · exact (LinearMap.BilinForm.negativeIndexOn_le_iff Q).2 fun W _ _ hW ↦ by
      exact_mod_cast (hbound W hW).2
  · rw [← hdim]
    exact LinearMap.BilinForm.finrank_le_negativeIndexOn Q _ le_top hneg

end TauCeti

namespace IsCoercive

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace V] [CompleteSpace H]
  {B Q : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H} {c : ℝ}

/-- **The index statement.** Let `J` be compact with dense range, `Q` symmetric and
`B = Q + c ⟪J·, J·⟫` coercive. Then `H` has a Hilbert basis of eigenvectors `J uₓ` of the form
operator, with eigenvalues `μₓ`, only finitely many of them negative, such that:

* `Q` is negative definite on the span of the `uₓ` with `μₓ < 0`, which has dimension the number
  of negative eigenvalues counted with multiplicity;
* every subspace of `V` on which `Q` is negative definite is finite-dimensional, of dimension at
  most that number.

So `LinearMap.BilinForm.negativeIndex Q.toLinearMap₁₂`, the largest dimension of a subspace on
which `Q` is negative definite, is the number of negative eigenvalues of the form operator. -/
theorem exists_hilbertBasis_formOperator_negativeIndex_eq_card (hB : IsCoercive B)
    (hJc : IsCompactOperator J) (hJ : DenseRange J)
    (hBQ : ∀ u v, B u v = Q u v + c * ⟪J u, J v⟫_ℝ) (hsymm : ∀ u v, Q u v = Q v u) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (μ : s → ℝ) (u : s → V), ⇑b = ((↑) : s → H) ∧
      (∀ x, J (u x) = x) ∧
      (∀ x : s, ∃ hx : (x : H) ∈ (hB.formOperator J c).domain,
        hB.formOperator J c ⟨x, hx⟩ = μ x • (x : H)) ∧
      {x : s | μ x < 0}.Finite ∧
      LinearMap.BilinForm.negativeIndex Q.toLinearMap₁₂ = Nat.card {x : s | μ x < 0} ∧
      finrank ℝ (span ℝ (u '' {x | μ x < 0})) = Nat.card {x : s | μ x < 0} ∧
      (∀ w ∈ span ℝ (u '' {x | μ x < 0}), w ≠ 0 → Q w w < 0) ∧
      ∀ W : Submodule ℝ V, (∀ w ∈ W, w ≠ 0 → Q w w < 0) →
        FiniteDimensional ℝ W ∧ finrank ℝ W ≤ Nat.card {x : s | μ x < 0} := by
  have hsymmB (u v : V) : B u v = B v u := by
    rw [hBQ, hBQ, hsymm, real_inner_comm]
  obtain ⟨s, b, κ, u, hb, hκ, -, hJu, heq, -⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner hJc hJ hsymmB
  have hu : Orthonormal ℝ fun x ↦ J (u x) := by simpa only [hJu, hb] using b.orthonormal
  have hfin : {x : s | κ x - c < 0}.Finite :=
    (hB.finite_setOf_le_of_orthonormal hJc hu hκ (fun _ ↦ rfl) heq c).subset
      fun x hx ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; linarith
  have heqQ (x : s) (v : V) : Q (u x) v = (κ x - c) * ⟪J (u x), J v⟫_ℝ := by
    linarith [heq x v, hBQ (u x) v]
  have hindex := TauCeti.negativeIndex_eq_card_of_hilbertBasis (B := B.toLinearMap₁₂)
    (Q := Q.toLinearMap₁₂) (J := J.toLinearMap) hB.apply_self_nonneg hBQ hsymmB b
    (by simpa only [ContinuousLinearMap.coe_coe, hb] using hJu) heqQ hfin
  refine ⟨s, b, fun x ↦ κ x - c, u, hb, hJu, fun x ↦ ?_, hfin, ?_⟩
  · refine (hB.exists_formOperator_apply_eq_smul_iff hJ (by simpa using (hκ x).ne')).2 ?_
    simpa [hJu] using hB.formSolutionOperator_apply_eq_inv_smul (hκ x).ne' (heq x)
  · simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using hindex

end IsCoercive
