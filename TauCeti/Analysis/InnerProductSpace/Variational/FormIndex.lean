/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.FormOperator
import TauCeti.Analysis.InnerProductSpace.Variational.MinMax

/-!
# The index of a form coercive after a shift

Let `J : V → H` be compact with dense range and `Q` a symmetric bounded form on `V` with
`B = Q + c ⟪J·, J·⟫` coercive, so that `Q` is represented by the self-adjoint operator
`A = IsCoercive.formOperator` with a Hilbert basis of eigenvectors. Only finitely many of its
eigenvalues are negative. This file proves the **index statement**
(`IsCoercive.exists_hilbertBasis_formOperator_isGreatest_index`): the largest dimension of a
subspace of `V` on which `Q` is negative definite is the number of negative eigenvalues of `A`,
counted with multiplicity, and it is attained on the span of the corresponding eigenfunctions.

For the form of the normal Jacobi operator on `V = W¹,²₀(D)` this is the Morse index of a
minimal submanifold on a domain `D`: the number of negative Dirichlet eigenvalues of its Jacobi
operator.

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

namespace IsCoercive

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
  {ι : Type*} {u : ι → V} {κ : ι → ℝ}

private theorem norm_apply_sum_smul_sq (hu : Orthonormal ℝ fun i ↦ J (u i)) (G : Finset ι)
    (a : ι → ℝ) : ‖J (∑ i ∈ G, a i • u i)‖ ^ 2 = ∑ i ∈ G, a i ^ 2 := by
  simpa only [map_sum, map_smul, ← real_inner_self_eq_norm_sq, starRingEnd_apply,
    star_trivial, ← pow_two] using hu.inner_sum a a G

variable {Q : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ}

/-- **`Q` is nonnegative off the negative eigenvectors.** If `J w` is orthogonal to the basis
eigenvectors with `κₓ < c`, that is with negative eigenvalue `κₓ - c`, then `Q(w, w) ≥ 0`. -/
theorem apply_self_nonneg_of_forall_inner_eq_zero (hB : IsCoercive B)
    (hBQ : ∀ u v, B u v = Q u v + c * ⟪J u, J v⟫_ℝ) (hsymmB : ∀ u v, B u v = B v u)
    {s : Set H} (b : HilbertBasis s ℝ H) (hb : ⇑b = ((↑) : s → H)) {κ : s → ℝ} {u : s → V}
    (hJu : ∀ x, J (u x) = x) (heq : ∀ x v, B (u x) v = κ x * ⟪J (u x), J v⟫_ℝ) {w : V}
    (hw : ∀ x : s, κ x < c → ⟪(x : H), J w⟫_ℝ = 0) : 0 ≤ Q w w := by
  have hQ : Q w w = B w w - c * ‖J w‖ ^ 2 := by
    rw [hBQ, real_inner_self_eq_norm_sq]
    ring
  rw [hQ]
  rcases le_or_gt c 0 with hc | hc
  · nlinarith [hB.apply_self_nonneg w, sq_nonneg ‖J w‖]
  have hu : Orthonormal ℝ fun x ↦ J (u x) := by simpa only [hJu, hb] using b.orthonormal
  -- Parseval's identity `∑ₓ ⟪J uₓ, J w⟫² = ‖J w‖²`.
  have hpars : HasSum (fun x : s ↦ ⟪J (u x), J w⟫_ℝ ^ 2) (‖J w‖ ^ 2) := by
    have h := b.hasSum_inner_mul_inner (J w) (J w)
    rw [real_inner_self_eq_norm_sq] at h
    convert h using 1
    funext x
    rw [hb, hJu, sq, real_inner_comm]
  refine sub_nonneg.2 (hasSum_le_of_sum_le (hpars.mul_left c) fun G ↦ ?_)
  calc ∑ x ∈ G, c * ⟪J (u x), J w⟫_ℝ ^ 2 ≤ ∑ x ∈ G, κ x * ⟪J (u x), J w⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun x _ ↦ by
          rcases lt_or_ge (κ x) c with hx | hx
          · rw [hJu, hw x hx]
            simp
          · exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    _ ≤ B w w := by
      let Bₗ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := (ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap
      have h := TauCeti.sum_mul_inner_sq_le_apply_self (B := Bₗ) (J := J.toLinearMap)
        (u := u) (kappa := κ) hsymmB hB.apply_self_nonneg hu (fun _ ↦ rfl) heq w G
      exact h

variable [CompleteSpace V] [CompleteSpace H]

/-- **The index statement.** Let `J` be compact with dense range, `Q` symmetric and
`B = Q + c ⟪J·, J·⟫` coercive. Then `H` has a Hilbert basis of eigenvectors `J uₓ` of the form
operator, with eigenvalues `μₓ`, only finitely many of them negative, such that:

* `Q` is negative definite on the span of the `uₓ` with `μₓ < 0`, which has dimension the number
  of negative eigenvalues counted with multiplicity;
* every subspace of `V` on which `Q` is negative definite is finite-dimensional, of dimension at
  most that number.

So the index of `Q`, the largest dimension of a subspace on which it is negative definite, is the
number of negative eigenvalues of the form operator. -/
theorem exists_hilbertBasis_formOperator_isGreatest_index (hB : IsCoercive B)
    (hJc : IsCompactOperator J) (hJ : DenseRange J)
    (hBQ : ∀ u v, B u v = Q u v + c * ⟪J u, J v⟫_ℝ) (hsymm : ∀ u v, Q u v = Q v u) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (μ : s → ℝ) (u : s → V), ⇑b = ((↑) : s → H) ∧
      (∀ x, J (u x) = x) ∧
      (∀ x : s, ∃ hx : (x : H) ∈ (hB.formOperator J c).domain,
        hB.formOperator J c ⟨x, hx⟩ = μ x • (x : H)) ∧
      {x : s | μ x < 0}.Finite ∧
      finrank ℝ (span ℝ (u '' {x | μ x < 0})) = Nat.card {x : s | μ x < 0} ∧
      (∀ w ∈ span ℝ (u '' {x | μ x < 0}), w ≠ 0 → Q w w < 0) ∧
      ∀ W : Submodule ℝ V, (∀ w ∈ W, w ≠ 0 → Q w w < 0) →
        FiniteDimensional ℝ W ∧ finrank ℝ W ≤ Nat.card {x : s | μ x < 0} := by
  have hsymmB (u v : V) : B u v = B v u := by
    rw [hBQ, hBQ, hsymm, real_inner_comm]
  obtain ⟨s, b, κ, u, hb, hκ, -, hJu, heq, -⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner hJc hJ hsymmB
  have hu : Orthonormal ℝ fun x ↦ J (u x) := by simpa only [hJu, hb] using b.orthonormal
  set N := {x : s | κ x - c < 0}
  have hfin : N.Finite := (hB.finite_setOf_le_of_orthonormal hJc hu hκ (fun _ ↦ rfl) heq c).subset
    fun x hx ↦ by simp only [N, Set.mem_ofPred_eq] at hx ⊢; linarith
  have hQu (G : Finset s) (a : s → ℝ) :
      Q (∑ x ∈ G, a x • u x) (∑ x ∈ G, a x • u x) = ∑ x ∈ G, (κ x - c) * a x ^ 2 := by
    have h := hBQ (∑ x ∈ G, a x • u x) (∑ x ∈ G, a x • u x)
    let Bₗ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := (ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap
    have hdiag := TauCeti.apply_sum_smul_sum_smul_eq_sum_mul_sq
      (B := Bₗ) (J := J.toLinearMap) (u := u) (kappa := κ) hu (fun _ ↦ rfl) heq a G
    change B (∑ x ∈ G, a x • u x) (∑ x ∈ G, a x • u x) = _ at hdiag
    rw [hdiag, real_inner_self_eq_norm_sq,
      norm_apply_sum_smul_sq hu, Finset.mul_sum] at h
    rw [← sub_eq_iff_eq_add.2 h, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have := hfin.fintype
  refine ⟨s, b, fun x ↦ κ x - c, u, hb, hJu, fun x ↦ ?_, hfin, ?_, ?_, fun W hW ↦ ?_⟩
  · refine (hB.exists_formOperator_apply_eq_smul_iff hJ (by simpa using (hκ x).ne')).2 ?_
    simpa [hJu] using hB.formSolutionOperator_apply_eq_inv_smul (hκ x).ne' (heq x)
  · have hli : LinearIndependent ℝ (u ∘ ((↑) : N → s)) :=
      (hu.linearIndependent.of_comp (J : V →ₗ[ℝ] H)).comp _ Subtype.val_injective
    rw [Nat.card_eq_fintype_card, ← finrank_span_eq_card hli, Set.range_comp,
      Subtype.range_coe]
  · intro w hw hw0
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 hw
    rw [Finsupp.linearCombination_apply, Finsupp.sum, hQu]
    have hne : l.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h ↦ hw0 (by simp [h])
    refine (Finset.sum_lt_sum_of_nonempty hne fun x hx ↦ ?_).trans_eq Finset.sum_const_zero
    exact mul_neg_of_neg_of_pos (hl hx) (pow_pos (abs_pos.2 (Finsupp.mem_support_iff.1 hx)) 2
      |>.trans_eq (sq_abs _))
  · set T : W →ₗ[ℝ] (N → ℝ) :=
      { toFun := fun w x ↦ ⟪((x : s) : H), J w⟫_ℝ
        map_add' := fun w w' ↦ by ext x; simp [inner_add_right]
        map_smul' := fun a w ↦ by ext x; simp [real_inner_smul_right] }
    have hT : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      by_contra hw0
      have h0 := hB.apply_self_nonneg_of_forall_inner_eq_zero hBQ hsymmB b hb hJu heq
        (w := w) fun x hx ↦ congrFun (LinearMap.mem_ker.1 hw) ⟨x, by
          simp only [N, Set.mem_ofPred_eq]; linarith⟩
      exact (hW w w.property (fun h ↦ hw0 (Subtype.ext h))).not_ge h0
    have : FiniteDimensional ℝ W := Module.Finite.of_injective T hT
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card ℝ]
    exact LinearMap.finrank_le_finrank_of_injective hT

end IsCoercive
