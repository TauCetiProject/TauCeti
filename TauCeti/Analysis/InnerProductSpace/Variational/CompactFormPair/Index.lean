/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CourantFischer
public import TauCeti.LinearAlgebra.BilinearForm.NegativeIndex
import TauCeti.Analysis.InnerProductSpace.Variational.Form.Index

/-!
# The index of a compact form pair on a core

Let `P` be a real compact form pair with inclusion `j : V → H` and form `a`, let `φ : S → V` be a
linear map from a vector space `S`, and suppose that `H` has a Hilbert basis `j (φ (s k))` formed by
variational eigenvectors, `a(φ (s k), v) = λ k ⟪j (φ (s k)), j v⟫`. Then the largest dimension of a
subspace of `S` on which `(s, t) ↦ a(φ s, φ t)` is negative definite is the number of negative `λ k`
(`TauCeti.CompactFormPair.negativeIndex_eq_encard`).

For an elliptic operator, whose eigenfunctions are smooth, `S` can be a space of smooth functions.
No topology on `S` is needed, and no density beyond the existence of the eigenbasis. For `S = V` and
`φ` the identity this is the index theorem on the form domain. The min–max principle on a core is
`TauCeti.CompactFormPair.isLeast_isGreatest_rayleigh`.
-/

public section

open Set
open scoped InnerProductSpace

namespace TauCeti.CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : CompactFormPair ℝ V H)

/-- **The index on a core.** Let `Q` be the form `(s, t) ↦ a(φ s, φ t)` obtained from a real compact
form pair and a linear map `φ : S → V`, and let `j (φ (s k))` be a Hilbert basis of `H` formed by
variational eigenvectors with eigenvalues `λ k`. Then the largest dimension of a subspace of `S` on
which `Q` is negative definite is the number of negative eigenvalues `λ k`. For `S = V` this is
the index of the form itself. -/
theorem negativeIndex_eq_encard {S : Type*} [AddCommGroup S] [Module ℝ S]
    (φ : S →ₗ[ℝ] V) {Q : LinearMap.BilinForm ℝ S}
    (hQ : ∀ s t, Q s t = P.form (φ s) (φ t)) {ι : Type*} (b : HilbertBasis ι ℝ H) {s : ι → S}
    {lam : ι → ℝ} (hb : ∀ k, P.inclusion (φ (s k)) = b k)
    (heq : ∀ k, φ (s k) ∈ P.formEigenspace (lam k)) :
    Q.negativeIndex = {k | lam k < 0}.encard := by
  obtain ⟨c, hc, ω, hω⟩ := P.exists_shifted_coercive
  let J : S →ₗ[ℝ] H := (P.inclusion : V →ₗ[ℝ] H) ∘ₗ φ
  let B : LinearMap.BilinForm ℝ S := Q + ω • (innerₗ H).compl₁₂ J J
  have hB (s t : S) : B s t = Q s t + ω * ⟪J s, J t⟫_ℝ := by
    simp only [B, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply, smul_eq_mul,
      innerₗ_apply_apply]
  have hfin : {k | lam k < 0}.Finite :=
    (P.finite_setOf_eigenvalue_le (linearIndependent_of_orthonormal_inclusion
      (orthonormal_inclusion_of_hilbertBasis b hb)) heq 0).subset
        fun _ hk ↦ le_of_lt (mem_ofPred_eq ▸ hk)
  have hindex := (negativeIndex_eq_card_of_hilbertBasis (B := B) (Q := Q) (J := J) (c := ω)
    (fun v ↦ ?_) hB (fun s t ↦ ?_) b hb (fun k t ↦ ?_) hfin).1
  · rw [hindex, ← hfin.cast_ncard_eq, Nat.card_coe_set_eq]
  · rw [hB, hQ, real_inner_self_eq_norm_sq]
    exact (by positivity : 0 ≤ c * ‖φ v‖ ^ 2).trans (hω (φ v))
  · rw [hB, hB, hQ, hQ, P.hermitian, star_trivial, real_inner_comm]
  · rw [hQ]
    exact mem_formEigenspace.1 (heq k) (φ t)

end TauCeti.CompactFormPair
