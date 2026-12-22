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
# Min–max and index of a compact form pair on a core

Let `P` be a compact form pair with inclusion `j : V → H` and form `a`, let `φ : S → V` be a linear
map from a vector space `S`, and suppose that `H` has a Hilbert basis `j (φ (s k))` formed by
variational eigenvectors, `a(φ (s k), v) = λ k ⟪j (φ (s k)), j v⟫`. For an elliptic operator, whose
eigenfunctions are smooth, `S` can be a space of smooth functions. No topology on `S` is needed, and
no density beyond the existence of the eigenbasis.

* **Min–max on a core.** If `φ` is injective and the `λ k`, `k : ℕ`, are nondecreasing, then `λ n`
  is the minimum, over the `(n + 1)`-dimensional subspaces `W` of `S`, of the maximum of the
  Rayleigh quotient `q(φ v) / ‖j (φ v)‖²` over the nonzero `v ∈ W`, and both the minimum and the
  maximum are attained (`TauCeti.CompactFormPair.isLeast_isGreatest_rayleigh`).
* **The index on a core.** For a real pair, the largest dimension of a subspace of `S` on which
  `(s, t) ↦ a(φ s, φ t)` is negative definite is the number of negative `λ k`
  (`TauCeti.CompactFormPair.negativeIndex_eq_encard`).

For `S = V` and `φ` the identity these are the min–max principle, with attainment, and the index
theorem on the form domain.
-/

public section

open Module Submodule Set
open scoped InnerProductSpace

namespace TauCeti.CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {P : CompactFormPair 𝕜 V H}

/-! ### The min–max principle on a core -/

/-- **The min–max principle on a core.** Let `j (φ (s k))`, `k : ℕ`, be a Hilbert basis of `H`
formed by variational eigenvectors with nondecreasing eigenvalues `λ k`, where `φ : S → V` is an
injective linear map. Then `λ n` is the least of the maxima of the Rayleigh quotient
`q(φ v) / ‖j (φ v)‖²` over the nonzero vectors `v` of an `(n + 1)`-dimensional submodule of `S`. -/
theorem isLeast_isGreatest_rayleigh {S : Type*} [AddCommGroup S] [Module 𝕜 S] (φ : S →ₗ[𝕜] V)
    (hφ : Function.Injective φ) (b : HilbertBasis ℕ 𝕜 H) {s : ℕ → S} {lam : ℕ → ℝ}
    (hb : ∀ k, P.inclusion (φ (s k)) = b k) (hlam : Monotone lam)
    (heq : ∀ k, φ (s k) ∈ P.formEigenspace (lam k)) (n : ℕ) :
    IsLeast {C | ∃ W : Submodule 𝕜 S, finrank 𝕜 W = n + 1 ∧
      IsGreatest ((fun v ↦ P.energy (φ v) / ‖P.inclusion (φ v)‖ ^ 2) '' {v | v ∈ W ∧ v ≠ 0}) C}
      (lam n) := by
  have hu : Orthonormal 𝕜 fun k ↦ P.inclusion (φ (s k)) :=
    orthonormal_inclusion_of_hilbertBasis b hb
  have hne {v : S} (hv : v ≠ 0) : 0 < ‖P.inclusion (φ v)‖ ^ 2 :=
    pow_pos (P.norm_inclusion_pos ((map_ne_zero_iff φ hφ).2 hv)) 2
  constructor
  · set W : Submodule 𝕜 S := span 𝕜 (range fun i : Fin (n + 1) ↦ s i)
    have hW : W.map φ = span 𝕜 (range fun i : Fin (n + 1) ↦ φ (s i)) := by
      rw [map_span, ← range_comp, Function.comp_def]
    refine ⟨W, ?_, ⟨s n, ⟨subset_span ⟨Fin.last n, rfl⟩, fun h ↦ hu.ne_zero n (by simp [h])⟩, ?_⟩,
      ?_⟩
    · rw [← finrank_span_eq_of_orthonormal hu n, ← hW]
      exact (equivMapOfInjective φ hφ W).finrank_eq
    · dsimp only
      rw [energy_eq_of_mem_formEigenspace (heq n), hu.1 n, one_pow, mul_one, div_one]
    · rintro _ ⟨v, ⟨hvW, hv⟩, rfl⟩
      exact (div_le_iff₀ (hne hv)).2 (energy_le_mul_norm_sq_of_mem_span (fun _ hi ↦ hlam hi)
        (hu.comp _ Fin.val_injective) (fun k _ ↦ heq k) (hW ▸ mem_map_of_mem hvW))
  · rintro C ⟨W, hW, hC⟩
    obtain ⟨_, ⟨v, hvW, rfl⟩, hv, hle⟩ := exists_mem_ne_zero_mul_norm_sq_le_energy b hb
      (fun _ hk ↦ hlam hk) heq (M := W.map φ)
      ((equivMapOfInjective φ hφ W).finrank_eq.symm.trans hW).ge
    have hv0 : v ≠ 0 := fun h ↦ hv (by rw [h, map_zero])
    exact ((le_div_iff₀ (hne hv0)).2 hle).trans (hC.2 ⟨v, ⟨hvW, hv0⟩, rfl⟩)

/-! ### The index on a core -/

/-- **The index on a core.** Let `Q` be the form `(s, t) ↦ a(φ s, φ t)` obtained from a real compact
form pair and a linear map `φ : S → V`, and let `j (φ (s k))` be a Hilbert basis of `H` formed by
variational eigenvectors with eigenvalues `λ k`. Then the largest dimension of a subspace of `S` on
which `Q` is negative definite is the number of negative eigenvalues `λ k`. For `S = V` this is
the index of the form itself. -/
theorem negativeIndex_eq_encard {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : CompactFormPair ℝ V H)
    {S : Type*} [AddCommGroup S] [Module ℝ S] (φ : S →ₗ[ℝ] V) {Q : LinearMap.BilinForm ℝ S}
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
