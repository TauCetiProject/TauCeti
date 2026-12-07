/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# The min-max form of the Courant–Fischer theorem

Let `T` be a symmetric operator on a finite-dimensional inner product space of dimension `n`
over `𝕜 = ℝ` or `ℂ`, with eigenvalues `λ₀ ≥ λ₁ ≥ ⋯ ≥ λₙ₋₁`
(`LinearMap.IsSymmetric.eigenvalues`). Besides the max-min formula
`λₖ = max_{dim V = k + 1} min_{x ∈ V, ‖x‖ = 1} re ⟪T x, x⟫`
(`LinearMap.IsSymmetric.eigenvalues_eq_iSup_iInf_re_inner`), the eigenvalues satisfy the dual
min-max formula
`λₖ = min_{dim V = n - k} max_{x ∈ V, ‖x‖ = 1} re ⟪T x, x⟫`.
Its two directions are the max-min directions for `-T`, whose eigenvalues are those of `T`
negated in reverse order (`LinearMap.IsSymmetric.eigenvalues_neg`).

## Main results

* `LinearMap.IsSymmetric.re_inner_apply_self_le_eigenvalues_zero_mul_norm_sq`: the Rayleigh
  bound `re ⟪T x, x⟫ ≤ λ₀ ‖x‖²` by the largest eigenvalue.
* `LinearMap.IsSymmetric.exists_unit_vector_eigenvalue_le_re_inner`: every subspace of
  dimension `n - k` contains a unit vector `x` with `λₖ ≤ re ⟪T x, x⟫`.
* `LinearMap.IsSymmetric.exists_submodule_forall_unit_re_inner_le_eigenvalue`: some subspace of
  dimension `n - k` has `re ⟪T x, x⟫ ≤ λₖ` for all its unit vectors.
* `LinearMap.IsSymmetric.eigenvalues_eq_iInf_iSup_re_inner`: the min-max formula.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Theorem 4.2.6.
* R. Bhatia, *Matrix Analysis*, Springer (1997), Corollary III.1.2.
-/

public section

open Module (finrank)
open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} {T : E →ₗ[𝕜] E}

/-- **Rayleigh bound by the largest eigenvalue.** For every vector `x`,
`re ⟪T x, x⟫ ≤ λ₀ ‖x‖²`, where `λ₀` is the largest eigenvalue of `T`. -/
theorem re_inner_apply_self_le_eigenvalues_zero_mul_norm_sq (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) (h0 : 0 < n) (x : E) :
    RCLike.re ⟪T x, x⟫_𝕜 ≤ hT.eigenvalues hn ⟨0, h0⟩ * ‖x‖ ^ 2 := by
  -- In the eigenbasis `b` the Rayleigh form is `∑ᵢ λᵢ ‖b.repr x i‖²` and `λᵢ ≤ λ₀`.
  set b := hT.eigenvectorBasis hn
  calc RCLike.re ⟪T x, x⟫_𝕜 = ∑ i, hT.eigenvalues hn i * ‖b.repr x i‖ ^ 2 :=
        hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn x
    _ ≤ ∑ i, hT.eigenvalues hn ⟨0, h0⟩ * ‖b.repr x i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (hT.eigenvalues_antitone hn (Fin.le_iff_val_le_val.mpr (Nat.zero_le i))) (sq_nonneg _)
    _ = hT.eigenvalues hn ⟨0, h0⟩ * ‖x‖ ^ 2 := by
        rw [← Finset.mul_sum]
        simp only [b.repr_apply_apply, b.sum_sq_norm_inner_right]

/-- **Courant–Fischer, lower direction for the min-max form.** Every subspace `V` of dimension
`n - k` contains a unit vector `x` with `λₖ(T) ≤ re ⟪T x, x⟫`. -/
theorem exists_unit_vector_eigenvalue_le_re_inner (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
    (k : Fin n) (V : Submodule 𝕜 E) (hV : finrank 𝕜 V = n - k) :
    ∃ x ∈ V, ‖x‖ = 1 ∧ hT.eigenvalues hn k ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  obtain ⟨x, hxV, hx, hle⟩ := hT.neg.exists_unit_vector_re_inner_le_eigenvalue hn k.rev V
    (by rw [hV, Fin.val_rev]; omega)
  exact ⟨x, hxV, hx, by simpa [hT.eigenvalues_neg] using hle⟩

/-- **Courant–Fischer, upper direction for the min-max form.** Some subspace `V` of dimension
`n - k` satisfies `re ⟪T x, x⟫ ≤ λₖ(T)` for all its unit vectors `x`. -/
theorem exists_submodule_forall_unit_re_inner_le_eigenvalue (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) (k : Fin n) :
    ∃ V : Submodule 𝕜 E, finrank 𝕜 V = n - k ∧
      ∀ x ∈ V, ‖x‖ = 1 → RCLike.re ⟪T x, x⟫_𝕜 ≤ hT.eigenvalues hn k := by
  obtain ⟨V, hV, hle⟩ := hT.neg.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k.rev
  exact ⟨V, by rw [hV, Fin.val_rev]; omega,
    fun x hxV hx ↦ by simpa [hT.eigenvalues_neg] using hle x hxV hx⟩

/-- **Courant–Fischer min-max equality.** The `k`-th (decreasingly sorted) eigenvalue of a
symmetric operator on a space of dimension `n` is the infimum, over the subspaces `V` of
dimension `n - k`, of the supremum of `re ⟪T x, x⟫` over the unit vectors of `V`
(Horn–Johnson, Theorem 4.2.6). -/
theorem eigenvalues_eq_iInf_iSup_re_inner (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
    (k : Fin n) :
    hT.eigenvalues hn k =
      ⨅ V : {V : Submodule 𝕜 E // finrank 𝕜 V = n - k},
        ⨆ x : {x : E // x ∈ (V : Submodule 𝕜 E) ∧ ‖x‖ = 1},
          RCLike.re ⟪T (x : E), (x : E)⟫_𝕜 := by
  -- Every unit vector has `re ⟪T x, x⟫ ≤ λ₀`; this bounds every inner supremum.
  have hbdd (V : {V : Submodule 𝕜 E // finrank 𝕜 V = n - k}) :
      BddAbove (Set.range fun x : {x : E // x ∈ (V : Submodule 𝕜 E) ∧ ‖x‖ = 1} ↦
        RCLike.re ⟪T (x : E), (x : E)⟫_𝕜) := by
    refine ⟨hT.eigenvalues hn ⟨0, k.pos⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa [x.property.2] using hT.re_inner_apply_self_le_eigenvalues_zero_mul_norm_sq hn k.pos x
  -- Every inner supremum is at least `λₖ`.
  have hlower (V : {V : Submodule 𝕜 E // finrank 𝕜 V = n - k}) :
      hT.eigenvalues hn k ≤ ⨆ x : {x : E // x ∈ (V : Submodule 𝕜 E) ∧ ‖x‖ = 1},
        RCLike.re ⟪T (x : E), (x : E)⟫_𝕜 := by
    obtain ⟨x, hxV, hx1, hle⟩ :=
      hT.exists_unit_vector_eigenvalue_le_re_inner hn k V.val V.property
    exact hle.trans (le_ciSup (hbdd V) ⟨x, hxV, hx1⟩)
  -- The witness subspace attains `λₖ` from above.
  obtain ⟨V₀, hV₀, hV₀up⟩ := hT.exists_submodule_forall_unit_re_inner_le_eigenvalue hn k
  obtain ⟨x₀, hx₀V, hx₀1, -⟩ := hT.exists_unit_vector_eigenvalue_le_re_inner hn k V₀ hV₀
  have : Nonempty {V : Submodule 𝕜 E // finrank 𝕜 V = n - k} := ⟨⟨V₀, hV₀⟩⟩
  have : Nonempty {x : E // x ∈ V₀ ∧ ‖x‖ = 1} := ⟨⟨x₀, hx₀V, hx₀1⟩⟩
  refine le_antisymm (le_ciInf hlower) ((ciInf_le ⟨hT.eigenvalues hn k, ?_⟩ ⟨V₀, hV₀⟩).trans
    (ciSup_le fun x ↦ hV₀up _ x.property.1 x.property.2))
  rintro _ ⟨V, rfl⟩
  exact hlower V

end LinearMap.IsSymmetric
