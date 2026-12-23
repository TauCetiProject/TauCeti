/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Dual.HookNumber
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct

/-!
# Reading a vector from its pairings with a dual weight

Let `A` be an integer matrix pairing a vector space with coordinates indexed by `ι` with one
indexed by `ι'`, for instance the invariant pairing of dual weights
`TauCeti.DualWeylModule.exists_int_dualPairing`.

* If `A` has an integer left inverse up to a nonzero integer `h`, and the pairing of `ζ` with every
  integer vector is `h` times an element of a subring `S` of `ℂ`, then the coordinates of `ζ` lie
  in `S`.
* If pairing with each vector is the Hermitian product with a vector of the same norm, and the
  `σ`-conjugate of the pairing of `ζ` with every `u` is at most `K` times the norm of `σ ∘ u`, then
  `σ ∘ ζ` has norm at most `K`.

These read the values of an algebraic form from its pairings with delta forms of the dual weight.

## Main results

* `TauCeti.DualWeylModule.mem_of_forall_dotProduct_map_mulVec_eq_mul`: integrality from pairings.
* `TauCeti.DualWeylModule.norm_sq_ofCoords`: the squared norm of a coordinate vector is its Gram
  pairing.
* `TauCeti.DualWeylModule.norm_ofCoords_comp_le_of_dotProduct_map_mulVec`: size from pairings.

## Provenance

This follows `New.Data.mem_embValRing_of_dualPairing_eq_dualHook_mul` and
`New.Data.weylNormSq_le_of_dualPairing` of `src/New/Determinant/AuxiliaryForms/SpanningForms.lean`
in the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descending from grh-lean, Copyright 2026 Anthropic, PBC), stated here for any integer pairing.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace TauCeti.DualWeylModule

/-- **Integrality from pairings.** Let `C * A = h • 1` for integer matrices and `h ≠ 0`. If the
pairing of `ζ` with every integer vector `w` is `h` times an element of the subring `S`, then
every coordinate of `ζ` lies in `S`. -/
theorem mem_of_forall_dotProduct_map_mulVec_eq_mul {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] (S : Subring ℂ) {A : Matrix ι' ι ℤ} {C : Matrix ι ι' ℤ} {h : ℤ} (hh : h ≠ 0)
    (hCA : C * A = h • 1) {ζ : ι → ℂ}
    (hζ : ∀ w : ι' → ℤ, ∃ a ∈ S,
      (fun k ↦ (w k : ℂ)) ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ ζ = h * a) (i : ι) : ζ i ∈ S := by
  obtain ⟨a, ha, hpair⟩ := hζ (C i)
  have hrow : (fun k ↦ (C i k : ℂ)) ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ ζ = h * ζ i := by
    have h1 : (fun k ↦ (C i k : ℂ)) ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ ζ =
        (C.map (Int.castRingHom ℂ) *ᵥ (A.map (Int.castRingHom ℂ) *ᵥ ζ)) i := rfl
    rw [h1, mulVec_mulVec, ← Matrix.map_mul, hCA]
    simp [Matrix.smul_eq_diagonal_mul, mulVec_diagonal]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  rw [hrow] at hpair
  rw [mul_left_cancel₀ hh' hpair]
  exact ha

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ μ' : Φ → YoungDiagram}

omit [Fintype Φ] [DecidableEq Φ] in
/-- The squared norm of the point of `WeylCoord N μ` with coordinates `x` is the Gram pairing
`xᴴ G x`, as a complex number. -/
theorem norm_sq_ofCoords [Fintype Φ] [DecidableEq Φ] (x : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    ((‖WeylCoord.ofCoords (N := N) x‖ ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ x := by
  have h : ⟪WeylCoord.ofCoords (N := N) x, WeylCoord.ofCoords x⟫_ℂ =
      star x ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ x := by
    rw [WeylCoord.inner_eq, WeylCoord.toCoords_apply]
  rw [inner_self_eq_norm_sq_to_K] at h
  push_cast
  exact h

/-- **Size from pairings.** Let pairing by the integer matrix `A` with every vector `v` be the
Hermitian product, for the Gram matrix of `μ'`, with a vector `v'` of the same norm as `v`. If, for
an automorphism `σ` of `ℂ` and `K ≥ 0`, the `σ`-conjugate of the pairing of `ζ` with every `u` has
absolute value at most `K` times the norm of `σ ∘ u`, then `σ ∘ ζ` has norm at most `K`. -/
theorem norm_ofCoords_comp_le_of_dotProduct_map_mulVec
    {A : Matrix (∀ τ, BoundedSSYT (N τ) (μ' τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℤ}
    (hA : ∀ v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ, ∃ v' : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ,
      star v' ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ v' = star v ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ v ∧
      ∀ u, u ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ v = star v' ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ u)
    (σ : ℂ ≃+* ℂ) {ζ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hζ : ∀ u : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ,
      ‖σ (u ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ ζ)‖ ≤ K * ‖WeylCoord.ofCoords (N := N) (σ ∘ u)‖) :
    ‖WeylCoord.ofCoords (N := N) (σ ∘ ζ)‖ ≤ K := by
  obtain ⟨w, hw, hpair⟩ := hA (σ ∘ ζ)
  -- The squared norm of `w` is the pairing of `σ ∘ ζ` with `w`, the `σ`-conjugate of the pairing
  -- of `ζ` with `σ⁻¹ ∘ w`.
  have hnorm' : ‖WeylCoord.ofCoords (N := N) w‖ = ‖WeylCoord.ofCoords (N := N) (σ ∘ ζ)‖ := by
    have h2 : ‖WeylCoord.ofCoords (N := N) w‖ ^ 2 =
        ‖WeylCoord.ofCoords (N := N) (σ ∘ ζ)‖ ^ 2 := by
      have := (norm_sq_ofCoords w).trans (hw.trans (norm_sq_ofCoords (σ ∘ ζ)).symm)
      exact_mod_cast this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  have hσ : σ ((σ.symm ∘ w) ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ ζ) =
      w ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ (σ ∘ ζ) := by
    simp only [dotProduct, mulVec, map_sum, map_mul, Matrix.map_apply, eq_intCast, map_intCast,
      Function.comp_apply, RingEquiv.apply_symm_apply]
  have hle : ‖WeylCoord.ofCoords (N := N) w‖ ^ 2 ≤ K * ‖WeylCoord.ofCoords (N := N) w‖ := by
    have h3 := hζ (σ.symm ∘ w)
    rw [hσ, hpair w, ← norm_sq_ofCoords w, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)] at h3
    have hc : σ ∘ (σ.symm ∘ w) = w := funext fun _ ↦ σ.apply_symm_apply _
    rwa [hc] at h3
  rw [← hnorm']
  rcases (norm_nonneg (WeylCoord.ofCoords (N := N) w)).eq_or_lt with h0 | h0
  · rw [← h0]; exact hK
  · nlinarith

end TauCeti.DualWeylModule
