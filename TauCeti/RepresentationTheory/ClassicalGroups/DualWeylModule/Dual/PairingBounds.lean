/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Dual.HookNumber
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct
import TauCeti.Analysis.Matrix.DualBounds
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product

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
  -- Row `i` of `C` applied to `A *ᵥ ζ` is `h • ζ i`; `(M *ᵥ v) i` is the pairing of row `i` of `M`
  -- with `v`, by definition.
  have hrow : (fun k ↦ (C i k : ℂ)) ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ ζ = h * ζ i :=
    congrFun (mulVec_mulVec_eq_smul_of_mul_eq_smul
      (map_mul_eq_smul_one (Int.castRingHom ℂ) hCA) ζ) i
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
  classical
  obtain ⟨w, hw, hpair⟩ := hA (σ ∘ ζ)
  have hH : (prodGramMatrix ℂ N μ').IsSymm := isSymm_prodGramMatrix μ'
  -- Pairing `σ ∘ ζ` with `v` is the `σ`-conjugate of pairing `ζ` with `σ⁻¹ ∘ v`.
  have hσ (v : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ) :
      σ ((σ.symm ∘ v) ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ ζ) =
        v ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ (σ ∘ ζ) := by
    have hc : σ.toRingHom ∘ (σ.symm ∘ v) = v := funext fun _ ↦ σ.apply_symm_apply _
    rw [← RingEquiv.coe_toRingHom, RingHom.map_dotProduct_mulVec, map_map_intCastRingHom, hc]
  have hre (v : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ) :
      ‖WeylCoord.ofCoords (N := N) v‖ ^ 2 = RCLike.re (v ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ star v) := by
    rw [hH.dotProduct_mulVec_comm, RCLike.re_to_complex, ← norm_sq_ofCoords, Complex.ofReal_re]
  -- The tests of the dual quadratic bound are the pairings with `w`.
  have h := re_dotProduct_conjTranspose_mul_mul_mulVec_le_of_forall_norm_dotProduct_le
    (prodGramMatrix ℂ N μ') 1 (star w) (K := K) fun v ↦ by
      have hc : σ ∘ (σ.symm ∘ v) = v := funext fun _ ↦ σ.apply_symm_apply _
      rw [Matrix.mul_one, hH.dotProduct_mulVec_comm, ← hpair v, ← hσ v, ← hre,
        Real.sqrt_sq (norm_nonneg _)]
      have h3 := hζ (σ.symm ∘ v)
      rwa [hc] at h3
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, star_star, ← hre] at h
  -- `w` and `σ ∘ ζ` have the same norm.
  have hnorm : ‖WeylCoord.ofCoords (N := N) w‖ = ‖WeylCoord.ofCoords (N := N) (σ ∘ ζ)‖ := by
    have h2 : ‖WeylCoord.ofCoords (N := N) w‖ ^ 2 =
        ‖WeylCoord.ofCoords (N := N) (σ ∘ ζ)‖ ^ 2 := by
      have := (norm_sq_ofCoords w).trans (hw.trans (norm_sq_ofCoords (σ ∘ ζ)).symm)
      exact_mod_cast this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  rw [hnorm] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 h

end TauCeti.DualWeylModule
