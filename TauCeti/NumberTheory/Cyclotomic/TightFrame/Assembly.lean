/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned
public import TauCeti.NumberTheory.Cyclotomic.TightFrame.Orbit
public import TauCeti.NumberTheory.Cyclotomic.TightFrame.PairReplacement
import TauCeti.Logic.Equiv.Set

/-!
# The cyclotomic tight frame of corrected length

Let `ζ` be a root of unity of order dividing `n` generating a power basis of a finite separable
extension `E` of `K`, `dᵢ` the basis of `E` dual to the powers `ζⁱ` under the trace, and `a ∈ K`.
The inverse powers `ζ⁻ᵏ` (`k < n`) together with the Galois orbits `ζᵏ g(a dᵢ)` form a tight
frame for the complex embeddings of `E`, of length `n (1 + ∑ᵢ ∑_ρ |ρ(a dᵢ)|²)`
(`PowerBasis.conjTranspose_mul_self_embeddingsMatrix_inv_pow_sumElim_galois_orbit_pow`).
Replacing each pair `(ζ⁻ⁱ, a dᵢ)`, `i < [E : K]`, by its sum adds `a + conj a` to the length
(`PowerBasis.conjTranspose_embeddingsMatrix_inv_pow_mul_traceDual_add`).

This file assembles the two steps:
`PowerBasis.exists_conjTranspose_mul_self_embeddingsMatrix_eq_add` gives a family whose embeddings
matrix `A` satisfies `Aᴴ A = (n (1 + ∑ᵢ ∑_ρ |ρ(a dᵢ)|²) + a + conj a) • 1` and which contains
`ζ · a d_{[E:K]-1}`. Every member lies in each additive subgroup of `E` that contains the
inverse powers `ζ⁻ᵏ` and the orbit members `ζᵏ g(a dᵢ)`, which is how a consumer places the frame
in a lattice. This is the Gram identity underlying the frame of length prime to `q₁`: in the
setting `n = q₁`, `K = ℚ(√−d)`, `a = conj(β_K)^j`, once `1 + ∑ᵢ ∑_ρ |ρ(a dᵢ)|²` is an integer
`t`, the length `q₁ t + β_K^j + conj(β_K)^j` is prime to `q₁` by
`TauCeti.OneSidedBound.Parameters.exists_isCoprime_trace_dual_frame_length`.

## Main statements

* `PowerBasis.exists_conjTranspose_mul_self_embeddingsMatrix_eq_add`: the pair-replaced orbit
  frame, its length, its member `ζ · a d_{[E:K]-1}`, and the subgroups containing it.

## Provenance

The assembly is `New.Parameters.exists_isTightFrame_factor_eq_add` in lsernau/grh-lean (`72fead1`,
`grh/src/New/Derivatives/Vacuum/ShortVectors.lean`; Apache 2.0, Copyright 2026 Anthropic, PBC),
where the frame is indexed by the complement of the replaced pairs in the same way.
-/

public section

open Matrix
open scoped ComplexConjugate

namespace PowerBasis

universe u v

variable {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E] [Algebra K ℂ]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

open Classical in
/-- **The cyclotomic tight frame of corrected length.** For a root of unity `ζ` with `ζⁿ = 1`,
`1 < n`, generating a power basis of `E/K`, and `a ∈ K`, replacing the pairs `(ζ⁻ⁱ, a dᵢ)` of
the orbit frame by their sums gives a family whose embeddings matrix `A` satisfies
`Aᴴ A = (n (1 + ∑ᵢ ∑_ρ |ρ(a dᵢ)|²) + a + conj a) • 1`. The family contains
`ζ · a d_{[E:K]-1}`, which belongs to no replaced pair, and every member lies in each additive
subgroup containing the inverse powers `ζ⁻ᵏ` and the orbit members `ζᵏ g(a dᵢ)`. -/
theorem exists_conjTranspose_mul_self_embeddingsMatrix_eq_add (pb : PowerBasis K E) {n : ℕ}
    (hn : 1 < n) (hζ : pb.gen ^ n = 1) (a : K) :
    ∃ (I : Type v) (_ : Fintype I) (w : I → E),
      (Algebra.embeddingsMatrix K ℂ w)ᴴ * Algebra.embeddingsMatrix K ℂ w =
        ((n : ℂ) * (1 + ∑ i, ∑ ρ : E →ₐ[K] ℂ,
            (‖ρ (algebraMap K E a * pb.basis.traceDual i)‖ ^ 2 : ℝ)) +
          (algebraMap K ℂ a + conj (algebraMap K ℂ a))) • 1 ∧
      (∃ i, w i = pb.gen *
        (algebraMap K E a * pb.basis.traceDual ⟨pb.dim - 1, Nat.sub_one_lt pb.dim_pos.ne'⟩)) ∧
      ∀ M : AddSubgroup E, (∀ k : ℕ, pb.gen⁻¹ ^ k ∈ M) →
        (∀ (k : ℕ) (g : E ≃ₐ[K] E) (i : Fin pb.dim),
          pb.gen ^ k * g (algebraMap K E a * pb.basis.traceDual i) ∈ M) →
        ∀ x, w x ∈ M := by
  -- The minimal polynomial divides `X ^ n - 1`.
  have hdim : pb.dim ≤ n :=
    (pb.dim_le_natDegree_of_root (Polynomial.X_pow_sub_C_ne_zero (by omega) 1)
      (by simp [hζ])).trans_eq (Polynomial.natDegree_X_pow_sub_C _)
  set d : Fin pb.dim → E := fun i ↦ algebraMap K E a * pb.basis.traceDual i
  let J := Fin n ⊕ Fin pb.dim × ((E ≃ₐ[K] E) × Fin n)
  let F : J → E := Sum.elim (fun k : Fin n ↦ pb.gen⁻¹ ^ (k : ℕ))
    (fun k ↦ pb.gen ^ (k.2.2 : ℕ) * k.2.1 (d k.1))
  -- The pairs `(ζ⁻ⁱ, a dᵢ)`, and the complement `C` of their indices.
  let p : Fin pb.dim ⊕ Fin pb.dim ↪ J :=
    (Fin.castLEEmb hdim).sumMap (Function.Embedding.sectL _ ((1 : E ≃ₐ[K] E), ⟨0, by omega⟩))
  let e := Equiv.ofInjectiveSumCompl p p.injective
  have hFe : F ∘ e =
      Sum.elim (Sum.elim (fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ)) d)
        (fun k : ↥(Set.range p)ᶜ ↦ F k) := by
    funext x
    rcases x with (i | i) | k
    · simp only [Function.comp_apply, e, Equiv.ofInjectiveSumCompl_apply_inl]
      simp [F, p, Function.Embedding.sumMap]
    · simp only [Function.comp_apply, e, Equiv.ofInjectiveSumCompl_apply_inl]
      simp [F, p, Function.Embedding.sumMap]
    · simp [e]
  -- The orbit frame, reindexed along `e`.
  have hframe := (Algebra.conjTranspose_mul_self_embeddingsMatrix_comp_equiv F e).trans
    (pb.conjTranspose_mul_self_embeddingsMatrix_inv_pow_sumElim_galois_orbit_pow hζ d)
  rw [hFe] at hframe
  simp only [Algebra.embeddingsMatrix_sumElim] at hframe
  refine ⟨Fin pb.dim ⊕ ↥(Set.range p)ᶜ, inferInstance,
    Sum.elim ((fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ)) + d)
      (fun k : ↥(Set.range p)ᶜ ↦ F k), ?_, ?_, ?_⟩
  · rw [Algebra.embeddingsMatrix_sumElim, Algebra.embeddingsMatrix_add]
    exact conjTranspose_mul_self_fromRows_add _ _ _ hframe
      (pb.conjTranspose_embeddingsMatrix_inv_pow_mul_traceDual_add (by omega) hζ a)
  · -- The member `ζ · a d_{[E:K]-1}` of the orbit belongs to no pair.
    let k₀ : J := .inr (⟨pb.dim - 1, Nat.sub_one_lt pb.dim_pos.ne'⟩, 1, ⟨1, hn⟩)
    have hk₀ : k₀ ∉ Set.range p := by
      rintro ⟨i | i, h⟩
      · exact Sum.inl_ne_inr h
      · have h01 := congrArg (Sum.elim (fun _ ↦ 0) (fun y ↦ (y.2.2 : ℕ))) h
        simp [p, k₀, Function.Embedding.sumMap] at h01
    exact ⟨.inr ⟨k₀, hk₀⟩, by simp [F, k₀, d]⟩
  · -- The pair sums, the inverse powers and the orbit members lie in `M`.
    intro M hinv horb x
    rcases x with i | ⟨k | ⟨i, g, k⟩, _⟩
    · exact add_mem (hinv i) (by simpa using horb 0 1 i)
    · exact hinv k
    · exact horb k g i

end PowerBasis
