/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.CStarAlgebra.Representation.VectorFunctional

/-!
# Norm domination of representations from a total set of vectors

Let `T` be a representation of a star ring `R` on a Hilbert space `H`, and let `Ψ` be a star
homomorphism from `R` to a normed star ring with the C⋆-identity. If the vectors `ζ` for which the
orbit map `z ↦ T z ζ` is bounded for the seminorm `z ↦ ‖Ψ z‖`, with a constant depending on `ζ`,
span a dense subspace of `H`, then `‖T z‖ ≤ ‖Ψ z‖` for every `z`
(`NonUnitalStarAlgHom.norm_apply_le_of_forall_exists_norm_apply_apply_le`). The codomain of `Ψ`
need not be complete.

For `u 0 = z` and `u (k + 1) = star (u k) * u k`, the Cauchy–Schwarz inequality gives
`‖T z ζ‖ ^ (2 ^ k) * ‖ζ‖ ≤ ‖T (u k) ζ‖ * ‖ζ‖ ^ (2 ^ k)`, while `‖Ψ (u k)‖ = ‖Ψ z‖ ^ (2 ^ k)`. So the
constant of `ζ` disappears as `k` tends to infinity.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*,
  II.9.5.1–II.9.5.2, for the comparison of C⋆-norms on tensor products, where the criterion is used.
-/

public section

open scoped InnerProductSpace

namespace NonUnitalStarAlgHom

variable {R D H : Type*} [NonUnitalSemiring R] [Module ℂ R] [Star R]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The iterated squares `u 0 = z`, `u (k + 1) = star (u k) * u k`. -/
private def iterSquare (z : R) (k : ℕ) : R := (fun u ↦ star u * u)^[k] z

omit [Module ℂ R] in
private theorem iterSquare_zero (z : R) : iterSquare z 0 = z := rfl

omit [Module ℂ R] in
private theorem iterSquare_succ (z : R) (k : ℕ) :
    iterSquare z (k + 1) = star (iterSquare z k) * iterSquare z k :=
  Function.iterate_succ_apply' _ k z

private theorem norm_apply_iterSquare (Ψ : R →⋆ₙₐ[ℂ] D) (z : R) (k : ℕ) :
    ‖Ψ (iterSquare z k)‖ = ‖Ψ z‖ ^ 2 ^ k := by
  induction k with
  | zero => simp [iterSquare_zero]
  | succ k ih =>
    rw [iterSquare_succ, map_mul, map_star, CStarRing.norm_star_mul_self, ih, pow_succ, pow_mul, sq]

private theorem norm_apply_pow_mul_le (T : R →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (z : R) (ζ : H) (k : ℕ) :
    ‖T z ζ‖ ^ 2 ^ k * ‖ζ‖ ≤ ‖T (iterSquare z k) ζ‖ * ‖ζ‖ ^ 2 ^ k := by
  induction k with
  | zero => simp [iterSquare_zero]
  | succ k ih =>
    have h : ‖T (iterSquare z k) ζ‖ ^ 2 ≤ ‖T (iterSquare z (k + 1)) ζ‖ * ‖ζ‖ := by
      rw [iterSquare_succ, ← Complex.ofReal_re (_ ^ 2), ← inner_apply_star_mul_self_apply,
        mul_comm]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    rcases (norm_nonneg ζ).eq_or_lt with hζ | hζ
    · simp [← hζ]
    · refine le_of_mul_le_mul_right ?_ hζ
      calc ‖T z ζ‖ ^ 2 ^ (k + 1) * ‖ζ‖ * ‖ζ‖ = (‖T z ζ‖ ^ 2 ^ k * ‖ζ‖) ^ 2 := by ring
        _ ≤ (‖T (iterSquare z k) ζ‖ * ‖ζ‖ ^ 2 ^ k) ^ 2 := by gcongr
        _ = ‖T (iterSquare z k) ζ‖ ^ 2 * ‖ζ‖ ^ 2 ^ (k + 1) := by ring
        _ ≤ ‖T (iterSquare z (k + 1)) ζ‖ * ‖ζ‖ * ‖ζ‖ ^ 2 ^ (k + 1) := by gcongr
        _ = _ := by ring

/-- If the orbit map of `ζ` is bounded for the seminorm `z ↦ ‖Ψ z‖`, then it is bounded by `‖ζ‖`. -/
private theorem norm_apply_apply_le (T : R →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (Ψ : R →⋆ₙₐ[ℂ] D) {ζ : H} {C : ℝ}
    (hC : ∀ z, ‖T z ζ‖ ≤ C * ‖Ψ z‖) (z : R) : ‖T z ζ‖ ≤ ‖Ψ z‖ * ‖ζ‖ := by
  rcases (norm_nonneg ζ).eq_or_lt with hζ | hζ
  · simp [norm_eq_zero.mp hζ.symm]
  rcases (norm_nonneg (Ψ z)).eq_or_lt with hz | hz
  · simpa [← hz] using hC z
  refine TauCeti.le_of_forall_pow_two_pow_le (m := C / ‖ζ‖) (by positivity) fun k ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hζ, mul_pow, ← mul_assoc, ← norm_apply_iterSquare]
  exact (norm_apply_pow_mul_le T z ζ k).trans (by gcongr; exact hC _)

/-- **Norm domination from a total set.** Let `T` be a representation of a star ring on a Hilbert
space `H` and `Ψ` a star homomorphism to a normed star ring with the C⋆-identity. If `s` spans a
dense subspace of `H` and for each `ζ ∈ s` there is a constant `C` with `‖T z ζ‖ ≤ C * ‖Ψ z‖` for
all `z`, then `‖T z‖ ≤ ‖Ψ z‖` for all `z`. -/
theorem norm_apply_le_of_forall_exists_norm_apply_apply_le (T : R →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (Ψ : R →⋆ₙₐ[ℂ] D) {s : Set H} (hs : Dense (Submodule.span ℂ s : Set H))
    (h : ∀ ζ ∈ s, ∃ C : ℝ, ∀ z, ‖T z ζ‖ ≤ C * ‖Ψ z‖) (z : R) : ‖T z‖ ≤ ‖Ψ z‖ := by
  have hspan (ζ : H) (hζ : ζ ∈ Submodule.span ℂ s) : ∃ C : ℝ, ∀ z, ‖T z ζ‖ ≤ C * ‖Ψ z‖ := by
    induction hζ using Submodule.span_induction with
    | mem ζ hζ => exact h ζ hζ
    | zero => exact ⟨0, by simp⟩
    | add ζ ξ _ _ hζ hξ =>
      obtain ⟨C, hC⟩ := hζ
      obtain ⟨C', hC'⟩ := hξ
      refine ⟨C + C', fun z ↦ ?_⟩
      rw [map_add, add_mul]
      exact norm_add_le_of_le (hC z) (hC' z)
    | smul c ζ _ hζ =>
      obtain ⟨C, hC⟩ := hζ
      refine ⟨‖c‖ * C, fun z ↦ ?_⟩
      rw [map_smul, norm_smul, mul_assoc]
      gcongr
      exact hC z
  refine (T z).opNorm_le_bound (norm_nonneg _) fun ζ ↦ ?_
  induction ζ using hs.induction with
  | mem ζ hζ =>
    obtain ⟨C, hC⟩ := hspan ζ hζ
    exact norm_apply_apply_le T Ψ hC z
  | isClosed => exact isClosed_le (by fun_prop) (by fun_prop)

end NonUnitalStarAlgHom
