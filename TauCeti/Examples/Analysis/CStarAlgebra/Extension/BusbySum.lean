/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Extension.Busby.Sum
public import TauCeti.Analysis.CStarAlgebra.Multiplier.CompactOperator.Basic
import TauCeti.Analysis.CStarAlgebra.Multiplier.CompactOperator.CuntzFamily

/-!
# Sums of Busby invariants along incomplete pairs of isometries

Let `K` be the C⋆-algebra of compact operators on an infinite-dimensional Hilbert space `H`, for
instance `ℓ²(ℕ)`. The multiplier algebra of `K` contains two isometries `s 0` and `s 1` with
orthogonal ranges for which `1 - s 0 * (s 0)⋆ - s 1 * (s 1)⋆` is the range projection of a third
isometry, hence is not in `K`. On `ℓ²(ℕ)` one can take the isometries `e_n ↦ e_{3n}` and
`e_n ↦ e_{3n+1}`. The sum along `s` of two copies of the unital star homomorphism from `ℂ` to the
corona algebra of `K` is then not even weakly equivalent to their sum along a complete pair. So
sums of Busby invariants need complete pairs; orthogonality of the ranges does not suffice.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Section 15.6.
-/

public section

open scoped MultiplierAlgebra

namespace TauCeti.BusbySumExample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **An incomplete pair.** There are two isometries with orthogonal ranges in the multiplier
algebra of `K(H)` along which the sum of two Busby invariants is never weakly equivalent to a sum of
two unital Busby invariants along a complete pair. In particular, for two unital invariants, such as
the scalar homomorphisms `ℂ → 𝓜(K(H)) ⧸ K(H)`, the sum depends on completeness of the pair. -/
theorem exists_not_busbyWeaklyEquivalent_busbySum (hH : ¬ FiniteDimensional ℂ H) (A : Type*)
    [CStarAlgebra A] :
    ∃ (s : Fin 2 → 𝓜(ℂ, compactOperatorIdeal ℂ H)) (hs : IsOrthogonalIsometryFamily s),
      ∀ (t : Fin 2 → 𝓜(ℂ, compactOperatorIdeal ℂ H)) (ht : IsCuntzFamily t)
        (τ σ : Fin 2 → A →⋆ₙₐ[ℂ] CoronaAlgebra (compactOperatorIdeal ℂ H)),
        (∀ i, σ i 1 = 1) →
        ¬ BusbyWeaklyEquivalent (hs.busbySum τ) (ht.busbySum σ) := by
  obtain ⟨r, hr⟩ := NonUnitalStarAlgHom.isMultiplierNondegenerate_coeHom.exists_isCuntzFamily
    (B := compactOperatorIdeal ℂ H) (Fin 3) (.inr hH)
  have hs : IsOrthogonalIsometryFamily (r ∘ Fin.castSucc) :=
    hr.comp_injective (Fin.castSucc_injective 2)
  refine ⟨_, hs, fun t ht τ σ hσ ↦
    hs.not_busbyWeaklyEquivalent_busbySum (fun h ↦ ?_) (ht.busbySum_one hσ)⟩
  -- The defect is the range projection of the isometry `r 2`, which would put `1` into the ideal.
  have h2 : 1 - ∑ i, (r ∘ Fin.castSucc) i * star ((r ∘ Fin.castSucc) i) = r 2 * star (r 2) := by
    rw [← hr.sum_mul_star, Fin.sum_univ_castSucc]
    simp
  refine hH (compactOperatorIdeal.one_mem_coeTwoSidedIdeal_iff.1 ?_)
  have h3 := TwoSidedIdeal.mul_mem_right _ _ (r 2) (TwoSidedIdeal.mul_mem_left _ (star (r 2)) _ h)
  rwa [h2, ← mul_assoc, hr.star_mul_self, one_mul, hr.star_mul_self] at h3

end TauCeti.BusbySumExample
