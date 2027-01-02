/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SurfaceGroup.Prym.Regular

/-!
# Dimension and character of the compact Prym deck representation

Let `φ : S⁺(g, 2) →* G` be a surjective homomorphism from the orientable surface group of genus
`g` with two boundary components to a finite group `G`, killing the handle generators. The compact
Prym cohomology `compactPrymCohomology φ R` has the `R`-basis `compactPrymCohomologyBasis` indexed
by `Σ _ : Fin g ⊕ Fin g, G`, and the deck representation acts on it by permuting the basis through
left multiplication on the sheet index. This file records the resulting dimension and character:
the space has dimension `2 g · #G`, and the character of the deck representation is `2 g · #G` at
the identity and `0` elsewhere, that is, the compact Prym deck representation is `2 g` copies of
the regular representation of `G`.

## Main results

* `TauCeti.SurfaceGroup.Orientable.finrank_compactPrymCohomology`: the compact Prym cohomology
  has `R`-dimension `2 g · #G`.
* `TauCeti.SurfaceGroup.Orientable.trace_compactPrymDeckRepresentation`: the character of the deck
  representation at `h ∈ G` is `2 g · #G` if `h = 1` and `0` otherwise.
-/

public section

namespace TauCeti.SurfaceGroup.Orientable

variable {g : ℕ} {G : Type*} [Group G] {φ : Orientable g 2 →* G}

/-- **Dimension of compact Prym cohomology.** For a finite deck group `G`, a field `R`, and a
surjection `φ : S⁺(g, 2) →* G` killing the handle generators, the compact Prym cohomology has
`R`-dimension `2 g · #G`. -/
private theorem finrank_compactPrymCohomology_of_fintype [Fintype G] (R : Type*) [Field R]
    (hφ : Function.Surjective φ) (ha : ∀ i, φ (a g 2 i) = 1)
    (hb : ∀ i, φ (b g 2 i) = 1) :
    Module.finrank R (compactPrymCohomology φ R) = 2 * g * Fintype.card G := by
  rw [Module.finrank_eq_card_basis (compactPrymCohomologyBasis φ R hφ ha hb)]
  simp [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin, two_mul]

/-- **Dimension of compact Prym cohomology.** For a finite deck group `G`, a field `R`, and a
surjection `φ : S⁺(g, 2) →* G` killing the handle generators, the compact Prym cohomology has
`R`-dimension `2 g · #G`. -/
theorem finrank_compactPrymCohomology [Finite G] (R : Type*) [Field R]
    (hφ : Function.Surjective φ) (ha : ∀ i, φ (a g 2 i) = 1)
    (hb : ∀ i, φ (b g 2 i) = 1) :
    Module.finrank R (compactPrymCohomology φ R) = 2 * g * Nat.card G := by
  rw [@Nat.card_eq_fintype_card G (Fintype.ofFinite G)]
  exact @finrank_compactPrymCohomology_of_fintype g G _ φ (Fintype.ofFinite G) R _ hφ ha hb

/-- **Character of the compact Prym deck representation.** For a finite deck group `G`, a
commutative ring `R`, and a surjection `φ : S⁺(g, 2) →* G` killing the handle generators, the
trace of the deck action of `h ∈ G` on `compactPrymCohomology φ R` is `2 g · #G` if `h = 1` and
`0` otherwise: the compact Prym deck representation is `2 g` copies of the regular
representation. -/
private theorem trace_compactPrymDeckRepresentation_of_fintype [Fintype G] [DecidableEq G]
    (R : Type*)
    [CommRing R] (hφ : Function.Surjective φ) (ha : ∀ i, φ (a g 2 i) = 1)
    (hb : ∀ i, φ (b g 2 i) = 1) (h : G) :
    LinearMap.trace R (compactPrymCohomology φ R)
        (compactPrymDeckRepresentation φ R hφ h) =
      if h = 1 then ((2 * g * Fintype.card G : ℕ) : R) else 0 := by
  let b := compactPrymCohomologyBasis φ R hφ ha hb
  rw [LinearMap.trace_eq_matrix_trace R b]
  by_cases hh : h = 1
  · subst hh
    have hmat : LinearMap.toMatrix b b (compactPrymDeckRepresentation φ R hφ 1) = 1 := by
      ext i j
      rcases i with ⟨j', k'⟩
      rcases j with ⟨j, k⟩
      rw [LinearMap.toMatrix_apply, Matrix.one_apply,
        compactPrymDeckRepresentation_compactPrymCohomologyBasis]
      simp [b, Finsupp.single_apply, and_comm]
    rw [hmat, Matrix.trace_one]
    simp [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin, two_mul]
  · rw [Matrix.trace]
    have hif : (if h = 1 then ((2 * g * Fintype.card G : ℕ) : R) else 0) = 0 := by
      simp [hh]
    rw [hif]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases i with ⟨j, k⟩
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    rw [compactPrymDeckRepresentation_compactPrymCohomologyBasis]
    have hk : h * k ≠ k := fun hk' =>
      hh (mul_right_cancel (a := h) (b := k) (c := 1) (by rw [one_mul]; exact hk'))
    simp [b, hk]

/-- **Character of the compact Prym deck representation.** For a finite deck group `G`, a
commutative ring `R`, and a surjection `φ : S⁺(g, 2) →* G` killing the handle generators, the
trace of the deck action of `h ∈ G` on `compactPrymCohomology φ R` is `2 g · #G` if `h = 1` and
`0` otherwise: the compact Prym deck representation is `2 g` copies of the regular
representation. -/
theorem trace_compactPrymDeckRepresentation [Finite G] [DecidableEq G] (R : Type*) [CommRing R]
    (hφ : Function.Surjective φ) (ha : ∀ i, φ (a g 2 i) = 1)
    (hb : ∀ i, φ (b g 2 i) = 1) (h : G) :
    LinearMap.trace R (compactPrymCohomology φ R)
        (compactPrymDeckRepresentation φ R hφ h) =
      if h = 1 then ((2 * g * Nat.card G : ℕ) : R) else 0 := by
  rw [@Nat.card_eq_fintype_card G (Fintype.ofFinite G)]
  exact @trace_compactPrymDeckRepresentation_of_fintype g G _ φ (Fintype.ofFinite G)
    (inferInstance : DecidableEq G) R _ hφ ha hb h

end TauCeti.SurfaceGroup.Orientable
