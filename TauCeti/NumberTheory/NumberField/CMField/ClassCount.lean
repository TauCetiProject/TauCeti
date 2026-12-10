/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.GramData
import TauCeti.NumberTheory.NumberField.RingOfIntegers.BoundedConjugates

/-!
# Counting classes by pairs of adelic Gram matrices

For a family of adelic unitary frames distinguished by their Gram data, a bound on the
conjugates of the basis and inverse-approximation matrices gives an explicit class count.
Counting both matrices together makes finiteness part of the conclusion, rather than a
prerequisite to using the bound.

## Main results

* `TauCeti.finite_and_natCard_le_of_adelic_gram_data`: a family of classes separated by their
  adelic Gram data, with bounded conjugates, is finite, with an explicit bound on its size.

## Provenance

* This is the counting step of `New.Space.card_stdClasses_le` in
  `New/UpperBound/Size/ClassCount.lean` of [lsernau/grh-lean][short-proof],
  revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC).
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #49068](https://github.com/TauCetiProject/TauCeti/pull/49068).

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead1/grh/src
-/

public section

open NumberField IsDedekindDomain.FiniteAdeleRing Matrix
open scoped NumberField NumberField.AdeleRing

namespace TauCeti

/-- Suppose the classes in `C` are distinguished by `(Yᴴ * Y, Yᴴ * Y * X)`, where the
columns of `Y` are integral in the finite adelic unitary frame `g` and `X` approximates a
right inverse of `g * Y` modulo integral finite adeles. If every embedding bounds the
entries of `Y` by `c = 6N(fn)²` and those of `X` by `(2f)²N`, then `C` is finite and has
at most `(1 + 2c³)^(4fn²)` elements. Here `f` is the number of infinite places and `n` the
matrix size. -/
theorem finite_and_natCard_le_of_adelic_gram_data {E ι C : Type*} [Field E] [NumberField E]
    [IsCMField E] [Fintype ι] [DecidableEq ι] {N : ℕ}
    (g B : C → Matrix ι ι 𝔸ᶠ[E]) (Y X : C → Matrix ι ι E)
    (hg : ∀ a, (g a)ᴴ * g a = 1)
    (hB : ∀ a, (g a * (Y a).map (algebraMap E 𝔸ᶠ[E])) * B a = 1)
    (hY : ∀ a i j, (g a * (Y a).map (algebraMap E 𝔸ᶠ[E])) i j ∈ integralAdeles (𝓞 E) E)
    (hX : ∀ a i j, (B a - (X a).map (algebraMap E 𝔸ᶠ[E])) i j ∈ integralAdeles (𝓞 E) E)
    (hYbound : ∀ a (φ : E →+* ℂ) i j,
      ‖φ (Y a i j)‖ ≤ 6 * N * ((Fintype.card (InfinitePlace E) : ℝ) * Fintype.card ι) ^ 2)
    (hXbound : ∀ a (φ : E →+* ℂ) i j,
      ‖φ (X a i j)‖ ≤ (2 * (Fintype.card (InfinitePlace E) : ℝ)) ^ 2 * N)
    (hsep : Function.Injective fun a ↦ ((Y a)ᴴ * Y a, (Y a)ᴴ * Y a * X a)) :
    let c : ℝ := 6 * N * ((Fintype.card (InfinitePlace E) : ℝ) * Fintype.card ι) ^ 2
    Finite C ∧ (Nat.card C : ℝ) ≤
      (1 + 2 * c ^ 3) ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2) := by
  intro c
  -- Put both Gram matrices into one vector over the ring of integers.
  let I := (ι × ι) ⊕ (ι × ι)
  have hint (a : C) (i j : ι) :=
    isIntegral_conjTranspose_mul_self_apply_and_conjTranspose_mul_self_mul_apply_of_adelic
      (g a) (hg a) (hB a) (hY a) i j (hX a · j)
  let v (a : C) : I → 𝓞 E := Sum.elim
    (fun p ↦ ⟨((Y a)ᴴ * Y a) p.1 p.2, (hint a p.1 p.2).1⟩)
    (fun p ↦ ⟨((Y a)ᴴ * Y a * X a) p.1 p.2, (hint a p.1 p.2).2⟩)
  have hleft (a : C) (i j : ι) : (v a (.inl (i, j)) : E) = ((Y a)ᴴ * Y a) i j := rfl
  have hright (a : C) (i j : ι) : (v a (.inr (i, j)) : E) = ((Y a)ᴴ * Y a * X a) i j := rfl
  have hinj : Function.Injective v := by
    intro a b hab
    exact hsep (Prod.ext
      (funext₂ fun i j ↦ congrArg (fun f ↦ (f (Sum.inl (i, j)) : E)) hab)
      (funext₂ fun i j ↦ congrArg (fun f ↦ (f (Sum.inr (i, j)) : E)) hab))
  have hnorm (a : C) (i j : ι) (w : InfinitePlace E) :=
    max_norm_conjTranspose_mul_self_apply_norm_conjTranspose_mul_self_mul_apply_le
      (Y a) (X a) w.embedding i j (hYbound a w.embedding) (hXbound a w.embedding · j)
  have hbound : ∀ u ∈ Set.range v, ∀ (i : I) (w : InfinitePlace E), w (u i) ≤ c ^ 3 := by
    rintro _ ⟨a, rfl⟩ (⟨i, j⟩ | ⟨i, j⟩) w
    · rw [← w.norm_embedding_eq, hleft]
      exact (max_le_iff.mp (hnorm a i j w)).1
    · rw [← w.norm_embedding_eq, hright]
      exact (max_le_iff.mp (hnorm a i j w)).2
  refine ⟨(Set.finite_range_iff hinj).mp (RingOfIntegers.finite_of_forall_infinitePlace_le hbound),
    ?_⟩
  rw [← Set.ncard_range_of_injective hinj]
  have hexp : 2 * Nat.card I * Fintype.card (InfinitePlace E) =
      4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2 := by
    simp only [I, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod]
    ring
  rw [← hexp]
  exact RingOfIntegers.ncard_le_one_add_two_mul_pow hbound

end TauCeti
