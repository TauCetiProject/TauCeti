/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Idempotents.MatSingleObj

/-!
# The objects of `Karoubi (Mat_ C₁)` for `End = k × k`

Let `k` be a field and `C₁ = SingleObj (k × k)` the one-object category with endomorphism ring
`k × k`. The objects of the abstract idempotent-complete category `Karoubi (Mat_ C₁)` are
classified by pairs `(m, n)` of natural numbers (`TauCeti.KaroubiMatProd.pair`): an object is an
idempotent matrix `e` over `k × k`, and `(m, n)` are the ranks of its two components. Biproducts
add the pairs, every pair occurs, and the indecomposable objects are those with pairs `(1, 0)` and
`(0, 1)`.

The proof goes through the class of `e` in the monoid of idempotent matrices
(`CategoryTheory.Idempotents.Karoubi.idempotentClass`), which splits along `k × k`
(`TauCeti.IdempotentMonoid.prodEquiv`) and is `ℕ` over a field
(`TauCeti.IdempotentMonoid.finrankAddEquiv`).
-/

public section

namespace TauCeti.KaroubiMatProd

open CategoryTheory Limits Idempotents Karoubi

universe u

variable (k : Type u) [Field k]

/-- The monoid of classes of idempotent matrices over `k × k` is `ℕ × ℕ`, by the ranks of the two
components. -/
noncomputable def rankPairEquiv : IdempotentMonoid (k × k) ≃+ ℕ × ℕ :=
  (IdempotentMonoid.prodEquiv k k).trans
    ((IdempotentMonoid.finrankAddEquiv k).prodCongr (IdempotentMonoid.finrankAddEquiv k))

variable {k}

/-- The pair `(m, n)` of an object of `Karoubi (Mat_ C₁)`: the ranks of the two components of its
idempotent. -/
noncomputable def pair (P : Karoubi (Mat_ (SingleObj (k × k)))) : ℕ × ℕ :=
  rankPairEquiv k (idempotentClass P)

variable {P Q : Karoubi (Mat_ (SingleObj (k × k)))}

/-- **Objects are classified by their pairs.** -/
theorem nonempty_iso_iff_pair_eq : Nonempty (P ≅ Q) ↔ pair P = pair Q := by
  rw [pair, pair, (rankPairEquiv k).injective.eq_iff, idempotentClass_eq_iff]

/-- **Biproducts add the pairs.** -/
theorem pair_biprod : pair (P ⊞ Q) = pair P + pair Q := by
  rw [pair, pair, pair, idempotentClass_biprod, map_add]

variable (k) in
/-- **Every pair occurs.** -/
theorem pair_surjective :
    Function.Surjective (pair : Karoubi (Mat_ (SingleObj (k × k))) → ℕ × ℕ) :=
  (rankPairEquiv k).surjective.comp idempotentClass_surjective

/-- The zero objects are those with pair `(0, 0)`. -/
theorem isZero_iff_pair_eq_zero : IsZero P ↔ pair P = 0 := by
  rw [pair, AddEquiv.map_eq_zero_iff, idempotentClass_eq_zero_iff]

/-- If the pair of an indecomposable object is a sum with a nonzero first summand, then the second
summand is zero. -/
private theorem eq_zero_of_pair_eq_add (hP : Indecomposable P) {a b : ℕ × ℕ}
    (hab : pair P = a + b) (ha : a ≠ 0) : b = 0 := by
  obtain ⟨U, rfl⟩ := pair_surjective k a
  obtain ⟨V, rfl⟩ := pair_surjective k b
  obtain ⟨e⟩ := nonempty_iso_iff_pair_eq.2 (hab.trans pair_biprod.symm)
  rcases hP.2 U V e with hU | hV
  · exact absurd (isZero_iff_pair_eq_zero.1 hU) ha
  · exact isZero_iff_pair_eq_zero.1 hV

/-- **The indecomposable objects are those with pairs `(1, 0)` and `(0, 1)`.** -/
theorem indecomposable_iff : Indecomposable P ↔ pair P = (1, 0) ∨ pair P = (0, 1) := by
  constructor
  · intro hP
    have h0 : pair P ≠ 0 := fun h ↦ hP.1 (isZero_iff_pair_eq_zero.2 h)
    rcases hmn : pair P with ⟨m, n⟩
    rw [hmn] at h0
    rcases m with _ | m
    · have hn : n ≠ 0 := fun hn ↦ h0 (by rw [hn]; rfl)
      have := eq_zero_of_pair_eq_add hP (a := (0, 1)) (b := (0, n - 1))
        (by rw [hmn]; ext <;> simp; omega) (by simp)
      simp only [Prod.mk_eq_zero, true_and] at this
      exact .inr (by rw [show n = 1 by omega])
    · have := eq_zero_of_pair_eq_add hP (a := (1, 0)) (b := (m, n))
        (by rw [hmn]; ext <;> simp; omega) (by simp)
      simp only [Prod.mk_eq_zero] at this
      exact .inl (by rw [this.1, this.2])
  · intro h
    have h0 : pair P ≠ 0 := by rcases h with h | h <;> simp [h]
    refine ⟨fun hz ↦ h0 (isZero_iff_pair_eq_zero.1 hz), fun Y Z e ↦ ?_⟩
    have hYZ : pair Y + pair Z = pair P :=
      pair_biprod.symm.trans (nonempty_iso_iff_pair_eq.1 ⟨e.symm⟩)
    simp only [isZero_iff_pair_eq_zero]
    generalize pair Y = y at hYZ ⊢
    generalize pair Z = z at hYZ ⊢
    rcases h with h | h <;> rw [h] at hYZ <;>
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
        at hYZ ⊢ <;>
      omega

end TauCeti.KaroubiMatProd
