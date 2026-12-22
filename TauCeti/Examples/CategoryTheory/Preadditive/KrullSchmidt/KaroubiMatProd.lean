/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Idempotents.MatSingleObj

/-!
# The objects of `Karoubi (Mat_ C₁)` for `End = k × k`

Let `k` be a division ring and `C₁ = SingleObj (k × k)` the one-object category with endomorphism
ring `k × k`. The objects of the abstract idempotent-complete category `Karoubi (Mat_ C₁)` are
classified by pairs `(m, n)` of natural numbers
(`CategoryTheory.Idempotents.Karoubi.rankPair`): an object is an
idempotent matrix `e` over `k × k`, and `(m, n)` are the ranks of its two components. Biproducts
add the pairs, every pair occurs, and the indecomposable objects are those with pairs `(1, 0)` and
`(0, 1)`.

The proof goes through the class of `e` in the monoid of idempotent matrices
(`CategoryTheory.Idempotents.Karoubi.idempotentClass`), which splits along `k × k`
(`TauCeti.IdempotentMonoid.prodEquiv`) and is `ℕ` over a division ring
(`TauCeti.IdempotentMonoid.finrankAddEquiv`).
-/

public section

namespace TauCeti.KaroubiMatProd

universe u

/-- The monoid of classes of idempotent matrices over `k × k` is `ℕ × ℕ`, by the ranks of the two
components. -/
noncomputable def rankPairEquiv (k : Type u) [DivisionRing k] : IdempotentMonoid (k × k) ≃+ ℕ × ℕ :=
  (IdempotentMonoid.prodEquiv k k).trans
    ((IdempotentMonoid.finrankAddEquiv k).prodCongr (IdempotentMonoid.finrankAddEquiv k))

/-- `rankPairEquiv` sends the class of `e` to the classes of its two components, read in `ℕ`. -/
@[simp]
theorem rankPairEquiv_mk {k : Type u} [DivisionRing k] {ι : Type*} [Fintype ι]
    {e : Matrix ι ι (k × k)} (he : IsIdempotentElem e) :
    rankPairEquiv k (IdempotentMonoid.mk e he) =
      (IdempotentMonoid.finrankAddEquiv k (IdempotentMonoid.mk (e.map Prod.fst)
          (he.matrix_map (NonUnitalRingHom.fst k k))),
        IdempotentMonoid.finrankAddEquiv k (IdempotentMonoid.mk (e.map Prod.snd)
          (he.matrix_map (NonUnitalRingHom.snd k k)))) := by
  rw [rankPairEquiv, AddEquiv.trans_apply, IdempotentMonoid.prodEquiv_mk]
  rfl

end TauCeti.KaroubiMatProd

namespace CategoryTheory.Idempotents.Karoubi

open Limits TauCeti TauCeti.KaroubiMatProd

universe u

variable {k : Type u} [DivisionRing k]

/-- The pair `(m, n)` of an object of `Karoubi (Mat_ C₁)`: the ranks of the two components of its
idempotent. -/
noncomputable def rankPair (P : Karoubi (Mat_ (SingleObj (k × k)))) : ℕ × ℕ :=
  rankPairEquiv k (idempotentClass P)

theorem rankPair_def (P : Karoubi (Mat_ (SingleObj (k × k)))) :
    rankPair P = rankPairEquiv k (idempotentClass P) :=
  (rfl)

/-- The pair of `P`, through the ranks of the two components of its idempotent. -/
theorem rankPair_eq (P : Karoubi (Mat_ (SingleObj (k × k)))) :
    rankPair P =
      (IdempotentMonoid.finrankAddEquiv k (IdempotentMonoid.mk ((matrix P).map _root_.Prod.fst)
          ((isIdempotentElem_matrix P).matrix_map (NonUnitalRingHom.fst k k))),
        IdempotentMonoid.finrankAddEquiv k (IdempotentMonoid.mk ((matrix P).map _root_.Prod.snd)
          ((isIdempotentElem_matrix P).matrix_map (NonUnitalRingHom.snd k k)))) := by
  rw [rankPair_def, idempotentClass_def, rankPairEquiv_mk]

variable {P Q : Karoubi (Mat_ (SingleObj (k × k)))}

/-- **Objects are classified by their pairs.** -/
theorem nonempty_iso_iff_rankPair_eq : Nonempty (P ≅ Q) ↔ rankPair P = rankPair Q := by
  rw [rankPair_def, rankPair_def, (rankPairEquiv k).injective.eq_iff, idempotentClass_eq_iff]

/-- **Biproducts add the pairs.** -/
@[simp]
theorem rankPair_biprod : rankPair (P ⊞ Q) = rankPair P + rankPair Q := by
  rw [rankPair_def, rankPair_def, rankPair_def, idempotentClass_biprod, map_add]

variable (k) in
/-- **Every pair occurs.** -/
theorem rankPair_surjective :
    Function.Surjective (rankPair : Karoubi (Mat_ (SingleObj (k × k))) → ℕ × ℕ) :=
  (rankPairEquiv k).surjective.comp idempotentClass_surjective

/-- The zero objects are those with pair `(0, 0)`. -/
theorem isZero_iff_rankPair_eq_zero : IsZero P ↔ rankPair P = 0 := by
  rw [rankPair_def, AddEquiv.map_eq_zero_iff, idempotentClass_eq_zero_iff]

/-- If the pair of an indecomposable object is a sum with a nonzero first summand, then the
second summand is zero. -/
private theorem eq_zero_of_rankPair_eq_add (hP : Indecomposable P) {a b : ℕ × ℕ}
    (hab : rankPair P = a + b) (ha : a ≠ 0) : b = 0 := by
  obtain ⟨U, rfl⟩ := rankPair_surjective k a
  obtain ⟨V, rfl⟩ := rankPair_surjective k b
  obtain ⟨e⟩ := nonempty_iso_iff_rankPair_eq.2 (hab.trans rankPair_biprod.symm)
  rcases hP.2 U V e with hU | hV
  · exact absurd (isZero_iff_rankPair_eq_zero.1 hU) ha
  · exact isZero_iff_rankPair_eq_zero.1 hV

/-- **The indecomposable objects are those with pairs `(1, 0)` and `(0, 1)`.** -/
theorem indecomposable_iff_rankPair_eq :
    Indecomposable P ↔ rankPair P = (1, 0) ∨ rankPair P = (0, 1) := by
  constructor
  · intro hP
    have h0 : rankPair P ≠ 0 := fun h ↦ hP.1 (isZero_iff_rankPair_eq_zero.2 h)
    rcases hmn : rankPair P with ⟨m, n⟩
    rw [hmn] at h0
    rcases m with _ | m
    · have hn : n ≠ 0 := fun hn ↦ h0 (by rw [hn]; rfl)
      have := eq_zero_of_rankPair_eq_add hP (a := (0, 1)) (b := (0, n - 1))
        (by rw [hmn]; ext <;> simp; omega) (by simp)
      simp only [Prod.mk_eq_zero, true_and] at this
      exact .inr (by rw [show n = 1 by omega])
    · have := eq_zero_of_rankPair_eq_add hP (a := (1, 0)) (b := (m, n))
        (by rw [hmn]; ext <;> simp; omega) (by simp)
      simp only [Prod.mk_eq_zero] at this
      exact .inl (by rw [this.1, this.2])
  · intro h
    have h0 : rankPair P ≠ 0 := by rcases h with h | h <;> simp [h]
    refine ⟨fun hz ↦ h0 (isZero_iff_rankPair_eq_zero.1 hz), fun Y Z e ↦ ?_⟩
    have hYZ : rankPair Y + rankPair Z = rankPair P :=
      rankPair_biprod.symm.trans (nonempty_iso_iff_rankPair_eq.1 ⟨e.symm⟩)
    simp only [isZero_iff_rankPair_eq_zero]
    generalize rankPair Y = y at hYZ ⊢
    generalize rankPair Z = z at hYZ ⊢
    rcases h with h | h <;> rw [h] at hYZ <;>
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
        at hYZ ⊢ <;>
      omega

end CategoryTheory.Idempotents.Karoubi
