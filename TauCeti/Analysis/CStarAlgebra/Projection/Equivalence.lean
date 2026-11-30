/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CStarMatrix.Block
public import TauCeti.Algebra.Star.PartialIsometry
import TauCeti.Algebra.Algebra.Unitization
import TauCeti.Algebra.Star.Projection.Basic

/-!
# Rectangular Murray–von Neumann equivalence

Matrix projections are Murray–von Neumann equivalent when they are the initial and final
projections of a rectangular matrix. The index types may differ, so this relation identifies
a projection with its zero padding, without identifying different matrix sizes by casts.

`CStarMatrix.murrayVonNeumannEquiv_iff_matrix` identifies `CStarMatrix.MurrayVonNeumannEquiv` with
`Matrix.IsMurrayVonNeumannEquivalent` on the underlying matrices. Using that bridge, we deduce
reflexivity, symmetry, transitivity, compatibility with block sums, corner embeddings, matrix units,
zero padding, reindexing, orthogonal sums, and preservation by nonunital star homomorphisms, as well
as descent of unitary conjugacy in the forced unitization to Murray–von Neumann equivalence and the
resulting projection setoid. No unit, separability, or cancellation is assumed.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, §4.6 (Definition 4.6.1) and §5.1.
-/

public section

open scoped Matrix

namespace CStarMatrix

variable {A B m n k l : Type*} [Fintype m] [Fintype n] [Fintype k] [Fintype l]

section Algebraic

variable [NonUnitalSemiring A] [StarRing A]
  {p : CStarMatrix m m A} {q : CStarMatrix n n A} {r : CStarMatrix k k A}

/-- Two matrix projections are Murray–von Neumann equivalent when a rectangular matrix has
them as its initial and final projections. The projection conditions are part of the relation. -/
def MurrayVonNeumannEquiv (p : CStarMatrix m m A) (q : CStarMatrix n n A) : Prop :=
  IsStarProjection p ∧ IsStarProjection q ∧
    ∃ v : CStarMatrix n m A, v.conjTranspose * v = p ∧ v * v.conjTranspose = q

/-- Rectangular Murray–von Neumann equivalence on `CStarMatrix` agrees with
`Matrix.IsMurrayVonNeumannEquivalent` on the underlying `Matrix` values. -/
theorem murrayVonNeumannEquiv_iff_matrix :
    MurrayVonNeumannEquiv p q ↔
      Matrix.IsMurrayVonNeumannEquivalent (ofMatrix.symm p) (ofMatrix.symm q) := by
  rw [MurrayVonNeumannEquiv, Matrix.isMurrayVonNeumannEquivalent_iff,
    isStarProjection_ofMatrix_symm_iff, isStarProjection_ofMatrix_symm_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hvp, hvq⟩
    exact ⟨ofMatrix.symm v, by rw [← ofMatrix_symm_conjTranspose, ← ofMatrix_symm_mul, hvp],
      by rw [← ofMatrix_symm_conjTranspose, ← ofMatrix_symm_mul, hvq]⟩
  · rintro ⟨v, hvp, hvq⟩
    refine ⟨ofMatrix v, ofMatrix.symm.injective ?_, ofMatrix.symm.injective ?_⟩
    · simpa only [ofMatrix_symm_mul, ofMatrix_symm_conjTranspose, Equiv.symm_apply_apply] using hvp
    · simpa only [ofMatrix_symm_mul, ofMatrix_symm_conjTranspose, Equiv.symm_apply_apply] using hvq

/-- Diagonal matrix units supported by the same projection `a` at positions `i` and `j` are
Murray–von Neumann equivalent. -/
theorem _root_.IsStarProjection.murrayVonNeumannEquiv_single [DecidableEq m] [DecidableEq n]
    {a : A} (ha : IsStarProjection a) (i : m) (j : n) :
    MurrayVonNeumannEquiv (CStarMatrix.single i i a) (CStarMatrix.single j j a) := by
  rw [murrayVonNeumannEquiv_iff_matrix, ofMatrix_symm_single, ofMatrix_symm_single]
  exact ha.isMurrayVonNeumannEquivalent_single i j

/-- Padding a projection by a zero block in the lower-right corner preserves Murray–von Neumann
equivalence. -/
theorem _root_.IsStarProjection.murrayVonNeumannEquiv_fromBlocks_zero (hp : IsStarProjection p) :
    MurrayVonNeumannEquiv p (CStarMatrix.fromBlocks p 0 0 (0 : CStarMatrix k k A)) := by
  rw [murrayVonNeumannEquiv_iff_matrix, ofMatrix_symm_fromBlocks, ofMatrix_symm_zero]
  exact (isStarProjection_ofMatrix_symm_iff.mpr hp).isMurrayVonNeumannEquivalent_fromBlocks_zero

/-- Padding a projection by a zero block in the upper-left corner preserves Murray–von Neumann
equivalence. -/
theorem _root_.IsStarProjection.murrayVonNeumannEquiv_zero_fromBlocks (hp : IsStarProjection p) :
    MurrayVonNeumannEquiv p (CStarMatrix.fromBlocks (0 : CStarMatrix k k A) 0 0 p) := by
  rw [murrayVonNeumannEquiv_iff_matrix, ofMatrix_symm_fromBlocks, ofMatrix_symm_zero]
  exact (isStarProjection_ofMatrix_symm_iff.mpr hp).isMurrayVonNeumannEquivalent_zero_fromBlocks

/-- Block-diagonal embeddings into opposing corners are equivalent exactly when the projections
are equivalent: `p ⊕ 0 ∼ 0 ⊕ q ↔ p ∼ q`. -/
theorem _root_.IsStarProjection.murrayVonNeumannEquiv_fromBlocks_iff (hp : IsStarProjection p)
    (hq : IsStarProjection q) :
    MurrayVonNeumannEquiv (CStarMatrix.fromBlocks p 0 0 (0 : CStarMatrix n n A))
        (CStarMatrix.fromBlocks (0 : CStarMatrix m m A) 0 0 q) ↔
      MurrayVonNeumannEquiv p q := by
  rw [murrayVonNeumannEquiv_iff_matrix, murrayVonNeumannEquiv_iff_matrix, ofMatrix_symm_fromBlocks,
    ofMatrix_symm_fromBlocks, ofMatrix_symm_zero, ofMatrix_symm_zero]
  exact (isStarProjection_ofMatrix_symm_iff.mpr hp).isMurrayVonNeumannEquivalent_fromBlocks_iff
    (isStarProjection_ofMatrix_symm_iff.mpr hq)

/-- A projection is Murray–von Neumann equivalent to each of its reindexings. -/
theorem _root_.IsStarProjection.murrayVonNeumannEquiv_reindexₐ {R m' : Type*} [Semiring R]
    [Module R A] [Fintype m'] (hp : IsStarProjection p) (e : m ≃ m') :
    MurrayVonNeumannEquiv p (CStarMatrix.reindexₐ R A e p) := by
  rw [murrayVonNeumannEquiv_iff_matrix, ofMatrix_symm_reindexₐ]
  exact (isStarProjection_ofMatrix_symm_iff.mpr hp).isMurrayVonNeumannEquivalent_reindex e

namespace MurrayVonNeumannEquiv

/-- The initial matrix of a Murray–von Neumann equivalence is a projection. -/
theorem isStarProjection_left (h : MurrayVonNeumannEquiv p q) : IsStarProjection p :=
  h.1

/-- The final matrix of a Murray–von Neumann equivalence is a projection. -/
theorem isStarProjection_right (h : MurrayVonNeumannEquiv p q) : IsStarProjection q :=
  h.2.1

/-- Extract a rectangular implementing matrix. -/
theorem exists_matrix (h : MurrayVonNeumannEquiv p q) :
    ∃ v : CStarMatrix n m A, v.conjTranspose * v = p ∧ v * v.conjTranspose = q :=
  h.2.2

/-- Every matrix projection is Murray–von Neumann equivalent to itself. -/
protected theorem refl (hp : IsStarProjection p) : MurrayVonNeumannEquiv p p :=
  murrayVonNeumannEquiv_iff_matrix.mpr
    (Matrix.IsMurrayVonNeumannEquivalent.refl (isStarProjection_ofMatrix_symm_iff.mpr hp))

/-- Rectangular Murray–von Neumann equivalence is symmetric. -/
protected theorem symm (h : MurrayVonNeumannEquiv p q) : MurrayVonNeumannEquiv q p :=
  murrayVonNeumannEquiv_iff_matrix.mpr (murrayVonNeumannEquiv_iff_matrix.mp h).symm

/-- Zero projections of any two finite sizes are equivalent. -/
protected theorem zero : MurrayVonNeumannEquiv (0 : CStarMatrix m m A)
    (0 : CStarMatrix n n A) :=
  ⟨.zero _, .zero _, 0, by simp, by simp⟩

/-- Block-diagonal sums of equivalent projections are equivalent. -/
theorem fromBlocks {p' : CStarMatrix k k A} {q' : CStarMatrix l l A}
    (h : MurrayVonNeumannEquiv p q) (h' : MurrayVonNeumannEquiv p' q') :
    MurrayVonNeumannEquiv (CStarMatrix.fromBlocks p 0 0 p')
      (CStarMatrix.fromBlocks q 0 0 q') := by
  rw [murrayVonNeumannEquiv_iff_matrix, ofMatrix_symm_fromBlocks, ofMatrix_symm_fromBlocks,
    ofMatrix_symm_zero]
  exact (murrayVonNeumannEquiv_iff_matrix.mp h).fromBlocks (murrayVonNeumannEquiv_iff_matrix.mp h')

/-- Upper-left corner embeddings of equivalent projections are equivalent. -/
theorem inl {R : Type*} [Monoid R] [DistribMulAction R A] (h : MurrayVonNeumannEquiv p q) :
    MurrayVonNeumannEquiv (CStarMatrix.inl (n := k) (R := R) p)
      (CStarMatrix.inl (n := l) (R := R) q) := by
  simpa only [inl_apply] using h.fromBlocks .zero

/-- Lower-right corner embeddings of equivalent projections are equivalent. -/
theorem inr {R : Type*} [Monoid R] [DistribMulAction R A] (h : MurrayVonNeumannEquiv p q) :
    MurrayVonNeumannEquiv (CStarMatrix.inr (m := k) (R := R) p)
      (CStarMatrix.inr (m := l) (R := R) q) := by
  simpa only [inr_apply] using MurrayVonNeumannEquiv.zero.fromBlocks h

/-- Reindexing equivalent projections along size equivalences preserves Murray–von Neumann
equivalence. -/
theorem reindexₐ {R m' n' : Type*} [Semiring R] [Module R A] [Fintype m'] [Fintype n']
    (h : MurrayVonNeumannEquiv p q) (eₘ : m ≃ m') (eₙ : n ≃ n') :
    MurrayVonNeumannEquiv (CStarMatrix.reindexₐ R A eₘ p) (CStarMatrix.reindexₐ R A eₙ q) := by
  rw [murrayVonNeumannEquiv_iff_matrix, ofMatrix_symm_reindexₐ, ofMatrix_symm_reindexₐ]
  exact (murrayVonNeumannEquiv_iff_matrix.mp h).reindex eₘ eₙ

/-- A nonunital star ring homomorphism preserves rectangular equivalence entrywise. -/
theorem map [NonUnitalSemiring B] [StarRing B] {F : Type*} [FunLike F A B]
    [NonUnitalRingHomClass F A B] [StarHomClass F A B]
    (h : MurrayVonNeumannEquiv p q) (f : F) :
    MurrayVonNeumannEquiv (p.map f) (q.map f) := by
  have hp : ofMatrix.symm (p.map f) = Matrix.map (ofMatrix.symm p) f := by
    ext i j; simp [map_apply]
  have hq : ofMatrix.symm (q.map f) = Matrix.map (ofMatrix.symm q) f := by
    ext i j; simp [map_apply]
  rw [murrayVonNeumannEquiv_iff_matrix, hp, hq]
  exact (murrayVonNeumannEquiv_iff_matrix.mp h).map f

/-- A nonunital `⋆`-algebra homomorphism preserves Murray–von Neumann equivalence entrywise. -/
theorem mapₙₐ {R : Type*} [Semiring R] [NonUnitalSemiring B] [StarRing B] [Module R A]
    [Module R B] (h : MurrayVonNeumannEquiv p q) (f : A →⋆ₙₐ[R] B) :
    MurrayVonNeumannEquiv (CStarMatrix.mapₙₐ f p) (CStarMatrix.mapₙₐ f q) := by
  simpa only [mapₙₐ_eq_map] using h.map f

/-- Padding a projection by a zero block does not change its rectangular equivalence class. -/
theorem pad_zero (hp : IsStarProjection p) :
    MurrayVonNeumannEquiv p (CStarMatrix.fromBlocks p 0 0 (0 : CStarMatrix k k A)) :=
  hp.murrayVonNeumannEquiv_fromBlocks_zero

/-- A Murray–von Neumann equivalence is implemented by a matrix supported on its initial
projection. -/
theorem exists_matrix_mul_eq_self (h : MurrayVonNeumannEquiv p q) :
    ∃ v : CStarMatrix n m A,
      v.conjTranspose * v = p ∧ v * v.conjTranspose = q ∧ v * p = v := by
  obtain ⟨hp, hq, v, hv, hv'⟩ := h
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have hpc : p.conjTranspose = p := by rw [← star_eq_conjTranspose, hp.isSelfAdjoint.star_eq]
  refine ⟨v * p, ?_, ?_, by rw [mul_assoc_rectangular, hpp]⟩
  · calc
      _ = p * (v.conjTranspose * v) * p := by
        simp only [conjTranspose_mul, hpc, mul_assoc_rectangular]
      _ = p := by rw [hv, hpp, hpp]
  · calc
      _ = v * (p * p) * v.conjTranspose := by
        simp only [conjTranspose_mul, hpc, mul_assoc_rectangular]
      _ = (v * v.conjTranspose) * (v * v.conjTranspose) := by
        rw [hpp, ← hv]
        simp only [mul_assoc_rectangular]
      _ = q := by rw [hv', hq.isIdempotentElem.eq]

/-- Rectangular Murray–von Neumann equivalence is transitive. -/
protected theorem trans (h : MurrayVonNeumannEquiv p q) (h' : MurrayVonNeumannEquiv q r) :
    MurrayVonNeumannEquiv p r :=
  murrayVonNeumannEquiv_iff_matrix.mpr
    ((murrayVonNeumannEquiv_iff_matrix.mp h).trans (murrayVonNeumannEquiv_iff_matrix.mp h'))

/-- Reindexing the initial projection of a Murray–von Neumann equivalence preserves equivalence. -/
theorem reindexₐ_left {R m' : Type*} [Semiring R] [Module R A] [Fintype m']
    (h : MurrayVonNeumannEquiv p q) (eₘ : m ≃ m') :
    MurrayVonNeumannEquiv (CStarMatrix.reindexₐ R A eₘ p) q :=
  MurrayVonNeumannEquiv.trans
    (MurrayVonNeumannEquiv.symm (h.isStarProjection_left.murrayVonNeumannEquiv_reindexₐ eₘ)) h

/-- Reindexing the target projection of a Murray–von Neumann equivalence preserves equivalence. -/
theorem reindexₐ_right {R n' : Type*} [Semiring R] [Module R A] [Fintype n']
    (h : MurrayVonNeumannEquiv p q) (eₙ : n ≃ n') :
    MurrayVonNeumannEquiv p (CStarMatrix.reindexₐ R A eₙ q) :=
  MurrayVonNeumannEquiv.trans h (h.isStarProjection_right.murrayVonNeumannEquiv_reindexₐ eₙ)

/-- Orthogonal sums of Murray–von Neumann equivalent projections are equivalent. -/
theorem add_of_mul_eq_zero {p₁ p₂ : CStarMatrix m m A} {q₁ q₂ : CStarMatrix n n A}
    (h₁ : MurrayVonNeumannEquiv p₁ q₁) (h₂ : MurrayVonNeumannEquiv p₂ q₂)
    (hp : p₁ * p₂ = 0) (hq : q₁ * q₂ = 0) :
    MurrayVonNeumannEquiv (p₁ + p₂) (q₁ + q₂) := by
  rw [murrayVonNeumannEquiv_iff_matrix, ofMatrix_symm_add, ofMatrix_symm_add]
  exact (murrayVonNeumannEquiv_iff_matrix.mp h₁).add (murrayVonNeumannEquiv_iff_matrix.mp h₂)
    (by simpa only [ofMatrix_symm_zero] using ofMatrix_symm_mul_eq hp)
    (by simpa only [ofMatrix_symm_zero] using ofMatrix_symm_mul_eq hq)

end MurrayVonNeumannEquiv

/-- The witness criterion for Murray–von Neumann equivalence of given projections. -/
theorem murrayVonNeumannEquiv_iff (hp : IsStarProjection p) (hq : IsStarProjection q) :
    MurrayVonNeumannEquiv p q ↔
      ∃ v : CStarMatrix n m A, v.conjTranspose * v = p ∧ v * v.conjTranspose = q :=
  ⟨MurrayVonNeumannEquiv.exists_matrix, fun h => ⟨hp, hq, h⟩⟩

/-- Reflexivity characterizes the matrices on which the relation is defined. -/
@[simp]
theorem murrayVonNeumannEquiv_self_iff : MurrayVonNeumannEquiv p p ↔ IsStarProjection p :=
  ⟨MurrayVonNeumannEquiv.isStarProjection_left, MurrayVonNeumannEquiv.refl⟩

/-- For equal matrix sizes, two matrices are Murray–von Neumann equivalent if and only if they
are the initial and final projections of some partial isometry. -/
theorem murrayVonNeumannEquiv_iff_exists_partialIsometry {q : CStarMatrix m m A} :
    MurrayVonNeumannEquiv p q ↔
      ∃ v : CStarMatrix m m A, TauCeti.IsPartialIsometry v ∧ star v * v = p ∧
        v * star v = q := by
  constructor
  · intro h
    obtain ⟨v, hv, hv', hvp⟩ := h.exists_matrix_mul_eq_self
    simp only [← star_eq_conjTranspose] at hv hv'
    refine ⟨v, ?_, hv, hv'⟩
    rw [TauCeti.isPartialIsometry_iff, mul_assoc, hv]
    exact hvp
  · rintro ⟨v, hv, rfl, rfl⟩
    exact ⟨hv.isStarProjection_star_mul_self, hv.isStarProjection_mul_star_self, v,
      by rw [star_eq_conjTranspose], by rw [star_eq_conjTranspose]⟩

/-- Only the zero projection is equivalent to a zero projection, in any matrix size. -/
@[simp]
theorem murrayVonNeumannEquiv_zero_iff :
    MurrayVonNeumannEquiv p (0 : CStarMatrix n n A) ↔ p = 0 := by
  rw [murrayVonNeumannEquiv_iff_matrix, ofMatrix_symm_zero,
    Matrix.isMurrayVonNeumannEquivalent_zero_right_iff, ← ofMatrix_symm_zero,
    ofMatrix.symm.injective.eq_iff]

/-- Only zero is equivalent to the zero projection on the initial side. -/
@[simp]
theorem zero_murrayVonNeumannEquiv_iff :
    MurrayVonNeumannEquiv (0 : CStarMatrix n n A) p ↔ p = 0 :=
  ⟨fun h => murrayVonNeumannEquiv_zero_iff.mp h.symm,
    fun h => h ▸ MurrayVonNeumannEquiv.zero⟩

end Algebraic

/-- Unitary conjugacy implies Murray–von Neumann equivalence. -/
theorem murrayVonNeumannEquiv_unitary_conj [Semiring B] [StarRing B] [DecidableEq m]
    {p : CStarMatrix m m B} (hp : IsStarProjection p) (u : unitary (CStarMatrix m m B)) :
    MurrayVonNeumannEquiv p ((u : CStarMatrix m m B) * p * star (u : CStarMatrix m m B)) := by
  rw [murrayVonNeumannEquiv_iff_matrix, ofMatrix_symm_mul, ofMatrix_symm_mul, ofMatrix_symm_star,
    ← Matrix.star_eq_conjTranspose]
  exact (isStarProjection_ofMatrix_symm_iff.mpr hp).isMurrayVonNeumannEquivalent_mul_mul_star
    (ofMatrix_symm_mem_unitary_iff.mpr u.property)

/-- If two matrix projections `p, q : CStarMatrix n n A` over a possibly non-unital `⋆`-algebra `A`
become unitarily conjugate inside the unitization `Unitization R (CStarMatrix n n A)`, then `p` and
`q` are Murray–von Neumann equivalent inside `CStarMatrix n n A`. -/
theorem murrayVonNeumannEquiv_of_unitization_unitary_conj {R : Type*}
    [CommSemiring R] [StarRing R] [NonUnitalSemiring A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    {p q : CStarMatrix n n A} (hp : IsStarProjection p)
    {u : Unitization R (CStarMatrix n n A)}
    (hu : u ∈ unitary (Unitization R (CStarMatrix n n A)))
    (hconj : u * (p : Unitization R (CStarMatrix n n A)) * star u =
      (q : Unitization R (CStarMatrix n n A))) :
    MurrayVonNeumannEquiv p q := by
  have hq_eq : u.conjStar p = q :=
    Unitization.inr_injective (R := R) ((Unitization.inr_conjStar u p).trans hconj)
  have hq : IsStarProjection q := hq_eq ▸ hp.conjStar (Unitary.star_mul_self_of_mem hu)
  obtain ⟨v, hv₁, hv₂⟩ := hp.exists_star_mul_self_eq_of_mem_unitary_unitization hu hconj
  exact (murrayVonNeumannEquiv_iff hp hq).mpr
    ⟨v, by rwa [← star_eq_conjTranspose], by rwa [← star_eq_conjTranspose]⟩

/-- Setoid of Murray–von Neumann equivalence on star projections of fixed size `n`. -/
def murrayVonNeumannSetoid (n A : Type*) [Fintype n]
    [NonUnitalSemiring A] [StarRing A] :
    Setoid {p : CStarMatrix n n A // IsStarProjection p} where
  r p q := MurrayVonNeumannEquiv p.val q.val
  iseqv := ⟨fun p ↦ .refl p.property, .symm, .trans⟩

/-- The relation of `murrayVonNeumannSetoid n A` is Murray–von Neumann equivalence on the underlying
projections. -/
@[simp] theorem murrayVonNeumannSetoid_r (n A : Type*) [Fintype n]
    [NonUnitalSemiring A] [StarRing A]
    (p q : {p : CStarMatrix n n A // IsStarProjection p}) :
    (murrayVonNeumannSetoid n A).r p q ↔ MurrayVonNeumannEquiv p.val q.val :=
  (Iff.rfl)

end CStarMatrix
