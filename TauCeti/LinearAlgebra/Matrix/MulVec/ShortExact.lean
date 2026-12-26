/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.MulVec.Bijective
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Short exact sequences in finite free coordinates

For a complex with matrices `A` and `B`, choose supplementary columns `C` on which `B`
acts bijectively. The complex is short exact if and only if the columns of `A` and
`C` together form a basis. In particular, changing coefficients preserves short
exactness even when the coefficient map is not flat.
-/

public section

open Function

namespace Matrix

variable {R S m n p : Type*} [Fintype m] [Fintype n]

/-- The sequence of column vectors under `A` followed by `B` is short exact. -/
structure ShortExact [NonUnitalNonAssocSemiring R]
    (A : Matrix n m R) (B : Matrix p n R) : Prop where
  /-- The first arrow is injective. -/
  injective : Injective A.mulVec
  /-- The image of the first arrow equals the kernel of the second. -/
  exact : Exact A.mulVec B.mulVec
  /-- The second arrow is surjective. -/
  surjective : Surjective B.mulVec

/-- The composite in a short exact sequence vanishes. -/
theorem ShortExact.mul_eq_zero [Semiring R] {A : Matrix n m R} {B : Matrix p n R}
    (h : A.ShortExact B) : B * A = 0 := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, h.exact.apply_apply_eq_zero, zero_mulVec]

section
variable [Fintype p]

section
variable [Semiring R] {A : Matrix n m R} {B : Matrix p n R} {C : Matrix n p R}

/-- When `B` kills the first block of columns, only the second block contributes. -/
theorem mulVec_fromCols_mulVec_of_mul_eq_zero (h : B * A = 0) (v : m ⊕ p → R) :
    B *ᵥ (fromCols A C *ᵥ v) = (B * C) *ᵥ (v ∘ Sum.inr) := by
  rw [fromCols_mulVec, mulVec_add, mulVec_mulVec, h, zero_mulVec, zero_add, mulVec_mulVec]

/-- A basis adapted to the two arrows gives a short exact sequence over a semiring. -/
theorem ShortExact.of_bijective_fromCols_mulVec (h : B * A = 0)
    (hC : Bijective (B * C).mulVec) (hb : Bijective (fromCols A C).mulVec) :
    A.ShortExact B := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩, fun z ↦ ?_⟩
  · have eq : Sum.elim x (0 : p → R) = Sum.elim y 0 :=
      hb.1 (by rw [fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, hxy])
    exact funext fun i ↦ congrFun eq (.inl i)
  · obtain ⟨v, rfl⟩ := hb.2 y
    rw [mulVec_fromCols_mulVec_of_mul_eq_zero h] at hy
    have hr : v ∘ Sum.inr = 0 := hC.1 (by rw [hy, mulVec_zero])
    exact ⟨v ∘ Sum.inl, by rw [fromCols_mulVec, hr, mulVec_zero, add_zero]⟩
  · rintro ⟨x, rfl⟩
    rw [mulVec_mulVec, h, zero_mulVec]
  · obtain ⟨x, rfl⟩ := hC.2 z
    exact ⟨C *ᵥ x, mulVec_mulVec _ _ _⟩

end

variable [Ring R] {A : Matrix n m R} {B : Matrix p n R}

/-- If `B` acts bijectively on the supplementary block `C`, short exactness means that
the columns of `A` and `C` together give unique coordinates. -/
theorem shortExact_iff_bijective_fromCols_mulVec (h : B * A = 0)
    {C : Matrix n p R} (hC : Bijective (B * C).mulVec) :
    A.ShortExact B ↔ Bijective (fromCols A C).mulVec := by
  refine ⟨?_, ShortExact.of_bijective_fromCols_mulVec h hC⟩
  have he := mulVec_fromCols_mulVec_of_mul_eq_zero (C := C) h
  rintro ⟨hi, hx, _⟩
  constructor
  · intro v w hv
    have hr := hC.1 ((he v).symm.trans ((congrArg B.mulVec hv).trans (he w)))
    rw [fromCols_mulVec, fromCols_mulVec, hr] at hv
    have hl := hi (add_right_cancel hv)
    exact (Equiv.sumArrowEquivProdArrow m p R).injective (Prod.ext hl hr)
  · intro y
    obtain ⟨z, hz⟩ := hC.2 (B *ᵥ y)
    obtain ⟨x, hx⟩ := (hx (y - C *ᵥ z)).mp (by rw [mulVec_sub, mulVec_mulVec, hz, sub_self])
    exact ⟨Sum.elim x z, by rw [fromCols_mulVec_sumElim, hx, sub_add_cancel]⟩

/-- A short exact sequence admits supplementary columns on which the quotient map
acts bijectively. -/
theorem ShortExact.exists_bijective_fromCols_mulVec (h : A.ShortExact B) :
    ∃ C : Matrix n p R, Bijective (B * C).mulVec ∧ Bijective (fromCols A C).mulVec := by
  classical
  obtain ⟨C, hC⟩ := mulVec_surjective_iff_exists_right_inverse.mp h.surjective
  have hb : Bijective (B * C).mulVec := by
    rw [hC, show (1 : Matrix p p R).mulVec = id from funext one_mulVec]
    exact bijective_id
  exact ⟨C, hb, (shortExact_iff_bijective_fromCols_mulVec h.mul_eq_zero hb).mp h⟩

end

section
variable [Finite p] [Ring R] {A : Matrix n m R} {B : Matrix p n R}

/-- Changing coefficients preserves short exact sequences of finite free modules. -/
theorem ShortExact.map_of_finite [Semiring S] (h : A.ShortExact B) (φ : R →+* S) :
    (A.map φ).ShortExact (B.map φ) := by
  cases nonempty_fintype p
  obtain ⟨C, hC, hc⟩ := h.exists_bijective_fromCols_mulVec
  have hb := mulVec_map_bijective φ hC
  rw [Matrix.map_mul] at hb
  refine ShortExact.of_bijective_fromCols_mulVec ?_ hb ?_
  · rw [← Matrix.map_mul, h.mul_eq_zero, Matrix.map_zero _ φ.map_zero]
  · rw [← fromCols_map]
    exact mulVec_map_bijective φ hc

end

/-- All sequences of column vectors over the zero ring are short exact. -/
theorem ShortExact.of_subsingleton [NonUnitalNonAssocSemiring R] [Subsingleton R]
    (A : Matrix n m R) (B : Matrix p n R) : A.ShortExact B :=
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦
    ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩,
    fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- For a commutative source ring, the last index type need not be assumed finite.
Over a nonzero ring this follows from surjectivity of the second arrow. -/
theorem ShortExact.map [CommRing R] [Semiring S] {A : Matrix n m R} {B : Matrix p n R}
    (h : A.ShortExact B) (φ : R →+* S) : (A.map φ).ShortExact (B.map φ) := by
  rcases subsingleton_or_nontrivial R with ht | ht
  · have := φ.codomain_trivial
    exact .of_subsingleton _ _
  · have := finite_of_mulVec_surjective B h.surjective
    exact h.map_of_finite φ

end Matrix
