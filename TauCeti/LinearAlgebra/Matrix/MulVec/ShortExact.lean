/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.MulVec.Bijective
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Short exact sequences in finite free coordinates

For a complex of finite free modules over a ring with matrices `A` and `B`, choose
supplementary columns `C` on which `B` acts bijectively. The complex is short exact if and
only if the columns of `A` and `C` together form a basis. Consequently changing coefficients
preserves short exactness even when the coefficient map is not flat. Over a semiring the
implication from an adapted basis to short exactness still holds.
-/

public section

open Function

namespace Matrix

variable {R S m n p : Type*} [Fintype m] [Fintype n]

/-- The sequence of column vectors under `A` followed by `B` is short exact. -/
@[mk_iff] structure ShortExact [NonUnitalNonAssocSemiring R]
    (A : Matrix n m R) (B : Matrix p n R) : Prop where
  /-- The first arrow is injective. -/
  injective : Injective A.mulVec
  /-- The image of the first arrow equals the kernel of the second. -/
  exact : Exact A.mulVec B.mulVec
  /-- The second arrow is surjective. -/
  surjective : Surjective B.mulVec

/-- The composite in a short exact sequence vanishes. -/
theorem ShortExact.mul_eq_zero [NonAssocSemiring R] {A : Matrix n m R} {B : Matrix p n R}
    (h : A.ShortExact B) : B * A = 0 := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [mulVec_single_one, col_mul_eq_mulVec_col, ← mulVec_single_one,
    h.exact.apply_apply_eq_zero, zero_mulVec]

section
variable [Semiring R] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    {A : Matrix n m R} {B : Matrix p n R}

-- The linear ladder lemma assumes a ring. Use its additive version over semirings.
local notation "φ" M:max => LinearMap.toAddMonoidHom (mulVecBilin R Rᵐᵒᵖ M)

private theorem coe_mulVecBilin_toAddMonoidHom {i j : Type*} [Fintype j] (M : Matrix i j R) :
    ⇑(φ M) = M.mulVec := by
  rw [LinearMap.toAddMonoidHom_coe]
  exact funext (mulVecBilin_apply R Rᵐᵒᵖ M)

/-- Changing the three frames preserves short exactness. -/
theorem ShortExact.changeBasis (h : A.ShortExact B) (Q : (Matrix m m R)ˣ)
    (P : (Matrix n n R)ˣ) (T : (Matrix p p R)ˣ) :
    (P.val * A * Q.val).ShortExact (T.val * B * (↑P⁻¹ : Matrix n n R)) := by
  have hP := mulVec_bijective_of_isUnit P.isUnit
  have hQ := mulVec_bijective_of_isUnit Q.isUnit
  have hT := mulVec_bijective_of_isUnit T.isUnit
  have hP' := mulVec_bijective_of_isUnit (P⁻¹).isUnit
  have hQ' := mulVec_bijective_of_isUnit (Q⁻¹).isUnit
  refine ⟨?_, ?_, ?_⟩
  · intro x z hx
    simp only [← mulVec_mulVec] at hx
    exact hQ.1 (h.injective (hP.1 hx))
  · have ladder := AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
      (φ A) (φ B) (φ (P.val * A * Q.val)) (φ (T.val * B * (↑P⁻¹ : Matrix n n R)))
      (φ (↑Q⁻¹ : Matrix m m R)) (φ P.val) (φ T.val)
      (by apply AddMonoidHom.ext; intro x; simp [mulVec_mulVec, Matrix.mul_assoc])
      (by apply AddMonoidHom.ext; intro x; simp [mulVec_mulVec, Matrix.mul_assoc])
    simp only [coe_mulVecBilin_toAddMonoidHom] at ladder
    exact (ladder hQ'.2 hP hT.1).mp h.exact
  · intro w
    obtain ⟨x, hx⟩ := hT.2 w
    obtain ⟨y, hy⟩ := h.surjective x
    obtain ⟨z, hz⟩ := hP'.2 y
    exact ⟨z, by rw [← mulVec_mulVec, ← mulVec_mulVec, hz, hy, hx]⟩

/-- Short exactness is independent of the frames of all three terms. -/
@[simp] theorem shortExact_changeBasis_iff (Q : (Matrix m m R)ˣ)
    (P : (Matrix n n R)ˣ) (T : (Matrix p p R)ˣ) :
    (P.val * A * Q.val).ShortExact (T.val * B * (↑P⁻¹ : Matrix n n R)) ↔ A.ShortExact B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.changeBasis Q P T⟩
  have hh := h.changeBasis Q⁻¹ P⁻¹ T⁻¹
  simp only [inv_inv, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at hh
  simpa only [Matrix.mul_assoc, Units.inv_mul, Units.mul_inv, Matrix.mul_one] using hh

end

/-- Over a commutative ring, frame invariance in the simp normal form for matrix inverses. -/
@[simp] theorem shortExact_changeBasis_inv_iff [CommRing R] [Fintype p]
    [DecidableEq m] [DecidableEq n] [DecidableEq p] {A : Matrix n m R} {B : Matrix p n R}
    (Q : (Matrix m m R)ˣ) (P : (Matrix n n R)ˣ) (T : (Matrix p p R)ˣ) :
    (P.val * A * Q.val).ShortExact (T.val * B * P.val⁻¹) ↔ A.ShortExact B := by
  rw [← coe_units_inv, shortExact_changeBasis_iff]

section
variable {q : Type*} [Fintype q]

section
variable [Semiring R] {A : Matrix n m R} {B : Matrix p n R} {C : Matrix n q R}

/-- A basis adapted to the two arrows gives a short exact sequence over a semiring. -/
theorem ShortExact.of_mulVec_fromCols_bijective (h : B * A = 0)
    (hC : Bijective (B * C).mulVec) (hb : Bijective (fromCols A C).mulVec) :
    A.ShortExact B := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩, fun z ↦ ?_⟩
  · have eq : Sum.elim x (0 : q → R) = Sum.elim y 0 :=
      hb.1 (by rw [fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, hxy])
    exact funext fun i ↦ by simpa only [Sum.elim_inl] using congrFun eq (.inl i)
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

/-- If `B * A = 0` and `B` acts bijectively on the supplementary block `C`, short exactness
means that the columns of `A` and `C` together give unique coordinates. -/
theorem shortExact_iff_mulVec_fromCols_bijective (h : B * A = 0)
    {C : Matrix n q R} (hC : Bijective (B * C).mulVec) :
    A.ShortExact B ↔ Bijective (fromCols A C).mulVec := by
  refine ⟨?_, ShortExact.of_mulVec_fromCols_bijective h hC⟩
  have he := mulVec_fromCols_mulVec_of_mul_eq_zero (C := C) h
  rintro ⟨hi, hx, _⟩
  constructor
  · intro v w hv
    have hr := hC.1 ((he v).symm.trans ((congrArg B.mulVec hv).trans (he w)))
    rw [fromCols_mulVec, fromCols_mulVec, hr] at hv
    have hl := hi (add_right_cancel hv)
    rw [← Sum.elim_comp_inl_inr v, ← Sum.elim_comp_inl_inr w, hl, hr]
  · intro y
    obtain ⟨z, hz⟩ := hC.2 (B *ᵥ y)
    obtain ⟨x, hx⟩ := (hx (y - C *ᵥ z)).mp (by rw [mulVec_sub, mulVec_mulVec, hz, sub_self])
    exact ⟨Sum.elim x z, by rw [fromCols_mulVec_sumElim, hx, sub_add_cancel]⟩

variable [Fintype p]

/-- A short exact sequence admits supplementary columns on which the quotient map
acts bijectively. -/
theorem ShortExact.exists_mulVec_fromCols_bijective (h : A.ShortExact B) :
    ∃ C : Matrix n p R, Bijective (B * C).mulVec ∧ Bijective (fromCols A C).mulVec := by
  classical
  obtain ⟨C, hC⟩ := mulVec_surjective_iff_exists_right_inverse.mp h.surjective
  have hb : Bijective (B * C).mulVec := by
    rw [hC, show (1 : Matrix p p R).mulVec = id from funext one_mulVec]
    exact bijective_id
  exact ⟨C, hb, (shortExact_iff_mulVec_fromCols_bijective h.mul_eq_zero hb).mp h⟩

end

section
variable [Finite p] [Ring R] {A : Matrix n m R} {B : Matrix p n R}

/-- Changing coefficients preserves short exact sequences of finite free modules. -/
theorem ShortExact.map_of_finite [Semiring S] (h : A.ShortExact B) (φ : R →+* S) :
    (A.map φ).ShortExact (B.map φ) := by
  cases nonempty_fintype p
  obtain ⟨C, hC, hc⟩ := h.exists_mulVec_fromCols_bijective
  have hb := mulVec_map_bijective φ hC
  rw [Matrix.map_mul] at hb
  refine ShortExact.of_mulVec_fromCols_bijective ?_ hb ?_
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

/-- Applying any ring homomorphism from a commutative ring to the entries preserves short
exactness. Unlike in `ShortExact.map_of_finite`, the last index type `p` may be infinite. -/
theorem ShortExact.map [CommRing R] [Semiring S] {A : Matrix n m R} {B : Matrix p n R}
    (h : A.ShortExact B) (φ : R →+* S) : (A.map φ).ShortExact (B.map φ) := by
  rcases subsingleton_or_nontrivial R with ht | ht
  · have := φ.codomain_trivial
    exact .of_subsingleton _ _
  · have := finite_of_mulVec_surjective B h.surjective
    exact h.map_of_finite φ

end Matrix
