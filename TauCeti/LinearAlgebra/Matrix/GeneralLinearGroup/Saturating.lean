/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Saturating matrices

Let `S` be a subalgebra of a commutative ring `A`, for instance the integral finite adeles `Ô`
inside the finite adeles `𝔸_f` of a number field, and write `Sⁿ` for the vectors of `Aⁿ` with
entries in `S`. For `g ∈ GL_n(A)`, a matrix `u ∈ GL_n(A)` is **saturating** for `g`
(`Matrix.GeneralLinearGroup.IsSaturating`) if `u` and `g u` have entries in `S` and
`u⁻¹ = l + m g` for matrices `l`, `m` with entries in `S`. Equivalently, `g = (g u) u⁻¹` is a
fraction of the two matrices `g u` and `u` over `S` that is right coprime: `l u + m (g u) = 1`.

The main point is that a saturating matrix computes the lattice `Sⁿ ∩ g⁻¹Sⁿ`: its columns span
it over `S` (`Matrix.GeneralLinearGroup.IsSaturating.span_col_eq`), and two invertible matrices
whose columns span the same `S`-submodule differ by a matrix of `GL_n(S)` on the right
(`Matrix.GeneralLinearGroup.exists_eq_mul_map_of_span_col_eq`). So the class of `det u` modulo
the units of `S` depends on `g` alone. Saturating matrices are compatible with the operations on
`g` that this class sees: `g u` is saturating for `g⁻¹`, `k'⁻¹ u` for `k g k'` with `k`,
`k' ∈ GL_n(S)`, and saturating matrices of two blocks, or of two matrices cut along
complementary idempotents of `S`, assemble to one of the assembled matrix.

Over the finite adeles of a number field saturating matrices exist, and the class of `det u`
modulo the integral units is the multiplier of `g`
(`TauCeti.NumberTheory.NumberField.Global.Adeles.Multiplier`).

## Main declarations

* `Matrix.GeneralLinearGroup.IsSaturating`: saturating matrices.
* `Matrix.GeneralLinearGroup.IsSaturating.span_col_eq`: `u Sⁿ = Sⁿ ∩ g⁻¹ Sⁿ`.
* `Matrix.GeneralLinearGroup.IsSaturating.exists_eq_mul_map`: two saturating matrices of `g`
  differ by an element of `GL_n(S)`.
* `Matrix.GeneralLinearGroup.isSaturating_iff_span_col_transpose_eq`: `u` is saturating for `g`
  exactly when the columns of `(u⁻¹)ᵀ` span `Sⁿ + gᵀ Sⁿ`.
* `Matrix.GeneralLinearGroup.isSaturating_one_of_mem`: `1` is saturating for a matrix with
  entries in `S`.
* `Matrix.GeneralLinearGroup.exists_det_mul_det_eq_of_span_col_eq_inf_of_span_col_eq_sup`: if
  `c Sⁿ = w₁ Sⁿ ∩ w₂ Sⁿ` and `d Sⁿ = w₁ Sⁿ + w₂ Sⁿ`, then `det c · det d = det w₁ · det w₂` up to a
  unit of `S`.
* `Matrix.GeneralLinearGroup.IsSaturating.exists_det_eq_mul_of_transpose`: saturating matrices of
  `g` and of `gᵀ` have the same determinant up to a unit of `S`.
* `Matrix.GeneralLinearGroup.IsSaturating.inv`, `IsSaturating.map_mul_mul_map`,
  `IsSaturating.mul_map`, `IsSaturating.fromBlocksGL`, `IsSaturating.cutGL_mul_cutGL_one_sub`,
  `IsSaturating.map`: the compatibilities with inverses, with `GL_n(S)` on both sides, with
  block-diagonal matrices, with cutting along idempotents and with ring homomorphisms.

## References

* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, American Mathematical Society, 1997: coprime fractions of matrices over a
  Dedekind domain and the denominator ideal `det(c)` of `x = c⁻¹ d` (here in the transposed form
  `g = (g u) u⁻¹`).

## Attribution

The definition of saturating matrices follows `New.IsSaturating` in the file
`src/Lib/Weil/Construction/FiniteMultiplier.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace Matrix.GeneralLinearGroup

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {S : Subalgebra R A}
variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Saturating matrices -/

variable {g u : GL n A}

variable (S) in
/-- For `g ∈ GL_n(A)`, a matrix `u ∈ GL_n(A)` is **saturating** for `g`, relative to the
subalgebra `S`, if `u` and `g u` have entries in `S` and `u⁻¹ = l + m g` for matrices `l`, `m`
with entries in `S`. Then the columns of `u` span `Sⁿ ∩ g⁻¹Sⁿ` over `S`
(`Matrix.GeneralLinearGroup.IsSaturating.span_col_eq`). -/
structure IsSaturating (g u : GL n A) : Prop where
  /-- The entries of `u` lie in `S`. -/
  val_mem : (u : Matrix n n A) ∈ S.matrix
  /-- The entries of `g u` lie in `S`. -/
  mul_val_mem : (g : Matrix n n A) * (u : Matrix n n A) ∈ S.matrix
  /-- `u⁻¹ = l + m g` for matrices `l`, `m` with entries in `S`. -/
  exists_inv_eq : ∃ l ∈ S.matrix, ∃ m ∈ S.matrix,
    ((u⁻¹ : GL n A) : Matrix n n A) = l + m * (g : Matrix n n A)

/-- **A saturating matrix computes `Sⁿ ∩ g⁻¹Sⁿ`.** If `u` is saturating for `g`, the `S`-span of
the columns of `u` is the set of `x ∈ Sⁿ` with `g x ∈ Sⁿ`. -/
theorem IsSaturating.span_col_eq (h : IsSaturating S g u) :
    Submodule.span S (Set.range (u : Matrix n n A).col) =
      Submodule.span S (Set.range (1 : Matrix n n A).col) ⊓
        Submodule.span S (Set.range ((g⁻¹ : GL n A) : Matrix n n A).col) := by
  obtain ⟨l, hl, m, hm, hlm⟩ := h.exists_inv_eq
  ext x
  rw [Submodule.mem_inf, mem_span_col_one_iff, mem_span_col_iff_mulVec_inv_mem,
    mem_span_col_iff_mulVec_inv_mem, inv_inv]
  constructor
  · intro hx
    -- `x = u (u⁻¹ x)` and `g x = (g u) (u⁻¹ x)`.
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa [mulVec_mulVec] using
        Matrix.mulVec_apply_mem (s := S) (Subalgebra.mem_matrix.1 h.val_mem) hx i
    · simpa [mulVec_mulVec, Matrix.mul_assoc] using
        Matrix.mulVec_apply_mem (s := S) (Subalgebra.mem_matrix.1 h.mul_val_mem) hx i
  · rintro ⟨hx, hgx⟩ i
    -- `u⁻¹ x = l x + m (g x)`.
    rw [hlm, add_mulVec, ← mulVec_mulVec]
    exact S.add_mem (Matrix.mulVec_apply_mem (s := S) (Subalgebra.mem_matrix.1 hl) hx i)
      (Matrix.mulVec_apply_mem (s := S) (Subalgebra.mem_matrix.1 hm) hgx i)

/-- **Uniqueness of saturating matrices.** Two saturating matrices `u`, `u'` of `g` differ by an
element of `GL_n(S)`: `u' = u k`. -/
theorem IsSaturating.exists_eq_mul_map {u' : GL n A} (h : IsSaturating S g u)
    (h' : IsSaturating S g u') : ∃ k : GL n S, u' = u * map S.val.toRingHom k :=
  exists_eq_mul_map_of_span_col_eq (h.span_col_eq.trans h'.span_col_eq.symm)

/-- If the columns of `(u⁻¹)ᵀ` span `Sⁿ + gᵀ Sⁿ` over `S`, then `u` is saturating for `g`. -/
private theorem isSaturating_of_span_col_transpose_eq
    (hspan : Submodule.span S (Set.range ((u⁻¹ : GL n A) : Matrix n n A)ᵀ.col) =
      Submodule.span S (Set.range (1 : Matrix n n A).col) ⊔
        Submodule.span S (Set.range (g : Matrix n n A)ᵀ.col)) :
    IsSaturating S g u := by
  -- `w = (u⁻¹)ᵀ` is invertible, with inverse `uᵀ`.
  rw [← coe_inverseTranspose] at hspan
  set w : GL n A := inverseTranspose u
  have hw_inv := coe_inv_inverseTranspose u
  -- The columns of `1` and of `gᵀ` lie in the span of those of `w`, so `w⁻¹ = uᵀ` and
  -- `w⁻¹ gᵀ = (g u)ᵀ` have entries in `S`.
  have hu := inv_mul_mem_matrix_of_col_mem_span w (B := 1) fun j ↦
    hspan.ge (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩))
  have hgu := inv_mul_mem_matrix_of_col_mem_span w (B := (g : Matrix n n A)ᵀ) fun j ↦
    hspan.ge (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
  rw [Matrix.mul_one, hw_inv] at hu
  rw [hw_inv, ← transpose_mul] at hgu
  -- Each column of `w` is `y + gᵀ b` with `y`, `b` in `Sⁿ`.
  have hcol (j : n) : ∃ y : n → A, (∀ i, y i ∈ S) ∧ ∃ b : n → A, (∀ i, b i ∈ S) ∧
      y + (g : Matrix n n A)ᵀ *ᵥ b = (w : Matrix n n A).col j := by
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hspan.le (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨b, hb, rfl⟩ := mem_span_col_iff.1 hz
    exact ⟨y, mem_span_col_one_iff.1 hy, b, hb, hyz⟩
  choose y hy b hb hyb using hcol
  -- Then `u⁻¹ = wᵀ = yᵀ + bᵀ g`.
  refine ⟨Subalgebra.mem_matrix.2 fun i j ↦ Subalgebra.mem_matrix.1 hu j i,
    Subalgebra.mem_matrix.2 fun i j ↦ Subalgebra.mem_matrix.1 hgu j i, Matrix.of fun i j ↦ y i j,
    Subalgebra.mem_matrix.2 fun i j ↦ hy i j, Matrix.of fun i j ↦ b i j,
    Subalgebra.mem_matrix.2 fun i j ↦ hb i j, ?_⟩
  ext i j
  have h := congrFun (hyb i) j
  simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, col_apply, w,
    coe_inverseTranspose] at h
  simp [← h, Matrix.mul_apply, mul_comm]

/-- **The row lattice of a saturating matrix.** A matrix `u` is saturating for `g` exactly when
the rows of `u⁻¹` span `Sⁿ + Sⁿ g` over `S`, that is, when the columns of `(u⁻¹)ᵀ` span
`Sⁿ + gᵀ Sⁿ`. -/
theorem isSaturating_iff_span_col_transpose_eq :
    IsSaturating S g u ↔
      Submodule.span S (Set.range ((u⁻¹ : GL n A) : Matrix n n A)ᵀ.col) =
        Submodule.span S (Set.range (1 : Matrix n n A).col) ⊔
          Submodule.span S (Set.range (g : Matrix n n A)ᵀ.col) := by
  refine ⟨fun ⟨hu, hgu, l, hl, m, hm, hlm⟩ ↦ ?_, isSaturating_of_span_col_transpose_eq⟩
  -- `w = (u⁻¹)ᵀ` is invertible, with inverse `uᵀ`.
  set w : GL n A := inverseTranspose u
  have hw : (w : Matrix n n A) = ((u⁻¹ : GL n A) : Matrix n n A)ᵀ := coe_inverseTranspose u
  have hw_inv := coe_inv_inverseTranspose u
  rw [← hw]
  refine le_antisymm (Submodule.span_le.2 ?_) (sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_))
  · -- The `j`-th column of `(u⁻¹)ᵀ = lᵀ + gᵀ mᵀ` lies in `Sⁿ + gᵀ Sⁿ`.
    rintro _ ⟨j, rfl⟩
    have hcol : (w : Matrix n n A).col j = lᵀ.col j + (g : Matrix n n A)ᵀ *ᵥ mᵀ.col j := by
      ext i
      simp [hw, hlm, mulVec, dotProduct, Matrix.mul_apply, mul_comm]
    rw [SetLike.mem_coe, hcol]
    exact Submodule.add_mem_sup (mem_span_col_one_iff.2 fun i ↦ Subalgebra.mem_matrix.1 hl j i)
      (mem_span_col_iff.2 ⟨_, fun i ↦ Subalgebra.mem_matrix.1 hm j i, rfl⟩)
  · -- `w⁻¹ x = uᵀ x`.
    rw [mem_span_col_iff_mulVec_inv_mem, hw_inv]
    exact Matrix.mulVec_apply_mem (fun i j ↦ Subalgebra.mem_matrix.1 hu j i)
      (mem_span_col_one_iff.1 hx)
  · -- `w⁻¹ gᵀ y = (g u)ᵀ y`.
    obtain ⟨y, hy, rfl⟩ := mem_span_col_iff.1 hx
    rw [mem_span_col_iff_mulVec_inv_mem, hw_inv, mulVec_mulVec, ← transpose_mul]
    exact Matrix.mulVec_apply_mem (fun i j ↦ Subalgebra.mem_matrix.1 hgu j i) hy

/-- A matrix with entries in `S` has `1` as a saturating matrix. -/
theorem isSaturating_one_of_mem (hg : (g : Matrix n n A) ∈ S.matrix) : IsSaturating S g 1 where
  val_mem := one_mem _
  mul_val_mem := by rwa [Units.val_one, Matrix.mul_one]
  exists_inv_eq := ⟨1, one_mem _, 0, zero_mem _, by simp⟩

/-- Multiplying a saturating matrix on the right by an element of `GL_n(S)` gives a saturating
matrix. -/
theorem IsSaturating.mul_map (h : IsSaturating S g u) (k : GL n S) :
    IsSaturating S g (u * map S.val.toRingHom k) := by
  obtain ⟨l, hl, m, hm, hlm⟩ := h.exists_inv_eq
  have hk := coe_map_val_mem_matrix k
  have hk' := coe_map_val_mem_matrix k⁻¹
  rw [map_inv] at hk'
  refine ⟨?_, ?_, ((map S.val.toRingHom k)⁻¹ : GL n A) * l, mul_mem hk' hl,
    ((map S.val.toRingHom k)⁻¹ : GL n A) * m, mul_mem hk' hm, ?_⟩
  · rw [Units.val_mul]
    exact mul_mem h.val_mem hk
  · rw [Units.val_mul, ← Matrix.mul_assoc]
    exact mul_mem h.mul_val_mem hk
  · rw [_root_.mul_inv_rev, Units.val_mul, hlm, Matrix.mul_add, Matrix.mul_assoc]

/-- If `u` is saturating for `g`, then `k'⁻¹ u` is saturating for `k g k'`, for `k`,
`k' ∈ GL_n(S)`. -/
theorem IsSaturating.map_mul_mul_map (h : IsSaturating S g u) (k k' : GL n S) :
    IsSaturating S (map S.val.toRingHom k * g * map S.val.toRingHom k')
      ((map S.val.toRingHom k')⁻¹ * u) := by
  obtain ⟨l, hl, m, hm, hlm⟩ := h.exists_inv_eq
  have hk' := coe_map_val_mem_matrix k'
  have hk_inv := coe_map_val_mem_matrix k⁻¹
  have hk'_inv := coe_map_val_mem_matrix k'⁻¹
  rw [map_inv] at hk_inv hk'_inv
  refine ⟨?_, ?_, l * map S.val.toRingHom k', mul_mem hl hk',
    m * ((map S.val.toRingHom k)⁻¹ : GL n A), mul_mem hm hk_inv, ?_⟩
  · rw [Units.val_mul]
    exact mul_mem hk'_inv h.val_mem
  · -- `(k g k') (k'⁻¹ u) = k (g u)`.
    have h_mul : ((map S.val.toRingHom k * g * map S.val.toRingHom k' : GL n A) :
        Matrix n n A) * ((map S.val.toRingHom k')⁻¹ * u : GL n A) =
          (map S.val.toRingHom k : Matrix n n A) * ((g : Matrix n n A) * (u : Matrix n n A)) := by
      simp only [← Units.val_mul, mul_assoc, mul_inv_cancel_left]
    rw [h_mul]
    exact mul_mem (coe_map_val_mem_matrix k) h.mul_val_mem
  · -- `(k'⁻¹ u)⁻¹ = u⁻¹ k' = l k' + m k⁻¹ (k g k')`.
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, hlm, Matrix.add_mul]
    simp only [Units.val_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]

/-- **Saturating matrices of the inverse.** If `u` is saturating for `g`, then `g u` is
saturating for `g⁻¹`. -/
theorem IsSaturating.inv (h : IsSaturating S g u) : IsSaturating S g⁻¹ (g * u) := by
  obtain ⟨l, hl, m, hm, hlm⟩ := h.exists_inv_eq
  refine ⟨?_, ?_, m, hm, l, hl, ?_⟩
  · rw [Units.val_mul]
    exact h.mul_val_mem
  · rw [Units.val_mul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    exact h.val_mem
  · -- `(g u)⁻¹ = u⁻¹ g⁻¹ = (l + m g) g⁻¹ = m + l g⁻¹`.
    rw [_root_.mul_inv_rev, Units.val_mul, hlm, Matrix.add_mul, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one, add_comm]

/-- Saturating matrices of two blocks assemble to a saturating matrix of the block-diagonal
matrix. -/
theorem IsSaturating.fromBlocksGL {m : Type*} [Fintype m] [DecidableEq m] {g₁ u₁ : GL n A}
    {g₂ u₂ : GL m A} (h₁ : IsSaturating S g₁ u₁) (h₂ : IsSaturating S g₂ u₂) :
    IsSaturating S (TauCeti.fromBlocksGL (g₁, g₂)) (TauCeti.fromBlocksGL (u₁, u₂)) := by
  obtain ⟨l₁, hl₁, m₁, hm₁, hlm₁⟩ := h₁.exists_inv_eq
  obtain ⟨l₂, hl₂, m₂, hm₂, hlm₂⟩ := h₂.exists_inv_eq
  have h_mem {P : Matrix n n A} {Q : Matrix m m A} (hP : P ∈ S.matrix) (hQ : Q ∈ S.matrix) :
      fromBlocks P 0 0 Q ∈ S.matrix := by
    refine Subalgebra.mem_matrix.2 ?_
    rintro (i | i) (j | j)
    exacts [Subalgebra.mem_matrix.1 hP i j, zero_mem S, zero_mem S, Subalgebra.mem_matrix.1 hQ i j]
  refine ⟨?_, ?_, fromBlocks l₁ 0 0 l₂, h_mem hl₁ hl₂, fromBlocks m₁ 0 0 m₂, h_mem hm₁ hm₂, ?_⟩
  · rw [TauCeti.coe_fromBlocksGL]
    exact h_mem h₁.val_mem h₂.val_mem
  · simp only [TauCeti.coe_fromBlocksGL, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
    exact h_mem h₁.mul_val_mem h₂.mul_val_mem
  · rw [← map_inv, TauCeti.coe_fromBlocksGL, Prod.fst_inv, Prod.snd_inv, hlm₁, hlm₂,
      TauCeti.coe_fromBlocksGL, fromBlocks_multiply, fromBlocks_add]
    simp

/-- **Cutting along an idempotent.** Let `e ∈ S` be an idempotent. If `u₁` is saturating for
`g₁` and `u₂` for `g₂`, then the matrix equal to `u₁` along `e` and to `u₂` along `1 - e` is
saturating for the matrix equal to `g₁` along `e` and to `g₂` along `1 - e`. -/
theorem IsSaturating.cutGL_mul_cutGL_one_sub {e : A} (he : IsIdempotentElem e) (heS : e ∈ S)
    {g₁ g₂ u₁ u₂ : GL n A} (h₁ : IsSaturating S g₁ u₁) (h₂ : IsSaturating S g₂ u₂) :
    IsSaturating S (he.cutGL g₁ * he.one_sub.cutGL g₂) (he.cutGL u₁ * he.one_sub.cutGL u₂) := by
  obtain ⟨l₁, hl₁, m₁, hm₁, hlm₁⟩ := h₁.exists_inv_eq
  obtain ⟨l₂, hl₂, m₂, hm₂, hlm₂⟩ := h₂.exists_inv_eq
  have h_mem {P Q : Matrix n n A} (hP : P ∈ S.matrix) (hQ : Q ∈ S.matrix) :
      e • P + (1 - e) • Q ∈ S.matrix := Subalgebra.mem_matrix.2 fun i j ↦
    S.add_mem (S.mul_mem heS (Subalgebra.mem_matrix.1 hP i j))
      (S.mul_mem (S.sub_mem (S.one_mem) heS) (Subalgebra.mem_matrix.1 hQ i j))
  refine ⟨?_, ?_, e • l₁ + (1 - e) • l₂, h_mem hl₁ hl₂, e • m₁ + (1 - e) • m₂, h_mem hm₁ hm₂, ?_⟩
  · rw [he.val_cutGL_mul_cutGL_one_sub]
    exact h_mem h₁.val_mem h₂.val_mem
  · rw [he.val_cutGL_mul_cutGL_one_sub, he.val_cutGL_mul_cutGL_one_sub,
      he.smul_add_smul_mul_smul_add_smul]
    exact h_mem h₁.mul_val_mem h₂.mul_val_mem
  · rw [he.val_inv_cutGL_mul_cutGL_one_sub, he.val_cutGL_mul_cutGL_one_sub,
      he.smul_add_smul_mul_smul_add_smul, hlm₁, hlm₂, smul_add, smul_add]
    abel

/-! ### Sums and intersections of lattices, and transposes -/

/-- **Saturating matrices along a ring homomorphism.** If `σ : A →+* B` maps `S` into a subalgebra
`S'` of `B`, then the image under `σ` of a saturating matrix of `g` is saturating for the image of
`g`. -/
theorem IsSaturating.map {R' B : Type*} [CommRing R'] [CommRing B] [Algebra R' B]
    {S' : Subalgebra R' B} (σ : A →+* B) (hσ : ∀ x ∈ S, σ x ∈ S') (h : IsSaturating S g u) :
    IsSaturating S' (map σ g) (map σ u) := by
  obtain ⟨l, hl, m, hm, hlm⟩ := h.exists_inv_eq
  have h_mem {P : Matrix n n A} (hP : P ∈ S.matrix) : P.map σ ∈ S'.matrix :=
    Subalgebra.mem_matrix.2 fun i j ↦ hσ _ (Subalgebra.mem_matrix.1 hP i j)
  refine ⟨h_mem h.val_mem, ?_, l.map σ, h_mem hl, m.map σ, h_mem hm, ?_⟩
  · simpa [Matrix.map_mul] using h_mem h.mul_val_mem
  · rw [← map_inv]
    ext i j
    simp only [GeneralLinearGroup.map_apply, hlm]
    simp [Matrix.mul_apply, map_sum]

/-- **The determinants of the sum and the intersection of two lattices.** Let the columns of
`w₁`, `w₂ ∈ GL_n(A)` span the `S`-modules `L₁ = w₁ Sⁿ` and `L₂ = w₂ Sⁿ`, and let the columns of
`c`, `d ∈ GL_n(A)` span `L₁ ∩ L₂` and `L₁ + L₂`. Then `det c · det d = det w₁ · det w₂ · t` for a
unit `t` of `S`. -/
theorem exists_det_mul_det_eq_of_span_col_eq_inf_of_span_col_eq_sup {w₁ w₂ c d : GL n A}
    (hc : Submodule.span S (Set.range (c : Matrix n n A).col) =
      Submodule.span S (Set.range (w₁ : Matrix n n A).col) ⊓
        Submodule.span S (Set.range (w₂ : Matrix n n A).col))
    (hd : Submodule.span S (Set.range (d : Matrix n n A).col) =
      Submodule.span S (Set.range (w₁ : Matrix n n A).col) ⊔
        Submodule.span S (Set.range (w₂ : Matrix n n A).col)) :
    ∃ t : Sˣ, det c * det d = det w₁ * det w₂ * Units.map (S.val : S →* A) t := by
  set L₁ := Submodule.span S (Set.range (w₁ : Matrix n n A).col)
  set L₂ := Submodule.span S (Set.range (w₂ : Matrix n n A).col)
  -- Write each column of `d` as `x j + y j` with `x j ∈ L₁` and `y j ∈ L₂`.
  have hcol (j : n) : ∃ x ∈ L₁, ∃ y ∈ L₂, x + y = (d : Matrix n n A).col j :=
    Submodule.mem_sup.1 (hd ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose x hx y hy hxy using hcol
  set X : Matrix n n A := Matrix.of fun i j ↦ x j i
  set Y : Matrix n n A := Matrix.of fun i j ↦ y j i
  have hXY : X + Y = d := by
    ext i j
    simpa [X, Y] using congrFun (hxy j) i
  have hX {t : n → A} (ht : ∀ j, t j ∈ S) : X *ᵥ t ∈ L₁ :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hx j) (mem_span_col_iff.2 ⟨t, ht, rfl⟩)
  have hY {t : n → A} (ht : ∀ j, t j ∈ S) : Y *ᵥ t ∈ L₂ :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hy j) (mem_span_col_iff.2 ⟨t, ht, rfl⟩)
  -- The block matrix `M = [X, -c; Y, c]` has determinant `det d · det c`, and its columns span
  -- `L₁ × L₂`, as do those of the block-diagonal matrix of `w₁` and `w₂`.
  set M : Matrix (n ⊕ n) (n ⊕ n) A := fromBlocks X (-(c : Matrix n n A)) Y c
  have hdetM : M.det = (d : Matrix n n A).det * (c : Matrix n n A).det := by
    have h := congrArg Matrix.det (show fromBlocks 1 1 0 1 * M = fromBlocks (d : Matrix n n A) 0 Y c
      by simp [M, fromBlocks_multiply, ← hXY])
    rwa [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, one_mul, one_mul] at h
  have hMu : IsUnit M := (isUnit_iff_isUnit_det M).2 (by
    rw [hdetM]
    exact ((det d).isUnit.mul (det c).isUnit))
  set W := TauCeti.fromBlocksGL (w₁, w₂)
  have hspan : Submodule.span S (Set.range (W : Matrix (n ⊕ n) (n ⊕ n) A).col) =
      Submodule.span S (Set.range (hMu.unit : Matrix (n ⊕ n) (n ⊕ n) A).col) := by
    have hW (v : n ⊕ n → A) :
        v ∈ Submodule.span S (Set.range (W : Matrix (n ⊕ n) (n ⊕ n) A).col) ↔
          v ∘ Sum.inl ∈ L₁ ∧ v ∘ Sum.inr ∈ L₂ := by
      simp only [mem_span_col_iff_mulVec_inv_mem, W, ← map_inv, Prod.inv_mk, L₁, L₂]
      simp [fromBlocks_mulVec, Sum.forall]
    ext v
    rw [hW, IsUnit.unit_spec, mem_span_col_iff (M := M)]
    constructor
    · -- `v = p + q` with `p ∈ L₁`, `q ∈ L₂`: write `p + q = d t`, then `q - Y t ∈ L₁ ∩ L₂`.
      rintro ⟨hp, hq⟩
      obtain ⟨t, ht, hdt⟩ := mem_span_col_iff.1 (hd.ge (Submodule.add_mem_sup hp hq))
      rw [← hXY, add_mulVec] at hdt
      have hr : v ∘ Sum.inr - Y *ᵥ t ∈ L₁ ⊓ L₂ := by
        refine ⟨?_, L₂.sub_mem hq (hY ht)⟩
        rw [show v ∘ Sum.inr - Y *ᵥ t = -(v ∘ Sum.inl - X *ᵥ t) by linear_combination -hdt]
        exact L₁.neg_mem (L₁.sub_mem hp (hX ht))
      obtain ⟨t', ht', hct⟩ := mem_span_col_iff.1 (hc.ge hr)
      have h₁ : X *ᵥ t - c *ᵥ t' = v ∘ Sum.inl := by rw [hct]; linear_combination hdt
      have h₂ : Y *ᵥ t + c *ᵥ t' = v ∘ Sum.inr := by rw [hct]; abel
      refine ⟨Sum.elim t t', fun i ↦ i.rec ht ht', funext fun i ↦ ?_⟩
      cases i with
      | inl i => simpa [M, fromBlocks_mulVec, sub_eq_add_neg, neg_mulVec] using congrFun h₁ i
      | inr i => simpa [M, fromBlocks_mulVec] using congrFun h₂ i
    · rintro ⟨s, hs, rfl⟩
      have hc' := hc.le (mem_span_col_iff.2 ⟨_, fun i ↦ hs (Sum.inr i), rfl⟩)
      simp only [M, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec]
      exact ⟨L₁.add_mem (hX fun i ↦ hs _) (L₁.neg_mem hc'.1),
        L₂.add_mem (hY fun i ↦ hs _) hc'.2⟩
  obtain ⟨k, hk⟩ := exists_eq_mul_map_of_span_col_eq hspan
  refine ⟨det k, Units.ext ?_⟩
  have h := congrArg (fun w : GL (n ⊕ n) A ↦ (w : Matrix (n ⊕ n) (n ⊕ n) A).det) hk
  have hk' : ((map S.val.toRingHom k : GL (n ⊕ n) A) : Matrix (n ⊕ n) (n ⊕ n) A).det =
      ((k : Matrix (n ⊕ n) (n ⊕ n) S).det : A) := (RingHom.map_det S.val.toRingHom _).symm
  simp only [IsUnit.unit_spec, hdetM, Units.val_mul, det_mul, W, TauCeti.coe_fromBlocksGL,
    det_fromBlocks_zero₂₁, hk'] at h
  simp [val_det_apply, ← h, mul_comm (c : Matrix n n A).det]

/-- **Saturating matrices of the transpose.** If `u` is saturating for `g` and `u'` for the
transpose `g' = gᵀ`, then `det u' = det u · t` for a unit `t` of `S`. -/
theorem IsSaturating.exists_det_eq_mul_of_transpose {g' u' : GL n A}
    (hg : (g' : Matrix n n A) = (g : Matrix n n A)ᵀ) (h : IsSaturating S g u)
    (h' : IsSaturating S g' u') : ∃ t : Sˣ, det u' = det u * Units.map (S.val : S →* A) t := by
  -- The columns of `g' u'` span `Sⁿ ∩ g' Sⁿ` and those of `(u⁻¹)ᵀ` span `Sⁿ + g' Sⁿ`.
  have hc := h'.inv.span_col_eq
  rw [inv_inv] at hc
  have hd := isSaturating_iff_span_col_transpose_eq.1 h
  rw [← hg, ← coe_inverseTranspose] at hd
  obtain ⟨t, ht⟩ := exists_det_mul_det_eq_of_span_col_eq_inf_of_span_col_eq_sup (S := S)
    (w₁ := 1) (w₂ := g') (c := g' * u') (d := inverseTranspose u) (by rwa [Units.val_one])
    (by rwa [Units.val_one])
  have h_det : det (inverseTranspose u) = (det u)⁻¹ := by
    rw [← map_inv]
    ext
    simp [val_det_apply, coe_inverseTranspose, -coe_units_inv]
  refine ⟨t, ?_⟩
  rw [map_mul, map_one, one_mul, h_det, mul_assoc, mul_right_inj] at ht
  rw [← ht, mul_comm (det u'), mul_inv_cancel_left]

end Matrix.GeneralLinearGroup
