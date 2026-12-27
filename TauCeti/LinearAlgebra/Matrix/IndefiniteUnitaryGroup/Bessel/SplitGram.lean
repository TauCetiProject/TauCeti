/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Data.Matrix.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The split hermitian form

Let `R` be a ring with involution, `ϱ` a natural number, and `κ` a type. The space `R^𝐁` has the
basis `e₀, …, e_{ϱ-1}`, then a middle block `x_i` (`i ∈ κ`) and `z`, then `e*₀, …, e*_{ϱ-1}`; the
index type is `TauCeti.BesselIndex ϱ κ`. For a matrix `T` on the middle block, the **split form**
`TauCeti.splitGram ϱ T` pairs `e_a` with `e*_b` by `δ_ab`, makes the hyperbolic pairs orthogonal
to the middle block, and has Gram matrix `T` on the middle block. Its unitary group is
`Matrix.unitaryGroupOf (TauCeti.splitGram ϱ T)`. The levels, floors, frame and Bessel subgroups
built on it are in `TauCeti/LinearAlgebra/Matrix/IndefiniteUnitaryGroup/Bessel/Basic.lean`.

## Main definitions

* `TauCeti.SplitIndex`, `TauCeti.BesselIndex`, `TauCeti.BesselIndex.z`: the index types for the
  split form and the Bessel basis.
* `TauCeti.hyperbolicGram`: the Gram matrix of hyperbolic planes indexed by any type and a middle
  block `T`.
* `TauCeti.splitGram`, `TauCeti.middleGram`: the split Gram matrix attached to a middle block `T`,
  and the standard middle Gram matrix `diag(1_κ, -N)`.

## Main results

* `TauCeti.conjTranspose_hyperbolicGram`, `TauCeti.isHermitian_hyperbolicGram`: the conjugate
  transpose of the Gram matrix of hyperbolic planes and `T` is the one of `Tᴴ`; in particular it
  is hermitian, and so is the split form, when `T` is hermitian.
* `TauCeti.hyperbolicGram_mem_matrix`: it is integral when `T` is.
* `TauCeti.star_dotProduct_splitGram_mulVec`: the value `h(v, v)` of the split form for `ϱ = 1`.
* `TauCeti.conjTranspose_fromBlocks_mul_splitGram_mul_fromBlocks`: congruence by
  `diag(1, A, 1)` turns the middle block `T` of the split form into `Aᴴ * T * A`.
* `TauCeti.isHermitian_middleGram`: `middleGram N` is hermitian when `star N = N`.
* `TauCeti.map_middleGram`: `(middleGram N).map f = middleGram (f N)` for a ring map `f`.
* `TauCeti.isUnit_splitGram`, `TauCeti.isUnit_middleGram`: the split form of an invertible middle
  block is invertible, and `middleGram N` is invertible for a unit `N`.
* `TauCeti.val_mul_splitGram_inv_mul_conjTranspose`: `g J⁻¹ gᴴ = J⁻¹` for an isometry `g` of the
  split form `J` of an invertible middle block.
* `TauCeti.det_middleGram`: the determinant of `middleGram N` is `-N`.
* `TauCeti.isHermitian_splitGram_middleGram_one`: the split form with middle Gram matrix
  `diag(1_κ, -1)` is hermitian.
* `TauCeti.splitGram_middleGram_one_mul_self`, `TauCeti.inv_splitGram_middleGram_one`: the split
  form with middle Gram matrix `diag(1_κ, -1)` is an involution, and so its own inverse.
* `TauCeti.conjTranspose_splitGram_middleGram_one`,
  `TauCeti.splitGram_middleGram_one_mul_one_sub`, `TauCeti.one_sub_mul_splitGram_middleGram_one`:
  the split form `J` with middle Gram matrix `diag(1_κ, -1)` satisfies `Jᴴ = J` and
  `J (1 - J) = (1 - J) J = -(1 - J)`.
* `TauCeti.splitGram_middleGram_one_mem_unitary`: the split form with middle Gram matrix
  `diag(1_κ, -1)` is unitary.

## References

The definitions are adapted from the Lean project grh-lean, also called riemann-hypothesis
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Groups/BesselGroups.lean` (declaration `New.Shape.Form.splitGram`).
-/

public section

open Matrix

namespace TauCeti

/-! ### The basis and the split form -/

/-- The index set made of `ϱ` indices, a middle set `μ`, and `ϱ` further indices. -/
abbrev SplitIndex (ϱ : ℕ) (μ : Type*) : Type _ := Fin ϱ ⊕ μ ⊕ Fin ϱ

/-- The index set of the basis `e₀, …, e_{ϱ-1}, x_i (i ∈ κ), z, e*₀, …, e*_{ϱ-1}`. -/
abbrev BesselIndex (ϱ : ℕ) (κ : Type*) : Type _ := SplitIndex ϱ (κ ⊕ Unit)

/-- The index of the vector `z`. -/
abbrev BesselIndex.z (ϱ : ℕ) (κ : Type*) : BesselIndex ϱ κ := Sum.inr (Sum.inl (Sum.inr ()))

section HyperbolicGram

variable {R : Type*} [Zero R] [One R] (κ : Type*) [DecidableEq κ] {μ : Type*} (T : Matrix μ μ R)

/-- The Gram matrix of hyperbolic planes indexed by `κ` and a middle block with Gram matrix `T`:
identity blocks pair the first and the last `κ`, `T` is the middle block, all else is zero. -/
def hyperbolicGram : Matrix (κ ⊕ μ ⊕ κ) (κ ⊕ μ ⊕ κ) R :=
  fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (fromBlocks T 0 0 0)

/-- The matrix `hyperbolicGram κ T` as nested block matrices, with the outer identity blocks
pairing the two isotropic summands. -/
theorem hyperbolicGram_eq_fromBlocks :
    hyperbolicGram κ T = fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (fromBlocks T 0 0 0) := (rfl)

variable {κ}

@[simp] lemma hyperbolicGram_inl_inl (a b : κ) :
    hyperbolicGram κ T (.inl a) (.inl b) = 0 := (rfl)
@[simp] lemma hyperbolicGram_inl_middle (a : κ) (j : μ) :
    hyperbolicGram κ T (.inl a) (.inr (.inl j)) = 0 := (rfl)
@[simp] lemma hyperbolicGram_middle_inl (i : μ) (b : κ) :
    hyperbolicGram κ T (.inr (.inl i)) (.inl b) = 0 := (rfl)
@[simp] lemma hyperbolicGram_middle_middle (i j : μ) :
    hyperbolicGram κ T (.inr (.inl i)) (.inr (.inl j)) = T i j := (rfl)
@[simp] lemma hyperbolicGram_inl_eStar (a b : κ) :
    hyperbolicGram κ T (.inl a) (.inr (.inr b)) = (1 : Matrix κ κ R) a b := (rfl)
@[simp] lemma hyperbolicGram_eStar_inl (a b : κ) :
    hyperbolicGram κ T (.inr (.inr a)) (.inl b) = (1 : Matrix κ κ R) a b := (rfl)
@[simp] lemma hyperbolicGram_middle_eStar (i : μ) (b : κ) :
    hyperbolicGram κ T (.inr (.inl i)) (.inr (.inr b)) = 0 := (rfl)
@[simp] lemma hyperbolicGram_eStar_middle (a : κ) (j : μ) :
    hyperbolicGram κ T (.inr (.inr a)) (.inr (.inl j)) = 0 := (rfl)
@[simp] lemma hyperbolicGram_eStar_eStar (a b : κ) :
    hyperbolicGram κ T (.inr (.inr a)) (.inr (.inr b)) = 0 := (rfl)

end HyperbolicGram

/-- The conjugate transpose of the Gram matrix of hyperbolic planes is the Gram matrix of
hyperbolic planes with the conjugate transpose of the middle block. -/
theorem conjTranspose_hyperbolicGram {R : Type*} [NonAssocSemiring R] [StarRing R] (κ : Type*)
    [DecidableEq κ] {μ : Type*} (T : Matrix μ μ R) :
    (hyperbolicGram κ T)ᴴ = hyperbolicGram κ Tᴴ := by
  ext (a | i | a) (b | j | b) <;> simp [(isHermitian_one (n := κ) (α := R)).apply]

/-- The Gram matrix of hyperbolic planes and a hermitian matrix is hermitian. In particular, the
split form `splitGram ϱ T` of a hermitian matrix `T` is hermitian. -/
theorem isHermitian_hyperbolicGram {R : Type*} [NonAssocSemiring R] [StarRing R] {κ : Type*}
    [DecidableEq κ] {μ : Type*} {T : Matrix μ μ R} (hT : T.IsHermitian) :
    (hyperbolicGram κ T).IsHermitian := by
  rw [IsHermitian, conjTranspose_hyperbolicGram, hT.eq]

/-- The Gram matrix of hyperbolic planes and an integral middle block is integral. -/
theorem hyperbolicGram_mem_matrix {R : Type*} [Ring R] {𝒪 : Subring R} {κ μ : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype μ] [DecidableEq μ] {T : Matrix μ μ R} (hT : T ∈ 𝒪.matrix) :
    hyperbolicGram κ T ∈ 𝒪.matrix := by
  have h_one (a b : κ) : (1 : Matrix κ κ R) a b ∈ 𝒪 := Subring.mem_matrix.1 (one_mem _) a b
  refine Subring.mem_matrix.2 ?_
  rintro (i | i | i) (j | j | j)
  all_goals simp [h_one, Subring.mem_matrix.1 hT _ _]

/-- The Gram matrix of `ϱ` hyperbolic planes and a middle block with Gram matrix `T`: the matrix
`hyperbolicGram` for pairs indexed by `Fin ϱ`. -/
abbrev splitGram {R : Type*} [Zero R] [One R] (ϱ : ℕ) {μ : Type*} (T : Matrix μ μ R) :
    Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R := hyperbolicGram (Fin ϱ) T

/-- Mapping a split Gram matrix maps its middle block and leaves the hyperbolic pairs unchanged. -/
@[simp]
theorem map_splitGram {R A F : Type*} [Zero R] [One R] [Zero A] [One A] [FunLike F R A]
    [ZeroHomClass F R A] [OneHomClass F R A] (f : F) (ϱ : ℕ) {μ : Type*}
    (T : Matrix μ μ R) : (splitGram ϱ T).map f = splitGram ϱ (T.map f) := by
  have h (a b : Fin ϱ) : f ((1 : Matrix (Fin ϱ) (Fin ϱ) R) a b) =
      (1 : Matrix (Fin ϱ) (Fin ϱ) A) a b :=
    congrFun₂ (Matrix.map_one f (map_zero f) (map_one f)) a b
  ext (a | i | a) (b | j | b) <;> simp [Matrix.map_apply, h]

/-- The value of the split form for `ϱ = 1`, that is of a hyperbolic plane `(e, e')` plus `T`:
for `v = xe + w + te'`, `h(v, v) = star x * t + star t * x + w*Tw`. -/
theorem star_dotProduct_splitGram_mulVec {R : Type*} [Semiring R] [StarRing R] {μ : Type*}
    [Fintype μ] (T : Matrix μ μ R) (v : SplitIndex 1 μ → R) :
    star v ⬝ᵥ splitGram 1 T *ᵥ v =
      star (v (.inl 0)) * v (.inr (.inr 0)) + star (v (.inr (.inr 0))) * v (.inl 0) +
        star (fun i ↦ v (.inr (.inl i))) ⬝ᵥ T *ᵥ fun i ↦ v (.inr (.inl i)) := by
  simp [dotProduct, mulVec, Fintype.sum_sum_type, Finset.mul_sum]
  abel

/-- The product of two split Gram matrices is the identity on the hyperbolic summands and
has middle block `A * B`. -/
theorem splitGram_mul_splitGram {R : Type*} [NonAssocSemiring R] {μ : Type*} [Fintype μ]
    (ϱ : ℕ) (A B : Matrix μ μ R) :
    splitGram ϱ A * splitGram ϱ B = fromBlocks 1 0 0 (fromBlocks (A * B) 0 0 1) := by
  ext (i | i | i) (j | j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Congruence by the block-diagonal matrix `diag(1, A, 1)` keeps the hyperbolic pairs and replaces
the middle block `T` of the split form by `Aᴴ * T * A`. -/
theorem conjTranspose_fromBlocks_mul_splitGram_mul_fromBlocks {R : Type*} [Semiring R] [StarRing R]
    {μ ν : Type*} [Fintype μ] (ϱ : ℕ) (T : Matrix μ μ R) (A : Matrix μ ν R) :
    (fromBlocks 1 0 0 (fromBlocks A 0 0 1) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ ν) R)ᴴ *
        splitGram ϱ T * fromBlocks 1 0 0 (fromBlocks A 0 0 1) =
      splitGram ϱ (Aᴴ * T * A) := by
  -- `splitGram ϱ` is the abbreviation `hyperbolicGram (Fin ϱ)`
  rw [splitGram, splitGram, hyperbolicGram_eq_fromBlocks, hyperbolicGram_eq_fromBlocks]
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, fromCols_mul_fromBlocks,
    fromBlocks_mul_fromRows]

/-- The split Gram matrix of an invertible middle block is invertible: its inverse is the split
Gram matrix of the inverse block. -/
theorem isUnit_splitGram {R : Type*} [Semiring R] {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ϱ : ℕ) {T : Matrix μ μ R} (hT : IsUnit T) : IsUnit (splitGram ϱ T) := by
  obtain ⟨u, rfl⟩ := hT
  exact ⟨⟨splitGram ϱ u, splitGram ϱ ↑u⁻¹, by simp [splitGram_mul_splitGram, fromBlocks_one],
    by simp [splitGram_mul_splitGram, fromBlocks_one]⟩, rfl⟩

/-- An isometry `g` of the split form `J` of an invertible middle block `T` satisfies
`g J⁻¹ gᴴ = J⁻¹`, where `J⁻¹` is the split form of `T⁻¹`. -/
theorem val_mul_splitGram_inv_mul_conjTranspose {R : Type*} [CommRing R] [StarRing R] {μ : Type*}
    [Fintype μ] [DecidableEq μ] {ϱ : ℕ} {T : Matrix μ μ R} (hT : IsUnit T)
    (g : unitaryGroupOf (splitGram ϱ T)) :
    ((g : GL (SplitIndex ϱ μ) R) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *
        (splitGram ϱ T⁻¹ *
          ((g : GL (SplitIndex ϱ μ) R) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)ᴴ) =
      splitGram ϱ T⁻¹ := by
  have hJ : (splitGram ϱ T)⁻¹ = splitGram ϱ T⁻¹ := inv_eq_right_inv <| by
    rw [splitGram_mul_splitGram, mul_nonsing_inv _ ((isUnit_iff_isUnit_det T).1 hT),
      fromBlocks_one, fromBlocks_one]
  simpa only [hJ, Matrix.mul_assoc, star_eq_conjTranspose] using
    (mem_unitaryGroupOf_iff' (isUnit_splitGram ϱ hT)).1 g.property

section MiddleGram

variable {R : Type*} [Zero R] [One R] [Neg R] {κ : Type*} [DecidableEq κ]

/-- The Gram matrix `diag(1_κ, -N)` on the middle block `κ ⊕ {z}`. -/
def middleGram (N : R) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R := fromBlocks 1 0 0 (of fun _ _ ↦ -N)

theorem middleGram_eq_fromBlocks (N : R) :
    middleGram (κ := κ) N = fromBlocks 1 0 0 (of fun _ _ ↦ -N) := (rfl)

@[simp] lemma middleGram_inl_inl (N : R) (i j : κ) :
    middleGram (κ := κ) N (.inl i) (.inl j) = (1 : Matrix κ κ R) i j := (rfl)
@[simp] lemma middleGram_inl_inr (N : R) (i : κ) (u : Unit) :
    middleGram (κ := κ) N (.inl i) (.inr u) = 0 := (rfl)
@[simp] lemma middleGram_inr_inl (N : R) (u : Unit) (j : κ) :
    middleGram (κ := κ) N (.inr u) (.inl j) = 0 := (rfl)
@[simp] lemma middleGram_inr_inr (N : R) (u v : Unit) :
    middleGram (κ := κ) N (.inr u) (.inr v) = -N := (rfl)

end MiddleGram

/-- Mapping `middleGram N` entrywise along a ring map gives `middleGram (f N)`. -/
@[simp]
theorem map_middleGram {R S : Type*} [Ring R] [Ring S] {κ : Type*} [DecidableEq κ]
    (f : R →+* S) (N : R) : (middleGram (κ := κ) N).map f = middleGram (f N) := by
  ext (i | u) (j | v) <;> simp [Matrix.one_apply, apply_ite f]

/-- The middle Gram matrix `diag(1_κ, -N)` is hermitian when `N` is self-adjoint. -/
theorem isHermitian_middleGram {R : Type*} [Ring R] [StarRing R] {κ : Type*} [DecidableEq κ]
    {N : R} (hN : star N = N) : (middleGram (κ := κ) N).IsHermitian := by
  ext (i | u) (j | v) <;> simp [hN, (isHermitian_one (n := κ) (α := R)).apply]

/-- The middle Gram matrix `diag(1_κ, -N)` of a unit `N` is invertible, with inverse
`diag(1_κ, -N⁻¹)`. -/
theorem isUnit_middleGram {R : Type*} [Ring R] {κ : Type*} [Fintype κ] [DecidableEq κ] {N : R}
    (hN : IsUnit N) : IsUnit (middleGram (κ := κ) N) := by
  obtain ⟨n, rfl⟩ := hN
  exact ⟨⟨middleGram n, middleGram ↑n⁻¹,
    by ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [Matrix.mul_apply, Matrix.one_apply],
    by ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [Matrix.mul_apply, Matrix.one_apply]⟩, rfl⟩

/-- The determinant of `diag(1_κ, -N)` is `-N`. -/
@[simp]
theorem det_middleGram {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [DecidableEq κ] (N : R) :
    (middleGram (κ := κ) N).det = -N := by
  have h : middleGram (κ := κ) N = fromBlocks 1 0 0 (of fun _ _ ↦ -N) := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp
  simp [h]

/-- The split form with middle Gram matrix `diag(1_κ, -1)` is an involution. -/
theorem splitGram_middleGram_one_mul_self {R : Type*} [Ring R] {ϱ : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] :
    splitGram ϱ (middleGram (κ := κ) (1 : R)) * splitGram ϱ (middleGram (κ := κ) (1 : R)) = 1 := by
  rw [splitGram_mul_splitGram]
  ext (a | (k | u) | a) (b | (l | v) | b) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- The split form with middle Gram matrix `diag(1_κ, -1)` is its own inverse. -/
@[simp]
theorem inv_splitGram_middleGram_one {R : Type*} [CommRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] :
    (splitGram ϱ (middleGram (κ := κ) (1 : R)))⁻¹ = splitGram ϱ (middleGram (κ := κ) (1 : R)) :=
  Matrix.inv_eq_left_inv splitGram_middleGram_one_mul_self

/-- The split form with middle Gram matrix `diag(1_κ, -1)` is hermitian. -/
theorem isHermitian_splitGram_middleGram_one {R : Type*} [Ring R] [StarRing R] {ϱ : ℕ}
    {κ : Type*} [DecidableEq κ] : (splitGram ϱ (middleGram (κ := κ) (1 : R))).IsHermitian :=
  isHermitian_hyperbolicGram (isHermitian_middleGram (star_one R))

/-- The split form with middle Gram matrix `diag(1_κ, -1)` is its own conjugate transpose. -/
@[simp]
theorem conjTranspose_splitGram_middleGram_one {R : Type*} [Ring R] [StarRing R] {ϱ : ℕ}
    {κ : Type*} [DecidableEq κ] :
    (splitGram ϱ (middleGram (κ := κ) (1 : R)))ᴴ = splitGram ϱ (middleGram (κ := κ) (1 : R)) :=
  isHermitian_splitGram_middleGram_one.eq

/-- For the split form `J` with middle Gram matrix `diag(1_κ, -1)`, `J (1 - J) = -(1 - J)`: the
columns of `1 - J` lie in the `-1` eigenspace of `J`. -/
theorem splitGram_middleGram_one_mul_one_sub {R : Type*} [Ring R] {ϱ : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] :
    splitGram ϱ (middleGram (κ := κ) (1 : R)) * (1 - splitGram ϱ (middleGram (κ := κ) (1 : R))) =
      -(1 - splitGram ϱ (middleGram (κ := κ) (1 : R))) := by
  rw [Matrix.mul_sub, Matrix.mul_one, splitGram_middleGram_one_mul_self, neg_sub]

/-- For the split form `J` with middle Gram matrix `diag(1_κ, -1)`, `(1 - J) J = -(1 - J)`. -/
theorem one_sub_mul_splitGram_middleGram_one {R : Type*} [Ring R] {ϱ : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] :
    (1 - splitGram ϱ (middleGram (κ := κ) (1 : R))) * splitGram ϱ (middleGram (κ := κ) (1 : R)) =
      -(1 - splitGram ϱ (middleGram (κ := κ) (1 : R))) := by
  rw [Matrix.sub_mul, Matrix.one_mul, splitGram_middleGram_one_mul_self, neg_sub]

/-- The split form of `diag(1_κ, -1)` is unitary: it is hermitian and squares to `1`. -/
theorem splitGram_middleGram_one_mem_unitary {R : Type*} [Ring R] [StarRing R] {ϱ : ℕ}
    {κ : Type*} [Fintype κ] [DecidableEq κ] :
    splitGram ϱ (middleGram (κ := κ) (1 : R)) ∈
      unitary (Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_splitGram_middleGram_one]
  exact ⟨splitGram_middleGram_one_mul_self, splitGram_middleGram_one_mul_self⟩

end TauCeti
