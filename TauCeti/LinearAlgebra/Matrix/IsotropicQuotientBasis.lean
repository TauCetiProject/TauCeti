/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.RingTheory.Valuation.Pair
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Primitive
import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# The quotient of a lattice by an isotropic sublattice

Let `R ⊆ A` be a subring of a commutative star ring, let `Λ = R^π` carry the form given by a matrix
`J` over `A`, and let the columns of `ι` lie in `Λ` and span an isotropic space `I`
(`ιᴴ J ι = 0`). `Matrix.IsIsotropicQuotientBasis` says that the columns of a matrix `B` represent a
basis of the lattice `(Λ ∩ I^⊥)/(Λ ∩ I)`, with a matrix `q` that gives the coordinates of the class
of a vector of `I^⊥` in this basis. Such a basis exists over a valuation pair `R ⊆ A` when `J` is
invertible. For hermitian `J`, the form `Bᴴ J B` is the form induced by `J` on the quotient, and if
moreover `R` is closed under `star`, it is unimodular when `J` is.

## Main definitions and results

* `Matrix.IsIsotropicQuotientBasis R J ι B q`: `B` represents a basis of `(Λ ∩ I^⊥)/(Λ ∩ I)` and
  `q` gives the coordinates of classes.
* `Matrix.IsIsotropicQuotientBasis.coord_mulVec_eq_zero_iff`: a vector of `Λ ∩ I^⊥` has the class
  zero exactly when it lies in `Λ ∩ I`, the `R`-combinations of the columns of `ι`.
* `Matrix.IsIsotropicQuotientBasis.exists_mem_eq_mulVec`: a vector of `Λ` that is an
  `A`-combination of the columns of `ι` is an `R`-combination of them.
* `Matrix.IsIsotropicQuotientBasis.conjTranspose_coord_mul_gram_mul_coord`: for hermitian `J`, on
  the coordinates of the classes of two vectors of `I^⊥`, the form `Bᴴ J B` takes the value of `J`
  on the vectors.
* `Matrix.IsIsotropicQuotientBasis.exists_mul_gram_eq_one`: for `R` closed under `star` and `J`
  hermitian with an inverse over `R`, the form `Bᴴ J B` has an inverse over `R`.
* `Subring.IsValuationPair.exists_isIsotropicQuotientBasis`: over a valuation pair `R ⊆ A`, for
  `J` invertible and `(ι₀ | y)` a basis of `I^⊥` over `A`, the columns of `ι₀` become integral
  after a change of basis `a`, and the quotient has a basis.

## Provenance

`New.IsQuotientBasis`, `New.IsQuotientBasis.mul_basis_mul_coord`, `New.IsQuotientBasis.gram_coord`,
`New.IsQuotientBasis.isUnimodular` and `New.exists_isQuotientBasis` in
`src/Lib/General/NumberTheory/LatticeCovolumes.lean` of `leanprover-community/riemann-hypothesis`
at commit `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC; it descends from
`lsernau/grh-lean`). Here integrality is stated entrywise, and the existence needs only that `J`
is invertible over `A`.
-/

public section

open Matrix

namespace Matrix

variable {A : Type*} [CommRing A] [StarRing A] (R : Subring A) {π σ μ : Type*} [Fintype π]
  [Fintype σ] [Fintype μ] [DecidableEq μ]

/-- Let `Λ = R^π` carry the form `J`, and let the columns of `ι` lie in `Λ` and span an isotropic
space `I`. The columns of `B` represent a basis of the lattice `(Λ ∩ I^⊥)/(Λ ∩ I)`, and `q` gives
the coordinates of the class of a vector of `I^⊥` in this basis; the vectors of `Λ ∩ I` are the
combinations of the columns of `ι` with coefficients in `R`. -/
structure IsIsotropicQuotientBasis (J : Matrix π π A) (ι : Matrix π σ A) (B : Matrix π μ A)
    (q : Matrix μ π A) : Prop where
  /-- The columns of `ι` lie in `Λ`. -/
  isotropic_mem : ∀ i k, ι i k ∈ R
  /-- The columns of `ι` span an isotropic space. -/
  isotropic : ιᴴ * J * ι = 0
  /-- The representatives lie in `Λ`. -/
  basis_mem : ∀ i k, B i k ∈ R
  /-- A vector of `Λ` has coordinates in `R`. -/
  coord_mem : ∀ k i, q k i ∈ R
  /-- The vectors of `I` have the class zero. -/
  coord_mul_isotropic : q * ι = 0
  /-- The coordinates of the columns of `B` are the unit vectors. -/
  coord_mul_basis : q * B = 1
  /-- The representatives lie in `I^⊥`. -/
  isotropic_mul_basis : ιᴴ * J * B = 0
  /-- A vector of `I^⊥` differs from the representative of its class by a vector of `I`, with
  coefficients given by a matrix over `R`. -/
  exists_eq_add : ∃ l : Matrix σ π A, (∀ k i, l k i ∈ R) ∧
    ∀ x : π → A, (ιᴴ * J) *ᵥ x = 0 → x = ι *ᵥ (l *ᵥ x) + B *ᵥ (q *ᵥ x)

namespace IsIsotropicQuotientBasis

variable {R} {J : Matrix π π A} {ι : Matrix π σ A} {B : Matrix π μ A} {q : Matrix μ π A}
  {ρ ρ' : Type*} {x : Matrix π ρ A} {y : Matrix π ρ' A}

/-- A matrix whose columns lie in `I^⊥` is the sum of a matrix with columns in `I` and of the
representatives of the classes of its columns. -/
theorem exists_eq_mul_add_mul (h : IsIsotropicQuotientBasis R J ι B q) :
    ∃ l : Matrix σ π A, (∀ k i, l k i ∈ R) ∧
      ∀ {ρ : Type*} (x : Matrix π ρ A), ιᴴ * J * x = 0 → x = ι * (l * x) + B * (q * x) := by
  obtain ⟨l, hl, h_eq⟩ := h.exists_eq_add
  refine ⟨l, hl, fun x hx ↦ ?_⟩
  -- Apply the vector statement to each column.
  ext i k
  have hk : (ιᴴ * J) *ᵥ (fun j ↦ x j k) = 0 := by
    funext j
    simpa [mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hx j) k
  have := congrFun (h_eq _ hk) i
  simpa [mulVec_mulVec, ← Matrix.mul_assoc, mulVec, dotProduct, Matrix.mul_apply] using this

/-- **The zero class.** A vector `v` of `Λ ∩ I^⊥` has the class zero exactly when it lies in
`Λ ∩ I`, that is, when it is a combination of the columns of `ι` with coefficients in `R`. -/
theorem coord_mulVec_eq_zero_iff (h : IsIsotropicQuotientBasis R J ι B q) {v : π → A}
    (hv : ∀ i, v i ∈ R) (hv' : (ιᴴ * J) *ᵥ v = 0) :
    q *ᵥ v = 0 ↔ ∃ c : σ → A, (∀ k, c k ∈ R) ∧ v = ι *ᵥ c := by
  refine ⟨fun hq ↦ ?_, ?_⟩
  · obtain ⟨l, hl, h_eq⟩ := h.exists_eq_add
    refine ⟨l *ᵥ v, mulVec_apply_mem hl hv, ?_⟩
    simpa [hq] using h_eq v hv'
  · rintro ⟨c, -, rfl⟩
    rw [mulVec_mulVec, h.coord_mul_isotropic, zero_mulVec]

/-- **Saturation of `Λ ∩ I`.** A vector of `Λ` that is a combination of the columns of `ι` with
coefficients in `A` is one with coefficients in `R`. -/
theorem exists_mem_eq_mulVec (h : IsIsotropicQuotientBasis R J ι B q) {v : π → A}
    (hv : ∀ i, v i ∈ R) {c : σ → A} (hc : v = ι *ᵥ c) :
    ∃ c' : σ → A, (∀ k, c' k ∈ R) ∧ v = ι *ᵥ c' := by
  refine (h.coord_mulVec_eq_zero_iff hv ?_).1 ?_ <;> rw [hc, mulVec_mulVec]
  · rw [h.isotropic, zero_mulVec]
  · rw [h.coord_mul_isotropic, zero_mulVec]

/-- The product of a vector orthogonal to `I` with a vector of `I^⊥` depends only on the class of
the second. -/
theorem mul_basis_mul_coord (h : IsIsotropicQuotientBasis R J ι B q) (hx : xᴴ * J * ι = 0)
    (hy : ιᴴ * J * y = 0) : xᴴ * J * B * (q * y) = xᴴ * J * y := by
  obtain ⟨l, -, hl⟩ := h.exists_eq_mul_add_mul
  conv_rhs => rw [hl y hy]
  rw [Matrix.mul_add, ← Matrix.mul_assoc _ ι, hx, Matrix.zero_mul, zero_add, Matrix.mul_assoc _ B]

/-- For hermitian `J`, the form `Bᴴ J B` on the quotient is induced by `J`: on the coordinates of
the classes of two vectors of `I^⊥` it takes the value of `J` on the vectors themselves. -/
theorem conjTranspose_coord_mul_gram_mul_coord (h : IsIsotropicQuotientBasis R J ι B q)
    (hJ : J.IsHermitian) (hx : ιᴴ * J * x = 0) (hy : ιᴴ * J * y = 0) :
    (q * x)ᴴ * (Bᴴ * J * B) * (q * y) = xᴴ * J * y := by
  -- Replace the class of `y` by `y`, take adjoints, and replace the class of `x` by `x`.
  rw [Matrix.mul_assoc, h.mul_basis_mul_coord
    (hJ.conjTranspose_mul_mul_eq_zero_of_eq_zero h.isotropic_mul_basis) hy]
  simpa [hJ.eq, Matrix.mul_assoc] using
    congrArg conjTranspose
      (h.mul_basis_mul_coord (hJ.conjTranspose_mul_mul_eq_zero_of_eq_zero hy) hx)

/-- For `R` closed under `star` and `J` with entries in `R`, the form `Bᴴ J B` has entries in
`R`. -/
theorem gram_mem (h : IsIsotropicQuotientBasis R J ι B q) (hR : ∀ a ∈ R, star a ∈ R)
    (hJ : ∀ i j, J i j ∈ R) (k k' : μ) : (Bᴴ * J * B) k k' ∈ R :=
  mul_apply_mem (mul_apply_mem (fun i k ↦ hR _ (h.basis_mem k i)) hJ) h.basis_mem k k'

/-- For `R` closed under `star` and `J` hermitian with an inverse `J'` over `R`, the form `Bᴴ J B`
has an inverse over `R`. -/
theorem exists_mul_gram_eq_one [DecidableEq π] (h : IsIsotropicQuotientBasis R J ι B q)
    (hR : ∀ a ∈ R, star a ∈ R) (hJ : J.IsHermitian) {J' : Matrix π π A}
    (hJ' : ∀ i j, J' i j ∈ R) (hJJ' : J * J' = 1) :
    ∃ G : Matrix μ μ A, (∀ k k', G k k' ∈ R) ∧ G * (Bᴴ * J * B) = 1 := by
  classical
  refine ⟨q * (J' * qᴴ),
    mul_apply_mem h.coord_mem (mul_apply_mem hJ' fun i k ↦ hR _ (h.coord_mem k i)), ?_⟩
  -- `Bᴴ J B (q J' qᴴ) = Bᴴ J J' qᴴ = (q B)ᴴ = 1`, since `J' qᴴ` lies in `I^⊥`.
  have hy : ιᴴ * J * (J' * qᴴ) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc J, hJJ', Matrix.one_mul, ← conjTranspose_mul,
      h.coord_mul_isotropic, conjTranspose_zero]
  refine mul_eq_one_comm.1 ?_
  rw [h.mul_basis_mul_coord (hJ.conjTranspose_mul_mul_eq_zero_of_eq_zero h.isotropic_mul_basis) hy]
  exact conjTranspose_mul_mul_mul_conjTranspose_eq_one hJJ' h.coord_mul_basis

end IsIsotropicQuotientBasis

variable {R} [DecidableEq π] [DecidableEq σ]

/-- **A basis of the quotient by an isotropic sublattice.** Let `R ⊆ A` be a valuation pair, `J`
an invertible matrix, and let the columns of `(ι₀ | y)` have a left inverse, be orthogonal to those
of `ι₀` for `J`, and be as many as the rank of the orthogonal complement of `ι₀`. Then for some
invertible `a` the columns of `ι₀ a` lie in `R^π`, and `(R^π ∩ I^⊥)/(R^π ∩ I)` has a basis `B`
with coordinates `q`, where `I` is spanned by the columns of `ι₀`. -/
theorem _root_.Subring.IsValuationPair.exists_isIsotropicQuotientBasis (hR : R.IsValuationPair)
    {J J' : Matrix π π A} (hJJ' : J * J' = 1) {ι₀ : Matrix π σ A} {y : Matrix π μ A}
    {L : Matrix (σ ⊕ μ) π A} (hL : L * fromCols ι₀ y = 1) (h_orth : ι₀ᴴ * J * fromCols ι₀ y = 0)
    (h_card : Fintype.card π = Fintype.card σ + Fintype.card (σ ⊕ μ)) :
    ∃ (a : GL σ A) (B : Matrix π μ A) (q : Matrix μ π A),
      IsIsotropicQuotientBasis R J (ι₀ * (a : Matrix σ σ A)) B q := by
  -- A block triangular change of basis makes `(ι₀ | y)` primitive, with columns `(ι | B)`.
  obtain ⟨a, e, z, Y, M, hMY, hXb⟩ := hR.exists_mul_fromBlocks_eq_map hL
  rw [fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero] at hXb
  set ι := ι₀ * (a : Matrix σ σ A)
  set B := ι₀ * z + y * (e : Matrix μ μ A)
  set M' := M.map Subtype.val
  have hM' : M' * fromCols ι B = 1 := by
    rw [hXb]
    exact (map_val_mul M Y).symm.trans (by rw [hMY, Matrix.map_one _ rfl rfl])
  have hY_mem (i : π) (k : σ ⊕ μ) : fromCols ι B i k ∈ R := by
    rw [hXb]
    exact (Y i k).property
  -- The row blocks of the left inverse `M'` give the coordinates along `ι` and `B`.
  have h_blocks : fromBlocks (M'.toRows₁ * ι) (M'.toRows₁ * B) (M'.toRows₂ * ι)
      (M'.toRows₂ * B) = fromBlocks 1 0 0 1 := by
    rw [← fromRows_mul_fromCols, fromRows_toRows, hM', fromBlocks_one]
  obtain ⟨h_left, -, h_zero, h_one⟩ := fromBlocks_inj.1 h_blocks
  -- The columns of `(ι | B)` are orthogonal to those of `ι`.
  have h_orth' : ιᴴ * J * fromCols ι B = 0 := by
    have : fromCols ι B = fromCols ι₀ y * fromBlocks (a : Matrix σ σ A) z 0 (e : Matrix μ μ A) := by
      rw [fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero]
    rw [this, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc ι₀ᴴ,
      ← Matrix.mul_assoc (ι₀ᴴ * J), h_orth, Matrix.zero_mul, Matrix.mul_zero]
  obtain ⟨hι_orth, hB_orth⟩ : ιᴴ * J * ι = 0 ∧ ιᴴ * J * B = 0 := by
    rw [mul_fromCols, ← fromCols_zero, fromCols_ext_iff] at h_orth'
    exact h_orth'
  refine ⟨a, B, M'.toRows₂, {
    isotropic_mem := fun i k ↦ by simpa using hY_mem i (Sum.inl k)
    isotropic := hι_orth
    basis_mem := fun i k ↦ by simpa using hY_mem i (Sum.inr k)
    coord_mem := fun k i ↦ (M (Sum.inr k) i).property
    coord_mul_isotropic := h_zero
    coord_mul_basis := h_one
    isotropic_mul_basis := hB_orth
    exists_eq_add := ⟨M'.toRows₁, fun k i ↦ (M (Sum.inl k) i).property, fun x hx ↦ ?_⟩ }⟩
  -- `ιᴴ J` has the right inverse `J' (M'.toRows₁)ᴴ` and kills `(ι | B)`, which has the left
  -- inverse `M'`.
  have hPB : ιᴴ * J * (J' * M'.toRows₁ᴴ) = 1 :=
    conjTranspose_mul_mul_mul_conjTranspose_eq_one hJJ' h_left
  let eqv : σ ⊕ (σ ⊕ μ) ≃ π := Fintype.equivOfCardEq (by rw [Fintype.card_sum, h_card])
  have hx' := eq_mulVec_mulVec_of_mulVec_eq_zero eqv hPB hM' h_orth' hx
  rwa [← fromRows_toRows M', fromRows_mulVec, fromCols_mulVec_sumElim] at hx'

end Matrix
