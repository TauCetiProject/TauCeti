/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Star.Rat
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Positive definiteness over the rationals

For an integer matrix, positive definiteness over `ℤ` is equivalent to positive definiteness
after casting its entries to `ℚ`. This lets results about rational quadratic forms certify
positive definiteness of integer matrices, and conversely. Likewise a rational matrix is positive
definite exactly when its cast to `ℝ`, or to any linearly ordered field whose order is its star
order, is: a symmetric rational matrix is congruent over `ℚ` to a diagonal one, and congruence by
an invertible matrix and the positivity of diagonal entries both survive the cast.

The file also records the standard way of certifying a rational matrix as positive definite: write
it as `Bᴴ * B` for an explicit `B`, and check that it is invertible. Two general facts about
`Matrix.PosDef` are recorded alongside, since Mathlib does not state them: over any ring, a matrix
on an empty index type is positive definite, which is what the rank-zero members of the classical
Cartan families need; and over an ordered star ring, a block-diagonal matrix is positive definite
exactly when its blocks are. So is the `1 × 1` criterion: such a matrix over a nontrivial
star-ordered ring without zero divisors is positive definite exactly when its single entry is
positive. So is the positive definiteness of `1 + A Aᴴ` over a star-ordered ring with a proper
star, such as `ℝ`, and the positive definiteness of a two-block diagonal matrix
`fromBlocks A 0 0 D` exactly when both diagonal blocks are positive definite, and, over a field,
the Schur complement criterion for positive definiteness of `fromBlocks A B Bᴴ D`. On at most two
indices over a linearly ordered ring with trivial star, a symmetric matrix is positive definite if
its diagonal entries and order-two principal minors are positive.

## Main results

* `Matrix.PosDef.of_isEmpty`: a matrix on an empty index type is positive definite.
* `Matrix.posDef_blockDiagonal'_iff`, `Matrix.posDef_blockDiagonal_iff`: a block-diagonal matrix
  (with blocks of varying or uniform sizes) is positive definite exactly when
  its blocks are.
* `Matrix.posDef_of_forall_fiber`: a matrix vanishing between distinct fibres of a map is positive
  definite when its square block on every fibre is.
* `Matrix.posDef_fin_one_iff`: a `1 × 1` matrix is positive definite exactly when its single
  entry is positive.
* `Matrix.IsSymm.posDef_of_card_le_two`: positive diagonal entries and order-two principal
  minors imply positive definiteness on at most two indices.
* `Matrix.posDef_one_add_mul_conjTranspose`: `1 + A Aᴴ` is positive definite over a star-ordered
  ring with a proper star.
* `Matrix.posDef_one_sub_conjTranspose_mul_iff`: `1 - Zᴴ * Z` and `1 - Z * Zᴴ` are positive
  definite simultaneously.
* `Matrix.posDef_fromBlocks_zero₁₂_zero₂₁_iff`: a block diagonal matrix is positive definite
  exactly when both diagonal blocks are.
* `Matrix.posDef_fromBlocks₂₂_iff`: over a field, a block matrix whose lower diagonal block is
  positive definite is positive definite exactly when its Schur complement is.
* `Matrix.posDef_submatrix_equiv`: reindexing along an equivalence preserves positive
  definiteness.
* `Matrix.IsHermitian.posDef_one_add_mul_self`: `1 + A²` is positive definite for Hermitian `A`
  over such a ring.
* `Matrix.PosDef.one_of_star_mul_self_pos` and
  `Matrix.PosDef.conjTranspose_mul_self_of_star_mul_self_pos`: `1`, and `Aᴴ * A` for an injective
  `A`, are positive definite over a star ring with a translation-invariant order in which
  `star x * x > 0` for `x ≠ 0`, not necessarily the star order.
* `TauCeti.Matrix.posDef_map_intCast`: an integer matrix that is positive definite over `ℤ` is
  positive definite over `ℚ`.
* `TauCeti.Matrix.posDef_map_intCast_iff`: positive definiteness over `ℤ` and over `ℚ` agree.
* `TauCeti.Matrix.posDef_map_ratCast_iff`: positive definiteness over `ℚ` and over `ℝ` agree, and
  more generally over any linearly ordered field with the star order.
* `TauCeti.Matrix.posDef_conjTranspose_mul_self_of_isUnit`: an invertible rational matrix of the
  form `Bᴴ * B` is positive definite.
* `Matrix.PosDef.trivialStar`: over a linearly ordered field, a positive definite matrix on a
  nonempty index type forces the star to be trivial.
* `Matrix.PosDef.exists_sq_le_of_dotProduct_mulVec_le`: for a positive definite matrix `S`, the
  vectors `c` with `c ⬝ᵥ S *ᵥ c ≤ c ⬝ᵥ w` have uniformly bounded coordinates.
* `Matrix.PosDef.eq_of_eq_smul_of_trace_eq_trace_inv`: two positive definite scalar multiples
  with `Tr M = Tr M⁻¹` are equal.
* `Matrix.PosDef.mul_mul_conjTranspose_same_eq_zero_iff`: for positive definite `S`, the
  congruence `M S Mᴴ` vanishes exactly when `M` does.
* `Matrix.PosDef.dotProduct_mulVec_eq_zero_iff`: the quadratic form of a positive definite matrix
  vanishes only at `0`.
* `Matrix.PosDef.inv_add_conjTranspose_mul_inv_mul`: for positive definite `P` and positive
  semidefinite `R`, the information matrix `P⁻¹ + Cᴴ R⁻¹ C` is positive definite.
* `Matrix.PosSemidef.mul_mul_transpose_same`: over a ring with trivial star, a congruence
  `M S Mᵀ` of a positive semidefinite matrix is positive semidefinite.
-/

public section

open scoped Matrix

namespace Matrix

private theorem posDef_one_sub_conjTranspose_mul {m n 𝕜 : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [StarOrderedRing 𝕜] [IsProperStar 𝕜] {Z : Matrix m n 𝕜}
    (hZ : (1 - Z * Zᴴ).PosDef) : (1 - Zᴴ * Z).PosDef := by
  let _ : Invertible (1 : Matrix m m 𝕜) := invertibleOne
  let _ : Invertible (1 : Matrix n n 𝕜) := invertibleOne
  have h₁ : (fromBlocks (1 : Matrix m m 𝕜) Z Zᴴ (1 : Matrix n n 𝕜)).PosSemidef := by
    apply (PosDef.fromBlocks₂₂ _ _ PosDef.one).2
    simpa using hZ.posSemidef
  have h₂ : (1 - Zᴴ * Z).PosSemidef := by
    simpa using (PosDef.fromBlocks₁₁ _ _ PosDef.one).1 h₁
  exact h₂.posDef_iff_det_ne_zero.2 (by
    rw [← det_one_sub_mul_comm Z Zᴴ]
    exact ((isUnit_iff_isUnit_det _).mp hZ.isUnit).ne_zero)

/-- The two identity defects of a rectangular matrix are positive definite simultaneously. -/
theorem posDef_one_sub_conjTranspose_mul_iff {m n 𝕜 : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [StarOrderedRing 𝕜] [IsProperStar 𝕜] (Z : Matrix m n 𝕜) :
    (1 - Zᴴ * Z).PosDef ↔ (1 - Z * Zᴴ).PosDef := by
  refine ⟨fun h ↦ ?_, posDef_one_sub_conjTranspose_mul⟩
  simpa only [conjTranspose_conjTranspose] using
    (posDef_one_sub_conjTranspose_mul (Z := Zᴴ)
      (by simpa only [conjTranspose_conjTranspose] using h))

/-- A block diagonal matrix `fromBlocks A 0 0 D` is positive definite if and only if both
diagonal blocks `A` and `D` are. -/
@[simp]
theorem posDef_fromBlocks_zero₁₂_zero₂₁_iff {m n R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [AddLeftMono R] {A : Matrix m m R} {D : Matrix n n R} :
    (fromBlocks A 0 0 D).PosDef ↔ A.PosDef ∧ D.PosDef := by
  refine ⟨fun h ↦ ⟨h.submatrix Sum.inl_injective, h.submatrix Sum.inr_injective⟩,
    fun ⟨hA, hD⟩ ↦ ?_⟩
  -- Every finite principal submatrix sits inside the block diagonal matrix of two finite
  -- principal submatrices of `A` and `D`, where the quadratic form splits into two parts.
  refine (posDef_iff_submatrix_of_forall_finset
    (fun p : Finset m × Finset n ↦ Sum.map ((↑) : p.1 → m) ((↑) : p.2 → n))
    (fun p ↦ Sum.map_injective.2 ⟨Subtype.coe_injective, Subtype.coe_injective⟩)
    (fun t ↦ ⟨(t.toLeft, t.toRight), by rintro (_ | _) h <;> simp_all⟩)).2 fun p ↦ ?_
  simp only [fromBlocks_submatrix_sumMap, submatrix_zero, Pi.zero_apply]
  have hA' := posDef_iff_dotProduct_mulVec.1 (hA.submatrix (Subtype.coe_injective (p := (· ∈ p.1))))
  have hD' := posDef_iff_dotProduct_mulVec.1 (hD.submatrix (Subtype.coe_injective (p := (· ∈ p.2))))
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx ↦ ?_⟩
  · simp [IsHermitian, fromBlocks_conjTranspose, hA'.1.eq, hD'.1.eq]
  have hsplit : star x ⬝ᵥ (fromBlocks (A.submatrix (↑) (↑)) 0 0 (D.submatrix (↑) (↑)) *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (A.submatrix (↑) (↑) *ᵥ (x ∘ Sum.inl)) +
        star (x ∘ Sum.inr) ⬝ᵥ (D.submatrix (↑) (↑) *ᵥ (x ∘ Sum.inr)) := by
    simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hsplit]
  by_cases hl : x ∘ Sum.inl = 0
  · have hr : x ∘ Sum.inr ≠ 0 := fun hr ↦ hx <| funext fun
      | .inl i => congrFun hl i
      | .inr j => congrFun hr j
    exact add_pos_of_nonneg_of_pos (by simp [hl]) (hD'.2 hr)
  · exact add_pos_of_pos_of_nonneg (hA'.2 hl)
      ((hD.posSemidef.submatrix ((↑) : p.2 → n)).dotProduct_mulVec_nonneg _)

/-- Over a field, a Hermitian block matrix `fromBlocks A B Bᴴ D` with `D` positive definite is
positive definite exactly when the Schur complement `A - B * D⁻¹ * Bᴴ` is. This is the positive
definite counterpart of `Matrix.PosDef.fromBlocks₂₂`. -/
theorem posDef_fromBlocks₂₂_iff {m n 𝕜 : Type*} [Finite m] [Fintype n] [DecidableEq n]
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [IsProperStar 𝕜]
    (A : Matrix m m 𝕜) (B : Matrix m n 𝕜) {D : Matrix n n 𝕜} (hD : D.PosDef) [Invertible D] :
    (fromBlocks A B Bᴴ D).PosDef ↔ (A - B * D⁻¹ * Bᴴ).PosDef := by
  classical
  have := Fintype.ofFinite m
  -- Over a field, positive definite means positive semidefinite with nonzero determinant.
  simp only [posDef_iff_posSemidef_and_mulVec_injective, mulVec_injective_iff_isUnit,
    isUnit_iff_isUnit_det, PosDef.fromBlocks₂₂ _ _ hD, det_fromBlocks₂₂, invOf_eq_nonsing_inv,
    IsUnit.mul_iff, isUnit_det_of_invertible, true_and]

/-- Reindexing a matrix along an equivalence does not change positive definiteness. -/
@[simp]
theorem posDef_submatrix_equiv {m n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {M : Matrix n n R} (e : m ≃ n) : (M.submatrix e e).PosDef ↔ M.PosDef :=
  ⟨fun h ↦ by simpa using h.submatrix e.symm.injective, fun h ↦ h.submatrix e.injective⟩

end Matrix

namespace TauCeti

namespace Matrix

variable {n : Type*}

/-- Clearing denominators: a nonzero rational vector on a finite index type is a nonzero integer
vector scaled by a common nonzero denominator. -/
private theorem exists_intCast_eq_mul_of_ne_zero [Finite n] {x : n → ℚ} (hx : x ≠ 0) :
    ∃ (c : ℤ) (z : n → ℤ), c ≠ 0 ∧ z ≠ 0 ∧ ∀ i, (z i : ℚ) = (c : ℚ) * x i := by
  classical
  have _i : Fintype n := Fintype.ofFinite n
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  have hc' : ∀ i, ∃ y : ℤ, (y : ℚ) = ((c : ℤ) : ℚ) * x i := fun i => by
    obtain ⟨y, hy⟩ := hc i
    exact ⟨y, by simpa [Algebra.smul_def] using hy⟩
  choose z hz using hc'
  have hc0 : ((c : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero c)
  have hzne : z ≠ 0 := by
    intro h
    refine hx (funext fun i ↦ ?_)
    have hi := hz i
    rw [h] at hi
    simpa [hc0] using hi.symm
  exact ⟨(c : ℤ), z, nonZeroDivisors.coe_ne_zero c, hzne, hz⟩

/-- **A matrix on an empty index type is vacuously positive definite.** This is what the
rank-zero members of the classical Cartan families `A 0`, `B 0`, `C 0` and `D 0` need. -/
theorem _root_.Matrix.PosDef.of_isEmpty {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [IsEmpty n] (A : _root_.Matrix n n R) : A.PosDef :=
  ⟨_root_.Matrix.ext fun i _ ↦ isEmptyElim i,
    fun _ hx ↦ (hx (Finsupp.ext fun i ↦ isEmptyElim i)).elim⟩

/-- The finite case of `Matrix.posDef_blockDiagonal'_iff`, where the quadratic form of a
block-diagonal matrix is the sum of the quadratic forms of its blocks. -/
private theorem posDef_blockDiagonal'_of_finite {R o : Type*} {m : o → Type*} [Ring R]
    [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R] [Finite o] [∀ k, Finite (m k)]
    [DecidableEq o] {M : ∀ k, _root_.Matrix (m k) (m k) R} (hM : ∀ k, (M k).PosDef) :
    (_root_.Matrix.blockDiagonal' M).PosDef := by
  have := Fintype.ofFinite o
  have (k : o) : Fintype (m k) := Fintype.ofFinite (m k)
  rw [_root_.Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨_root_.Matrix.isHermitian_blockDiagonal'_iff.2 fun k ↦ (hM k).isHermitian,
    fun x hx ↦ ?_⟩
  obtain ⟨⟨k, i⟩, hik⟩ := Function.ne_iff.1 hx
  have hstar (l : o) : (fun i ↦ (star x) ⟨l, i⟩) = star fun i ↦ x ⟨l, i⟩ :=
    funext fun i ↦ by simp only [Pi.star_apply]
  rw [_root_.Matrix.dotProduct_blockDiagonal'_mulVec]
  simp only [hstar]
  exact Finset.sum_pos' (fun l _ ↦ (hM l).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨k, Finset.mem_univ _, (hM k).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨i, hik⟩)⟩

/-- **A block-diagonal matrix with blocks of varying sizes is positive definite exactly when each
of its blocks is.** There may be infinitely many blocks, each of any size: positive definiteness
is checked on the finitely many blocks met by each finite principal submatrix. -/
theorem _root_.Matrix.posDef_blockDiagonal'_iff {R o : Type*} {m : o → Type*} [Ring R]
    [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R] [DecidableEq o]
    {M : ∀ k, _root_.Matrix (m k) (m k) R} :
    (_root_.Matrix.blockDiagonal' M).PosDef ↔ ∀ k, (M k).PosDef := by
  classical
  refine ⟨fun h k ↦ ?_, fun hM ↦ ?_⟩
  · have hk : (_root_.Matrix.blockDiagonal' M).submatrix (Sigma.mk k) (Sigma.mk k) =
        _root_.Matrix.blockDiag' (_root_.Matrix.blockDiagonal' M) k := rfl
    rw [← _root_.Matrix.blockDiag'_blockDiagonal' M, ← hk]
    exact h.submatrix sigma_mk_injective
  -- Restrict to the blocks met by a finite set `s` of indices, and to the indices of `s` in each.
  let κ (s : Finset (Σ k, m k)) : Type _ :=
    Σ k : s.image Sigma.fst, s.preimage (Sigma.mk k.val) sigma_mk_injective.injOn
  let f (s : Finset (Σ k, m k)) : κ s → Σ k, m k := fun i ↦ ⟨i.1.val, i.2.val⟩
  have hf_inj (s : Finset (Σ k, m k)) : Function.Injective (f s) := by
    rintro ⟨⟨k₁, hk₁⟩, i₁, hi₁⟩ ⟨⟨k₂, hk₂⟩, i₂, hi₂⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
    obtain rfl := eq_of_heq h
    rfl
  refine (_root_.Matrix.posDef_iff_submatrix_of_forall_finset f hf_inj fun s ↦
    ⟨s, fun x hx ↦ ⟨⟨⟨x.1, Finset.mem_image_of_mem _ hx⟩, x.2, by simpa using hx⟩, rfl⟩⟩).2
    fun s ↦ ?_
  have hsub : (_root_.Matrix.blockDiagonal' M).submatrix (f s) (f s) =
      _root_.Matrix.blockDiagonal' fun k : s.image Sigma.fst ↦
        (M k.val).submatrix (fun i : s.preimage (Sigma.mk k.val) _ ↦ i.val) (·.val) := by
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    obtain rfl | hk := eq_or_ne k₁ k₂
    · simp [f]
    · rw [_root_.Matrix.blockDiagonal'_apply_ne _ _ _ hk]
      exact _root_.Matrix.blockDiagonal'_apply_ne _ _ _ (Subtype.val_injective.ne hk)
  rw [hsub]
  exact posDef_blockDiagonal'_of_finite fun k ↦ (hM k.val).submatrix Subtype.val_injective

/-- **A block-diagonal matrix is positive definite exactly when each of its blocks is.** -/
theorem _root_.Matrix.posDef_blockDiagonal_iff {R m o : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [IsOrderedAddMonoid R] [DecidableEq o] {M : o → _root_.Matrix m m R} :
    (_root_.Matrix.blockDiagonal M).PosDef ↔ ∀ k, (M k).PosDef := by
  rw [← _root_.Matrix.blockDiagonal'_submatrix_eq_blockDiagonal,
    ← _root_.Matrix.posDef_blockDiagonal'_iff]
  exact _root_.Matrix.posDef_submatrix_equiv
    ((Equiv.prodComm m o).trans (Equiv.sigmaEquivProd o m).symm)

/-- **A matrix that is block diagonal along the fibres of a map is positive definite when each of
its blocks is.** If `M i j = 0` whenever `b i ≠ b j`, and the square block of `M` on every fibre
`{i // b i = c}` is positive definite, then so is `M`. -/
theorem _root_.Matrix.posDef_of_forall_fiber {R m ι : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [IsOrderedAddMonoid R] [Finite m] {M : _root_.Matrix m m R} (b : m → ι)
    (hM : ∀ i j, b i ≠ b j → M i j = 0)
    (hpd : ∀ c, (M.submatrix (Subtype.val : {i // b i = c} → m) Subtype.val).PosDef) :
    M.PosDef := by
  classical
  have := Fintype.ofFinite m
  refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    rw [_root_.Matrix.conjTranspose_apply]
    by_cases hij : b i = b j
    · exact (hpd (b j)).isHermitian.apply ⟨i, hij⟩ ⟨j, rfl⟩
    · rw [hM j i (Ne.symm hij), hM i j hij, star_zero]
  -- Sum over the fibres of `b` corestricted to its (finite) range.
  let b' := Set.rangeFactorization b
  have hpd' (c : Set.range b) :
      (M.submatrix (Subtype.val : {i // b' i = c} → m) Subtype.val).PosDef :=
    (_root_.Matrix.posDef_submatrix_equiv (M := M.submatrix (Subtype.val : {i // b i = c} → m)
      Subtype.val) (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)).mpr (hpd c)
  rw [_root_.Matrix.star_dotProduct_mulVec_eq_sum_fiber b'
    (fun i j h ↦ hM i j fun e ↦ h (Subtype.ext e)) x]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun c _ ↦ (hpd' c).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨b' i₀, Finset.mem_univ _, (hpd' _).dotProduct_mulVec_pos
      (Function.ne_iff.mpr ⟨⟨i₀, rfl⟩, hi₀⟩)⟩

/-- **`1 + A Aᴴ` is positive definite** for every matrix `A` over a star-ordered ring with a
proper star, such as `ℝ` or `ℂ`: it is the identity plus the positive semidefinite `A Aᴴ`. -/
theorem _root_.Matrix.posDef_one_add_mul_conjTranspose {m R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [IsProperStar R] [Fintype m] [DecidableEq n]
    (A : _root_.Matrix n m R) : (1 + A * Aᴴ).PosDef :=
  _root_.Matrix.PosDef.one.add_posSemidef (_root_.Matrix.posSemidef_self_mul_conjTranspose A)

/-- **`1 + A²` is positive definite** for every Hermitian matrix `A` over a star-ordered ring with
a proper star, such as a real symmetric matrix: it is `1 + A Aᴴ`. -/
theorem _root_.Matrix.IsHermitian.posDef_one_add_mul_self {R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [IsProperStar R] [Fintype n] [DecidableEq n]
    {A : _root_.Matrix n n R} (hA : A.IsHermitian) : (1 + A * A).PosDef := by
  simpa only [hA.eq] using _root_.Matrix.posDef_one_add_mul_conjTranspose A

/-- **The identity matrix is positive definite** over a star ring with a translation-invariant
partial order in which `star x * x` is positive for every nonzero `x`. Unlike in
`Matrix.PosDef.one`, the order need not be the star order: `ℤ[X]` with the trivial star, ordered by
the sign of the leading coefficient, is an example. -/
theorem _root_.Matrix.PosDef.one_of_star_mul_self_pos {R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [IsOrderedAddMonoid R] [DecidableEq n]
    (h : ∀ x : R, x ≠ 0 → 0 < star x * x) : (1 : _root_.Matrix n n R).PosDef := by
  refine _root_.Matrix.posDef_iff_submatrix_finset.mpr fun s ↦ ?_
  rw [_root_.Matrix.submatrix_one _ Subtype.coe_injective]
  refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos _root_.Matrix.isHermitian_one
    fun v hv ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  rw [_root_.Matrix.one_mulVec]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, h _ hi⟩
  obtain hj | hj := eq_or_ne (v j) 0
  · simp [hj]
  · exact (h _ hj).le

/-- **`Aᴴ * A` is positive definite for an injective `A`** over a star ring with a
translation-invariant partial order in which `star x * x` is positive for every nonzero `x`. This
generalizes `Matrix.PosDef.conjTranspose_mul_self`, whose order is the star order. -/
theorem _root_.Matrix.PosDef.conjTranspose_mul_self_of_star_mul_self_pos {m R : Type*} [Ring R]
    [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R] [Fintype m] [Fintype n]
    (h : ∀ x : R, x ≠ 0 → 0 < star x * x) (A : _root_.Matrix m n R)
    (hA : Function.Injective A.mulVec) : (Aᴴ * A).PosDef := by
  classical
  simpa using (_root_.Matrix.PosDef.one_of_star_mul_self_pos h).conjTranspose_mul_mul_same hA

/-- A `1 × 1` matrix over a nontrivial star-ordered ring without zero divisors, such as `ℝ` or
`ℂ`, is positive definite exactly when its single entry is positive. -/
@[simp]
theorem _root_.Matrix.posDef_fin_one_iff {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [NoZeroDivisors R] [Nontrivial R] (M : _root_.Matrix (Fin 1) (Fin 1) R) :
    M.PosDef ↔ 0 < M 0 0 := by
  have hdiag : M = _root_.Matrix.diagonal ![M 0 0] := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [hdiag, _root_.Matrix.posDef_diagonal_iff]
  simp

/-- A symmetric matrix on at most two indices over a linearly ordered ring with
trivial star is positive definite if its diagonal entries and order-two principal minors are
positive. The minor condition is vacuous on an empty or singleton index type. -/
theorem _root_.Matrix.IsSymm.posDef_of_card_le_two {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [StarRing R] [TrivialStar R] [Finite n] {M : Matrix n n R}
    (hM : M.IsSymm) (hn : Nat.card n ≤ 2) (hdiag : ∀ i, 0 < M i i)
    (hminor : ∀ i j, i ≠ j → 0 < M i i * M j j - M i j * M j i) : M.PosDef := by
  classical
  let : CommRing R := {
    ‹Ring R› with
    mul_comm := fun a b ↦ by simpa only [star_trivial] using star_mul a b }
  let := Fintype.ofFinite n
  refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos
    (_root_.Matrix.isHermitian_iff_isSymm.mpr hM) ?_
  intro x hx
  obtain ⟨i, hxi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  by_cases hpair : ∃ j, j ≠ i
  · obtain ⟨j, hji⟩ := hpair
    have hij := hji.symm
    simp only [dotProduct, _root_.Matrix.mulVec, Pi.star_apply, star_trivial,
      Fintype.sum_eq_add_of_natCard_le_two hn hij]
    -- Multiplying by the first diagonal entry completes the square without division.
    have hquad :
        M i i * (x i * (M i i * x i + M i j * x j) +
          x j * (M j i * x i + M j j * x j)) =
        (M i i * x i + M i j * x j) ^ 2 +
          (M i i * M j j - M i j * M j i) * (x j) ^ 2 := by
      rw [hM.apply i j]
      ring
    apply (mul_pos_iff_of_pos_left (hdiag i)).mp
    rw [hquad]
    by_cases hxj : x j = 0
    · simpa only [hxj, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
        sq_pos_of_ne_zero (mul_ne_zero (hdiag i).ne' hxi)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (hminor i j hij) (sq_pos_of_ne_zero hxj))
  · have hi (j : n) : j = i := not_not.mp fun hji ↦ hpair ⟨j, hji⟩
    let : Subsingleton n := ⟨fun j k ↦ (hi j).trans (hi k).symm⟩
    simpa only [dotProduct, _root_.Matrix.mulVec, Pi.star_apply, star_trivial,
      Fintype.sum_subsingleton _ i, mul_left_comm] using
      mul_pos (hdiag i) (mul_self_pos.mpr hxi)

/-- The finite case of `TauCeti.Matrix.posDef_map_intCast`, where positive definiteness can be
tested against ordinary vectors. -/
private theorem posDef_map_intCast_of_finite [Finite n] {A : Matrix n n ℤ} (hA : A.PosDef) :
    (A.map (Int.cast : ℤ → ℚ)).PosDef := by
  classical
  have _i : Fintype n := Fintype.ofFinite n
  refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    simpa using congrArg (fun m : ℤ ↦ (m : ℚ)) (hA.isHermitian.apply i j)
  -- Clear the denominators of `x`, producing a nonzero integer vector `z = c • x`.
  obtain ⟨c, z, hc0, hzne, hz⟩ := exists_intCast_eq_mul_of_ne_zero hx
  -- The two quadratic forms differ by the square of the common denominator.
  have key : ((star z ⬝ᵥ (A *ᵥ z) : ℤ) : ℚ) =
      (c : ℚ) ^ 2 * (star x ⬝ᵥ ((A.map (Int.cast : ℤ → ℚ)) *ᵥ x)) := by
    simp only [_root_.Matrix.dot_mulVec_eq_sum_sum, star_trivial, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hz, hz, _root_.Matrix.map_apply]
    ring
  have hpos : (0 : ℚ) < ((star z ⬝ᵥ (A *ᵥ z) : ℤ) : ℚ) := by
    exact_mod_cast hA.dotProduct_mulVec_pos hzne
  rw [key] at hpos
  have hsq : (0 : ℚ) < (c : ℚ) ^ 2 := by positivity
  exact (mul_pos_iff_of_pos_left hsq).mp hpos

/-- **An integer matrix positive definite over `ℤ` is positive definite over `ℚ`.** -/
theorem posDef_map_intCast {A : Matrix n n ℤ} (hA : A.PosDef) :
    (A.map (Int.cast : ℤ → ℚ)).PosDef := by
  classical
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simpa using congrArg (fun m : ℤ ↦ (m : ℚ)) (hA.isHermitian.apply i j)
  -- A test vector is supported on a finite set, so it is enough to know the finite case for the
  -- principal submatrix on the support of `x`.
  set e : {a // a ∈ x.support} → n := Subtype.val
  have hinj : Function.Injective e := Subtype.val_injective
  have hsupp : ↑x.support ⊆ Set.range e := fun a ha ↦ ⟨⟨a, ha⟩, rfl⟩
  have hmap : Finsupp.mapDomain e (Finsupp.comapDomain e x hinj.injOn) = x :=
    Finsupp.mapDomain_comapDomain _ hinj x hsupp
  have hsub : ((A.map (Int.cast : ℤ → ℚ)).submatrix e e).PosDef := by
    rw [_root_.Matrix.submatrix_map]
    exact posDef_map_intCast_of_finite (hA.submatrix hinj)
  have hne : Finsupp.comapDomain e x hinj.injOn ≠ 0 := fun h ↦ hx (by rw [← hmap, h]; simp)
  rw [← hmap]
  simpa [Finsupp.sum_mapDomain_index, add_mul, mul_add] using hsub.2 hne

/-- **An integer matrix is positive definite over `ℤ` exactly when its cast to `ℚ` is positive
definite.** This transfers positive definiteness results between integer and rational matrices. -/
theorem posDef_map_intCast_iff {A : Matrix n n ℤ} :
    (A.map (Int.cast : ℤ → ℚ)).PosDef ↔ A.PosDef := by
  refine ⟨fun hA ↦ ⟨?_, fun x hx ↦ ?_⟩, posDef_map_intCast⟩
  · ext i j
    have h := hA.isHermitian.apply i j
    simp only [_root_.Matrix.map_apply, star_trivial, Int.cast_inj] at h
    simp [h]
  · have hy : x.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero ≠ 0 := by
      rw [← Finsupp.mapRange_zero (f := (Int.cast : ℤ → ℚ)) (hf := Int.cast_zero)]
      exact (Finsupp.mapRange_injective _ Int.cast_zero Int.cast_injective).ne hx
    have h := hA.2 hy
    rw [Finsupp.sum_mapRange_index fun i ↦ by simp] at h
    simp only [Finsupp.sum_mapRange_index, star_trivial, _root_.Matrix.map_apply, mul_zero,
      implies_true] at h
    exact_mod_cast h

/-- **A rational matrix is positive definite exactly when its cast to `ℝ` is**, and more generally
its cast to any linearly ordered field `K` whose order is the star order of the trivial star. -/
theorem posDef_map_ratCast_iff {K : Type*} [Field K] [LinearOrder K] [StarRing K]
    [StarOrderedRing K] [Finite n] {A : Matrix n n ℚ} :
    (A.map (Rat.cast : ℚ → K)).PosDef ↔ A.PosDef := by
  classical
  have _i : Fintype n := Fintype.ofFinite n
  by_cases hA : A.IsSymm
  · obtain ⟨P, d, hP, hPAP⟩ := hA.exists_isUnit_transpose_mul_mul_eq_diagonal
    have hP' : IsUnit (P.map (Rat.cast : ℚ → K)) := hP.map (Rat.castHom K).mapMatrix
    -- The congruence `Pᵀ * A * P = diagonal d` survives the cast.
    have hPAP' : star (P.map (Rat.cast : ℚ → K)) * A.map Rat.cast * P.map Rat.cast =
        _root_.Matrix.diagonal fun i ↦ (d i : K) := by
      have h := congrArg (Rat.castHom K).mapMatrix hPAP
      simp only [map_mul, RingHom.mapMatrix_apply, Rat.coe_castHom] at h
      rw [_root_.Matrix.star_eq_conjTranspose, _root_.Matrix.conjTranspose_eq_transpose_of_trivial,
        ← _root_.Matrix.transpose_map, h, _root_.Matrix.diagonal_map Rat.cast_zero]
    rw [← _root_.Matrix.IsUnit.posDef_star_left_conjugate_iff hP,
      ← _root_.Matrix.IsUnit.posDef_star_left_conjugate_iff hP', hPAP',
      _root_.Matrix.star_eq_conjTranspose, _root_.Matrix.conjTranspose_eq_transpose_of_trivial,
      hPAP, _root_.Matrix.posDef_diagonal_iff, _root_.Matrix.posDef_diagonal_iff]
    simp only [Rat.cast_pos]
  · -- A positive definite matrix over either field is symmetric, since the star is trivial.
    refine iff_of_false (fun h ↦ hA ?_) (fun h ↦ hA ?_)
    · ext i j
      simpa using h.isHermitian.apply i j
    · ext i j
      simpa using h.isHermitian.apply i j

/-- **An invertible rational matrix of the form `Bᴴ * B` is positive definite.** Being of that
form gives positive *semi*definiteness for free; invertibility upgrades it, by way of the
injectivity hypothesis of `Matrix.PosDef.conjTranspose_mul_self`.

Mathlib's `Matrix.PosSemidef.posDef_iff_isUnit` says the same thing in one step, but only over an
`RCLike` field, which `ℚ` is not; `Matrix.PosDef.conjTranspose_mul_self` is the criterion that does
apply here, needing only `StarOrderedRing` and `NoZeroDivisors`. -/
theorem posDef_conjTranspose_mul_self_of_isUnit {m : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (B : _root_.Matrix m n ℚ) (hunit : IsUnit (Bᴴ * B)) : (Bᴴ * B).PosDef := by
  refine _root_.Matrix.PosDef.conjTranspose_mul_self B fun x y hxy ↦ ?_
  apply _root_.Matrix.mulVec_injective_iff_isUnit.mpr hunit
  rw [← _root_.Matrix.mulVec_mulVec x Bᴴ B, ← _root_.Matrix.mulVec_mulVec y Bᴴ B, hxy]

end Matrix

end TauCeti

namespace Matrix.PosDef

/-- The principal block of a positive definite matrix along an injective map is invertible. -/
theorem isUnit_det_submatrix {ι m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    [PartialOrder K] [StarRing K] {M : Matrix ι ι K} (hM : M.PosDef) {e : m → ι}
    (he : Function.Injective e) : IsUnit (M.submatrix e e).det :=
  (isUnit_iff_isUnit_det _).mp (hM.submatrix he).isUnit

/-- On an index type covered by two indices, an entry of the inverse of a positive definite
matrix vanishes exactly when the corresponding entry does. This also covers coinciding indices,
when both diagonal entries are positive. -/
theorem inv_apply_eq_zero_iff_of_eq_or_eq {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [PartialOrder K] [StarRing K] {Q : Matrix ι ι K} (hQ : Q.PosDef)
    (i j : ι) (hι : ∀ k, k = i ∨ k = j) : Q⁻¹ i j = 0 ↔ Q i j = 0 := by
  by_cases hij : i = j
  · subst j
    exact iff_of_false hQ.inv.diag_pos.ne' hQ.diag_pos.ne'
  have hrow : Q i i * Q⁻¹ i j + Q i j * Q⁻¹ j j = 0 := by
    have h := congrArg (fun M : Matrix ι ι K ↦ M i j)
      (mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ.isUnit))
    rw [Matrix.mul_apply, Finset.sum_eq_add i j hij (fun k _ hk ↦ ?_)
      (by simp) (by simp), one_apply_ne hij] at h
    · exact h
    · exact False.elim ((hι k).elim hk.1 hk.2)
  constructor
  · intro h0
    rw [h0, mul_zero, zero_add] at hrow
    exact (mul_eq_zero.1 hrow).resolve_right hQ.inv.diag_pos.ne'
  · intro h0
    rw [h0, zero_mul, add_zero] at hrow
    exact (mul_eq_zero.1 hrow).resolve_left hQ.diag_pos.ne'

section TrivialStar

variable {B K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [StarRing K]

/-- **A positive definite matrix on a nonempty index type forces the star of `K` to be trivial.**
This supplies the `TrivialStar K` instance, so that the ordinary quadratic-form results over a
linearly ordered commutative ring apply to such a matrix. -/
theorem trivialStar [Nonempty B] {S : Matrix B B K} (hS : S.PosDef) : TrivialStar K := by
  classical
  -- If `s ≠ star s`, the vector supported at one index with entry `s - star s` has a
  -- nonpositive quadratic form, contradicting positive definiteness.
  obtain ⟨k₀⟩ := ‹Nonempty B›
  exact ⟨fun s ↦ by
    by_contra hne
    have ht : s - star s ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have h := hS.2 (x := Finsupp.single k₀ (s - star s)) (Finsupp.single_ne_zero.mpr ht)
    have hpos : 0 < S k₀ k₀ := hS.diag_pos
    have htt : 0 < (s - star s) * (s - star s) := mul_self_pos.mpr ht
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
    simp only [star_sub, star_star] at h
    nlinarith [mul_pos htt hpos]⟩

end TrivialStar

variable {B K : Type*} [Fintype B] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [StarRing K]

/-- **A positive definite quadratic inequality bounds every coordinate.** For a positive definite
matrix `S` and a linear functional `w`, the vectors `c` with `c ⬝ᵥ S *ᵥ c ≤ c ⬝ᵥ w` have squared
coordinates bounded independently of `c`. -/
theorem exists_sq_le_of_dotProduct_mulVec_le {S : Matrix B B K} (hS : S.PosDef) (w : B → K) :
    ∃ M : K, ∀ c : B → K, c ⬝ᵥ S *ᵥ c ≤ c ⬝ᵥ w → ∀ k, c k ^ 2 ≤ M := by
  classical
  rcases isEmpty_or_nonempty B with hB | hB
  · exact ⟨0, fun _ _ k ↦ isEmptyElim k⟩
  have := hS.trivialStar
  set F : LinearMap.BilinForm K (B → K) := Matrix.toBilin' S
  have hFapply : ∀ u v : B → K, F u v = u ⬝ᵥ S *ᵥ v := fun u v ↦ Matrix.toBilin'_apply' S u v
  have hnonneg : ∀ u : B → K, 0 ≤ F u u := fun u ↦ by
    simpa [hFapply] using hS.posSemidef.dotProduct_mulVec_nonneg u
  have hsymmB : F.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hS.isHermitian.isSymm
  have hsymm : LinearMap.IsSymm F := LinearMap.BilinForm.isSymm_iff.mp hsymmB
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr hS.isUnit
  obtain ⟨z, hz⟩ := hsurj w
  choose u hu using fun k : B ↦ hsurj (Pi.single k 1)
  refine ⟨F z z * ∑ k, F (u k) (u k), fun c hc k ↦ ?_⟩
  have hle : F c c ≤ F c z := by rwa [hFapply, hFapply, hz]
  calc c k ^ 2 = F c (u k) ^ 2 := by rw [hFapply, hu, dotProduct_single_one]
    _ ≤ F z z * F (u k) (u k) := F.apply_sq_le_mul_of_apply_le_apply hnonneg hsymm hle _
    _ ≤ F z z * ∑ k, F (u k) (u k) := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ hnonneg (u j)) (Finset.mem_univ k)) (hnonneg z)

/-- If two positive definite matrices satisfy `F = c • G` and both are normalized by
`Tr M = Tr M⁻¹`, then `F = G`. -/
theorem eq_of_eq_smul_of_trace_eq_trace_inv {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [PartialOrder K] [StarRing K] [IsOrderedCancelAddMonoid K]
    {F G : Matrix n n K} {c : K} (hF : F.PosDef) (hG : G.PosDef) (hFG : F = c • G)
    (htrF : F.trace = F⁻¹.trace) (htrG : G.trace = G⁻¹.trace) :
    F = G := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact Subsingleton.elim F G
  · have hFtr : 0 < F.trace := hF.trace_pos
    have hGtr : 0 < G.trace := hG.trace_pos
    have hc : c = c⁻¹ := by
      apply mul_right_cancel₀ hGtr.ne'
      calc
        c * G.trace = F.trace := by rw [hFG, Matrix.trace_smul, smul_eq_mul]
        _ = F⁻¹.trace := htrF
        _ = c⁻¹ * G⁻¹.trace := by
          rw [hFG, Matrix.nonsing_inv_smul, Matrix.trace_smul, smul_eq_mul]
        _ = c⁻¹ * G.trace := by rw [htrG]
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [hFG, zero_smul, Matrix.trace_zero] at hFtr
      exact lt_irrefl 0 hFtr
    have hcsq : c * c = 1 := by
      conv_rhs => rw [← mul_inv_cancel₀ hc0]
      rw [← hc]
    rcases mul_self_eq_one_iff.mp hcsq with rfl | rfl
    · rw [hFG, one_smul]
    · exfalso
      have hsum : F.trace + G.trace = 0 := by
        rw [hFG, neg_one_smul, Matrix.trace_neg, neg_add_cancel]
      exact (add_pos hFtr hGtr).ne' hsum

section MulMulConjTranspose

variable {m n R : Type*} [Fintype n] [Ring R] [PartialOrder R] [StarRing R]

/-- A congruence `M S Mᴴ` of a positive definite matrix `S` vanishes only when `M` does: the
diagonal entry in row `i` is the quadratic form of `S` at the conjugate of the `i`-th row. -/
theorem mul_mul_conjTranspose_same_eq_zero_iff {S : Matrix n n R} (hS : S.PosDef)
    {M : Matrix m n R} : M * S * Mᴴ = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i j
  by_contra hij
  have hi : star (M i) ≠ 0 := fun h0 ↦ hij <| by
    simpa using congr_fun (star_eq_zero.mp h0) j
  have hdiag := congr_fun (congr_fun h i) i
  rw [mul_mul_apply] at hdiag
  have hpos := hS.dotProduct_mulVec_pos hi
  rw [star_star] at hpos
  have hrow : (Mᴴ)ᵀ i = star (M i) := by ext; simp
  rw [hrow] at hdiag
  simp [hdiag] at hpos

/-- The quadratic form `star w ⬝ᵥ S *ᵥ w` of a positive definite matrix `S` vanishes only at
`w = 0`. -/
theorem dotProduct_mulVec_eq_zero_iff {S : Matrix n n R} (hS : S.PosDef) {w : n → R} :
    star w ⬝ᵥ S *ᵥ w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ by_contra fun hw ↦ ?_, fun h ↦ by simp [h]⟩
  exact (hS.dotProduct_mulVec_pos hw).ne' h

end MulMulConjTranspose

/-- If `P` is positive definite and `R` positive semidefinite, the information matrix
`P⁻¹ + Cᴴ R⁻¹ C` is positive definite. -/
theorem inv_add_conjTranspose_mul_inv_mul {m n K : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Field K] [PartialOrder K] [StarRing K] [AddLeftMono K]
    {P : Matrix n n K} (hP : P.PosDef) {R : Matrix m m K} (hR : R.PosSemidef)
    (C : Matrix m n K) : (P⁻¹ + Cᴴ * R⁻¹ * C).PosDef :=
  hP.inv.add_posSemidef (hR.inv.conjTranspose_mul_mul_same C)

end Matrix.PosDef

namespace Matrix.PosSemidef

/-- Over a ring with trivial star, a congruence `M S Mᵀ` of a positive semidefinite matrix `S` is
positive semidefinite: this is `Matrix.PosSemidef.mul_mul_conjTranspose_same` with `Mᴴ = Mᵀ`. -/
theorem mul_mul_transpose_same {m n R : Type*} [Fintype n] [Ring R] [PartialOrder R]
    [StarRing R] [TrivialStar R] {S : Matrix n n R} (hS : S.PosSemidef) (M : Matrix m n R) :
    (M * S * Mᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same M

end Matrix.PosSemidef
