/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# `U(n) = Circle · SU(n)`

The determinant of a complex unitary matrix has modulus one, and every point of the circle has a
`card n`-th root there, so a unitary matrix can be rescaled by a scalar of modulus one until its
determinant is one: the unitary group is the product of the scalars of modulus one with the special
unitary group. Rescaling by a scalar of modulus one keeps a matrix unitary, so nothing is lost.

## Main results

* `Matrix.exists_circle_smul_mem_specialUnitaryGroup`: every complex unitary matrix becomes
  special unitary after multiplication by a suitable scalar of modulus one.
* `Matrix.circle_smul_one_mem_specialUnitaryGroup_iff`: the scalar matrix `ζ I`, for `ζ` on the
  circle, is special unitary exactly when `ζ` is a `card n`-th root of unity.
* `Matrix.mem_unitaryGroup_of_star_mul_self_eq_scalar`: over `ℝ` or `ℂ`, a matrix `A` for which
  `Aᴴ A` is a scalar matrix and `‖det A‖ = 1` is unitary. This turns conditions that determine a
  matrix only up to a scalar factor, such as those coming from its action on a projective space,
  into unitarity.
* `Matrix.mem_unitaryGroup_of_transpose_mul_map_star_eq_scalar`: the same with the conjugate on the
  other factor, for a matrix `A` for which `Aᵀ conj(A)` is a scalar matrix.
* `Matrix.inv_sqrt_smul_mem_unitaryGroup_of_mul_conjTranspose_eq`: a matrix `A` over `ℝ` or `ℂ`
  with `A Aᴴ = r • 1` for a positive real number `r` becomes unitary after division by `√r`.
* `Matrix.forall_sq_norm_add_sq_norm_eq_iff_mem_unitaryGroup`: a complex `2 × 2` matrix is
  unitary exactly when it preserves the Hermitian norm of every vector `(z, 1)`.
* `Matrix.mem_unitaryGroup_iff_of_unique`: a `1 × 1` matrix over `ℝ` or `ℂ` is unitary exactly
  when its entry has norm one.
* `Matrix.star_mul_self_eq_one_of_mem_unitaryGroup`: an eigenvalue `α` of a unitary matrix over
  `ℝ` or `ℂ` has modulus one, `star α * α = 1`.
* `Matrix.star_dotProduct_eq_zero_of_mem_unitaryGroup`: eigenvectors of a unitary matrix over
  `ℝ` or `ℂ` for distinct eigenvalues are orthogonal for the Hermitian dot product.
* `Matrix.sum_norm_sq_mulVec_of_mem_unitaryGroup`: Parseval's identity, a unitary matrix over `ℝ`
  or `ℂ` preserves the squared Euclidean norm `∑ i, ‖v i‖ ^ 2`.
* `Matrix.UnitaryGroup.transpose_mul_map_star`: the inverse of the transpose of a unitary matrix
  `U` is its entrywise conjugate, `Uᵀ conj(U) = 1`.


## Main definitions

* `Matrix.UnitaryGroup.detCircle`: the determinant of a complex unitary matrix, as a continuous
  group morphism `U(n) →* Circle`. It is multiplicative on block-diagonal sums
  (`Matrix.UnitaryGroup.detCircle_sum`) and inverted by complex conjugation of the entries
  (`Matrix.UnitaryGroup.detCircle_map_star`). Its kernel is the special unitary group
  (`Matrix.UnitaryGroup.mem_ker_detCircle_iff_mem_specialUnitaryGroup`), a closed subgroup of
  `U(n)` (`Matrix.UnitaryGroup.isClosed_ker_detCircle`).
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Recognizing unitary matrices.** If `Aᴴ A` is a scalar matrix and the determinant of `A` has
norm one, then `A` is unitary: the scalar is the squared norm of a column of `A`, a nonnegative
real number whose `card n`-th power is `‖det A‖ ^ 2 = 1`. -/
theorem mem_unitaryGroup_of_star_mul_self_eq_scalar {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    {u : 𝕜} (hdet : ‖A.det‖ = 1) (h : star A * A = scalar n u) :
    A ∈ unitaryGroup n 𝕜 := by
  rw [mem_unitaryGroup_iff', h]
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  obtain ⟨i⟩ := id hn
  -- The scalar is the squared norm of the `i`-th column of `A`.
  have hu : u = ((∑ k, ‖A k i‖ ^ 2 : ℝ) : 𝕜) := by
    have hii := congrFun (congrFun h i) i
    rw [Matrix.mul_apply, scalar_apply, diagonal_apply_eq] at hii
    simp only [star_apply] at hii
    rw [← hii]
    push_cast
    exact Finset.sum_congr rfl fun k _ => RCLike.conj_mul (A k i)
  -- Its `card n`-th power is `‖det A‖ ^ 2 = 1`.
  have hpow : (∑ k, ‖A k i‖ ^ 2) ^ Fintype.card n = 1 := by
    have hd := congrArg det h
    simp only [det_mul, star_eq_conjTranspose, det_conjTranspose, RCLike.star_def,
      RCLike.conj_mul, hdet, RCLike.ofReal_one, one_pow, scalar_apply, det_diagonal,
      Finset.prod_const, Finset.card_univ, hu] at hd
    exact_mod_cast hd.symm
  rw [hu, (pow_eq_one_iff_of_nonneg (a := ∑ k, ‖A k i‖ ^ 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    Fintype.card_ne_zero).mp hpow]
  simp

/-- **Recognizing unitary matrices, with the conjugate on the right.** If `Aᵀ conj(A)` is a scalar
matrix and the determinant of `A` has norm one, then `A` is unitary. -/
theorem mem_unitaryGroup_of_transpose_mul_map_star_eq_scalar {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n 𝕜} {u : 𝕜} (hdet : ‖A.det‖ = 1) (h : Aᵀ * A.map star = scalar n u) :
    A ∈ unitaryGroup n 𝕜 := by
  refine mem_unitaryGroup_of_star_mul_self_eq_scalar (u := u) hdet ?_
  have h' := (transpose_mul_mul_map_star_eq_iff A 1 (scalar n u)).1 (by rw [Matrix.mul_one, h])
  simpa [star_eq_conjTranspose] using h'

/-- **Normalizing a matrix with orthogonal rows of a common length.** If `A Aᴴ = r • 1` for a
positive real number `r`, then `A / √r` is unitary. -/
theorem inv_sqrt_smul_mem_unitaryGroup_of_mul_conjTranspose_eq {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n 𝕜} {r : ℝ} (hr : 0 < r) (h : A * Aᴴ = (r : 𝕜) • 1) :
    ((√r : ℝ) : 𝕜)⁻¹ • A ∈ unitaryGroup n 𝕜 := by
  -- The scalar `(√r)⁻¹` is real, so it is its own conjugate, and `(√r)⁻¹ ^ 2 * r = 1`.
  have hscalar : ((√r : ℝ) : 𝕜)⁻¹ * star ((√r : ℝ) : 𝕜)⁻¹ * (r : 𝕜) = 1 := by
    rw [star_inv₀, RCLike.star_def, RCLike.conj_ofReal, ← sq, ← RCLike.ofReal_inv]
    simpa only [RCLike.algebraMap_eq_ofReal] using Real.map_inv_sqrt_sq_mul (algebraMap ℝ 𝕜) hr
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, smul_mul_smul_comm, h,
    smul_smul, hscalar, one_smul]

open ComplexConjugate in
/-- **Recognizing `2 × 2` unitary matrices.** A complex matrix `!![a, b; c, d]` is unitary exactly
when `|a z + b|² + |c z + d|² = |z|² + 1` for every `z`, that is, when it preserves the Hermitian
norm of every vector `(z, 1)`. -/
theorem forall_sq_norm_add_sq_norm_eq_iff_mem_unitaryGroup (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ z : ℂ, ‖A 0 0 * z + A 0 1‖ ^ 2 + ‖A 1 0 * z + A 1 1‖ ^ 2 = ‖z‖ ^ 2 + 1) ↔
      A ∈ unitaryGroup (Fin 2) ℂ := by
  -- Unitarity says that the columns `(a, c)` and `(b, d)` are orthonormal.
  rw [mem_unitaryGroup_iff', ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Complex.star_def, Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, one_ne_zero]
  -- In complex form the identity reads `(conj a conj z + conj b) (a z + b) + ⋯ = conj z z + 1`.
  have key (z : ℂ) : ‖A 0 0 * z + A 0 1‖ ^ 2 + ‖A 1 0 * z + A 1 1‖ ^ 2 = ‖z‖ ^ 2 + 1 ↔
      (conj (A 0 0) * conj z + conj (A 0 1)) * (A 0 0 * z + A 0 1) +
        (conj (A 1 0) * conj z + conj (A 1 1)) * (A 1 0 * z + A 1 1) = conj z * z + 1 := by
    rw [← Complex.ofReal_inj]
    push_cast
    simp only [← Complex.conj_mul', map_add, map_mul]
  simp only [key]
  generalize A 0 0 = a
  generalize A 0 1 = b
  generalize A 1 0 = c
  generalize A 1 1 = d
  constructor
  · -- Evaluate at `z = 0, 1, -1, i` and compare.
    intro h
    have h0 := h 0
    have h1 := h 1
    have hm1 := h (-1)
    have hI := h Complex.I
    simp only [map_zero, map_one, map_neg, Complex.conj_I, mul_zero, zero_add, mul_one,
      mul_neg] at h0 h1 hm1 hI
    have h01 : conj a * b + conj c * d = 0 := by
      linear_combination (h1 - hm1) / 4 + Complex.I / 2 * hI - Complex.I / 4 * (h1 + hm1) +
        ((conj a * b + conj c * d - conj b * a - conj d * c) / 2 +
          Complex.I / 2 * (conj a * a + conj c * c - 1)) * Complex.I_sq
    refine ⟨⟨by linear_combination (h1 + hm1) / 2 - h0, h01⟩, ?_, h0⟩
    simpa [mul_comm] using congrArg conj h01
  · rintro ⟨⟨h00, h01⟩, h10, h11⟩ z
    linear_combination (conj z * z) * h00 + conj z * h01 + z * h10 + h11

/-- **Recognizing `1 × 1` unitary matrices.** A matrix with a single entry is unitary exactly when
that entry has norm one. -/
theorem mem_unitaryGroup_iff_of_unique {𝕜 : Type*} [RCLike 𝕜] [Unique n] {A : Matrix n n 𝕜} :
    A ∈ unitaryGroup n 𝕜 ↔ ‖A default default‖ = 1 := by
  suffices (‖A default default‖ : 𝕜) ^ 2 = 1 ↔ ‖A default default‖ = 1 by
    simpa [mem_unitaryGroup_iff', ← Matrix.ext_iff, Unique.forall_iff, Matrix.mul_apply,
      RCLike.conj_mul]
  norm_cast
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero

open scoped ComplexOrder in
/-- An eigenvalue of a unitary matrix over `ℝ` or `ℂ` has modulus one: if `A x = α x` for a
nonzero vector `x`, then `star α * α = 1`. -/
theorem star_mul_self_eq_one_of_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : A ∈ unitaryGroup n 𝕜) {x : n → 𝕜} {α : 𝕜} (hx : A *ᵥ x = α • x) (hx0 : x ≠ 0) :
    star α * α = 1 := by
  have keyx := star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup hA x x
  rw [hx, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at keyx
  exact mul_right_cancel₀ (dotProduct_star_self_eq_zero.not.mpr hx0)
    (by rw [one_mul, mul_assoc, keyx])

/-- Eigenvectors of a unitary matrix for distinct eigenvalues are orthogonal for the Hermitian
dot product. -/
theorem star_dotProduct_eq_zero_of_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : A ∈ unitaryGroup n 𝕜) {x y : n → 𝕜} {α β : 𝕜} (hx : A *ᵥ x = α • x)
    (hy : A *ᵥ y = β • y) (hαβ : α ≠ β) : star x ⬝ᵥ y = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hαα := star_mul_self_eq_one_of_mem_unitaryGroup hA hx hx0
  have key := star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup hA x y
  rw [hx, hy, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at key
  by_contra hxy
  have hαβ' : star α * β = 1 := mul_right_cancel₀ hxy (by rw [one_mul, mul_assoc, key])
  apply hαβ
  calc α = α * (star α * β) := by rw [hαβ', mul_one]
    _ = (star α * α) * β := by ring
    _ = β := by rw [hαα, one_mul]

/-- **Parseval's identity for a unitary matrix.** A unitary matrix over `ℝ` or `ℂ` preserves the
squared Euclidean norm `∑ i, ‖v i‖ ^ 2` of every vector `v`. -/
theorem sum_norm_sq_mulVec_of_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : A ∈ unitaryGroup n 𝕜) (v : n → 𝕜) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [ofReal_sum_norm_sq_eq_dotProduct_star_self, ofReal_sum_norm_sq_eq_dotProduct_star_self,
    star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup hA]

/-- `U(n) = Circle · SU(n)`: every complex unitary matrix becomes special unitary after
multiplication by a suitable scalar of modulus one. The scalar is a `card n`-th root of the inverse
of the determinant, which has modulus one; the root is taken through `Circle.exp`. -/
theorem exists_circle_smul_mem_specialUnitaryGroup (U : unitaryGroup n ℂ) :
    ∃ c : Circle, (c : ℂ) • (U : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ := by
  -- Rescaling by a scalar of modulus one keeps the matrix unitary, whatever the scalar.
  have hunit (c : Circle) : (c : ℂ) • (U : Matrix n n ℂ) ∈ unitaryGroup n ℂ :=
    Unitary.smul_mem_of_mem c.coe_mem_unitary U.property
  rcases isEmpty_or_nonempty n with hn | hn
  · -- With no indices at all every determinant is one and there is nothing to rescale.
    exact ⟨1, mem_specialUnitaryGroup_iff.mpr ⟨hunit 1, det_isEmpty⟩⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (⟨(U : Matrix n n ℂ).det,
    mem_sphere_zero_iff_norm.mpr (CStarRing.norm_of_mem_unitary (det_of_mem_unitary U.property))⟩ :
      Circle)
  refine ⟨Circle.exp (-(θ / Fintype.card n)), mem_specialUnitaryGroup_iff.mpr ⟨hunit _, ?_⟩⟩
  -- `c ^ card n` is the inverse of the determinant, viewed as a point of the circle.
  rw [det_smul, ← Circle.coe_pow, ← Circle.exp_natCast_mul, mul_neg,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Circle.exp_neg,
    Circle.coe_inv, hθ]
  exact inv_mul_cancel₀ (Circle.coe_ne_zero _)

/-- The scalar matrix `ζ I`, for `ζ` on the circle, is special unitary exactly when `ζ` is a
`card n`-th root of unity: it is always unitary, and its determinant is `ζ ^ card n`. -/
theorem circle_smul_one_mem_specialUnitaryGroup_iff {ζ : Circle} :
    (ζ : ℂ) • (1 : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ ↔ ζ ^ Fintype.card n = 1 := by
  rw [mem_specialUnitaryGroup_iff, det_smul, det_one, mul_one, ← Circle.coe_pow,
    Circle.coe_eq_one, and_iff_right_iff_imp]
  exact fun _ ↦ Unitary.smul_mem_of_mem ζ.coe_mem_unitary (one_mem _)

end Matrix

namespace Matrix.UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of a complex unitary matrix, as a point of the unit circle. -/
noncomputable def detCircle : unitaryGroup n ℂ →* Circle where
  toFun U := ⟨(U : Matrix n n ℂ).det,
    mem_sphere_zero_iff_norm.2 (CStarRing.norm_of_mem_unitary (det_of_mem_unitary U.property))⟩
  map_one' := Circle.ext det_one
  map_mul' U V := Circle.ext (det_mul (U : Matrix n n ℂ) V)

/-- The point of the circle given by a unitary matrix is its determinant. -/
@[simp]
theorem coe_detCircle (U : unitaryGroup n ℂ) : (detCircle U : ℂ) = (U : Matrix n n ℂ).det :=
  (rfl)

/-- The determinant of a unitary matrix depends continuously on the matrix. -/
theorem continuous_detCircle : Continuous (detCircle : unitaryGroup n ℂ → Circle) :=
  Continuous.subtype_mk (continuous_subtypeVal.matrix_det) _

/-- A unitary matrix lies in the kernel of the determinant exactly when its determinant is `1`. -/
theorem mem_ker_detCircle_iff {U : unitaryGroup n ℂ} :
    U ∈ (detCircle : unitaryGroup n ℂ →* Circle).ker ↔ (U : Matrix n n ℂ).det = 1 := by
  rw [MonoidHom.mem_ker, ← Circle.coe_eq_one, coe_detCircle]

/-- The kernel of the determinant of `U(n)` is the special unitary group `SU(n)`. -/
theorem mem_ker_detCircle_iff_mem_specialUnitaryGroup {U : unitaryGroup n ℂ} :
    U ∈ (detCircle : unitaryGroup n ℂ →* Circle).ker ↔
      (U : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ := by
  rw [mem_ker_detCircle_iff, mem_specialUnitaryGroup_iff, and_iff_right U.property]

/-- The special unitary group, the kernel of the determinant, is closed in `U(n)`. -/
theorem isClosed_ker_detCircle :
    IsClosed ((detCircle : unitaryGroup n ℂ →* Circle).ker : Set (unitaryGroup n ℂ)) :=
  isClosed_singleton.preimage continuous_detCircle

/-- The transpose of a unitary matrix is unitary, with inverse its entrywise conjugate:
`Uᵀ conj(U) = 1`. -/
theorem transpose_mul_map_star {α : Type*} [CommRing α] [StarRing α] (U : unitaryGroup n α) :
    (U : Matrix n n α)ᵀ * (U : Matrix n n α).map star = 1 := by
  simpa [transpose_inv_eq_map_star] using
    congrArg Subtype.val (mul_inv_cancel (UnitaryGroup.transpose U))

section Sum

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The block-diagonal sum of unitary matrices depends continuously on the two blocks. -/
theorem continuous_sum {α : Type*} [CommRing α] [StarRing α] [TopologicalSpace α] :
    Continuous (sum : unitaryGroup n α × unitaryGroup m α →* unitaryGroup (n ⊕ m) α) := by
  refine continuous_induced_rng.2 ?_
  simpa only [Function.comp_def, coe_sum] using
    Continuous.matrix_fromBlocks (continuous_subtypeVal.comp continuous_fst) continuous_const
      continuous_const (continuous_subtypeVal.comp continuous_snd)

/-- The determinant of a block-diagonal sum of unitary matrices is the product of the
determinants. -/
@[simp]
theorem detCircle_sum (p : unitaryGroup n ℂ × unitaryGroup m ℂ) :
    detCircle (sum p) = detCircle p.1 * detCircle p.2 := by
  refine Circle.ext ?_
  rw [Circle.coe_mul, coe_detCircle, coe_detCircle, coe_detCircle, coe_sum]
  exact det_fromBlocks_zero₂₁ _ _ _

/-- The block-diagonal embedding of a family of unitary matrices depends continuously on the
blocks. -/
theorem continuous_blockDiagonal {α : Type*} [CommRing α] [StarRing α] [TopologicalSpace α]
    {o : Type*} [Fintype o] [DecidableEq o] :
    Continuous (blockDiagonal : (o → unitaryGroup n α) →* unitaryGroup (n × o) α) := by
  refine continuous_induced_rng.2 ?_
  simpa only [Function.comp_def, coe_blockDiagonal_apply] using
    Continuous.matrix_blockDiagonal <| continuous_pi fun k ↦
      continuous_subtypeVal.comp (continuous_apply k)

end Sum

/-! ### Complex conjugation -/

/-- Conjugating the entries of a unitary matrix (`Matrix.UnitaryGroup.map_star`) is continuous. -/
theorem continuous_map_star {α : Type*} [CommRing α] [StarRing α] [TopologicalSpace α]
    [ContinuousStar α] : Continuous (map_star : unitaryGroup n α → unitaryGroup n α) :=
  Continuous.subtype_mk (continuous_subtypeVal.matrix_map continuous_star) _

/-- The determinant of the complex conjugate of a unitary matrix is the inverse of its
determinant. -/
@[simp]
theorem detCircle_map_star (U : unitaryGroup n ℂ) : detCircle (map_star U) = (detCircle U)⁻¹ := by
  refine Circle.ext ?_
  rw [coe_detCircle, map_star_coe, map_star_eq_map_starRingEnd, Circle.coe_inv_eq_conj,
    coe_detCircle, RingHom.map_det, RingHom.mapMatrix_apply]

end Matrix.UnitaryGroup
