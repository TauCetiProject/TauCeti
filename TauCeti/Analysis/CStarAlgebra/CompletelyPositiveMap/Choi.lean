/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic.TFAE
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.Kraus
public import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Choi's criterion for complete positivity

For a complex-linear map `φ : M_n(ℂ) → M_m(ℂ)`, with `M_n(ℂ) = CStarMatrix n n ℂ`, Choi's theorem
says that the following are equivalent:

* `φ` is completely positive;
* `φ` is `n`-positive, where `n` is the number of rows of the input matrices;
* the Choi matrix `[φ(e_ij)]_ij`, flattened to an `(n × m) × (n × m)` matrix by
  `TauCeti.choiMatrix`, is positive semidefinite;
* `φ` is a Kraus map `a ↦ ∑ k, (V k)ᴴ * a * V k` for some family `V : n × m → Matrix n m ℂ`.

The Choi matrix of a Kraus map is the Gram matrix of the vectorized transposes of its Kraus
operators. Hence `φ` is a Kraus map with Kraus operators indexed by `ι` exactly when its Choi
matrix is positive semidefinite of rank at most `Fintype.card ι`, so the least number of Kraus
operators of a completely positive map is the rank of its Choi matrix.

The criterion holds for maps `φ : M_n(ℂ) → B` into any C⋆-algebra `B`: the Choi matrix is then the
matrix `[φ(e_ij)]_ij` over `B`, and sending `φ` to it is a bijection from the completely positive
maps onto the positive matrices in `M_n(B)`.

## Main declarations

* `TauCeti.IsNPositive.posSemidef_choiMatrix`: an `n`-positive map has a positive semidefinite
  Choi matrix.
* `TauCeti.exists_krausMap_eq_iff`: Kraus decompositions with operators indexed by `ι` exist
  exactly when the Choi matrix is positive semidefinite of rank at most `Fintype.card ι`.
* `TauCeti.rank_choiMatrix_krausMap`: the rank of the Choi matrix of a Kraus map is the dimension
  of the span of its Kraus operators.
* `TauCeti.rank_choiMatrix_krausMap_eq_card_iff`: a Kraus family uses exactly as many operators
  as the rank of the Choi matrix when it is linearly independent.
* `LinearMap.isNPositive_choiMatrix_tfae`: Choi's theorem.
* `TauCeti.isNPositive_card_iff_map_matrixUnit_nonneg`: Choi's criterion for maps of `M_n(ℂ)` into
  any C⋆-algebra.
* `TauCeti.isNPositive_card_iff_forall_isNPositive`: an `n`-positive map of `M_n(ℂ)` into any
  C⋆-algebra is completely positive.
* `CompletelyPositiveMap.ofChoiMatrix`: the completely positive map `a ↦ ∑ aᵢⱼ yᵢⱼ` with a given
  positive Choi matrix `y`.
* `CompletelyPositiveMap.choiEquiv`: completely positive maps `M_n(ℂ) → B` are the same as positive
  matrices in `M_n(B)`.
* `CompletelyPositiveMap.exists_krausMap_eq`: a completely positive map has a Kraus decomposition
  with as many operators as the rank of its Choi matrix.

## Implementation notes

The block matrix `[e_ij]_ij` of matrix units is positive, being `n` times a rank-one projection.
Applying an `n`-positive map to it gives the Choi matrix, which is therefore positive. A positive
semidefinite Choi matrix is a Gram matrix
(`Matrix.posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self`), and unvectorizing the rows of its
Gram factor produces Kraus operators. Kraus maps are completely positive, which closes the cycle.

For an arbitrary codomain, factor a positive matrix over `B` as `y = z⋆z`. The quadratic forms of
`[∑ aᵢⱼ yᵢⱼ]`, for a positive matrix of matrices `a`, are sums over the rows of `z` of
expressions `∑ Pᵢⱼ vᵢ⋆ vⱼ` with `P` a positive scalar matrix.

## References

* M.-D. Choi, *Completely positive linear maps on complex matrices*, Linear Algebra and its
  Applications 10 (1975), 285–290, Theorems 1 and 2.
-/

public section

open scoped CStarAlgebra ComplexOrder Matrix
open CStarMatrix

variable {n m ι : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype ι]

namespace TauCeti

omit [Fintype n] [Fintype m] in
/-- Two linear maps of `M_n(ℂ)` into `M_m(ℂ)` with the same Choi matrix are equal. -/
@[simp]
theorem choiMatrix_ofMatrix_inj [Finite n] {φ ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ} :
    choiMatrix (ofMatrix.symm ∘ φ ∘ ofMatrix) = choiMatrix (ofMatrix.symm ∘ ψ ∘ ofMatrix) ↔
      φ = ψ := by
  let e : (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) ≃ₗ[ℂ] (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :=
    ofMatrixₗ.arrowCongr ofMatrixₗ
  -- Transport both maps to ordinary matrices, where `choiMatrix_inj` applies.
  have h (χ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
      ofMatrix.symm ∘ χ ∘ ofMatrix = ⇑(e.symm χ) := by
    funext X
    simp [e]
  rw [h, h, choiMatrix_inj, e.symm.injective.eq_iff]

/-- An `n`-positive map on `M_n(ℂ)`, `n` the number of rows, has a positive semidefinite Choi
matrix. -/
theorem IsNPositive.posSemidef_choiMatrix {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    (hφ : IsNPositive (Fintype.card n) φ) :
    (choiMatrix (ofMatrix.symm ∘ φ ∘ ofMatrix)).PosSemidef := by
  have h := hφ.map_cstarMatrix_nonneg_of_card_le le_rfl ofMatrix_of_matrixUnit_nonneg
  rw [← map_le_map_iff (compStarAlgEquiv ℂ n m ℂ), map_zero, nonneg_iff_posSemidef] at h
  convert h using 1
  ext p q
  simp [← ofMatrix_symm_matrixUnit]

/-- **Kraus decompositions.** A linear map `φ : M_n(ℂ) → M_m(ℂ)` is a Kraus map with Kraus operators
indexed by `ι` exactly when its Choi matrix is positive semidefinite of rank at most
`Fintype.card ι`. In particular the least number of Kraus operators of `φ` is the rank of its Choi
matrix. -/
theorem exists_krausMap_eq_iff {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ} :
    (∃ V : ι → Matrix n m ℂ, (Matrix.krausMap V).toLinearMap = φ) ↔
      (choiMatrix (ofMatrix.symm ∘ φ ∘ ofMatrix)).PosSemidef ∧
        (choiMatrix (ofMatrix.symm ∘ φ ∘ ofMatrix)).rank ≤ Fintype.card ι := by
  rw [Matrix.posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self]
  constructor
  · rintro ⟨V, rfl⟩
    exact ⟨_, (choiMatrix_krausMap V).trans
      (choiMatrix_krausMapLinearMap_eq_conjTranspose_mul_self V)⟩
  · rintro ⟨A, hA⟩
    -- Unvectorize the rows of the Gram factor `A` into the transposed Kraus operators.
    refine ⟨fun k => ((Matrix.vecLinearEquiv ℂ).symm (A k))ᵀ, choiMatrix_ofMatrix_inj.mp ?_⟩
    rw [CompletelyPositiveMap.coe_toLinearMap, choiMatrix_krausMap,
      choiMatrix_krausMapLinearMap_eq_conjTranspose_mul_self, hA]
    ext p q
    simp [Matrix.mul_apply]

/-- The rank of the Choi matrix of the Kraus map of `V : ι → Matrix n m ℂ` is the dimension of
the span of the Kraus operators `V k`. -/
theorem rank_choiMatrix_krausMap (V : ι → Matrix n m ℂ) :
    (choiMatrix (ofMatrix.symm ∘ Matrix.krausMap V ∘ ofMatrix)).rank =
      Module.finrank ℂ (Submodule.span ℂ (Set.range V)) := by
  rw [choiMatrix_krausMap, choiMatrix_krausMapLinearMap_eq_conjTranspose_mul_self,
    Matrix.rank_conjTranspose_mul_self, ← Matrix.finrank_span_range_row, Matrix.row_of]
  -- The rows of the Gram factor are the images of the Kraus operators under the linear
  -- equivalence `X ↦ Xᵀ.vec`.
  let e := (Matrix.transposeLinearEquiv n m ℂ ℂ).trans (Matrix.vecLinearEquiv (m := m) ℂ)
  have hrow : (fun k => (V k)ᵀ.vec) = e ∘ V := funext fun k => by simp [e]
  rw [hrow, Set.range_comp, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span,
    LinearEquiv.finrank_map_eq]

/-- The Choi matrix of the Kraus map of `V : ι → Matrix n m ℂ` has rank `Fintype.card ι`, the
least possible number of Kraus operators, exactly when the family `V` is linearly independent. -/
theorem rank_choiMatrix_krausMap_eq_card_iff (V : ι → Matrix n m ℂ) :
    (choiMatrix (ofMatrix.symm ∘ Matrix.krausMap V ∘ ofMatrix)).rank = Fintype.card ι ↔
      LinearIndependent ℂ V := by
  rw [rank_choiMatrix_krausMap, linearIndependent_iff_card_eq_finrank_span, eq_comm, Set.finrank]

/-- A linear map `φ : M_n(ℂ) → M_m(ℂ)` has a positive semidefinite Choi matrix exactly when it is
a Kraus map with `Fintype.card (n × m)` Kraus operators. -/
theorem posSemidef_choiMatrix_iff_exists_krausMap_eq
    {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ} :
    (choiMatrix (ofMatrix.symm ∘ φ ∘ ofMatrix)).PosSemidef ↔
      ∃ V : n × m → Matrix n m ℂ, (Matrix.krausMap V).toLinearMap = φ := by
  rw [exists_krausMap_eq_iff, and_iff_left (Matrix.rank_le_card_width _)]

/-- **Choi's theorem.** For a linear map `φ : M_n(ℂ) → M_m(ℂ)` the following are equivalent:
`φ` is completely positive; `φ` is `n`-positive, `n` the number of rows; the Choi matrix of `φ` is
positive semidefinite; `φ` is a Kraus map. -/
theorem _root_.LinearMap.isNPositive_choiMatrix_tfae
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    List.TFAE [∀ k, IsNPositive k φ, IsNPositive (Fintype.card n) φ,
      (choiMatrix (ofMatrix.symm ∘ φ ∘ ofMatrix)).PosSemidef,
      ∃ V : n × m → Matrix n m ℂ, (Matrix.krausMap V).toLinearMap = φ] := by
  tfae_have 1 → 2 := fun h => h _
  tfae_have 2 → 3 := IsNPositive.posSemidef_choiMatrix
  tfae_have 3 ↔ 4 := posSemidef_choiMatrix_iff_exists_krausMap_eq
  tfae_have 4 → 1 := by
    rintro ⟨V, rfl⟩
    exact (Matrix.krausMap V).isNPositive
  tfae_finish

section Codomain

/-! ### Arbitrary codomain

For a linear map `φ : M_n(ℂ) → B` into any C⋆-algebra, the Choi matrix is the matrix `[φ(e_ij)]_ij`
over `B`, that is `(ofMatrix (Matrix.of matrixUnit)).map φ : CStarMatrix n n B`. -/

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

omit [DecidableEq n] in
/-- The map `a ↦ ∑ aᵢⱼ yᵢⱼ` of `M_n(ℂ)` defined by a positive matrix `y` over a C⋆-algebra is
completely positive. -/
private theorem map_sum_sum_smul_nonneg {y : CStarMatrix n n B} (hy : 0 ≤ y) {k : ℕ}
    {M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)} (hM : 0 ≤ M) :
    0 ≤ M.map fun a => ∑ i, ∑ j, a i j • y i j := by
  obtain ⟨z, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy
  refine nonneg_iff_forall_sum_nonneg.mpr fun w => ?_
  have hP : 0 ≤ compStarAlgEquiv ℂ (Fin k) n ℂ M := map_nonneg _ hM
  -- The quadratic form at `w` is a sum over the rows `r` of `z` of scalar quadratic forms.
  have key : ∑ p, ∑ q, star (w p) * (M.map fun a => ∑ i, ∑ j, a i j • (star z * z) i j) p q * w q =
      ∑ r, ∑ a : Fin k × n, ∑ b : Fin k × n, compStarAlgEquiv ℂ (Fin k) n ℂ M a b •
        (star (z r a.2 * w a.1) * (z r b.2 * w b.1)) := by
    simp only [Fintype.sum_prod_type, compStarAlgEquiv_apply, map_apply, CStarMatrix.mul_apply,
      star_apply, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, star_mul, mul_smul_comm,
      smul_mul_assoc, mul_assoc]
    -- `T p q i j r` is the common summand, with block indices `p, q` and matrix indices `i, j`.
    let T (p q : Fin k) (i j r : n) : B :=
      M p q i j • (star (w p) * (star (z r i) * (z r j * w q)))
    calc ∑ p, ∑ q, ∑ i, ∑ j, ∑ r, T p q i j r
        = ∑ p, ∑ q, ∑ i, ∑ r, ∑ j, T p q i j r :=
          Fintype.sum_congr _ _ fun p => Fintype.sum_congr _ _ fun q =>
            Fintype.sum_congr _ _ fun i => Finset.sum_comm
      _ = ∑ p, ∑ q, ∑ r, ∑ i, ∑ j, T p q i j r :=
          Fintype.sum_congr _ _ fun p => Fintype.sum_congr _ _ fun q => Finset.sum_comm
      _ = ∑ p, ∑ r, ∑ q, ∑ i, ∑ j, T p q i j r :=
          Fintype.sum_congr _ _ fun p => Finset.sum_comm
      _ = ∑ r, ∑ p, ∑ q, ∑ i, ∑ j, T p q i j r := Finset.sum_comm
      _ = ∑ r, ∑ p, ∑ i, ∑ q, ∑ j, T p q i j r :=
          Fintype.sum_congr _ _ fun r => Fintype.sum_congr _ _ fun p => Finset.sum_comm
  rw [key]
  exact Finset.sum_nonneg fun r _ => sum_smul_star_mul_nonneg hP _

end Codomain

end TauCeti

namespace CompletelyPositiveMap

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

omit [DecidableEq n] in
/-- **The completely positive map with a given Choi matrix**: for a positive matrix `y` over a
C⋆-algebra `B`, the map `M_n(ℂ) → B`, `a ↦ ∑ aᵢⱼ yᵢⱼ`, which sends `e_ij` to `yᵢⱼ`. -/
def ofChoiMatrix (y : CStarMatrix n n B) (hy : 0 ≤ y) : CStarMatrix n n ℂ →CP B where
  toFun a := ∑ i, ∑ j, a i j • y i j
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, smul_smul]
  map_cstarMatrix_nonneg' _ _ hM := TauCeti.map_sum_sum_smul_nonneg hy hM

omit [DecidableEq n] in
theorem ofChoiMatrix_apply (y : CStarMatrix n n B) (hy : 0 ≤ y) (a : CStarMatrix n n ℂ) :
    ofChoiMatrix y hy a = ∑ i, ∑ j, a i j • y i j :=
  (rfl)

@[simp]
theorem ofChoiMatrix_matrixUnit (y : CStarMatrix n n B) (hy : 0 ≤ y) (i j : n) :
    ofChoiMatrix y hy (matrixUnit i j) = y i j := by
  simp [ofChoiMatrix_apply, matrixUnit_apply, ite_and, ite_smul]

/-- The value at `1` of the completely positive map with Choi matrix `y` is the trace of `y`. -/
@[simp]
theorem ofChoiMatrix_one (y : CStarMatrix n n B) (hy : 0 ≤ y) :
    ofChoiMatrix y hy 1 = ∑ i, y i i := by
  simp [ofChoiMatrix_apply, CStarMatrix.one_apply, ite_smul]

end CompletelyPositiveMap

namespace TauCeti

section Codomain

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A linear map with positive Choi matrix is the completely positive map with that Choi matrix. -/
private theorem toLinearMap_ofChoiMatrix_map {φ : CStarMatrix n n ℂ →ₗ[ℂ] B}
    (h : 0 ≤ (ofMatrix (Matrix.of matrixUnit)).map φ) :
    (CompletelyPositiveMap.ofChoiMatrix _ h).toLinearMap = φ := by
  refine LinearMap.ext fun a => ?_
  simp [CompletelyPositiveMap.ofChoiMatrix_apply, map_eq_sum_smul_matrixUnit φ a]

/-- **Choi's criterion for an arbitrary codomain.** A linear map `φ : M_n(ℂ) → B` into a C⋆-algebra
is `n`-positive, `n` the number of rows, exactly when its Choi matrix `[φ(e_ij)]_ij ∈ M_n(B)` is
positive. -/
theorem isNPositive_card_iff_map_matrixUnit_nonneg {φ : CStarMatrix n n ℂ →ₗ[ℂ] B} :
    IsNPositive (Fintype.card n) φ ↔ 0 ≤ (ofMatrix (Matrix.of matrixUnit)).map φ :=
  ⟨fun h => h.map_cstarMatrix_nonneg_of_card_le le_rfl ofMatrix_of_matrixUnit_nonneg,
    fun h => toLinearMap_ofChoiMatrix_map h ▸ CompletelyPositiveMap.isNPositive _ _⟩

omit [DecidableEq n] in
/-- A linear map of `M_n(ℂ)` into a C⋆-algebra that is `n`-positive, `n` the number of rows, is
completely positive. -/
theorem isNPositive_card_iff_forall_isNPositive {φ : CStarMatrix n n ℂ →ₗ[ℂ] B} :
    IsNPositive (Fintype.card n) φ ↔ ∀ k, IsNPositive k φ := by
  classical
  exact ⟨fun h k => toLinearMap_ofChoiMatrix_map (isNPositive_card_iff_map_matrixUnit_nonneg.mp h) ▸
    CompletelyPositiveMap.isNPositive _ k, fun h => h _⟩

end Codomain

/-- A linear map of `M_n(ℂ)` is `n`-positive, `n` the number of rows, exactly when its Choi matrix
is positive semidefinite. -/
theorem isNPositive_card_iff_posSemidef_choiMatrix
    {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ} :
    IsNPositive (Fintype.card n) φ ↔ (choiMatrix (ofMatrix.symm ∘ φ ∘ ofMatrix)).PosSemidef :=
  φ.isNPositive_choiMatrix_tfae.out 2 3

end TauCeti

namespace CompletelyPositiveMap

section Codomain

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **Choi's correspondence.** Sending a completely positive map `φ : M_n(ℂ) → B` to its Choi matrix
`[φ(e_ij)]_ij` is a bijection onto the positive matrices over `B`. -/
def choiEquiv : (CStarMatrix n n ℂ →CP B) ≃ {y : CStarMatrix n n B // 0 ≤ y} where
  toFun φ := ⟨(ofMatrix (Matrix.of matrixUnit)).map φ,
    TauCeti.isNPositive_card_iff_map_matrixUnit_nonneg.mp (φ.isNPositive _)⟩
  invFun y := ofChoiMatrix y.val y.property
  left_inv φ := by
    exact DFunLike.ext _ _ fun a => by simp [ofChoiMatrix_apply, map_eq_sum_smul_matrixUnit φ a]
  right_inv y := by
    ext i j
    simp

@[simp]
theorem coe_choiEquiv_apply (φ : CStarMatrix n n ℂ →CP B) (i j : n) :
    (choiEquiv φ : CStarMatrix n n B) i j = φ (matrixUnit i j) :=
  (rfl)

/-- The trace of the Choi matrix of `φ` is `φ 1`. -/
theorem sum_choiEquiv_apply_self (φ : CStarMatrix n n ℂ →CP B) :
    ∑ i, (choiEquiv φ : CStarMatrix n n B) i i = φ 1 := by
  simp [← sum_matrixUnit_self, map_sum]

@[simp]
theorem choiEquiv_symm_apply (y : {y : CStarMatrix n n B // 0 ≤ y}) :
    choiEquiv.symm y = ofChoiMatrix y.val y.property :=
  (rfl)

end Codomain

/-- The Choi matrix of a completely positive map of `M_n(ℂ)` is positive semidefinite. -/
theorem posSemidef_choiMatrix (φ : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ) :
    (TauCeti.choiMatrix (ofMatrix.symm ∘ φ ∘ ofMatrix)).PosSemidef :=
  (φ.isNPositive _).posSemidef_choiMatrix

/-- **Kraus decomposition** of a completely positive map `φ : M_n(ℂ) → M_m(ℂ)`, with as many
Kraus operators as the rank of its Choi matrix; by `TauCeti.exists_krausMap_eq_iff` no Kraus
decomposition of `φ` has fewer. -/
theorem exists_krausMap_eq (φ : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ) :
    ∃ V : Fin (TauCeti.choiMatrix (ofMatrix.symm ∘ φ ∘ ofMatrix)).rank → Matrix n m ℂ,
      Matrix.krausMap V = φ := by
  obtain ⟨V, hV⟩ := TauCeti.exists_krausMap_eq_iff (φ := φ.toLinearMap)
    (ι := Fin (TauCeti.choiMatrix (ofMatrix.symm ∘ φ ∘ ofMatrix)).rank) |>.mpr
    ⟨φ.posSemidef_choiMatrix, (Fintype.card_fin _).ge⟩
  exact ⟨V, DFunLike.ext _ _ fun a => by simpa using LinearMap.congr_fun hV a⟩

end CompletelyPositiveMap
