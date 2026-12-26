/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Data.Fin.VecResize
public import TauCeti.LinearAlgebra.Matrix.CornerBlockSucc
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import TauCeti.Algebra.BigOperators.Fin
-- `Matrix.dvd_dotProduct_mulVec_of_dvd_vecMul`, used only in the proof of
-- `Matrix.CongruenceObstruction.not_exists_mulVec_eq`.
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Linear equations through a rectangular diagonal factorization

Let `M` be a matrix over a semiring `R`, and let invertible matrices `U` and `V` bring it to a
matrix `D = U * M * V`. Then `a ↦ V⁻¹ *ᵥ a` identifies the solutions of `M *ᵥ a = t` with those
of `D *ᵥ y = U *ᵥ t`. When `D` is rectangular diagonal, the second equation is solved row by row.
This file records the resulting solvability criterion, the row congruences that obstruct
solutions, and, over a commutative semiring without zero divisors, linear parameterizations of
the kernels of `D` and `M` by the free coordinates of `D`.

The integer certificates in `TauCeti.LinearAlgebra.Matrix.RectangularDiagonal.Certificate` check
such a factorization for a supplied integer matrix. Existence of diagonalizations of square
matrices over principal ideal domains is in
`TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal`, and existence of such factorizations for
rectangular matrices over a ring with total divisibility is
`Matrix.exists_isRectDiag_smith_normal_form_of_preValuationRing` in
`TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Basic`. Here `rectDiag` and `IsRectDiag` extend
`Matrix.diag` and `Matrix.IsDiag` to rectangular matrices over any ring; the construction
`Matrix.rectDiagonal` in
`TauCeti.Analysis.Matrix.SingularValues.Decomposition` builds rectangular diagonal matrices with
real entries.

## Main definitions

* `Matrix.rectDiag D`: the entries `D i i` of a rectangular matrix `D`, and `0` on the
  rows without a diagonal column.
* `Matrix.IsRectDiag D`: every entry of `D` off the main diagonal vanishes.
* `Matrix.GLFactorization M`: invertible matrices `U`, `V` and a matrix `D` with `D = U * M * V`.
* `Matrix.CongruenceObstruction M t`: a row vector `c` and a modulus `d` such that `d` divides
  every entry of `c ᵥ* M` but not `c ⬝ᵥ t`.

## Main results

* `Matrix.GLFactorization.solutionEquiv`: the solutions of `M *ᵥ a = t` correspond to the
  solutions of `D *ᵥ y = U *ᵥ t`.
* `Matrix.CongruenceObstruction.not_exists_mulVec_eq`: an obstruction excludes every solution.
* `Matrix.GLFactorization.exists_mulVec_eq_iff`: if `D` is rectangular diagonal, then
  `M *ᵥ a = t` is solvable iff `rectDiag D i` divides `(U *ᵥ t) i` for every `i`.
* `Matrix.GLFactorization.nonempty_congruenceObstruction_iff`: if `D` is rectangular diagonal,
  then `M *ᵥ a = t` is unsolvable iff it has a congruence obstruction.
* `Matrix.rectDiag_eq_diag`, `Matrix.isRectDiag_iff_isDiag`: for square matrices these are
  `Matrix.diag` and `Matrix.IsDiag`.
* `Matrix.IsRectDiag.det_submatrix_castLE`: the leading `k × k` minor of a rectangular diagonal
  matrix is the product of its first `k` diagonal entries.
* `Matrix.IsRectDiag.prod_castLE_dvd_det_submatrix`: if the diagonal entries form a divisibility
  chain, this product divides every `k × k` minor.
* `Matrix.IsRectDiag.kerEquiv`: the kernel of a rectangular diagonal matrix `D` is
  linearly parameterized by the coordinates `j` with `rectDiag Dᵀ j = 0`.
* `Matrix.GLFactorization.kerEquiv`: the factorization transports that linear parameterization
  to the kernel of `M`.
* `Matrix.GLFactorization.fiberEquiv`: a particular solution translates the kernel
  parameterization to the full fiber of `M *ᵥ a = t`.
-/

public section

namespace Matrix

variable {R : Type*} {m n : ℕ}

section RectangularDiagonal

/-- The diagonal entries `D i i` of a rectangular matrix `D`, and `0` at the rows `i` that have
no diagonal column. This is the rectangular analogue of `Matrix.diag`: row `i` of `D` resized to
`Fin m` and read at `i`. -/
@[expose] def rectDiag [Zero R] (D : Matrix (Fin m) (Fin n) R) : Fin m → R :=
  fun i ↦ vecResize (D i) i

/-- On a row `i` with `i.val < n`, the diagonal entry is `D i i`. -/
@[simp]
theorem rectDiag_of_lt [Zero R] (D : Matrix (Fin m) (Fin n) R) {i : Fin m}
    (h : i.val < n) : D.rectDiag i = D i ⟨i.val, h⟩ :=
  vecResize_of_lt (D i) h

/-- On a row `i` with `n ≤ i.val`, which has no diagonal column, the diagonal entry is `0`. -/
@[simp]
theorem rectDiag_of_not_lt [Zero R] (D : Matrix (Fin m) (Fin n) R) {i : Fin m}
    (h : ¬i.val < n) : D.rectDiag i = 0 :=
  vecResize_of_not_lt (D i) h

/-- For a square matrix, `rectDiag` is `Matrix.diag`. -/
@[simp]
theorem rectDiag_eq_diag [Zero R] (D : Matrix (Fin n) (Fin n) R) : D.rectDiag = D.diag := by
  funext i
  simp

/-- The diagonal entry of row `i` of `D` is the diagonal entry of row `j` of `Dᵀ` when
`i.val = j.val`. -/
theorem rectDiag_eq_rectDiag_transpose [Zero R] (D : Matrix (Fin m) (Fin n) R) {i : Fin m}
    {j : Fin n} (h : i.val = j.val) : D.rectDiag i = Dᵀ.rectDiag j := by
  rw [rectDiag_of_lt D (h ▸ j.isLt), rectDiag_of_lt Dᵀ (h ▸ i.isLt),
    transpose_apply]
  congr 1 <;> ext <;> simp [h]

/-- A rectangular matrix is diagonal when all its entries off the main diagonal vanish. This is
the rectangular analogue of `Matrix.IsDiag`. -/
@[expose] def IsRectDiag [Zero R] (D : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃i j⦄, i.val ≠ j.val → D i j = 0

-- The nested finite quantifier needs its inner `DecidablePred` instance supplied explicitly.
instance [Zero R] [DecidableEq R] (D : Matrix (Fin m) (Fin n) R) :
    Decidable D.IsRectDiag :=
  @Fintype.decidableForallFintype _ _ (fun _ ↦ inferInstance) _

/-- A matrix is rectangular diagonal iff its transpose is. -/
@[simp]
theorem isRectDiag_transpose_iff [Zero R] {D : Matrix (Fin m) (Fin n) R} :
    Dᵀ.IsRectDiag ↔ D.IsRectDiag :=
  ⟨fun h _ _ hij ↦ h (Ne.symm hij), fun h _ _ hij ↦ h (Ne.symm hij)⟩

/-- For a square matrix, `IsRectDiag` is `Matrix.IsDiag`. -/
theorem isRectDiag_iff_isDiag [Zero R] {D : Matrix (Fin n) (Fin n) R} :
    D.IsRectDiag ↔ D.IsDiag :=
  ⟨fun h _ _ hij ↦ h (Fin.val_ne_of_ne hij), fun h _ _ hij ↦ h (Fin.ne_of_val_ne hij)⟩

/-- Applying a map that fixes `0` to every entry applies it to the diagonal entries. -/
theorem rectDiag_map {S : Type*} [Zero R] [Zero S] (D : Matrix (Fin m) (Fin n) R) {f : R → S}
    (hf : f 0 = 0) : (D.map f).rectDiag = f ∘ D.rectDiag := by
  funext i
  by_cases h : i.val < n <;> simp [h, hf]

/-- Applying a map that fixes `0` to every entry keeps a matrix rectangular diagonal. -/
theorem IsRectDiag.map {S : Type*} [Zero R] [Zero S] {D : Matrix (Fin m) (Fin n) R}
    (hD : D.IsRectDiag) {f : R → S} (hf : f 0 = 0) : (D.map f).IsRectDiag := fun _ _ hij ↦ by
  simp [hD hij, hf]

/-- The diagonal entries of a scalar multiple are the scalar multiples of the diagonal
entries. -/
@[simp]
theorem rectDiag_smul {α : Type*} [Zero R] [SMulZeroClass α R] (c : α)
    (D : Matrix (Fin m) (Fin n) R) : (c • D).rectDiag = c • D.rectDiag := by
  funext i
  by_cases h : i.val < n <;> simp [h]

/-- A scalar multiple of a rectangular diagonal matrix is rectangular diagonal. -/
theorem IsRectDiag.smul {α : Type*} [Zero R] [SMulZeroClass α R] {D : Matrix (Fin m) (Fin n) R}
    (hD : D.IsRectDiag) (c : α) : (c • D).IsRectDiag := fun _ _ hij ↦ by
  simp [hD hij]

/-- The first diagonal entry of the matrix assembled from a corner entry `a`, a row, a column and
a trailing block is `a`. -/
@[simp]
theorem rectDiag_fromBlocksFinSucc_zero [Zero R] (a : R) (row : Fin n → R) (col : Fin m → R)
    (A : Matrix (Fin m) (Fin n) R) : (fromBlocksFinSucc a row col A).rectDiag 0 = a := by
  rw [rectDiag_of_lt _ (Nat.succ_pos n)]
  exact fromBlocksFinSucc_zero_zero a row col A

/-- The later diagonal entries of the matrix assembled from a corner entry, a row, a column and a
trailing block `A` are the diagonal entries of `A`. -/
@[simp]
theorem rectDiag_fromBlocksFinSucc_succ [Zero R] (a : R) (row : Fin n → R) (col : Fin m → R)
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) :
    (fromBlocksFinSucc a row col A).rectDiag i.succ = A.rectDiag i := by
  by_cases h : i.val < n
  · rw [rectDiag_of_lt _ (Nat.succ_lt_succ h), rectDiag_of_lt _ h]
    exact (congrArg _ (Fin.ext rfl)).trans (fromBlocksFinSucc_succ_succ a row col A i ⟨i, h⟩)
  · rw [rectDiag_of_not_lt _ (by simpa using h), rectDiag_of_not_lt _ h]

/-- The block-diagonal matrix with a corner entry and a rectangular diagonal trailing block is
rectangular diagonal. -/
theorem IsRectDiag.fromBlocksFinSucc [Zero R] (a : R) {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsRectDiag) : (fromBlocksFinSucc a 0 0 A).IsRectDiag := by
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j => simp
  | succ i =>
    induction j using Fin.cases with
    | zero => simp
    | succ j => simpa using hA (by simpa using hij)

/-- The leading `k × k` minor of a rectangular diagonal matrix is the product of its first `k`
diagonal entries. -/
theorem IsRectDiag.det_submatrix_castLE [CommRing R] {D : Matrix (Fin m) (Fin n) R}
    (hD : D.IsRectDiag) {k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    (D.submatrix (Fin.castLE hkm) (Fin.castLE hkn)).det =
      ∏ j : Fin k, D.rectDiag (Fin.castLE hkm j) := by
  have h : D.submatrix (Fin.castLE hkm) (Fin.castLE hkn) =
      diagonal fun j ↦ D.rectDiag (Fin.castLE hkm j) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [submatrix_apply, diagonal_apply_eq, rectDiag_of_lt _ (by simpa using i.isLt.trans_le hkn)]
      exact congrArg _ (Fin.ext (by simp))
    · rw [submatrix_apply, diagonal_apply_ne _ hij]
      exact hD (by simpa using Fin.val_ne_of_ne hij)
  rw [h, det_diagonal]

/-- **Minors of a rectangular diagonal matrix with chained entries.** If the diagonal entries of a
rectangular diagonal matrix `D` form a divisibility chain, the product of the first `k` of them
divides every `k × k` minor of `D`. -/
theorem IsRectDiag.prod_castLE_dvd_det_submatrix [CommRing R] {D : Matrix (Fin m) (Fin n) R}
    (hD : D.IsRectDiag) (hs : ∀ ⦃i j : Fin m⦄, i ≤ j → D.rectDiag i ∣ D.rectDiag j) {k : ℕ}
    (hk : k ≤ m) (f : Fin k → Fin m) (g : Fin k → Fin n) :
    ∏ j : Fin k, D.rectDiag (Fin.castLE hk j) ∣ (D.submatrix f g).det := by
  -- a repeated row makes the minor vanish
  by_cases hf : Function.Injective f
  swap
  · obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_row_eq hne (by ext j; simp [hfeq])]
    exact dvd_zero _
  -- otherwise the minor is the product of the diagonal entries in its rows times a `0`/`1` minor
  have hsub : D.submatrix f g =
      diagonal (D.rectDiag ∘ f) * of fun i j ↦ if (f i : ℕ) = g j then (1 : R) else 0 := by
    ext i j
    by_cases h : (f i : ℕ) = g j
    · simp only [diagonal_mul, of_apply, h, ↓reduceIte, mul_one, Function.comp_apply,
        rectDiag_of_lt _ (h ▸ (g j).isLt), submatrix_apply]
    · simp only [diagonal_mul, of_apply, h, ↓reduceIte, mul_zero, submatrix_apply]
      exact hD h
  rw [hsub, det_mul, det_diagonal]
  exact dvd_mul_of_dvd_left (Fin.prod_castLE_dvd_prod_of_injective hs hk hf) _

/-- Entry `i` of `D *ᵥ y` for a rectangular diagonal `D` is the diagonal entry of row `i` times
the entry of `y` in column `i`, and `0` if row `i` has no diagonal column. -/
theorem IsRectDiag.mulVec_apply [NonUnitalNonAssocSemiring R]
    {D : Matrix (Fin m) (Fin n) R} (hD : D.IsRectDiag) (y : Fin n → R) (i : Fin m) :
    (D *ᵥ y) i = D.rectDiag i * vecResize y i := by
  simp only [mulVec, dotProduct]
  by_cases hi : i.val < n
  · rw [rectDiag_of_lt D hi, vecResize_of_lt y hi,
      Finset.sum_eq_single ⟨i.val, hi⟩ (fun j _ hj ↦ ?_) (by simp)]
    rw [hD (i := i) (j := j) fun h ↦ hj (Fin.ext h.symm), zero_mul]
  · rw [rectDiag_of_not_lt D hi, zero_mul]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [hD (i := i) (j := j) fun h ↦ hi (h ▸ j.isLt), zero_mul]

/-- A rectangular diagonal `D` maps `vecResize w` to the vector of products of the diagonal
entries with the entries of `w`. -/
theorem IsRectDiag.mulVec_vecResize [NonUnitalNonAssocSemiring R]
    {D : Matrix (Fin m) (Fin n) R} (hD : D.IsRectDiag) (w : Fin m → R) :
    D *ᵥ vecResize w = fun i ↦ D.rectDiag i * w i := by
  funext i
  rw [hD.mulVec_apply]
  by_cases hi : i.val < n <;> simp [hi]

/-- A rectangular diagonal equation `D *ᵥ y = z` is solvable iff each entry `z i` is divisible by
the diagonal entry of row `i`; on rows without a diagonal column this says `z i = 0`. -/
theorem IsRectDiag.exists_mulVec_eq_iff [NonUnitalSemiring R]
    {D : Matrix (Fin m) (Fin n) R} (hD : D.IsRectDiag) (z : Fin m → R) :
    (∃ y, D *ᵥ y = z) ↔ ∀ i, D.rectDiag i ∣ z i := by
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [hD.mulVec_apply]
    exact dvd_mul_right _ _
  · intro h
    choose w hw using h
    exact ⟨vecResize w, by rw [hD.mulVec_vecResize]; exact funext fun i ↦ (hw i).symm⟩

/-- Over a semiring without zero divisors, a vector is in the kernel of a rectangular diagonal
matrix `D` iff it vanishes at every coordinate `j` with `rectDiag Dᵀ j ≠ 0`. -/
theorem IsRectDiag.mulVec_eq_zero_iff [NonUnitalNonAssocSemiring R] [NoZeroDivisors R]
    {D : Matrix (Fin m) (Fin n) R} (hD : D.IsRectDiag) (y : Fin n → R) :
    D *ᵥ y = 0 ↔ ∀ j, Dᵀ.rectDiag j ≠ 0 → y j = 0 := by
  constructor
  · intro hy j hj
    have hjm : j.val < m := by
      by_contra h
      exact hj (rectDiag_of_not_lt Dᵀ h)
    have he := congrFun hy ⟨j.val, hjm⟩
    rw [hD.mulVec_apply, D.rectDiag_eq_rectDiag_transpose (j := j) rfl,
      vecResize_of_lt y (i := ⟨j.val, hjm⟩) j.isLt, Pi.zero_apply, Fin.eta] at he
    exact (mul_eq_zero.mp he).resolve_left hj
  · intro hy
    funext i
    rw [hD.mulVec_apply, Pi.zero_apply]
    by_cases hi : i.val < n
    · by_cases hd : Dᵀ.rectDiag ⟨i.val, hi⟩ = 0
      · rw [D.rectDiag_eq_rectDiag_transpose (j := ⟨i.val, hi⟩) rfl, hd, zero_mul]
      · rw [vecResize_of_lt y hi, hy _ hd, mul_zero]
    · rw [rectDiag_of_not_lt D hi, zero_mul]

/-- Over a commutative semiring without zero divisors, restriction to the free coordinates `j`,
those with `rectDiag Dᵀ j = 0`, is a linear equivalence from the kernel of a rectangular
diagonal matrix `D`. The inverse extends by `0`. -/
def IsRectDiag.kerEquiv [CommSemiring R] [NoZeroDivisors R]
    [DecidableEq R] {D : Matrix (Fin m) (Fin n) R} (hD : D.IsRectDiag) :
    LinearMap.ker D.mulVecLin ≃ₗ[R] ({j : Fin n // Dᵀ.rectDiag j = 0} → R) := by
  let I : Set (Fin n) := {j | Dᵀ.rectDiag j = 0}
  have hker : LinearMap.ker D.mulVecLin =
      ⨅ j ∈ Iᶜ, LinearMap.ker (LinearMap.proj j : (Fin n → R) →ₗ[R] R) := by
    ext y
    simp [I, LinearMap.mem_ker, hD.mulVec_eq_zero_iff]
  exact (LinearEquiv.ofEq _ _ hker).trans
    (LinearMap.iInfKerProjEquiv R (fun _ : Fin n ↦ R) disjoint_compl_right
      (Set.union_compl_self I).ge)

/-- `kerEquiv` restricts a kernel vector to the free coordinates. -/
@[simp]
theorem IsRectDiag.kerEquiv_apply [CommSemiring R] [NoZeroDivisors R]
    [DecidableEq R] {D : Matrix (Fin m) (Fin n) R} (hD : D.IsRectDiag)
    (y : LinearMap.ker D.mulVecLin) (j : {j : Fin n // Dᵀ.rectDiag j = 0}) :
    hD.kerEquiv y j = y.val j := by
  simp [IsRectDiag.kerEquiv, LinearMap.iInfKerProjEquiv]

/-- The inverse of `kerEquiv` extends a vector on the free coordinates by `0`. -/
@[simp]
theorem IsRectDiag.coe_kerEquiv_symm_apply [CommSemiring R]
    [NoZeroDivisors R] [DecidableEq R] {D : Matrix (Fin m) (Fin n) R}
    (hD : D.IsRectDiag) (p : {j : Fin n // Dᵀ.rectDiag j = 0} → R) :
    (hD.kerEquiv.symm p : Fin n → R) =
      fun j ↦ if h : Dᵀ.rectDiag j = 0 then p ⟨j, h⟩ else 0 := by
  funext j
  by_cases h : Dᵀ.rectDiag j = 0
  · simp [IsRectDiag.kerEquiv, LinearMap.iInfKerProjEquiv, LinearMap.pi_apply, h]
  · simp [IsRectDiag.kerEquiv, LinearMap.iInfKerProjEquiv, LinearMap.pi_apply, h]

end RectangularDiagonal

section Obstruction

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A congruence obstruction to `M *ᵥ a = t`: a row vector `row` and a `modulus` such that the
modulus divides every entry of `row ᵥ* M` but not `row ⬝ᵥ t`. A modulus `0` asks for
`row ᵥ* M = 0` and `row ⬝ᵥ t ≠ 0`. -/
structure CongruenceObstruction [NonUnitalSemiring R] (M : Matrix ι κ R) (t : ι → R) where
  /-- The modulus of the congruence. -/
  modulus : R
  /-- The row vector paired with the columns of `M` and with `t`. -/
  row : ι → R
  /-- The modulus divides the pairing of `row` with every column of `M`. -/
  dvd_vecMul : ∀ j, modulus ∣ (row ᵥ* M) j
  /-- The modulus does not divide the pairing of `row` with `t`. -/
  not_dvd_dotProduct : ¬modulus ∣ row ⬝ᵥ t

/-- A congruence obstruction to `M *ᵥ a = t` excludes every solution. -/
theorem CongruenceObstruction.not_exists_mulVec_eq [NonUnitalSemiring R] {M : Matrix ι κ R}
    {t : ι → R} (o : CongruenceObstruction M t) : ¬∃ a, M *ᵥ a = t := by
  rintro ⟨a, rfl⟩
  exact o.not_dvd_dotProduct (dvd_dotProduct_mulVec_of_dvd_vecMul M o.dvd_vecMul a)

end Obstruction

section GLFactorization

variable {ρ κ : Type*} [Fintype ρ] [Fintype κ] [DecidableEq ρ] [DecidableEq κ]

/-- A factorization `D = U * M * V` of a matrix `D` through `M` and invertible matrices `U`
and `V`. -/
structure GLFactorization [Semiring R] (M : Matrix ρ κ R) where
  /-- The invertible row transformation. -/
  U : GeneralLinearGroup ρ R
  /-- The invertible column transformation. -/
  V : GeneralLinearGroup κ R
  /-- The transformed matrix. -/
  D : Matrix ρ κ R
  /-- The transformed matrix is `U * M * V`. -/
  factorization : D = (U : Matrix ρ ρ R) * M * (V : Matrix κ κ R)

namespace GLFactorization

/-- The column change of basis attached to a factorization. -/
private def columnEquiv [CommSemiring R] {M : Matrix (Fin m) (Fin n) R}
    (c : GLFactorization M) : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
  Matrix.toLin'OfInv (Units.mul_inv c.V) (Units.inv_mul c.V)

@[simp]
private theorem columnEquiv_apply [CommSemiring R] {M : Matrix (Fin m) (Fin n) R}
    (c : GLFactorization M) (x : Fin n → R) :
    columnEquiv c x = ((↑c.V⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ x) := by
  funext j
  exact Matrix.toLin'OfInv_apply _ _ x j

@[simp]
private theorem columnEquiv_symm_apply [CommSemiring R] {M : Matrix (Fin m) (Fin n) R}
    (c : GLFactorization M) (x : Fin n → R) :
    (columnEquiv c).symm x = ((c.V : Matrix (Fin n) (Fin n) R) *ᵥ x) := by
  funext j
  exact Matrix.toLin'OfInv_symm_apply _ _ x j

variable [Semiring R] {M : Matrix ρ κ R} (c : GLFactorization M)

/-- `U * M = D * V⁻¹`. -/
theorem U_mul_eq_D_mul : (c.U : Matrix ρ ρ R) * M = c.D * (↑c.V⁻¹ : Matrix κ κ R) := by
  rw [c.factorization, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- `M *ᵥ a = t` holds iff `D *ᵥ (V⁻¹ *ᵥ a) = U *ᵥ t`. -/
theorem mulVec_eq_iff (a : κ → R) (t : ρ → R) :
    M *ᵥ a = t ↔ c.D *ᵥ ((↑c.V⁻¹ : Matrix κ κ R) *ᵥ a) = (c.U : Matrix ρ ρ R) *ᵥ t := by
  rw [mulVec_mulVec, ← c.U_mul_eq_D_mul, ← mulVec_mulVec]
  exact (mulVec_injective_of_isUnit c.U.isUnit).eq_iff.symm

/-- A solution `y` of `D *ᵥ y = U *ᵥ t` gives the solution `V *ᵥ y` of `M *ᵥ a = t`. -/
theorem mulVec_V_mulVec_of_D_mulVec {y : κ → R} {t : ρ → R}
    (hy : c.D *ᵥ y = (c.U : Matrix ρ ρ R) *ᵥ t) : M *ᵥ ((c.V : Matrix κ κ R) *ᵥ y) = t := by
  rwa [c.mulVec_eq_iff, mulVec_mulVec _ (↑c.V⁻¹ : Matrix κ κ R), Units.inv_mul, one_mulVec]

/-- `a ↦ V⁻¹ *ᵥ a` maps the solutions of `M *ᵥ a = t` bijectively onto the solutions of
`D *ᵥ y = U *ᵥ t`, with inverse `y ↦ V *ᵥ y`. -/
def solutionEquiv (t : ρ → R) :
    {a : κ → R // M *ᵥ a = t} ≃ {y : κ → R // c.D *ᵥ y = (c.U : Matrix ρ ρ R) *ᵥ t} where
  toFun a := ⟨(↑c.V⁻¹ : Matrix κ κ R) *ᵥ a.val, (c.mulVec_eq_iff a.val t).mp a.property⟩
  invFun y := ⟨(c.V : Matrix κ κ R) *ᵥ y.val, c.mulVec_V_mulVec_of_D_mulVec y.property⟩
  left_inv a := Subtype.ext <| by simp only [mulVec_mulVec, Units.mul_inv, one_mulVec]
  right_inv y := Subtype.ext <| by simp only [mulVec_mulVec, Units.inv_mul, one_mulVec]

/-- `solutionEquiv` maps a solution `a` to `V⁻¹ *ᵥ a`. -/
@[simp]
theorem coe_solutionEquiv_apply (t : ρ → R) (a : {a : κ → R // M *ᵥ a = t}) :
    (c.solutionEquiv t a : κ → R) = (↑c.V⁻¹ : Matrix κ κ R) *ᵥ a.val := by
  simp [solutionEquiv]

/-- The inverse of `solutionEquiv` maps `y` to `V *ᵥ y`. -/
@[simp]
theorem coe_solutionEquiv_symm_apply (t : ρ → R)
    (y : {y : κ → R // c.D *ᵥ y = (c.U : Matrix ρ ρ R) *ᵥ t}) :
    ((c.solutionEquiv t).symm y : κ → R) = (c.V : Matrix κ κ R) *ᵥ y.val := by
  simp [solutionEquiv]

end GLFactorization

end GLFactorization

namespace GLFactorization

/-- A rectangular diagonal factorization identifies the kernel of `M` linearly with the free
coordinates of `D`. -/
def kerEquiv [CommSemiring R] [NoZeroDivisors R] [DecidableEq R]
    {M : Matrix (Fin m) (Fin n) R} (c : GLFactorization M) (hD : c.D.IsRectDiag) :
    LinearMap.ker M.mulVecLin ≃ₗ[R] ({j : Fin n // c.Dᵀ.rectDiag j = 0} → R) := by
  let e := columnEquiv c
  have hker : LinearMap.ker M.mulVecLin =
      (LinearMap.ker c.D.mulVecLin).comap e.toLinearMap := by
    ext x
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply,
      mulVecLin_apply]
    simp only [e]
    simpa using c.mulVec_eq_iff x 0
  exact (LinearEquiv.ofEq _ _ hker).trans
    ((e.ofSubmodule' (LinearMap.ker c.D.mulVecLin)).trans hD.kerEquiv)

/-- `kerEquiv` first applies `V⁻¹` and then restricts to the free coordinates. -/
@[simp]
theorem kerEquiv_apply [CommSemiring R] [NoZeroDivisors R] [DecidableEq R]
    {M : Matrix (Fin m) (Fin n) R} (c : GLFactorization M) (hD : c.D.IsRectDiag)
    (x : LinearMap.ker M.mulVecLin) (j : {j : Fin n // c.Dᵀ.rectDiag j = 0}) :
    c.kerEquiv hD x j = ((↑c.V⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ x.val) j := by
  simp only [kerEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofSubmodule'_apply, IsRectDiag.kerEquiv_apply, columnEquiv_apply]

/-- The inverse of `kerEquiv` extends the free coordinates by zero and applies `V`. -/
@[simp]
theorem coe_kerEquiv_symm_apply [CommSemiring R] [NoZeroDivisors R] [DecidableEq R]
    {M : Matrix (Fin m) (Fin n) R} (c : GLFactorization M) (hD : c.D.IsRectDiag)
    (p : {j : Fin n // c.Dᵀ.rectDiag j = 0} → R) :
    ((c.kerEquiv hD).symm p : Fin n → R) =
      (c.V : Matrix (Fin n) (Fin n) R) *ᵥ
        fun j ↦ if h : c.Dᵀ.rectDiag j = 0 then p ⟨j, h⟩ else 0 := by
  simp only [kerEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.ofSubmodule'_symm_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply, columnEquiv_symm_apply,
    IsRectDiag.coe_kerEquiv_symm_apply]

/-- A particular solution `a₀` and a rectangular diagonal factorization parameterize the
whole fiber of `M *ᵥ a = t` by the free coordinates of `D`. -/
def fiberEquiv [CommRing R] [NoZeroDivisors R] [DecidableEq R]
    {M : Matrix (Fin m) (Fin n) R} (c : GLFactorization M) (hD : c.D.IsRectDiag)
    {t : Fin m → R} (a₀ : Fin n → R) (ha₀ : M *ᵥ a₀ = t) :
    ({j : Fin n // c.Dᵀ.rectDiag j = 0} → R) ≃ {a : Fin n → R // M *ᵥ a = t} :=
  (c.kerEquiv hD).symm.toEquiv.trans
    (((Equiv.subRight a₀).subtypeEquiv fun x ↦ by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      simp [mulVec_sub, ha₀, sub_eq_zero]).symm)

/-- `fiberEquiv` adds the particular solution to the kernel vector from the free parameters. -/
@[simp]
theorem coe_fiberEquiv_apply [CommRing R] [NoZeroDivisors R] [DecidableEq R]
    {M : Matrix (Fin m) (Fin n) R} (c : GLFactorization M) (hD : c.D.IsRectDiag)
    {t : Fin m → R} (a₀ : Fin n → R) (ha₀ : M *ᵥ a₀ = t)
    (p : {j : Fin n // c.Dᵀ.rectDiag j = 0} → R) :
    (c.fiberEquiv hD a₀ ha₀ p : Fin n → R) =
      ((c.kerEquiv hD).symm p : Fin n → R) + a₀ := by
  simp [fiberEquiv]

/-- The free parameters of a solution are obtained after subtracting the particular solution. -/
@[simp]
theorem fiberEquiv_symm_apply [CommRing R] [NoZeroDivisors R] [DecidableEq R]
    {M : Matrix (Fin m) (Fin n) R} (c : GLFactorization M) (hD : c.D.IsRectDiag)
    {t : Fin m → R} (a₀ : Fin n → R) (ha₀ : M *ᵥ a₀ = t)
    (x : {a : Fin n → R // M *ᵥ a = t}) :
    (c.fiberEquiv hD a₀ ha₀).symm x = c.kerEquiv hD ⟨x.val - a₀, by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      simp [mulVec_sub, x.property, ha₀]⟩ := by
  simp [fiberEquiv]

variable [Semiring R] {M : Matrix (Fin m) (Fin n) R} (c : GLFactorization M)

/-- If `D` is rectangular diagonal, the diagonal entry of row `i` of `D` divides the pairing of
row `i` of `U` with every column of `M`. -/
theorem rectDiag_dvd_vecMul (hD : c.D.IsRectDiag) (i : Fin m)
    (j : Fin n) : c.D.rectDiag i ∣ ((c.U : Matrix (Fin m) (Fin m) R) i ᵥ* M) j := by
  rw [← mul_apply_eq_vecMul, c.U_mul_eq_D_mul, ← col_apply (c.D * _), col_mul_eq_mulVec_col,
    hD.mulVec_apply]
  exact dvd_mul_right _ _

/-- If `D` is rectangular diagonal, `M *ᵥ a = t` is solvable iff the diagonal entry of each row
`i` of `D` divides `(U *ᵥ t) i`. -/
theorem exists_mulVec_eq_iff (hD : c.D.IsRectDiag) (t : Fin m → R) :
    (∃ a, M *ᵥ a = t) ↔
      ∀ i, c.D.rectDiag i ∣ ((c.U : Matrix (Fin m) (Fin m) R) *ᵥ t) i := by
  rw [← hD.exists_mulVec_eq_iff, ← nonempty_subtype, ← nonempty_subtype]
  exact (c.solutionEquiv t).nonempty_congr

/-- If `D` is rectangular diagonal and the diagonal entry of row `i` does not divide
`(U *ᵥ t) i`, then row `i` of `U` with this modulus is a congruence obstruction to
`M *ᵥ a = t`. -/
def congruenceObstruction (hD : c.D.IsRectDiag) {t : Fin m → R} (i : Fin m)
    (hi : ¬c.D.rectDiag i ∣ ((c.U : Matrix (Fin m) (Fin m) R) *ᵥ t) i) :
    CongruenceObstruction M t where
  modulus := c.D.rectDiag i
  row := (c.U : Matrix (Fin m) (Fin m) R) i
  dvd_vecMul := c.rectDiag_dvd_vecMul hD i
  not_dvd_dotProduct := by simpa only [mulVec] using hi

/-- The modulus of `c.congruenceObstruction hD i hi` is the diagonal entry of row `i` of `D`. -/
@[simp]
theorem congruenceObstruction_modulus (hD : c.D.IsRectDiag) {t : Fin m → R} (i : Fin m)
    (hi : ¬c.D.rectDiag i ∣ ((c.U : Matrix (Fin m) (Fin m) R) *ᵥ t) i) :
    (c.congruenceObstruction hD i hi).modulus = c.D.rectDiag i := by
  simp [congruenceObstruction]

/-- The row vector of `c.congruenceObstruction hD i hi` is row `i` of `U`. -/
@[simp]
theorem congruenceObstruction_row (hD : c.D.IsRectDiag) {t : Fin m → R} (i : Fin m)
    (hi : ¬c.D.rectDiag i ∣ ((c.U : Matrix (Fin m) (Fin m) R) *ᵥ t) i) :
    (c.congruenceObstruction hD i hi).row = (c.U : Matrix (Fin m) (Fin m) R) i := by
  simp [congruenceObstruction]

/-- If `D` is rectangular diagonal, `M *ᵥ a = t` has no solution iff it has a congruence
obstruction. -/
theorem nonempty_congruenceObstruction_iff (hD : c.D.IsRectDiag) (t : Fin m → R) :
    Nonempty (CongruenceObstruction M t) ↔ ¬∃ a, M *ᵥ a = t := by
  refine ⟨fun ⟨o⟩ ↦ o.not_exists_mulVec_eq, fun h ↦ ?_⟩
  rw [c.exists_mulVec_eq_iff hD, not_forall] at h
  obtain ⟨i, hi⟩ := h
  exact ⟨c.congruenceObstruction hD i hi⟩

end GLFactorization

end Matrix
