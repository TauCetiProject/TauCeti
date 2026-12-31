/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.BlockFamily
public import TauCeti.LinearAlgebra.Matrix.RectangularDiagonal.Basic
import TauCeti.Data.Finset.Basic

/-!
# Matrices as tensors at two sites

Let `X` be a set of sites and `a ≠ b` two of them. An `m × n` matrix `M` is a tensor on the set
`{a, b}` of sites, `TauCeti.CoordTensor.ofMatrix hab M`: its index at `a` runs over the rows of
`M`, its index at `b` over the columns, and its coordinate at a pair of indices is the entry of
`M` there.

Multiplying `M` on the left by a matrix `A` and on the right by a matrix `B` is the restriction by
`A` at `a` and the transpose of `B` at `b`. So `A * M * B` is a restriction of `M`
(`TauCeti.CoordTensor.restrictLE_ofMatrix_mul_mul`), and for an absolute value `v` it is an integral
restriction when the entries of `A` and `B` lie in `O_v = {x : v x ≤ 1}`
(`TauCeti.CoordTensor.isIntegralRestriction_ofMatrix_mul_mul`). A rectangular diagonal matrix
(`Matrix.IsRectDiag`) is the diagonal tensor (`TauCeti.CoordTensor.diagonal`) of its diagonal, in
the format of the matrix (`TauCeti.CoordTensor.ofMatrix_eq_diagonal`).

Across the site `a`, the flattening of `ofMatrix hab M` is `M` itself, up to the reading of the
indices (`TauCeti.CoordTensor.flattening_ofMatrix`), so its flattening rank is the rank of `M`
(`TauCeti.CoordTensor.flatRank_ofMatrix`). Conversely, for any tensor `U` at the two sites, every
submatrix of its flattening across `a`, as a tensor at `a` and `b`, is an integral restriction of
`U` (`TauCeti.CoordTensor.isIntegralRestriction_ofMatrix_submatrix_flattening`).

## Main definitions

* `TauCeti.CoordTensor.ofMatrix`: a matrix as a tensor at two sites.
* `TauCeti.CoordTensor.ofMatrixIndexEquiv`: its index tuples are the pairs of a row and a column.

## Main results

* `TauCeti.CoordTensor.map_ofMatrix`: a map applied to the coordinates is applied to the entries
  of `M`.
* `TauCeti.CoordTensor.restrictLE_ofMatrix_mul_mul`,
  `TauCeti.CoordTensor.isIntegralRestriction_ofMatrix_mul_mul`: `A * M * B` is a restriction of
  `M`, and an integral restriction when `A` and `B` have entries in `O_v`.
* `TauCeti.CoordTensor.ofMatrix_eq_diagonal`, `TauCeti.CoordTensor.ofMatrix_diagonal`: a
  rectangular diagonal matrix is the diagonal tensor of its diagonal.
* `TauCeti.CoordTensor.flattening_ofMatrix`, `TauCeti.CoordTensor.flatRank_ofMatrix`: the
  flattening across `a` is `M`, and the flattening rank is the rank of `M`.
* `TauCeti.CoordTensor.isIntegralRestriction_ofMatrix_submatrix_flattening`: submatrices of the
  flattening of a tensor at two sites are integral restrictions of it.
* `TauCeti.CoordTensor.coeff_ofMatrix_eq_zero_iff`: the tensor is zero exactly when `M` is.
* `TauCeti.CoordTensor.lt_dim_ofMatrix_of_rectDiag_ne_zero`: a row with a nonzero diagonal entry
  is an index at both sites.
-/

public section

open Matrix

namespace TauCeti.CoordTensor

variable {K X : Type*} [DecidableEq X] {a b : X}

/-- The `m × n` matrix `M` as a tensor at the two sites `a ≠ b`: its index at `a` runs over the
rows of `M` and its index at `b` over the columns. -/
def ofMatrix (hab : a ≠ b) {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    CoordTensor K ({a, b} : Finset X) where
  dim s := if (s : X) = a then m else n
  coeff x :=
    M (Fin.cast (by simp) (x ⟨a, by simp⟩)) (Fin.cast (by simp [hab.symm]) (x ⟨b, by simp⟩))

variable (hab : a ≠ b) {m n : ℕ}

/-- The dimensions of `ofMatrix hab M`: the number of rows at `a`, of columns elsewhere. -/
theorem dim_ofMatrix (M : Matrix (Fin m) (Fin n) K) (s : ({a, b} : Finset X)) :
    (ofMatrix hab M).dim s = if (s : X) = a then m else n :=
  (rfl)

/-- The dimension of `ofMatrix hab M` at `a` is the number of rows. -/
@[simp]
theorem dim_ofMatrix_left (M : Matrix (Fin m) (Fin n) K) :
    (ofMatrix hab M).dim ⟨a, by simp⟩ = m := by
  simp [dim_ofMatrix]

/-- The dimension of `ofMatrix hab M` at `b` is the number of columns. -/
@[simp]
theorem dim_ofMatrix_right (M : Matrix (Fin m) (Fin n) K) :
    (ofMatrix hab M).dim ⟨b, by simp⟩ = n := by
  simp [dim_ofMatrix, hab.symm]

/-- The coordinate of `ofMatrix hab M` at an index tuple is the entry of `M` in the row given by
the index at `a` and the column given by the index at `b`. -/
@[simp]
theorem coeff_ofMatrix (M : Matrix (Fin m) (Fin n) K) (x : ∀ s, Fin ((ofMatrix hab M).dim s)) :
    (ofMatrix hab M).coeff x =
      M (Fin.cast (dim_ofMatrix_left hab M) (x _)) (Fin.cast (dim_ofMatrix_right hab M) (x _)) :=
  (rfl)

/-- Applying `f` to the coordinates of the tensor of `M` gives the tensor of `M.map f`. -/
@[simp]
theorem map_ofMatrix {L : Type*} (M : Matrix (Fin m) (Fin n) K) (f : K → L) :
    (ofMatrix hab M).map f = ofMatrix hab (M.map f) :=
  -- by definition, both sides have the format of `M` and the entries of `M` under `f`
  (rfl)

/-- A row `i` with a nonzero diagonal entry `Matrix.rectDiag M i` is an index of `ofMatrix hab M`
at both sites. -/
theorem lt_dim_ofMatrix_of_rectDiag_ne_zero [Zero K] {M : Matrix (Fin m) (Fin n) K} {i : Fin m}
    (hi : M.rectDiag i ≠ 0) (s : ({a, b} : Finset X)) : (i : ℕ) < (ofMatrix hab M).dim s := by
  rw [dim_ofMatrix]
  split_ifs
  · exact i.isLt
  · exact not_le.1 fun h => hi (rectDiag_of_not_lt M h.not_gt)

/-- The index tuples of `ofMatrix hab M` are the pairs of a row index, at `a`, and a column index,
at `b`. -/
def ofMatrixIndexEquiv (M : Matrix (Fin m) (Fin n) K) :
    (∀ s, Fin ((ofMatrix hab M).dim s)) ≃ Fin m × Fin n where
  toFun x := (Fin.cast (dim_ofMatrix_left hab M) (x _), Fin.cast (dim_ofMatrix_right hab M) (x _))
  invFun p s := if h : (s : X) = a then Fin.cast (by simp [dim_ofMatrix, h]) p.1
    else Fin.cast (by simp [dim_ofMatrix, h]) p.2
  left_inv x := by
    funext s
    rcases Finset.eq_or_eq_of_mem_pair s with rfl | rfl
    · simp
    · simp [hab.symm]
  right_inv p := by
    ext <;> simp [hab.symm]

/-- The pair of an index tuple `x` of `ofMatrix hab M` is the row `x a` and the column `x b`. -/
@[simp]
theorem ofMatrixIndexEquiv_apply (M : Matrix (Fin m) (Fin n) K)
    (x : ∀ s, Fin ((ofMatrix hab M).dim s)) :
    ofMatrixIndexEquiv hab M x =
      (Fin.cast (dim_ofMatrix_left hab M) (x _), Fin.cast (dim_ofMatrix_right hab M) (x _)) :=
  (rfl)

/-- The index tuple of a pair has the row index at `a`. -/
@[simp]
theorem ofMatrixIndexEquiv_symm_apply_left (M : Matrix (Fin m) (Fin n) K) (p : Fin m × Fin n) :
    (ofMatrixIndexEquiv hab M).symm p ⟨a, by simp⟩ =
      Fin.cast (dim_ofMatrix_left hab M).symm p.1 := by
  simp [ofMatrixIndexEquiv]

/-- The index tuple of a pair has the column index at `b`. -/
@[simp]
theorem ofMatrixIndexEquiv_symm_apply_right (M : Matrix (Fin m) (Fin n) K) (p : Fin m × Fin n) :
    (ofMatrixIndexEquiv hab M).symm p ⟨b, by simp⟩ =
      Fin.cast (dim_ofMatrix_right hab M).symm p.2 := by
  simp [ofMatrixIndexEquiv, hab.symm]

/-- The coordinate of `ofMatrix hab M` at the index tuple of the pair `(i, j)` is `M i j`. -/
theorem coeff_ofMatrix_ofMatrixIndexEquiv_symm (M : Matrix (Fin m) (Fin n) K) (i : Fin m)
    (j : Fin n) : (ofMatrix hab M).coeff ((ofMatrixIndexEquiv hab M).symm (i, j)) = M i j := by
  simp

/-- The tensor `ofMatrix hab M` has all coordinates zero exactly when `M` is zero. -/
@[simp]
theorem coeff_ofMatrix_eq_zero_iff [Zero K] (M : Matrix (Fin m) (Fin n) K) :
    (ofMatrix hab M).coeff = 0 ↔ M = 0 := by
  refine ⟨fun h => ?_, fun h => funext fun x => by simp [coeff_ofMatrix, h]⟩
  ext i j
  simpa using congrFun h ((ofMatrixIndexEquiv hab M).symm (i, j))

/-- The matrices at the two sites through which `A * M * B` is a restriction of `M`: `A` at `a`
and the transpose of `B` at `b`. -/
private def factor [CommSemiring K] {m' n' : ℕ} (A : Matrix (Fin m') (Fin m) K)
    (M : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin n') K) (s : ({a, b} : Finset X)) :
    Matrix (Fin ((ofMatrix hab (A * M * B)).dim s)) (Fin ((ofMatrix hab M).dim s)) K :=
  if h : (s : X) = a then
    A.submatrix (Fin.cast (by simp [dim_ofMatrix, h])) (Fin.cast (by simp [dim_ofMatrix, h]))
  else Bᵀ.submatrix (Fin.cast (by simp [dim_ofMatrix, h])) (Fin.cast (by simp [dim_ofMatrix, h]))

/-- The coordinates of `ofMatrix hab (A * M * B)` are the image of those of `ofMatrix hab M` under
the Kronecker product of `A` at `a` and the transpose of `B` at `b`. -/
private theorem coeff_ofMatrix_mul_mul [CommSemiring K] {m' n' : ℕ}
    (A : Matrix (Fin m') (Fin m) K) (M : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin n') K) :
    (ofMatrix hab (A * M * B)).coeff =
      kroneckerPi (factor hab A M B) *ᵥ (ofMatrix hab M).coeff := by
  funext x
  simp only [mulVec, dotProduct]
  rw [← (ofMatrixIndexEquiv hab M).symm.sum_comp, Fintype.sum_prod_type]
  simp only [coeff_ofMatrix_ofMatrixIndexEquiv_symm, kroneckerPi_apply,
    Fintype.prod_eq_mul ⟨a, by simp⟩ ⟨b, by simp⟩ (Subtype.coe_ne_coe.1 hab) fun s hs =>
      absurd (Finset.eq_or_eq_of_mem_pair s) (not_or.2 hs)]
  simp only [coeff_ofMatrix, ofMatrixIndexEquiv_symm_apply_left,
    ofMatrixIndexEquiv_symm_apply_right, factor, Matrix.mul_apply, Finset.sum_mul, ↓reduceDIte,
    submatrix_apply, Fin.cast_cast, Fin.cast_eq_self, hab.symm, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **A rectangular diagonal matrix is a diagonal tensor.** At the two sites `a ≠ b`, a
rectangular diagonal matrix `D` is the diagonal tensor of its diagonal `Matrix.rectDiag D`, in the
format of `D`. -/
theorem ofMatrix_eq_diagonal [AddCommMonoid K] {D : Matrix (Fin m) (Fin n) K} (hD : D.IsRectDiag) :
    ofMatrix hab D = diagonal (ofMatrix hab D).dim D.rectDiag := by
  refine CoordTensor.ext (dim_diagonal _).symm fun x => ?_
  have : Nonempty ({a, b} : Finset X) := ⟨⟨a, by simp⟩⟩
  simp only [coeff_ofMatrix]
  set r := Fin.cast (dim_ofMatrix_left hab D) (x _) with hr
  set c := Fin.cast (dim_ofMatrix_right hab D) (x _) with hc
  by_cases hrc : (r : ℕ) = c
  · refine Eq.trans ?_ (coeff_diagonal_of_forall_eq D.rectDiag (j := r) fun s => ?_).symm
    · rw [rectDiag_of_lt D (hrc ▸ c.isLt)]
      exact congrArg (D r) (Fin.ext hrc.symm)
    · rcases Finset.eq_or_eq_of_mem_pair s with rfl | rfl
      · simp [hr]
      · simp [hrc, hc]
  · refine (hD hrc).trans (coeff_diagonal_eq_zero D.rectDiag fun j h => hrc ?_).symm
    simpa [hr, hc] using (h ⟨a, by simp⟩).trans (h ⟨b, by simp⟩).symm

/-- **A diagonal matrix is a diagonal tensor.** At the two sites `a ≠ b`, the square diagonal
matrix with diagonal `c` is the diagonal tensor with diagonal `c` and one index of dimension `q` at
each site. -/
@[simp]
theorem ofMatrix_diagonal [AddCommMonoid K] {q : ℕ} (c : Fin q → K) :
    ofMatrix hab (Matrix.diagonal c) = diagonal (fun _ => q) c := by
  have hdim : (ofMatrix hab (Matrix.diagonal c)).dim = fun _ => q :=
    funext fun s => by simp [dim_ofMatrix]
  rw [ofMatrix_eq_diagonal hab (Matrix.isRectDiag_iff_isDiag.2 (Matrix.isDiag_diagonal c)), hdim,
    Matrix.rectDiag_eq_diag, Matrix.diag_diagonal]

/-- The flattening of `ofMatrix hab M` across the site `a` is `M`, read through the indices at `a`
and at `b`. -/
theorem flattening_ofMatrix (M : Matrix (Fin m) (Fin n) K) :
    (ofMatrix hab M).flattening {⟨a, by simp⟩} = M.submatrix
      (fun x => Fin.cast (dim_ofMatrix_left hab M) (x ⟨_, Finset.mem_singleton_self _⟩))
      (fun y => Fin.cast (dim_ofMatrix_right hab M)
        (y ⟨⟨b, by simp⟩, by simp [Subtype.ext_iff, hab.symm]⟩)) := by
  ext x y
  simp [flattening_apply, Equiv.piEquivPiSubtypeProd_symm_apply, Subtype.ext_iff, hab.symm]

/-- The flattening rank of `ofMatrix hab M` across the site `a` is the rank of `M`. -/
@[simp]
theorem flatRank_ofMatrix [Semiring K] (M : Matrix (Fin m) (Fin n) K) :
    (ofMatrix hab M).flatRank {⟨a, by simp⟩} = M.rank := by
  -- `a` is the only party of the rows and `b` the only one of the columns, so reading the indices
  -- there is a bijection.
  let _ : Unique {p // p ∈ ({⟨a, by simp⟩} : Finset ({a, b} : Finset X))} :=
    ⟨⟨⟨_, Finset.mem_singleton_self _⟩⟩, fun p => Subtype.ext (Finset.mem_singleton.1 p.property)⟩
  let _ : Unique {p // p ∉ ({⟨a, by simp⟩} : Finset ({a, b} : Finset X))} :=
    ⟨⟨⟨⟨b, by simp⟩, by simp [Subtype.ext_iff, hab.symm]⟩⟩, fun ⟨p, hp⟩ => Subtype.ext <|
      (Finset.eq_or_eq_of_mem_pair p).resolve_left (by simpa using hp)⟩
  let er := (Equiv.piUnique fun p : {p // p ∈ ({⟨a, by simp⟩} : Finset ({a, b} : Finset X))} =>
    Fin ((ofMatrix hab M).dim p)).trans (finCongr (dim_ofMatrix_left hab M))
  let ec := (Equiv.piUnique fun p : {p // p ∉ ({⟨a, by simp⟩} : Finset ({a, b} : Finset X))} =>
    Fin ((ofMatrix hab M).dim p)).trans (finCongr (dim_ofMatrix_right hab M))
  rw [flatRank_def, flattening_ofMatrix]
  -- `er` and `ec` evaluate at `default`, which is `a`, resp. `b`, by definition of the two
  -- instances above.
  exact M.rank_submatrix er ec

variable [CommSemiring K] {m' n' : ℕ}

/-- **Submatrices of the flattening are integral restrictions.** For a tensor `U` at the two sites
`{a, b}` and an absolute value `v`, every submatrix of the flattening of `U` across the site `a`,
as a tensor at `a` and `b`, is an integral restriction of `U`: its coordinates are coordinates of
`U`. -/
theorem isIntegralRestriction_ofMatrix_submatrix_flattening [Nontrivial K]
    (v : AbsoluteValue K ℝ) (U : CoordTensor K ({a, b} : Finset X))
    (ρ : Fin m → ∀ p : {p // p ∈ ({⟨a, by simp⟩} : Finset ({a, b} : Finset X))}, Fin (U.dim p))
    (γ : Fin n → ∀ p : {p // p ∉ ({⟨a, by simp⟩} : Finset ({a, b} : Finset X))}, Fin (U.dim p)) :
    (ofMatrix hab ((U.flattening {⟨a, by simp⟩}).submatrix ρ γ)).IsIntegralRestriction v U := by
  refine isIntegralRestriction_of_coeff_eq v (fun p i => if hp : (p : X) = a then
      ρ (Fin.cast (by simp [dim_ofMatrix, hp]) i) ⟨p, by simp [Subtype.ext_iff, hp]⟩
    else γ (Fin.cast (by simp [dim_ofMatrix, hp]) i) ⟨p, by simp [Subtype.ext_iff, hp]⟩)
    fun x => ?_
  simp only [coeff_ofMatrix, submatrix_apply, flattening_apply]
  congr 1
  funext p
  obtain ⟨p, hp⟩ := p
  rcases Finset.mem_insert.1 hp with rfl | hpb
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply]
  · rw [Finset.mem_singleton] at hpb
    subst hpb
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, Subtype.ext_iff, hab.symm]

/-- **Multiplication on both sides is a restriction.** `A * M * B`, as a tensor at the two sites
`a ≠ b`, is a restriction of `M`, by `A` at `a` and the transpose of `B` at `b`. -/
theorem restrictLE_ofMatrix_mul_mul (A : Matrix (Fin m') (Fin m) K) (M : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin n) (Fin n') K) : (ofMatrix hab (A * M * B)).restrictLE (ofMatrix hab M) :=
  restrictLE_iff.2 ⟨factor hab A M B, coeff_ofMatrix_mul_mul hab A M B⟩

/-- **Multiplication by integral matrices is an integral restriction.** For an absolute value `v`
and matrices `A` and `B` with entries in `O_v = {x : v x ≤ 1}`, `A * M * B`, as a tensor at the
two sites `a ≠ b`, is an integral restriction of `M`. -/
theorem isIntegralRestriction_ofMatrix_mul_mul {v : AbsoluteValue K ℝ}
    {A : Matrix (Fin m') (Fin m) K} {B : Matrix (Fin n) (Fin n') K} (hA : ∀ i j, v (A i j) ≤ 1)
    (hB : ∀ i j, v (B i j) ≤ 1) (M : Matrix (Fin m) (Fin n) K) :
    (ofMatrix hab (A * M * B)).IsIntegralRestriction v (ofMatrix hab M) := by
  refine isIntegralRestriction_iff.2 ⟨factor hab A M B, fun s i j => ?_,
    coeff_ofMatrix_mul_mul hab A M B⟩
  unfold factor
  split_ifs
  · rw [submatrix_apply]
    exact hA _ _
  · rw [submatrix_apply, transpose_apply]
    exact hB _ _

end TauCeti.CoordTensor
