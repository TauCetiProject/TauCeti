/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `GL`, its diagonal embedding `Matrix.GeneralLinearGroup.diagonal` and
-- `Matrix.GeneralLinearGroup.det` occur in the statements below.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- Permutation matrices provide the canonical normalizer action on diagonal matrices.
public import Mathlib.LinearAlgebra.Matrix.Permutation
-- `Subgroup.centralizer` and its maximal-commutative-subgroup API occur below.
public import TauCeti.Algebra.Group.Subgroup.Centralizer
-- `Matrix.IsDiag` occurs in the statements below.
public import Mathlib.LinearAlgebra.Matrix.IsDiag
-- `Nat.card` occurs in the statement of `TauCeti.natCard_diagonalTorus`.
public import Mathlib.SetTheory.Cardinal.Finite
-- `Nat.card_units`, the number of units of a `GroupWithZero`.
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Diagonal elements of the general linear group, and the diagonal torus

A family of units indexed by a finite type `ι` is the diagonal of an invertible diagonal matrix,
and Mathlib's `Matrix.GeneralLinearGroup.diagonal : (ι → kˣ) →* GL ι k` is this injective group
homomorphism. Its conjugation action, trace, determinant and behaviour under ring maps are recorded
here, together with the fact that the diagonal entries of an invertible diagonal matrix are units.

The image of `Matrix.GeneralLinearGroup.diagonal` is the **diagonal torus**

`TauCeti.diagonalTorus k n =
  (Matrix.GeneralLinearGroup.diagonal : (Fin n → kˣ) →* GL (Fin n) k).range`

of `GL n k`, for which three descriptions are given. As the range of an injective homomorphism
it is isomorphic to the coordinatewise units `Fin n → kˣ` (`TauCeti.diagonalTorusEquiv`), whence
its order `(q - 1)ⁿ` over a division semiring with `q` elements
(`TauCeti.natCard_diagonalTorus`). An invertible matrix lies in it exactly when it is diagonal
(`TauCeti.mem_diagonalTorus_iff`). Over a commutative semiring with cancellation by nonzero
scalars, a diagonal element with pairwise distinct entries has this torus as its centralizer
(`TauCeti.centralizer_diagGL_of_injective`). And when there are at least two units, the torus is
its own centralizer (`TauCeti.centralizer_diagonalTorus`), hence a maximal abelian subgroup of
`GL n k`.

The hypothesis that `kˣ` is nontrivial cannot be dropped: over a semiring with a single unit,
such as `𝔽₂`, the torus is trivial (`TauCeti.diagonalTorus_eq_bot`) while its centralizer is the
whole of `GL n k` (`TauCeti.centralizer_diagonalTorus_eq_top`).

A scalar matrix is central in `GL ι k` over any commutative semiring
(`TauCeti.scalar_mem_center`), as is the scalar matrix of a unit of `k` in `GL ι A` for a
`k`-algebra `A` (`TauCeti.scalar_algebraMap_mem_center`), and
`Matrix.GeneralLinearGroup.diagonal` sends a constant family to the corresponding scalar
element (`TauCeti.diagGL_const`).

## Main definitions

* `TauCeti.diagonalTorus`: the subgroup of invertible diagonal matrices in `GL n k`.
* `TauCeti.diagonalTorusEquiv`: the identification `(Fin n → kˣ) ≃* diagonalTorus k n`.
* `TauCeti.detOneRescale`: the explicit rescaling of the first column of an invertible matrix
  that makes its determinant one.

## Main statements

* `TauCeti.diagGL_coe_fin_two`: the matrix underlying `GeneralLinearGroup.diagonal ![a, b]` is
  `diagonal ![a, b]`.
* `TauCeti.diagGL_mul_mul_inv_apply`: conjugation by `GeneralLinearGroup.diagonal t` acts on the
  `(i, j)` entry by
  `x ↦ tᵢ x tⱼ⁻¹`, and `TauCeti.diagGL_inv_mul_mul_apply` conjugation by its inverse;
  `TauCeti.coe_diagGL_mul_mul_inv_apply` and `TauCeti.coe_diagGL_inv_mul_mul_apply` are the same
  formulas for an arbitrary square matrix.
* `TauCeti.coe_diagGL_mulSingle_mul_mulSingle_inv`: over a ring, the diagonal matrix with `u` at
  `i`, `u⁻¹` at `j` and `1` elsewhere is `1 + (u - 1) E_{ii} + (u⁻¹ - 1) E_{jj}`.
* `TauCeti.isUnit_apply_of_isDiag`: the diagonal entries of an invertible diagonal matrix are
  units.
* `TauCeti.mem_range_diagGL_iff`: an invertible matrix is `GeneralLinearGroup.diagonal t` for
  some family of units `t` exactly when it is diagonal.
* `TauCeti.coe_inv_of_coe_eq_diagonal`: over a division ring, the inverse of an invertible
  diagonal matrix is the diagonal matrix of the inverse entries.
* `TauCeti.exists_det_eq_one_mul_map_eq_map_mul_diagGL`: a matrix intertwining another matrix with
  a diagonal matrix can be normalized to have determinant one while preserving the equation.
* `TauCeti.mem_diagonalTorus_iff`: membership in the torus is diagonality of the matrix.
* `TauCeti.mul_diagGL_of_coe_eq_permMatrix`: a permutation matrix moves past a diagonal by
  relabelling its entries.
* `TauCeti.natCard_diagonalTorus`: the torus has `(q - 1)ⁿ` elements over a division semiring
  with `q` elements.
* `TauCeti.neg_one_mem_diagonalTorus` and `TauCeti.map_det_diagonalTorus`: the torus contains `-1`,
  and the determinant maps it onto `kˣ` when `n ≥ 1`.
* `TauCeti.centralizer_diagGL_of_injective`: a diagonal element with pairwise distinct entries
  has the diagonal torus as its centralizer.
* `TauCeti.centralizer_diagonalTorus`: the diagonal torus is its own centralizer.
* `TauCeti.mem_centralizer_range_iff_apply_eq_zero_of_coe_eq_diagGL` and
  `TauCeti.mem_centralizer_range_iff_isDiag_of_coe_eq_diagGL`: inside any subgroup, an element
  centralizes a family of diagonal elements exactly when its entries vanish between the
  coordinates the family separates; for a family separating all coordinates, exactly when it is
  diagonal.
* `TauCeti.centralizer_diagonalTorus_eq_top`: over a semiring with a single unit the centralizer
  is instead the whole group.
* `TauCeti.scalar_mem_center` and `TauCeti.centralizer_scalar`: a scalar matrix is central, so its
  centralizer is the whole group.
* `TauCeti.diagGL_const` and `TauCeti.notMem_range_scalar_diagGL`: the diagonal embedding sends a
  constant family to the corresponding scalar element, and it is scalar *only* there.
* `TauCeti.diagGL_const_mul`: scaling all diagonal entries by `a` multiplies by the scalar `a`.
* `TauCeti.coe_diagGL_zpow_eq_smul`: a diagonal matrix of powers of `π` as a power of `π` times the
  image of a diagonal matrix over a subring containing `π`.
* `TauCeti.scalar_mul_inv_diagGL`: the scalar `a` times the inverse of the diagonal element of `t`
  is the diagonal element with entries `a * (t i)⁻¹`.
* `TauCeti.diagGL_fin_two_mul_swap`: `diag(a, b) diag(b, a) = (a b) I₂` over a commutative
  semiring.
* `Matrix.GeneralLinearGroup.conj_diagonal_mul_diagGL`: scaling the columns of `V` by
  coordinatewise units leaves `V * Matrix.diagonal a * V⁻¹` unchanged.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 15.
-/

public section

open Matrix

universe u

namespace TauCeti

variable {k : Type u} {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

section Semiring

variable [Semiring k]

/-- The matrix underlying `GeneralLinearGroup.diagonal ![a, b]` is the diagonal matrix with entries
`a` and `b`. -/
theorem diagGL_coe_fin_two (a b : kˣ) :
    (GeneralLinearGroup.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) k) =
        Matrix.diagonal ![(a : k), b] := by
  rw [GeneralLinearGroup.coe_diagonal_apply]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Conjugating an arbitrary square matrix by a diagonal matrix `t` acts on its `(i, j)` entry
by `x ↦ tᵢ x tⱼ⁻¹`. -/
theorem coe_diagGL_mul_mul_inv_apply (t : ι → kˣ) (x : Matrix ι ι k) (i j : ι) :
    ((GeneralLinearGroup.diagonal t : Matrix ι ι k) * x *
        (((GeneralLinearGroup.diagonal t)⁻¹ : GL ι k) : Matrix ι ι k)) i j =
      ((t i : kˣ) : k) * x i j * (((t j)⁻¹ : kˣ) : k) := by
  rw [← map_inv, GeneralLinearGroup.coe_diagonal_apply, GeneralLinearGroup.coe_diagonal_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.inv_apply]

/-- Conjugation by a diagonal matrix `t` acts on the `(i, j)` entry of a matrix by
`x ↦ tᵢ x tⱼ⁻¹`. -/
theorem diagGL_mul_mul_inv_apply (t : ι → kˣ) (g : GL ι k) (i j : ι) :
    ((GeneralLinearGroup.diagonal t * g * (GeneralLinearGroup.diagonal t)⁻¹ : GL ι k) : Matrix ι
        ι k) i j =
      ((t i : kˣ) : k) * ((g : GL ι k) : Matrix ι ι k) i j * (((t j)⁻¹ : kˣ) : k) := by
  rw [Units.val_mul, Units.val_mul, coe_diagGL_mul_mul_inv_apply]

/-- Conjugating an arbitrary square matrix by the inverse of a diagonal matrix `t` acts on its
`(i, j)` entry by `x ↦ tᵢ⁻¹ x tⱼ`. -/
theorem coe_diagGL_inv_mul_mul_apply (t : ι → kˣ) (x : Matrix ι ι k) (i j : ι) :
    ((((GeneralLinearGroup.diagonal t)⁻¹ : GL ι k) : Matrix ι ι k) * x *
        GeneralLinearGroup.diagonal t) i j =
      (((t i)⁻¹ : kˣ) : k) * x i j * ((t j : kˣ) : k) := by
  rw [← map_inv, GeneralLinearGroup.coe_diagonal_apply, GeneralLinearGroup.coe_diagonal_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.inv_apply]

/-- Conjugation by the inverse of a diagonal matrix `t` acts on the `(i, j)` entry of a matrix by
`x ↦ tᵢ⁻¹ x tⱼ`. -/
theorem diagGL_inv_mul_mul_apply (t : ι → kˣ) (g : GL ι k) (i j : ι) :
    (((GeneralLinearGroup.diagonal t)⁻¹ * g * GeneralLinearGroup.diagonal t : GL ι k) : Matrix ι
        ι k) i j =
      (((t i)⁻¹ : kˣ) : k) * ((g : GL ι k) : Matrix ι ι k) i j * ((t j : kˣ) : k) := by
  rw [Units.val_mul, Units.val_mul, coe_diagGL_inv_mul_mul_apply]

/-- The trace of a diagonal element of the general linear group is the sum of its diagonal
entries. -/
theorem trace_diagGL (t : ι → kˣ) :
    (GeneralLinearGroup.diagonal t : Matrix ι ι k).trace = ∑ i, (t i : k) := by
  rw [GeneralLinearGroup.coe_diagonal_apply, Matrix.trace_diagonal]

/-- Applying a ring homomorphism entrywise to `GeneralLinearGroup.diagonal t` gives the diagonal
matrix of the mapped
units. Unlike `TauCeti.map_diagGL`, this assumes no commutativity. -/
@[simp]
theorem _root_.RingHom.unitsMap_mapMatrix_diagGL {S : Type*} [Semiring S] (f : k →+* S)
    (t : ι → kˣ) :
    Units.map (f.mapMatrix (m := ι) : Matrix ι ι k →* Matrix ι ι S)
        (GeneralLinearGroup.diagonal t) =
      GeneralLinearGroup.diagonal fun i ↦ Units.map (f : k →* S) (t i) := by
  ext i j
  simp [Matrix.diagonal_apply, apply_ite f]

/-- **A constant family of units embeds as the corresponding scalar element** of the general linear
group. Together with `TauCeti.notMem_range_scalar_diagGL` this says that the diagonal embedding is
scalar exactly on the constant families. -/
@[simp]
theorem diagGL_const (a : kˣ) :
    GeneralLinearGroup.diagonal (fun _ : ι => a) = Matrix.GeneralLinearGroup.scalar ι a :=
  Units.ext <| by rw [GeneralLinearGroup.coe_diagonal_apply, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply]

/-- Multiplying every diagonal entry by the same unit `a` multiplies the diagonal element by the
scalar element `a`. -/
theorem diagGL_const_mul (a : kˣ) (t : ι → kˣ) :
    GeneralLinearGroup.diagonal (fun i => a * t i) = Matrix.GeneralLinearGroup.scalar ι a *
        GeneralLinearGroup.diagonal t := by
  rw [← diagGL_const, ← map_mul, Pi.mul_def]

/-- The scalar element `a` times the inverse of a diagonal element is the diagonal element with
entries `a * (t i)⁻¹`. -/
theorem scalar_mul_inv_diagGL (a : kˣ) (t : ι → kˣ) :
    Matrix.GeneralLinearGroup.scalar ι a * (GeneralLinearGroup.diagonal t)⁻¹ =
      GeneralLinearGroup.diagonal fun i ↦ a * (t i)⁻¹ := by
  rw [diagGL_const_mul, ← map_inv, Pi.inv_def]

/-- An invertible diagonal matrix with two distinct diagonal entries is not scalar. -/
theorem notMem_range_scalar_diagGL {t : ι → kˣ} {i j : ι} (ht : t i ≠ t j) :
    (GeneralLinearGroup.diagonal t : Matrix ι ι k) ∉ Set.range (Matrix.scalar ι) := by
  rintro ⟨c, hc⟩
  refine ht (Units.ext ?_)
  have hi : c = (t i : k) := by simpa using congrFun (congrFun hc i) i
  have hj : c = (t j : k) := by simpa using congrFun (congrFun hc j) j
  rw [← hi, ← hj]

/-- A general-linear element whose underlying matrix is the permutation matrix of `π` moves
past a diagonal matrix by relabelling its diagonal entries along `π`. -/
theorem mul_diagGL_of_coe_eq_permMatrix
    (g : GL ι k) (π : Equiv.Perm ι) (hg : (g : Matrix ι ι k) = π.permMatrix k)
    (d : ι → kˣ) :
    g * GeneralLinearGroup.diagonal d = GeneralLinearGroup.diagonal (d ∘ π) * g := by
  ext i j
  simp only [Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, hg, PEquiv.mul_toMatrix_toPEquiv,
    PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, Matrix.diagonal_apply]
  grind

/-- The diagonal entries of an invertible diagonal matrix are units. Unlike Mathlib's
`Matrix.isUnit_diagonal`, this assumes no commutativity of `k`. -/
theorem isUnit_apply_of_isDiag {g : GL ι k} (hg : (g : Matrix ι ι k).IsDiag) (i : ι) :
    IsUnit ((g : Matrix ι ι k) i i) := by
  have := g.isUnit
  rw [← hg.diagonal_diag] at this
  exact Pi.isUnit_iff.mp (isUnit_diagonal_iff.mp this) i

/-- An invertible matrix is `GeneralLinearGroup.diagonal t` for some family of units `t` exactly
when it is a diagonal matrix. -/
theorem mem_range_diagGL_iff {g : GL ι k} :
    g ∈ Set.range (GeneralLinearGroup.diagonal : (ι → kˣ) → GL ι k) ↔
      (g : Matrix ι ι k).IsDiag := by
  refine ⟨?_, fun hg => ⟨fun i => (isUnit_apply_of_isDiag hg i).unit, Units.ext ?_⟩⟩
  · rintro ⟨t, rfl⟩
    rw [GeneralLinearGroup.coe_diagonal_apply]
    exact Matrix.isDiag_diagonal _
  · rw [GeneralLinearGroup.coe_diagonal_apply]
    simp only [IsUnit.unit_spec]
    exact hg.diagonal_diag

/-- The **diagonal torus** of `GL n k`: the image of the coordinatewise units under
`Matrix.GeneralLinearGroup.diagonal`. -/
def diagonalTorus (k : Type u) [Semiring k] (n : ℕ) : Subgroup (GL (Fin n) k) :=
  MonoidHom.range (GeneralLinearGroup.diagonal (R := k) (n := Fin n))

/-- Membership in the diagonal torus, read off its definition as a range: an element lies in it
exactly when it is `GeneralLinearGroup.diagonal t` for a family of units `t`. -/
theorem mem_diagonalTorus_iff_exists_diagGL {g : GL (Fin n) k} :
    g ∈ diagonalTorus k n ↔ ∃ t : Fin n → kˣ, GeneralLinearGroup.diagonal t = g :=
  MonoidHom.mem_range

/-- An invertible matrix lies in the diagonal torus exactly when it is a diagonal matrix. -/
@[simp]
theorem mem_diagonalTorus_iff {g : GL (Fin n) k} :
    g ∈ diagonalTorus k n ↔ (g : Matrix (Fin n) (Fin n) k).IsDiag :=
  mem_diagonalTorus_iff_exists_diagGL.trans mem_range_diagGL_iff

/-- The diagonal torus is the group of coordinatewise units. -/
noncomputable def diagonalTorusEquiv (k : Type u) [Semiring k] (n : ℕ) :
    (Fin n → kˣ) ≃* diagonalTorus k n :=
  MonoidHom.ofInjective GeneralLinearGroup.diagonal_injective

/-- The torus element attached to a family of units is `GeneralLinearGroup.diagonal t`. -/
@[simp]
theorem coe_diagonalTorusEquiv_apply (t : Fin n → kˣ) :
    ((diagonalTorusEquiv k n t : diagonalTorus k n) : GL (Fin n) k) =
        GeneralLinearGroup.diagonal t :=
  MonoidHom.ofInjective_apply GeneralLinearGroup.diagonal_injective

/-- The `i`-th coordinate character of a torus element is its `(i, i)` matrix entry. -/
@[simp]
theorem coe_diagonalTorusEquiv_symm_apply (g : diagonalTorus k n) (i : Fin n) :
    (((diagonalTorusEquiv k n).symm g i : kˣ) : k) =
      ((g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i i := by
  have h : GeneralLinearGroup.diagonal ((diagonalTorusEquiv k n).symm g) = (g : GL (Fin n) k) :=
    MonoidHom.apply_ofInjective_symm GeneralLinearGroup.diagonal_injective g
  conv_rhs => rw [← h, GeneralLinearGroup.coe_diagonal_apply]
  rw [Matrix.diagonal_apply_eq]

/-- **The order of the diagonal torus**: over a division semiring with `q` elements it has
`(q - 1)ⁿ` elements, one invertible scalar per diagonal entry. Over an infinite division semiring
both sides vanish when `n > 0`. -/
theorem natCard_diagonalTorus (k : Type u) [DivisionSemiring k] (n : ℕ) :
    Nat.card (diagonalTorus k n) = (Nat.card k - 1) ^ n := by
  rw [← Nat.card_congr (diagonalTorusEquiv k n).toEquiv, Nat.card_fun, Nat.card_units,
    Nat.card_fin]

/-- An element centralizing the diagonal torus commutes, as a matrix, with every diagonal matrix
of units. -/
theorem commute_diagonal_of_mem_centralizer {g : GL (Fin n) k}
    (hg : g ∈ Subgroup.centralizer (diagonalTorus k n : Set (GL (Fin n) k))) (t : Fin n → kˣ) :
    Commute (Matrix.diagonal fun i => (t i : k)) (g : Matrix (Fin n) (Fin n) k) := by
  have h := congrArg Units.val <|
    Subgroup.mem_centralizer_iff.mp hg _ (mem_diagonalTorus_iff_exists_diagGL.mpr ⟨t, rfl⟩)
  rwa [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply] at h

section Subsingleton

variable [Subsingleton kˣ]

/-- Over a semiring with only one unit, such as `𝔽₂`, the diagonal torus is trivial. -/
theorem diagonalTorus_eq_bot : diagonalTorus k n = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro - ⟨t, rfl⟩
  rw [Subgroup.mem_bot, Subsingleton.elim t 1, map_one]

/-- Over a semiring with only one unit the centralizer of the diagonal torus is the whole group,
while the torus itself is trivial by `TauCeti.diagonalTorus_eq_bot`. So the hypothesis
`Nontrivial kˣ` of `TauCeti.centralizer_diagonalTorus` cannot simply be dropped: the two
subgroups differ as soon as `GL n k` is nontrivial, as it is over `𝔽₂` for `n ≥ 2`. -/
theorem centralizer_diagonalTorus_eq_top :
    Subgroup.centralizer (diagonalTorus k n : Set (GL (Fin n) k)) = ⊤ := by
  simp [diagonalTorus_eq_bot, Subgroup.centralizer_eq_top_iff_subset]

end Subsingleton

end Semiring

/-- A diagonal matrix of powers of `π`, with nonnegative exponents, is the image of the diagonal
matrix of the same powers of `ϖ`. -/
theorem coe_diagGL_zpow_natCast {R : Type*} [CommSemiring R] {K : Type*} [Semiring K]
    [Algebra R K] {ϖ : R} {π : Kˣ} (hπ : algebraMap R K ϖ = π) (α : ι → ℕ) :
    ((GeneralLinearGroup.diagonal fun i ↦ π ^ (α i : ℤ) : GL ι K) : Matrix ι ι
        K) =
      (diagonal fun i ↦ ϖ ^ α i).map (algebraMap R K) := by
  ext i j
  by_cases hij : i = j <;> simp [hij, ← hπ]

/-- Adding a common shift `m` to the exponents of `diag(π^a)` multiplies it by the scalar `π^m`. -/
theorem diagGL_zpow_add_const {K : Type*} [Semiring K] {π : Kˣ} (a : ι → ℤ) (m : ℤ) :
    (GeneralLinearGroup.diagonal fun i ↦ π ^ (a i + m) : GL ι K) =
      GeneralLinearGroup.scalar ι (π ^ m) * GeneralLinearGroup.diagonal fun i ↦ π ^ a i := by
  rw [← diagGL_const_mul]
  congr 1
  funext i
  rw [add_comm, _root_.zpow_add]

/-- If `c ≤ a i` for all `i`, then `diag(π^a)` is `π^c` times the image of the diagonal matrix of
the powers `ϖ ^ (a i - c)`. -/
theorem coe_diagGL_zpow_eq_smul {R : Type*} [CommSemiring R] {K : Type*} [Semiring K]
    [Algebra R K] {ϖ : R} {π : Kˣ} (hπ : algebraMap R K ϖ = π) {a : ι → ℤ} {c : ℤ}
    (hc : ∀ i, c ≤ a i) : ((GeneralLinearGroup.diagonal fun i ↦ π ^ a i : GL ι K) : Matrix ι ι K) =
      ((π ^ c : Kˣ) : K) • (diagonal fun i ↦ ϖ ^ (a i - c).toNat).map (algebraMap R K) := by
  have h : (GeneralLinearGroup.diagonal fun i ↦ π ^ a i : GL ι K) =
      GeneralLinearGroup.scalar ι (π ^ c) *
        GeneralLinearGroup.diagonal fun i ↦ π ^ ((a i - c).toNat : ℤ) := by
    simp only [← diagGL_zpow_add_const, Int.toNat_of_nonneg (sub_nonneg.2 (hc _)), sub_add_cancel]
  rw [h, Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, ← smul_eq_diagonal_mul,
    coe_diagGL_zpow_natCast hπ]

section CommSemiring

variable [CommSemiring k]

/-- Over a commutative semiring, conjugation by a diagonal matrix leaves diagonal entries
unchanged. -/
@[simp]
theorem diagGL_mul_mul_inv_apply_self (t : ι → kˣ) (g : GL ι k) (i : ι) :
    ((GeneralLinearGroup.diagonal t * g * (GeneralLinearGroup.diagonal t)⁻¹ : GL ι k) : Matrix ι
        ι k) i i =
      ((g : GL ι k) : Matrix ι ι k) i i := by
  rw [diagGL_mul_mul_inv_apply, mul_right_comm, Units.mul_inv, one_mul]

/-- Over a commutative semiring, inverse conjugation by a diagonal matrix leaves diagonal entries
unchanged. -/
@[simp]
theorem diagGL_inv_mul_mul_apply_self (t : ι → kˣ) (g : GL ι k) (i : ι) :
    (((GeneralLinearGroup.diagonal t)⁻¹ * g * GeneralLinearGroup.diagonal t : GL ι k) : Matrix ι
        ι k) i i =
      ((g : GL ι k) : Matrix ι ι k) i i := by
  rw [diagGL_inv_mul_mul_apply, mul_right_comm, Units.inv_mul, one_mul]

/-- **Swapping the entries of a `2 × 2` diagonal matrix inverts it up to a scalar:**
`diag(a, b) diag(b, a) = (a b) I₂`. For a prime `p`, `diag(1, p) = p diag(p, 1)⁻¹`. -/
theorem diagGL_fin_two_mul_swap (a b : kˣ) :
    GeneralLinearGroup.diagonal ![a, b] * GeneralLinearGroup.diagonal ![b, a] =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (a * b) := by
  rw [← map_mul, ← diagGL_const]
  congr 1
  funext i
  fin_cases i <;> simp [mul_comm]

/-- The diagonal torus is commutative. -/
instance instIsMulCommutativeDiagonalTorus : IsMulCommutative (diagonalTorus k n) :=
  Subgroup.range_isMulCommutative _

section Scalar

/-- The scalar matrix of the image of a unit of `k` in a `k`-algebra `A` is central in `GL ι A`. -/
theorem scalar_algebraMap_mem_center {A : Type*} [Semiring A] [Algebra k A] (u : kˣ) :
    Matrix.GeneralLinearGroup.scalar ι (Units.map (algebraMap k A : k →* A) u) ∈
      Subgroup.center (GL ι A) :=
  Subgroup.mem_center_iff.mpr fun g => Units.ext
    (Matrix.scalar_commute _ (Algebra.commutes (u : k)) (g : Matrix ι ι A)).symm

/-- **A scalar matrix is central in `GL ι k`**. Mathlib's
`Matrix.GeneralLinearGroup.scalar_commute` asks for a commutative ring. -/
theorem scalar_mem_center (u : kˣ) :
    Matrix.GeneralLinearGroup.scalar ι u ∈ Subgroup.center (GL ι k) := by
  simpa using scalar_algebraMap_mem_center (A := k) u

/-- A scalar matrix in a subgroup of a general linear group is central in that subgroup. -/
theorem _root_.Subgroup.scalar_mem_center {H : Subgroup (GL ι k)} {g : H} {u : kˣ}
    (hg : (g : GL ι k) = Matrix.GeneralLinearGroup.scalar ι u) : g ∈ Subgroup.center H := by
  have hc : (g : GL ι k) ∈ Subgroup.center (GL ι k) := hg.symm ▸ TauCeti.scalar_mem_center u
  exact Subgroup.comap_center_le_center (f := H.subtype) H.subtype_injective
    (Subgroup.mem_comap.mpr hc)

/-- **The centralizer of a scalar matrix is everything**, scalar matrices being central. The size of
its conjugacy class is `TauCeti.ncard_carrier_mk_scalar`, in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer`. -/
@[simp]
theorem centralizer_scalar (u : kˣ) :
    Subgroup.centralizer {Matrix.GeneralLinearGroup.scalar ι u} = ⊤ :=
  Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr (scalar_mem_center u))

end Scalar

section CentralizerDiagGL

variable [IsLeftCancelMulZero k]

/-- Over a commutative semiring with left cancellation by nonzero scalars, the centralizer of
`GeneralLinearGroup.diagonal t` with pairwise distinct diagonal entries is the
`diagonalTorus k n`. -/
theorem centralizer_diagGL_of_injective {n : ℕ} {t : Fin n → kˣ}
    (ht : Function.Injective t) : Subgroup.centralizer {GeneralLinearGroup.diagonal t} =
        diagonalTorus k n := by
  have htVal : Function.Injective fun i => (t i : k) := Units.val_injective.comp ht
  have htTorus : GeneralLinearGroup.diagonal t ∈ diagonalTorus k n :=
    mem_diagonalTorus_iff_exists_diagGL.mpr ⟨t, rfl⟩
  refine le_antisymm (fun g hg => mem_diagonalTorus_iff.mpr ?_) ?_
  · have hcomm : Commute (GeneralLinearGroup.diagonal t : Matrix (Fin n) (Fin n) k)
        (g : Matrix (Fin n) (Fin n) k) :=
      mem_centralizer_singleton_iff_commute_val.mp hg
    rw [GeneralLinearGroup.coe_diagonal_apply] at hcomm
    exact isDiag_of_commute_diagonal htVal hcomm
  · exact (Subgroup.le_centralizer (diagonalTorus k n)).trans
      (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr htTorus))

end CentralizerDiagGL

section IsLeftCancelMulZero

variable [IsLeftCancelMulZero k] [Nontrivial kˣ]

/-- **The diagonal torus is its own centralizer**, hence a maximal abelian subgroup of `GL n k`. -/
theorem centralizer_diagonalTorus :
    Subgroup.centralizer (diagonalTorus k n : Set (GL (Fin n) k)) = diagonalTorus k n := by
  refine le_antisymm (fun g hg => mem_diagonalTorus_iff.mpr fun i j hij => ?_)
    (Subgroup.le_centralizer _)
  obtain ⟨u, v, huv⟩ := exists_pair_ne kˣ
  refine apply_eq_zero_of_commute_diagonal
    (commute_diagonal_of_mem_centralizer hg fun m => if m = i then u else v) ?_
  rw [ite_eq_left rfl, ite_eq_right (Ne.symm hij)]
  exact fun h => huv (Units.ext h)

/-- A commutative subgroup of `GL n k` containing the diagonal torus equals it: this is the
maximality of the torus among abelian subgroups. -/
theorem eq_diagonalTorus_of_le_of_isMulCommutative (H : Subgroup (GL (Fin n) k))
    [IsMulCommutative H] (hle : diagonalTorus k n ≤ H) :
    H = diagonalTorus k n :=
  Subgroup.eq_of_centralizer_eq_self_of_le_of_isMulCommutative centralizer_diagonalTorus hle

end IsLeftCancelMulZero

section FamilyCentralizer

variable [IsLeftCancelMulZero k] {X : Type*} {P : Subgroup (GL ι k)} {T : X → P}
  {f : X → ι → kˣ}

/-- **The centralizer of a family of diagonal elements.** Suppose `T` sends each `x` to an element
of a subgroup `P` of `GL ι k` whose matrix is diagonal with entries `f x`. An element of `P`
commutes with every `T x` exactly when its `(i, j)` entry vanishes whenever some `f x` takes
different values at `i` and `j`. -/
theorem mem_centralizer_range_iff_apply_eq_zero_of_coe_eq_diagGL
    (hT : ∀ x, (T x : GL ι k) = GeneralLinearGroup.diagonal (f x)) (g : P) :
    g ∈ Subgroup.centralizer (Set.range T) ↔
      ∀ i j, (∃ x, f x i ≠ f x j) → ((g : GL ι k) : Matrix ι ι k) i j = 0 := by
  constructor
  · rintro hg i j ⟨x, hx⟩
    have hcomm := congrArg (fun y : P ↦ ((y : GL ι k) : Matrix ι ι k))
      (Subgroup.mem_centralizer_iff.mp hg (T x) ⟨x, rfl⟩)
    simp only [Subgroup.coe_mul, Units.val_mul, hT, GeneralLinearGroup.coe_diagonal_apply] at hcomm
    exact apply_eq_zero_of_commute_diagonal hcomm fun h ↦ hx (Units.ext h)
  · intro hg
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨x, rfl⟩
    refine Subtype.ext (Units.ext ?_)
    simp only [Subgroup.coe_mul, Units.val_mul, hT, GeneralLinearGroup.coe_diagonal_apply]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : f x i = f x j
    · rw [hij, mul_comm]
    · rw [hg i j ⟨x, hij⟩, mul_zero, zero_mul]

/-- **An element centralizing a separating family of diagonal elements is diagonal.** If every
pair of distinct coordinates is separated by some `f x`, an element of `P` commutes with every
`T x` exactly when its matrix is diagonal. -/
theorem mem_centralizer_range_iff_isDiag_of_coe_eq_diagGL
    (hT : ∀ x, (T x : GL ι k) = GeneralLinearGroup.diagonal (f x))
    (hf : Pairwise fun i j ↦ ∃ x, f x i ≠ f x j) (g : P) :
    g ∈ Subgroup.centralizer (Set.range T) ↔ ((g : GL ι k) : Matrix ι ι k).IsDiag := by
  rw [mem_centralizer_range_iff_apply_eq_zero_of_coe_eq_diagGL hT]
  refine ⟨fun h i j hij ↦ h i j (hf hij), fun h i j ⟨x, hx⟩ ↦ h ?_⟩
  rintro rfl
  exact hx rfl

end FamilyCentralizer

end CommSemiring

section DivisionRing

variable [DivisionRing k]

/-- The inverse of an invertible matrix that is the diagonal matrix of a family of scalars is the
diagonal matrix of their inverses. The scalars are automatically nonzero, by invertibility. -/
theorem coe_inv_of_coe_eq_diagonal {g : GL ι k} {d : ι → k}
    (hg : (g : Matrix ι ι k) = diagonal d) : ((g⁻¹ : GL ι k) : Matrix ι ι k) = diagonal d⁻¹ := by
  have hd (i : ι) : d i ≠ 0 := by
    have h := congrFun (congrFun g.mul_inv i) i
    rw [hg, diagonal_mul, one_apply_eq] at h
    exact left_ne_zero_of_mul_eq_one h
  refine Units.inv_eq_of_mul_eq_one_left ?_
  rw [hg, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (hd i))

end DivisionRing

section Ring

variable [Ring k]

/-- The diagonal matrix with `u` at `i`, `u⁻¹` at `j` and `1` elsewhere is
`1 + (u - 1) E_{ii} + (u⁻¹ - 1) E_{jj}`, for `i ≠ j`. -/
theorem coe_diagGL_mulSingle_mul_mulSingle_inv {i j : ι} (hij : i ≠ j) (u : kˣ) :
    (GeneralLinearGroup.diagonal (Pi.mulSingle i u * Pi.mulSingle j u⁻¹) : Matrix ι ι k) =
      1 + Matrix.single i i ((u : k) - 1) + Matrix.single j j (((u⁻¹ : kˣ) : k) - 1) := by
  rw [GeneralLinearGroup.coe_diagonal_apply]
  ext p q
  rw [Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    by_cases hpi : p = i
    · subst hpi
      simp [hij.symm]
    · by_cases hpj : p = j
      · subst hpj
        simp [hij]
      · simp [Ne.symm hpi, Ne.symm hpj, hpi, hpj]
  · have hi : ¬(i = p ∧ i = q) := fun h ↦ hpq (h.1.symm.trans h.2)
    have hj : ¬(j = p ∧ j = q) := fun h ↦ hpq (h.1.symm.trans h.2)
    simp [hpq, hi, hj]

/-- `-1` lies in the diagonal torus. -/
theorem neg_one_mem_diagonalTorus : (-1 : GL (Fin n) k) ∈ diagonalTorus k n :=
  mem_diagonalTorus_iff_exists_diagGL.2 ⟨fun _ ↦ -1, by
    ext i j
    by_cases h : i = j <;> simp [h]⟩

end Ring

variable [CommRing k]

/-- The determinant of a diagonal matrix is the product of its diagonal entries. -/
@[simp]
theorem det_diagGL (t : ι → kˣ) :
    Matrix.GeneralLinearGroup.det (GeneralLinearGroup.diagonal t) = ∏ i, t i := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_diagonal]

/-- The determinant of the diagonal matrix with `t` in position `i` and `1` elsewhere is `t`.
Simp proves it from `det_diagGL`, so it carries no `@[simp]`. -/
theorem det_diagGL_mulSingle (i : ι) (t : kˣ) :
    Matrix.GeneralLinearGroup.det (GeneralLinearGroup.diagonal (Pi.mulSingle i t)) = t := by
  rw [det_diagGL, Fintype.prod_pi_mulSingle']

/-- The determinant of `diag(1, d)` is `d`. -/
theorem det_diagGL_one_left (d : kˣ) : Matrix.GeneralLinearGroup.det
    (GeneralLinearGroup.diagonal ![1, d]) = d := by
  simp [Fin.prod_univ_two]

/-- Mapping the entries of `GeneralLinearGroup.diagonal t` along a ring homomorphism gives the
diagonal matrix of the
mapped units. -/
@[simp]
theorem map_diagGL {S : Type*} [CommRing S] (f : k →+* S) (t : ι → kˣ) :
    Matrix.GeneralLinearGroup.map f (GeneralLinearGroup.diagonal t) =
        GeneralLinearGroup.diagonal fun i ↦ Units.map (f : k →* S) (t i) :=
  f.unitsMap_mapMatrix_diagGL t

/-- Rescaling one column makes an invertible matrix have determinant one. For an empty index
type, every invertible matrix already has determinant one. -/
theorem exists_det_mul_diagGL_eq_one (P : GL ι k) :
    ∃ u : ι → kˣ, Matrix.GeneralLinearGroup.det (P * GeneralLinearGroup.diagonal u) = 1 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact ⟨1, Units.ext <| by simp [Matrix.GeneralLinearGroup.val_det_apply]⟩
  refine ⟨Pi.mulSingle i (Matrix.GeneralLinearGroup.det P)⁻¹, ?_⟩
  rw [map_mul, det_diagGL_mulSingle, mul_inv_cancel]

/-- Rescale the first column of an invertible matrix by the inverse of its determinant. The
result has determinant one (`TauCeti.det_detOneRescale`), and the operation is the identity on
determinant-one matrices (`TauCeti.detOneRescale_of_det_eq_one`).

Unlike `TauCeti.exists_det_mul_diagGL_eq_one`, the rescaling is an explicit formula, so it
commutes with entrywise ring homomorphisms (`TauCeti.map_detOneRescale`): it is a morphism of
schemes `GLₙ → SLₙ`. In rank zero it is the identity. -/
def detOneRescale (g : GL (Fin n) k) : GL (Fin n) k :=
  g * GeneralLinearGroup.diagonal fun i : Fin n ↦ if (i : ℕ) =
      0 then (Matrix.GeneralLinearGroup.det g)⁻¹ else 1

/-- The determinant-one rescaling multiplies on the right by the diagonal matrix
`diag((det g)⁻¹, 1, …, 1)`. -/
theorem detOneRescale_def (g : GL (Fin n) k) :
    detOneRescale g =
      g * GeneralLinearGroup.diagonal fun i : Fin n ↦ if (i : ℕ) =
          0 then (Matrix.GeneralLinearGroup.det g)⁻¹ else 1 :=
  (rfl)

/-- The determinant-one rescaling has determinant one. -/
@[simp]
theorem det_detOneRescale (g : GL (Fin n) k) :
    Matrix.GeneralLinearGroup.det (detOneRescale g) = 1 := by
  rw [detOneRescale, map_mul, det_diagGL]
  cases n with
  | zero =>
    rw [Fin.prod_univ_zero, mul_one]
    exact Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply])
  | succ m =>
    rw [Fin.prod_univ_succ]
    simp

/-- The determinant-one rescaling fixes matrices of determinant one. -/
theorem detOneRescale_of_det_eq_one {g : GL (Fin n) k}
    (hg : Matrix.GeneralLinearGroup.det g = 1) : detOneRescale g = g := by
  rw [detOneRescale, hg, inv_one]
  simp

/-- The determinant-one rescaling commutes with mapping the entries along a ring
homomorphism. -/
theorem map_detOneRescale {S : Type*} [CommRing S] (f : k →+* S) (g : GL (Fin n) k) :
    Matrix.GeneralLinearGroup.map f (detOneRescale g) =
      detOneRescale (Matrix.GeneralLinearGroup.map f g) := by
  rw [detOneRescale, detOneRescale, map_mul, map_diagGL, Matrix.GeneralLinearGroup.map_det]
  congr 2
  funext i
  split_ifs <;> simp

/-- If `P` intertwines `M` with a diagonal matrix, there is an intertwining matrix of determinant
one, obtained in the nonempty case by rescaling one of the columns of `P`. -/
theorem exists_det_eq_one_mul_map_eq_map_mul_diagGL {Q : Type*} [CommRing Q]
    (f : k →+* Q) (M : GL ι Q) (P : GL ι k) (t : ι → Qˣ)
    (h : M * Matrix.GeneralLinearGroup.map f P =
      Matrix.GeneralLinearGroup.map f P * GeneralLinearGroup.diagonal t) :
    ∃ P' : GL ι k, Matrix.GeneralLinearGroup.det P' = 1 ∧
      M * Matrix.GeneralLinearGroup.map f P' =
        Matrix.GeneralLinearGroup.map f P' * GeneralLinearGroup.diagonal t := by
  obtain ⟨u, hu⟩ := exists_det_mul_diagGL_eq_one P
  have hcomm : Commute (GeneralLinearGroup.diagonal t) (Matrix.GeneralLinearGroup.map f
      (GeneralLinearGroup.diagonal u)) := by
    rw [map_diagGL]
    exact (Commute.all _ _).map GeneralLinearGroup.diagonal
  refine ⟨P * GeneralLinearGroup.diagonal u, hu, ?_⟩
  rw [map_mul, ← mul_assoc, h, mul_assoc, hcomm.eq, ← mul_assoc]

/-- The determinant of an element of the diagonal torus is the product of its diagonal entries. -/
theorem det_of_mem_diagonalTorus {g : GL (Fin n) k} (hg : g ∈ diagonalTorus k n) :
    (Matrix.GeneralLinearGroup.det g : k) = ∏ i, (g : Matrix (Fin n) (Fin n) k) i i := by
  obtain ⟨t, rfl⟩ := hg
  simp

/-- **The determinant is surjective on the diagonal torus** of `GLₙ` for `n ≥ 1`. -/
theorem map_det_diagonalTorus [NeZero n] :
    (diagonalTorus k n).map Matrix.GeneralLinearGroup.det = ⊤ := by
  refine eq_top_iff.2 fun u _ ↦ ⟨GeneralLinearGroup.diagonal (Function.update 1 0 u), ?_, ?_⟩
  · exact mem_diagonalTorus_iff_exists_diagGL.2 ⟨_, rfl⟩
  · simp [det_diagGL, Finset.prod_update_of_mem]

end TauCeti

namespace Matrix.GeneralLinearGroup

/-- Scaling the columns of `V` by coordinatewise units leaves `V * Matrix.diagonal a * V⁻¹`
unchanged. -/
theorem conj_diagonal_mul_diagGL {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (V : GL ι R) (a : ι → R) (c : ι → Rˣ) :
    (V * GeneralLinearGroup.diagonal c).val * Matrix.diagonal a *
        (V * GeneralLinearGroup.diagonal c)⁻¹.val =
      V.val * Matrix.diagonal a * V⁻¹.val := by
  have hdiag : (GeneralLinearGroup.diagonal c).val * Matrix.diagonal a *
      (GeneralLinearGroup.diagonal c)⁻¹.val = Matrix.diagonal a := by
    rw [coe_diagonal_apply, (commute_diagonal _ a).eq, ← coe_diagonal_apply,
      Units.mul_inv_cancel_right]
  calc
    (V * GeneralLinearGroup.diagonal c).val * Matrix.diagonal a *
        (V * GeneralLinearGroup.diagonal c)⁻¹.val
        = V.val * ((GeneralLinearGroup.diagonal c).val * Matrix.diagonal a *
            (GeneralLinearGroup.diagonal c)⁻¹.val) * V⁻¹.val := by
          simp [mul_assoc]
    _ = V.val * Matrix.diagonal a * V⁻¹.val := by rw [hdiag]

end Matrix.GeneralLinearGroup
