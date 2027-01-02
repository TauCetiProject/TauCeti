/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- The Bruhat Weyl element and the Borel subgroup are compared with the diagonal normalizer below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
-- The monomial subgroup, which is the diagonal normalizer when there are enough units.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Monomial
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Coxeter.Length
import TauCeti.GroupTheory.Perm.Coxeter
import TauCeti.LinearAlgebra.Matrix.Triangular
-- `diagGL_mem_normalizer`: the diagonal torus normalizes the upper-unitriangular subgroup.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
-- `permutationGL_mul_diagGL_mem_upperUnitriangularGroup_iff`: a permutation matrix times a diagonal
-- matrix is upper unitriangular only when both factors are the identity.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Monomial
-- `Function.Injective.eq_id_of_le_id`: a permutation `σ` with `σ i ≤ i` for all `i` is trivial.
import TauCeti.Order.WellFounded.Injective

/-!
# The diagonal normalizer and the Bruhat data of `GL₂`

This file aligns upper-triangular Bruhat data with the monomial subgroup `Nₙ` of `GLₙ` and with
the diagonal normalizer. An upper-triangular monomial matrix is diagonal, so over every
commutative ring

`Bₙ ⊓ Nₙ = Tₙ`,

and hence `Bₙ ⊓ N(Tₙ) = Tₙ` over a domain with at least two units, where the monomial subgroup
is the normalizer `N(Tₙ)` of the diagonal torus.

Specializing to `GL₂`, the Weyl element used in the Bruhat decomposition is the permutation
matrix of the transposition, so it lies in `N(T)` and induces the nontrivial element of its
permutation quotient. In particular,

`B ⊓ N(T) = T`,

where `B` is the standard Borel subgroup. This is the kernel identification in the
rank-one `(B, N)`-pair: the already-established quotient `N(T) / T ≃ S₂` can equivalently be
written with `B ⊓ N(T)` as its denominator.

The assumption that there are at least two units is necessary in the intersection theorem for
the full group-theoretic normalizer. For example, over `𝔽₂` the diagonal torus of `GL₂` is
trivial, so its normalizer is all of `GL₂` and the displayed rank-one intersection would instead
be `B`. The intersection with the monomial subgroup needs no such assumption.

## Main definitions

* `Matrix.GeneralLinearGroup.bruhatPerm g`: over a field, the permutation `τ` with `g ∈ B τ B`.

## Main results

* `TauCeti.gl2WeylElement_eq_permutationGL_swap`: the Bruhat Weyl element is the permutation
  matrix of the transposition.
* `TauCeti.gl2WeylElement_mem_normalizer_diagonalTorus`: the Weyl element normalizes the diagonal
  torus.
* `TauCeti.gl2WeylElement_mem_normalizer_leviSubgroup`: the same for the diagonal matrices presented
  as a Levi subgroup.
* `TauCeti.diagonalNormalizerPerm_gl2WeylElement`: the Weyl element induces the transposition on
  the coordinate lines.
* `TauCeti.UpperTriangularGroup.inf_monomialGL_eq`: in every dimension, the intersection of the
  upper-triangular subgroup with the monomial subgroup is the diagonal torus.
* `TauCeti.UpperTriangularGroup.inf_normalizer_diagonalTorus_eq`: in every dimension, the
  intersection of the upper-triangular subgroup with the diagonal normalizer is the diagonal
  torus.
* `TauCeti.UpperTriangularGroup.permutationGL_inv_mul_mul_permutationGL_mem_iff`: when a
  conjugate by a permutation matrix is upper triangular.
* `TauCeti.permutationGL_mem_upperTriangularGroup_iff`: a permutation matrix is upper triangular
  only for the identity permutation.
* `TauCeti.UpperTriangularGroup.conj_swap_mem_of_apply_eq_zero`: conjugation by an adjacent
  transposition `a ⋖ b` preserves upper triangularity when the `(a, b)` entry vanishes.
* `TauCeti.UpperUnitriangularGroup.conj_swap_mem_of_apply_eq_zero`: the same for the
  upper-unitriangular subgroup.
* `TauCeti.transvectionUnit_mul_transvectionUnit_mul_permutationGL_mem`: the rank-one Bruhat
  factorization of a lower transvection by a unit.
* `TauCeti.UpperUnitriangularGroup.transvectionWeylElement_mul_mul_mem`: conjugation by the Weyl
  element at two adjacent indices preserves the upper-unitriangular matrices whose entry there is
  zero.
* `TauCeti.isLowerTriangular_permutationGL_inv_mul_mul_iff`: when the conjugate of an
  upper-triangular matrix by a permutation matrix is lower triangular.
* `TauCeti.permutationGL_swap_mul_mul_permutationGL_mem_of_lt` and
  `TauCeti.permutationGL_swap_mul_mul_permutationGL_mem`: the Tits multiplication step
  `s B τ ⊆ B s τ B`, over every commutative ring when `s τ` is longer than `τ`, and
  `s B τ ⊆ B s τ B ∪ B τ B` over a field.
* `TauCeti.exists_mem_blockTriangularGroup_mem_doubleCoset_permutationGL`: every double coset
  `B τ B` contains a lower triangular matrix, over every commutative ring.
* `TauCeti.closure_upperTriangularGroup_union_range_permutationGL`: the upper-triangular
  subgroup and permutation matrices generate `GLₘ(k)`.
* `TauCeti.eq_top_of_upperUnitriangularGroup_le`: the upper-unitriangular subgroup, the diagonal
  matrices and the simple Weyl elements generate `GLₘ(k)`.
* `TauCeti.exists_mem_doubleCoset_permutationGL`: the Bruhat decomposition of `GLₘ(k)` over any
  field, every element lies in `B τ B` for a permutation `τ`.
* `TauCeti.eq_of_mem_doubleCoset_permutationGL`: the double cosets `B τ B` of distinct permutations
  are disjoint, over every nontrivial commutative ring.
* `TauCeti.existsUnique_mem_doubleCoset_permutationGL`: over any field, including `𝔽₂`, every
  element of `GLₘ(k)` lies in `B τ B` for exactly one permutation `τ`.
* `Matrix.GeneralLinearGroup.bruhatPerm_eq_iff`: `bruhatPerm g = τ` if and only if `g ∈ B τ B`.
* `Matrix.GeneralLinearGroup.bruhatPerm_mul_mul`: `bruhatPerm` is constant on the double cosets
  of `B`.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), Sections 26.2–26.3 and 28.1.
* T. A. Springer, *Linear Algebraic Groups*, second edition (1998), Sections 8.3–8.4.
-/

public section

open Matrix

namespace TauCeti

universe u

noncomputable section

section WeylElement

variable (R : Type u) [Semiring R]

/-- The Weyl element in the Bruhat decomposition of `GL₂` is the permutation matrix of the
transposition of the two coordinate lines. -/
theorem gl2WeylElement_eq_permutationGL_swap :
    GL2WeylElement R = permutationGL (k := R) (Equiv.swap 0 1) := by
  apply Units.ext
  rw [permutationGL_coe, coe_gl2WeylElement]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Equiv.Perm.permMatrix]

/-- The Bruhat Weyl element normalizes the diagonal torus. -/
theorem gl2WeylElement_mem_normalizer_diagonalTorus :
    GL2WeylElement R ∈
      Subgroup.normalizer (diagonalTorus R 2 : Set (GL (Fin 2) R)) := by
  rw [gl2WeylElement_eq_permutationGL_swap]
  exact permutationGL_mem_normalizer (Equiv.swap 0 1)

/-- The Bruhat Weyl element normalizes the diagonal matrices, presented as the Levi subgroup of
`GL₂` for the ranking `id`. -/
theorem gl2WeylElement_mem_normalizer_leviSubgroup (R : Type u) [CommRing R] :
    GL2WeylElement R ∈
      Subgroup.normalizer (leviSubgroup (id : Fin 2 → Fin 2) R : Set (GL (Fin 2) R)) := by
  rw [leviSubgroup_eq_diagonalTorus_of_injective Function.injective_id]
  exact gl2WeylElement_mem_normalizer_diagonalTorus R

end WeylElement

section Field

variable {k : Type u} [Field k]

variable [Nontrivial kˣ]

/-- The coordinate permutation induced by the Bruhat Weyl element is the transposition. -/
theorem diagonalNormalizerPerm_gl2WeylElement :
    diagonalNormalizerPerm (k := k) (n := 2)
        ⟨GL2WeylElement k,
          gl2WeylElement_mem_normalizer_diagonalTorus (R := k)⟩ =
      Equiv.swap 0 1 := by
  simpa only [gl2WeylElement_eq_permutationGL_swap] using
    diagonalNormalizerPerm_permutationGL (k := k) (n := 2) (Equiv.swap 0 1)

end Field

section UpperTriangular

section CommRing

variable {R : Type u} [CommRing R] {n : ℕ}

namespace UpperTriangularGroup

/-- Every diagonal matrix is upper triangular, so the diagonal torus lies in the standard
upper-triangular subgroup. -/
theorem diagonalTorus_le :
    diagonalTorus R n ≤ upperTriangularGroup (Fin n) R := by
  intro g hg
  obtain ⟨d, rfl⟩ := mem_diagonalTorus_iff_exists_diagGL.mp hg
  exact diagGL_mem_upperTriangularGroup d

/-- Conjugating by the permutation matrix of `σ` gives an upper-triangular matrix exactly when
the entries of `g` at `(σ i, σ j)` vanish for all `j < i`. -/
theorem permutationGL_inv_mul_mul_permutationGL_mem_iff {ι : Type*} [Fintype ι]
    [LinearOrder ι] (σ : Equiv.Perm ι) (g : GL ι R) :
    (permutationGL (k := R) σ)⁻¹ * g * permutationGL (k := R) σ ∈ upperTriangularGroup ι R ↔
      ∀ ⦃i j : ι⦄, j < i → (g : Matrix ι ι R) (σ i) (σ j) = 0 := by
  rw [mem_iff, Matrix.IsUpperTriangular, Matrix.BlockTriangular]
  simp only [id, coe_permutationGL_inv_mul_mul_permutationGL_apply]

end UpperTriangularGroup

/-- Over a nontrivial commutative ring, the permutation matrix `P_σ` is upper triangular if and
only if `σ = 1`. -/
@[simp high]
theorem permutationGL_mem_upperTriangularGroup_iff [Nontrivial R] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {σ : Equiv.Perm ι} :
    permutationGL (k := R) σ ∈ upperTriangularGroup ι R ↔ σ = 1 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have hU := (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff ⟨_, h⟩ _).mpr rfl
  rw [← map_inv, permutationGL_mul_diagGL_mem_upperUnitriangularGroup_iff] at hU
  exact hU.1

/-- An upper-triangular `g` has lower-triangular conjugate `P_w⁻¹ g P_w` by the permutation
matrix of `w` exactly when its entries vanish at the pairs `i < j` that `w⁻¹` keeps in order. -/
theorem isLowerTriangular_permutationGL_inv_mul_mul_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    {w : Equiv.Perm ι} {g : GL ι R} (hg : (g : Matrix ι ι R).IsUpperTriangular) :
    (((permutationGL (k := R) w)⁻¹ * g * permutationGL (k := R) w : GL ι R) :
        Matrix ι ι R).IsLowerTriangular ↔
      ∀ i j, i < j → w.symm i < w.symm j → (g : Matrix ι ι R) i j = 0 := by
  simp only [IsLowerTriangular, BlockTriangular, OrderDual.toDual_lt_toDual,
    coe_permutationGL_inv_mul_mul_permutationGL_apply]
  constructor
  · intro h i j _ hw
    simpa using h hw
  · intro h a b hab
    rcases lt_trichotomy (w a) (w b) with hlt | heq | hgt
    · exact h _ _ hlt (by simpa using hab)
    · exact absurd (w.injective heq) (OrderDual.toDual_lt_toDual.mp hab).ne
    · exact hg hgt

end CommRing

section Monomial

variable {R : Type u} [CommRing R] {n : ℕ}

namespace UpperTriangularGroup

/-- An upper-triangular monomial matrix is diagonal: an upper-triangular matrix cannot carry a
nontrivial coordinate permutation. -/
theorem mem_diagonalTorus_of_mem_monomialGL {g : GL (Fin n) R}
    (hg : g ∈ upperTriangularGroup (Fin n) R) (hm : g ∈ monomialGL R n) :
    g ∈ diagonalTorus R n := by
  -- Over the zero ring every invertible matrix is the identity.
  cases subsingleton_or_nontrivial R
  · rw [Subsingleton.elim g 1]
    exact one_mem _
  obtain ⟨d, σ, rfl⟩ := mem_monomialGL_iff.mp hm
  obtain rfl : σ = 1 := permutationGL_mem_upperTriangularGroup_iff.mp
    ((Subgroup.mul_mem_cancel_left _ (diagGL_mem_upperTriangularGroup d)).mp hg)
  rw [map_one, mul_one]
  exact mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩

/-- The intersection of the upper-triangular subgroup of `GLₙ` with the monomial subgroup is
exactly the diagonal torus, over every commutative ring. -/
theorem inf_monomialGL_eq :
    upperTriangularGroup (Fin n) R ⊓ monomialGL R n = diagonalTorus R n :=
  le_antisymm (fun _ hg ↦ mem_diagonalTorus_of_mem_monomialGL hg.1 hg.2)
    (le_inf diagonalTorus_le diagonalTorus_le_monomialGL)

/-- Over a domain with at least two units, the intersection of the upper-triangular subgroup of
`GLₙ` with the normalizer of the diagonal torus is exactly the diagonal torus. -/
theorem inf_normalizer_diagonalTorus_eq [IsDomain R] [Nontrivial Rˣ] :
    upperTriangularGroup (Fin n) R ⊓
        Subgroup.normalizer (diagonalTorus R n : Set (GL (Fin n) R)) =
      diagonalTorus R n := by
  rw [normalizer_diagonalTorus_eq_monomialGL, inf_monomialGL_eq]

end UpperTriangularGroup

end Monomial

end UpperTriangular

end

/-- Conjugating by an adjacent transposition keeps an upper-triangular matrix upper triangular when
the entry in the swapped position vanishes. -/
theorem UpperTriangularGroup.conj_swap_mem_of_apply_eq_zero {R ι : Type*} [CommRing R] [Fintype ι]
    [LinearOrder ι] {a b : ι} (hab : a ⋖ b) {x : GL ι R} (hx : x ∈ upperTriangularGroup ι R)
    (hx0 : (x : Matrix ι ι R) a b = 0) :
    permutationGL (k := R) (Equiv.swap a b) * x * permutationGL (k := R) (Equiv.swap a b) ∈
      upperTriangularGroup ι R := by
  simpa only [permutationGL_swap_inv] using
    (UpperTriangularGroup.permutationGL_inv_mul_mul_permutationGL_mem_iff _ _).mpr
      ((UpperTriangularGroup.mem_iff.mp hx).submatrix_swap hab hx0)

/-- Conjugating by an adjacent transposition keeps an upper-unitriangular matrix upper unitriangular
when the entry in the swapped position vanishes. -/
theorem UpperUnitriangularGroup.conj_swap_mem_of_apply_eq_zero {R ι : Type*} [Ring R]
    [Fintype ι] [LinearOrder ι] {a b : ι} (hab : a ⋖ b) {x : GL ι R}
    (hx : x ∈ upperUnitriangularGroup ι R) (hx0 : (x : Matrix ι ι R) a b = 0) :
    permutationGL (k := R) (Equiv.swap a b) * x * permutationGL (k := R) (Equiv.swap a b) ∈
      upperUnitriangularGroup ι R := by
  have hx' := UpperUnitriangularGroup.mem_iff.1 hx
  have h : ((permutationGL (k := R) (Equiv.swap a b) * x * permutationGL (k := R)
      (Equiv.swap a b) : GL ι R) : Matrix ι ι R) =
        (x : Matrix ι ι R).submatrix (Equiv.swap a b) (Equiv.swap a b) := by
    ext i j
    rw [submatrix_apply, ← coe_permutationGL_inv_mul_mul_permutationGL_apply,
      permutationGL_swap_inv]
  rw [UpperUnitriangularGroup.mem_iff, h, isUpperUnitriangular_def]
  exact ⟨hx'.isUpperTriangular.submatrix_swap hab hx0, fun i ↦ hx'.apply_diag _⟩

/-- Conjugation by the Weyl element at two adjacent indices preserves the upper-unitriangular
matrices whose entry at these indices is zero. -/
theorem UpperUnitriangularGroup.transvectionWeylElement_mul_mul_mem {R ι : Type*} [Ring R]
    [Fintype ι] [LinearOrder ι] {k l : ι} (h : k ⋖ l) {w : GL ι R}
    (hw : w ∈ upperUnitriangularGroup ι R) (h0 : (w : Matrix ι ι R) k l = 0) :
    transvectionWeylElement h.lt.ne' * w * transvectionWeylElement h.lt.ne ∈
      upperUnitriangularGroup ι R := by
  have hs : transvectionWeylElement (A := R) h.lt.ne =
      permutationGL (Equiv.swap k l) * (GeneralLinearGroup.diagonal (Pi.mulSingle k (-1)))⁻¹ := by
    rw [transvectionWeylElement_eq_diagGL_mul_permutationGL, ← map_inv, ← Pi.mulSingle_inv,
      inv_neg, inv_one, permutationGL_mul_diagGL_mulSingle, Equiv.swap_apply_left]
  have := (Subgroup.mem_normalizer_iff.1 (diagGL_mem_normalizer (R := R) (Pi.mulSingle k (-1))) _).1
    (conj_swap_mem_of_apply_eq_zero h hw h0)
  rw [hs, transvectionWeylElement_eq_diagGL_mul_permutationGL, Equiv.swap_comm l k]
  simpa only [mul_assoc] using this

section Adjacent

section CommRing

variable {R : Type*} [CommRing R]

/-- The rank-one Bruhat factorization: for a unit `c`, the lower transvection `x_{ba}(c)` lies in
`B s x_{ab}(c⁻¹)`, where `s` is the transposition of `a` and `b`. -/
theorem transvectionUnit_mul_transvectionUnit_mul_permutationGL_mem {ι : Type*} [Fintype ι]
    [LinearOrder ι] {a b : ι} (hab : a < b) (c : Rˣ) :
    transvectionUnit hab.ne.symm (c : R) * transvectionUnit hab.ne (-(c⁻¹ : Rˣ) : R) *
        permutationGL (k := R) (Equiv.swap a b) ∈ upperTriangularGroup ι R := by
  have hfac := permutationGL_swap_mul_transvectionUnit hab.ne c⁻¹
  have hmem : permutationGL (k := R) (Equiv.swap a b) * transvectionUnit hab.ne (c⁻¹ : Rˣ).val *
      transvectionUnit hab.ne.symm (-c : R) ∈ upperTriangularGroup ι R := by
    rw [hfac, inv_inv, mul_assoc, ← transvectionUnit_add, add_neg_cancel, transvectionUnit_zero,
      mul_one]
    exact mul_mem (transvectionUnit_mem_upperTriangularGroup hab _)
      (UpperTriangularGroup.mem_iff.mpr
        (by rw [GeneralLinearGroup.coe_diagonal_apply]; exact Matrix.blockTriangular_diagonal _))
  have hinv := (upperTriangularGroup ι R).inv_mem hmem
  simpa only [_root_.mul_inv_rev, transvectionUnit_inv, neg_neg, permutationGL_swap_inv,
    mul_assoc] using hinv

/-- **The Tits multiplication step when the length increases.** Let `s` be the transposition of
adjacent indices `a ⋖ b`, and let `τ` be a permutation with `τ⁻¹ a < τ⁻¹ b`. Then
`s x τ ∈ B s τ B` for `x ∈ B`, over every commutative ring. -/
theorem permutationGL_swap_mul_mul_permutationGL_mem_of_lt {ι : Type*} [Fintype ι] [LinearOrder ι]
    {a b : ι} (hab : a ⋖ b) {x : GL ι R} (hx : x ∈ upperTriangularGroup ι R) {τ : Equiv.Perm ι}
    (hτ : τ.symm a < τ.symm b) :
    permutationGL (k := R) (Equiv.swap a b) * x * permutationGL (k := R) τ ∈
      DoubleCoset.doubleCoset
        (permutationGL (k := R) (Equiv.swap a b) * permutationGL (k := R) τ)
        (upperTriangularGroup ι R) (upperTriangularGroup ι R) := by
  obtain ⟨y, hy, hy0, c, rfl⟩ :=
    UpperTriangularGroup.exists_eq_mul_transvectionUnit hab.ne hx
  set s := permutationGL (k := R) (Equiv.swap a b)
  set P := permutationGL (k := R) τ with hP
  have hss (z : GL ι R) : s * (s * z) = z := by
    rw [← mul_assoc, permutationGL_swap_mul_self, one_mul]
  -- `τ` keeps `a` before `b`, so the transvection moves past `τ` into `B`
  have huP : P⁻¹ * transvectionUnit hab.ne c * P ∈ upperTriangularGroup ι R := by
    rw [hP, permutationGL_inv_mul_transvectionUnit_mul_permutationGL]
    exact transvectionUnit_mem_upperTriangularGroup hτ c
  refine DoubleCoset.mem_doubleCoset.mpr ⟨s * y * s,
    UpperTriangularGroup.conj_swap_mem_of_apply_eq_zero hab hy hy0, _, huP, ?_⟩
  simp only [mul_assoc, hss, mul_inv_cancel_left]

/-- **Every Bruhat double coset meets the opposite Borel subgroup**: for every permutation `τ` the
double coset `B τ B` of the upper triangular subgroup `B` of `GLₙ(R)`, over a commutative ring `R`,
contains a lower triangular matrix. -/
theorem exists_mem_blockTriangularGroup_mem_doubleCoset_permutationGL {n : ℕ}
    (τ : Equiv.Perm (Fin n)) :
    ∃ g ∈ blockTriangularGroup R (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ),
      g ∈ DoubleCoset.doubleCoset (permutationGL (k := R) τ) (upperTriangularGroup (Fin n) R)
        (upperTriangularGroup (Fin n) R) := by
  -- the product of the lower transvections `x_{i+1,i}(1)` along a reduced word of `τ` is such a
  -- matrix
  induction τ using (permCoxeterSystem n).induction_on_simple_mul with
  | one => exact ⟨1, one_mem _, by simpa using DoubleCoset.mem_doubleCoset_self _ _ _⟩
  | simple_mul i τ hlen ih =>
  have hlt := isLeftDescent_permCoxeterSystem_iff.not.1
    ((permCoxeterSystem n).not_isLeftDescent_iff.2 hlen)
  rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap]
  set a := BraidGroup.strand i
  set b := BraidGroup.strandSucc i
  have hab : a ⋖ b := Fin.covBy_of_val_add_one_eq (by simp [a, b])
  obtain ⟨g, hg, hgτ⟩ := ih
  obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hgτ
  have hβ : transvectionUnit hab.ne' 1 * (transvectionUnit hab.ne 1)⁻¹ *
      (permutationGL (Equiv.swap a b))⁻¹ ∈ upperTriangularGroup (Fin n) R := by
    simpa only [permutationGL_swap_inv, inv_one, Units.val_one, transvectionUnit_inv] using
      transvectionUnit_mul_transvectionUnit_mul_permutationGL_mem hab.lt (1 : Rˣ)
  have hstep := permutationGL_swap_mul_mul_permutationGL_mem_of_lt hab
    (mul_mem (transvectionUnit_mem_upperTriangularGroup hab.lt (1 : R)) hx)
    (τ := τ) ((not_lt.1 hlt).lt_of_ne (τ.symm.injective.ne hab.ne))
  rw [← map_mul] at hstep
  obtain ⟨x', hx', y', hy', h'⟩ := DoubleCoset.mem_doubleCoset.1 hstep
  refine ⟨transvectionUnit hab.ne' (1 : R) * _, mul_mem ?_ hg,
    DoubleCoset.mem_doubleCoset.2 ⟨_, mul_mem hβ hx', _, mul_mem hy' hy, ?_⟩⟩
  · refine mem_blockTriangularGroup_iff.2 ?_
    rw [coe_transvectionUnit]
    exact blockTriangular_transvection' (OrderDual.toDual_le_toDual.2 hab.le) 1
  · calc _ = transvectionUnit hab.ne' 1 * (transvectionUnit hab.ne 1)⁻¹ *
          (permutationGL (Equiv.swap a b))⁻¹ * (permutationGL (Equiv.swap a b) *
            (transvectionUnit hab.ne 1 * x) * permutationGL τ) * y := by group
      _ = _ := by
        rw [h']
        simp only [mul_assoc]

end CommRing

variable {k : Type u} [Field k]

/-- The Tits multiplication step for an adjacent transposition `s`: for `x ∈ B` and a
permutation `τ`, the product `s x τ` lies in `B s τ B ∪ B τ B`. -/
theorem permutationGL_swap_mul_mul_permutationGL_mem {ι : Type*} [Fintype ι] [LinearOrder ι]
    {a b : ι} (hab : a ⋖ b) {x : GL ι k} (hx : x ∈ upperTriangularGroup ι k) (τ : Equiv.Perm ι) :
    permutationGL (k := k) (Equiv.swap a b) * x * permutationGL (k := k) τ ∈
      DoubleCoset.doubleCoset
          (permutationGL (k := k) (Equiv.swap a b) * permutationGL (k := k) τ)
          (upperTriangularGroup ι k) (upperTriangularGroup ι k) ∪
        DoubleCoset.doubleCoset (permutationGL (k := k) τ)
          (upperTriangularGroup ι k) (upperTriangularGroup ι k) := by
  rcases lt_or_gt_of_ne (τ.symm.injective.ne hab.ne) with hτ | hτ
  · exact .inl (permutationGL_swap_mul_mul_permutationGL_mem_of_lt hab hx hτ)
  obtain ⟨y, hy, hy0, c, rfl⟩ :=
    UpperTriangularGroup.exists_eq_mul_transvectionUnit hab.ne hx
  have hsys := UpperTriangularGroup.conj_swap_mem_of_apply_eq_zero hab hy hy0
  set s := permutationGL (k := k) (Equiv.swap a b) with hs
  set P := permutationGL (k := k) τ with hP
  set u := transvectionUnit hab.ne c with hu
  have hsinv : s⁻¹ = s := permutationGL_swap_inv
  have hss (z : GL ι k) : s * (s * z) = z := by
    rw [← mul_assoc, permutationGL_swap_mul_self, one_mul]
  by_cases hc : c = 0
  · left
    refine DoubleCoset.mem_doubleCoset.mpr ⟨s * y * s, hsys, 1, one_mem _, ?_⟩
    simp only [hu, hc, transvectionUnit_zero, mul_one, mul_assoc, hss]
  · -- `τ` reverses `a` and `b`: factor `s u s` through the rank-one Bruhat cell.
    right
    set v := transvectionUnit hab.ne c⁻¹ with hv
    have hℓ : s * u * s = transvectionUnit hab.ne.symm c :=
      permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap hab.ne c
    have hℓv : s * u * s * v⁻¹ * s ∈ upperTriangularGroup ι k := by
      rw [hℓ, hv, transvectionUnit_inv]
      simpa only [Units.val_inv_eq_inv_val, Units.val_mk0] using
        transvectionUnit_mul_transvectionUnit_mul_permutationGL_mem hab.lt (.mk0 c hc)
    have hvP : (s * P)⁻¹ * v * (s * P) ∈ upperTriangularGroup ι k := by
      rw [hs, hP, hv, ← map_mul, permutationGL_inv_mul_transvectionUnit_mul_permutationGL]
      exact transvectionUnit_mem_upperTriangularGroup (by simpa [Equiv.Perm.mul_def] using hτ) _
    refine DoubleCoset.mem_doubleCoset.mpr ⟨s * y * s * (s * u * s * v⁻¹ * s),
      mul_mem hsys hℓv, (s * P)⁻¹ * v * (s * P), hvP, ?_⟩
    simp only [_root_.mul_inv_rev, hsinv, mul_assoc, hss, mul_inv_cancel_left,
      inv_mul_cancel_left]

/-- The upper-triangular subgroup and the permutation matrices generate `GLₘ(k)`. -/
theorem closure_upperTriangularGroup_union_range_permutationGL (k : Type u) [Field k]
    (m : ℕ) :
    Subgroup.closure ((upperTriangularGroup (Fin m) k : Set (GL (Fin m) k)) ∪
      Set.range (permutationGL (k := k))) = ⊤ := by
  set C := Subgroup.closure ((upperTriangularGroup (Fin m) k : Set (GL (Fin m) k)) ∪
    Set.range (permutationGL (k := k)))
  have hB : upperTriangularGroup (Fin m) k ≤ C := fun x hx ↦ Subgroup.subset_closure (Or.inl hx)
  have hN (σ : Equiv.Perm (Fin m)) : permutationGL (k := k) σ ∈ C :=
    Subgroup.subset_closure (Or.inr ⟨σ, rfl⟩)
  refine top_unique fun g _ ↦ ?_
  obtain ⟨h, hC, hh⟩ : ∃ h ∈ C, (h : Matrix (Fin m) (Fin m) k) = g := by
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun M ↦ ∃ h ∈ C, (h : Matrix (Fin m) (Fin m) k) = M) g
      (Matrix.isUnits_det_units g).ne_zero ?_ ?_ ?_
    · intro D hD
      have hD' (i : Fin m) : D i ≠ 0 := by
        rw [Matrix.det_diagonal] at hD
        exact Finset.prod_ne_zero_iff.mp hD i (Finset.mem_univ i)
      refine ⟨GeneralLinearGroup.diagonal fun i ↦ Units.mk0 (D i) (hD' i),
          hB (UpperTriangularGroup.diagonalTorus_le
        (mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩)), ?_⟩
      simp [GeneralLinearGroup.coe_diagonal_apply]
    · intro t
      refine ⟨transvectionUnit t.hij t.c, ?_, by
        rw [coe_transvectionUnit, Matrix.TransvectionStruct.toMatrix]⟩
      rcases lt_or_gt_of_ne t.hij with hlt | hgt
      · exact hB (transvectionUnit_mem_upperTriangularGroup hlt t.c)
      · -- A lower transvection is an upper one conjugated by the transposition of its indices.
        rw [← permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap t.hij.symm t.c]
        exact mul_mem (mul_mem (hN _)
          (hB (transvectionUnit_mem_upperTriangularGroup hgt t.c))) (hN _)
    · rintro A B - - ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x * y, mul_mem hx hy, rfl⟩
  rwa [← Units.ext hh]

/-- A subgroup of `GLₘ(k)` containing the upper-unitriangular matrices, the diagonal matrices and
the Weyl elements at adjacent indices is the whole group. -/
theorem eq_top_of_upperUnitriangularGroup_le {m : ℕ} (H : Subgroup (GL (Fin m) k))
    (hU : upperUnitriangularGroup (Fin m) k ≤ H)
    (hT : ∀ t : Fin m → kˣ, GeneralLinearGroup.diagonal t ∈ H)
    (hW : ∀ {a b : Fin m} (h : a ⋖ b), transvectionWeylElement (A := k) h.lt.ne ∈ H) : H = ⊤ := by
  rw [← top_le_iff, ← closure_upperTriangularGroup_union_range_permutationGL, Subgroup.closure_le,
    Set.union_subset_iff]
  constructor
  · intro b hb
    have hb' := (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff
      ⟨b, hb⟩ _).2 rfl
    simpa using mul_mem (hU hb') (hT (UpperTriangularGroup.diag ⟨b, hb⟩))
  · rintro _ ⟨p, rfl⟩
    obtain _ | m := m
    · rw [Subsingleton.elim p 1, map_one]
      exact one_mem H
    have hp : p ∈ Submonoid.closure (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top p
    induction hp using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      have := mul_mem (inv_mem (hT (Pi.mulSingle i.succ (-1)))) (hW (Fin.castSucc_covBy_succ i))
      rwa [transvectionWeylElement_eq_diagGL_mul_permutationGL, inv_mul_cancel_left] at this
    | one => rw [map_one]; exact one_mem H
    | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact mul_mem h₁ h₂

/-- Each element of a Bruhat cell `B τ B`, after left multiplication by an adjacent
transposition, belongs to a permutation double coset. -/
private theorem exists_permutationGL_swap_mul_mem_doubleCoset {m : ℕ} {a b : Fin m}
    (hab : a.val + 1 = b.val)
    {g : GL (Fin m) k} {τ : Equiv.Perm (Fin m)}
    (hg : g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) τ)
      (upperTriangularGroup (Fin m) k) (upperTriangularGroup (Fin m) k)) :
    ∃ τ' : Equiv.Perm (Fin m), permutationGL (k := k) (Equiv.swap a b) * g ∈
      DoubleCoset.doubleCoset (permutationGL (k := k) τ')
        (upperTriangularGroup (Fin m) k) (upperTriangularGroup (Fin m) k) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  have hmem : permutationGL (k := k) (Equiv.swap a b) * (x * permutationGL (k := k) τ * y) ∈
      DoubleCoset.doubleCoset (permutationGL (k := k) (Equiv.swap a b) * x *
        permutationGL (k := k) τ) (upperTriangularGroup (Fin m) k)
        (upperTriangularGroup (Fin m) k) :=
    DoubleCoset.mem_doubleCoset.mpr ⟨1, one_mem _, y, hy, by group⟩
  rcases permutationGL_swap_mul_mul_permutationGL_mem
      (Fin.covBy_of_val_add_one_eq hab) hx τ with h | h
  · refine ⟨Equiv.swap a b * τ, ?_⟩
    rw [map_mul, ← DoubleCoset.doubleCoset_eq_of_mem h]
    exact hmem
  · refine ⟨τ, ?_⟩
    rw [← DoubleCoset.doubleCoset_eq_of_mem h]
    exact hmem

/-- **Bruhat decomposition** of `GLₘ(k)` over any field: every invertible matrix lies in a
double coset `B τ B` of the upper-triangular subgroup represented by a permutation matrix. -/
theorem exists_mem_doubleCoset_permutationGL (g : GL (Fin m) k) :
    ∃ τ : Equiv.Perm (Fin m), g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) τ)
      (upperTriangularGroup (Fin m) k) (upperTriangularGroup (Fin m) k) := by
  obtain _ | n := m
  · exact ⟨1, DoubleCoset.mem_doubleCoset.mpr ⟨1, one_mem _, 1, one_mem _, Subsingleton.elim _ _⟩⟩
  -- The union of the cells `B τ B` is stable under left multiplication by `B` and by
  -- permutation matrices, which together generate `GLₙ₊₁(k)`.
  set B := upperTriangularGroup (Fin (n + 1)) k
  have hB {x h : GL (Fin (n + 1)) k} (hx : x ∈ B) :
      (∃ τ, h ∈ DoubleCoset.doubleCoset (permutationGL (k := k) τ) B B) →
        ∃ τ, x * h ∈ DoubleCoset.doubleCoset (permutationGL (k := k) τ) B B := by
    rintro ⟨τ, hτ⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hτ
    exact ⟨τ, DoubleCoset.mem_doubleCoset.mpr ⟨x * y, mul_mem hx hy, z, hz, by group⟩⟩
  have hperm (σ : Equiv.Perm (Fin (n + 1))) {h : GL (Fin (n + 1)) k} :
      (∃ τ, h ∈ DoubleCoset.doubleCoset (permutationGL (k := k) τ) B B) →
        ∃ τ, permutationGL (k := k) σ * h ∈
          DoubleCoset.doubleCoset (permutationGL (k := k) τ) B B := by
    induction (Equiv.Perm.mclosure_swap_castSucc_succ n).ge (Submonoid.mem_top σ) using
      Submonoid.closure_induction_left generalizing h with
    | one => simpa only [map_one, one_mul] using id
    | mul_left x hx y _ ih =>
      obtain ⟨i, rfl⟩ := hx
      rintro ⟨τ, hτ⟩
      rw [map_mul, mul_assoc]
      obtain ⟨τ', hτ'⟩ := ih ⟨τ, hτ⟩
      exact exists_permutationGL_swap_mul_mem_doubleCoset (by simp) hτ'
  have hg : g ∈ Subgroup.closure ((B : Set (GL (Fin (n + 1)) k)) ∪
      Set.range (permutationGL (k := k))) := by
    rw [closure_upperTriangularGroup_union_range_permutationGL]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨1, DoubleCoset.mem_doubleCoset.mpr ⟨1, one_mem _, 1, one_mem _, by simp⟩⟩
  | mul_left x hx y _ ih =>
    rcases hx with hx | ⟨σ, rfl⟩
    · exact hB hx ih
    · exact hperm σ ih
  | inv_mul_cancel x hx y _ ih =>
    rcases hx with hx | ⟨σ, rfl⟩
    · exact hB (inv_mem hx) ih
    · rw [← map_inv]
      exact hperm σ⁻¹ ih

end Adjacent

/-! ### Uniqueness in the Bruhat decomposition -/

/-- **Distinct permutations have disjoint double cosets**: over a nontrivial commutative ring, an
invertible matrix lies in `B τ B` for at most one permutation matrix `τ`. -/
theorem eq_of_mem_doubleCoset_permutationGL {ι : Type*} [Fintype ι] [LinearOrder ι]
    {R : Type*} [CommRing R] [Nontrivial R] {v w : Equiv.Perm ι} {g : GL ι R}
    (hv : g ∈ DoubleCoset.doubleCoset (permutationGL (k := R) v) (upperTriangularGroup ι R)
      (upperTriangularGroup ι R))
    (hw : g ∈ DoubleCoset.doubleCoset (permutationGL (k := R) w) (upperTriangularGroup ι R)
      (upperTriangularGroup ι R)) : v = w := by
  have hvw := DoubleCoset.mem_doubleCoset_self (upperTriangularGroup ι R)
    (upperTriangularGroup ι R) (permutationGL (k := R) v)
  rw [← DoubleCoset.doubleCoset_eq_of_mem hv, DoubleCoset.doubleCoset_eq_of_mem hw] at hvw
  obtain ⟨b, hb, c, hc, h⟩ := DoubleCoset.mem_doubleCoset.mp hvw
  -- The entry of `c = P_w⁻¹ b⁻¹ P_v` at `(w⁻¹ (v i), i)` is the diagonal entry of `b⁻¹` at `v i`,
  -- which is nonzero, so `w⁻¹ (v i) ≤ i` for every `i`.
  have hc' : (permutationGL (k := R) w)⁻¹ * b⁻¹ * permutationGL (k := R) w *
      permutationGL (k := R) (w⁻¹ * v) = c := by
    rw [map_mul, map_inv, h]
    group
  have hle : (w⁻¹ * v : Equiv.Perm ι) ≤ (id : ι → ι) := fun i ↦ by
    by_contra hi
    have hb' : b⁻¹ ∈ blockTriangularGroup R (id : ι → ι) := by
      rw [blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id]
      exact (upperTriangularGroup ι R).inv_mem hb
    refine apply_self_ne_zero_of_mem_blockTriangularGroup R hb' Function.injective_id (v i) ?_
    have h0 := UpperTriangularGroup.mem_iff.mp hc (not_le.mp hi)
    rw [← hc', coe_mul_permutationGL_apply,
      coe_permutationGL_inv_mul_mul_permutationGL_apply] at h0
    simpa using h0
  exact (inv_mul_eq_one.mp
    (DFunLike.coe_injective ((w⁻¹ * v).injective.eq_id_of_le_id hle))).symm

/-- **Bruhat decomposition of `GLₘ(k)`, with uniqueness**, over any field: every invertible matrix
lies in the double coset `B τ B` of exactly one permutation matrix `τ`. -/
theorem existsUnique_mem_doubleCoset_permutationGL {k : Type*} [Field k] {m : ℕ}
    (g : GL (Fin m) k) :
    ∃! τ : Equiv.Perm (Fin m), g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) τ)
      (upperTriangularGroup (Fin m) k) (upperTriangularGroup (Fin m) k) := by
  obtain ⟨τ, hτ⟩ := exists_mem_doubleCoset_permutationGL g
  exact ⟨τ, hτ, fun _ h ↦ eq_of_mem_doubleCoset_permutationGL h hτ⟩

end TauCeti

namespace Matrix.GeneralLinearGroup

open TauCeti

variable {k : Type*} [Field k] {n : ℕ}

/-- The permutation `w` in the Bruhat decomposition of `g`: the only one for which `g` lies in the
double coset of `P_w` modulo the upper triangular group; see
`Matrix.GeneralLinearGroup.bruhatPerm_eq_iff`. It is also the relative position
`Module.Basis.flagRelativePosition` of the flag of the columns of `g` to the standard flag; see
`Matrix.GeneralLinearGroup.bruhatPerm_eq_flagRelativePosition`. -/
noncomputable def bruhatPerm (g : GL (Fin n) k) : Equiv.Perm (Fin n) :=
  (existsUnique_mem_doubleCoset_permutationGL g).exists.choose

/-- `g` lies in the double coset of `P_w` modulo the upper triangular group, for
`w = bruhatPerm g`. -/
theorem mem_doubleCoset_bruhatPerm (g : GL (Fin n) k) :
    g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) (bruhatPerm g))
      (upperTriangularGroup (Fin n) k) (upperTriangularGroup (Fin n) k) :=
  (existsUnique_mem_doubleCoset_permutationGL g).exists.choose_spec

/-- `bruhatPerm g` is the permutation `w` for which `g` lies in the double coset of `P_w` modulo the
upper triangular group. -/
theorem bruhatPerm_eq_iff {g : GL (Fin n) k} {w : Equiv.Perm (Fin n)} :
    bruhatPerm g = w ↔ g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) w)
      (upperTriangularGroup (Fin n) k) (upperTriangularGroup (Fin n) k) :=
  ⟨fun h ↦ h ▸ mem_doubleCoset_bruhatPerm g,
    fun h ↦ eq_of_mem_doubleCoset_permutationGL (mem_doubleCoset_bruhatPerm g) h⟩

/-- The permutation in the Bruhat decomposition is constant on the double cosets of the group of
invertible upper triangular matrices. -/
theorem bruhatPerm_mul_mul {b b' : GL (Fin n) k} (hb : b ∈ upperTriangularGroup (Fin n) k)
    (hb' : b' ∈ upperTriangularGroup (Fin n) k) (g : GL (Fin n) k) :
    bruhatPerm (b * g * b') = bruhatPerm g := by
  obtain ⟨c, hc, c', hc', hg⟩ := DoubleCoset.mem_doubleCoset.1 (mem_doubleCoset_bruhatPerm g)
  exact bruhatPerm_eq_iff.2 (DoubleCoset.mem_doubleCoset.2
    ⟨b * c, mul_mem hb hc, c' * b', mul_mem hc' hb', by
      simpa only [mul_assoc] using congrArg (b * · * b') hg⟩)

/-- A permutation matrix `P_w` has the permutation `w` in its Bruhat decomposition. -/
@[simp]
theorem bruhatPerm_permutationGL (w : Equiv.Perm (Fin n)) :
    bruhatPerm (permutationGL (k := k) w) = w :=
  bruhatPerm_eq_iff.2 (DoubleCoset.mem_doubleCoset_self _ _ _)

/-- If `g = b P_w D b'` with `b` and `b'` upper triangular and `D` diagonal, then `w` is the
permutation in the Bruhat decomposition of `g`. In particular this holds if `b` and `b'` are upper
unitriangular. -/
theorem bruhatPerm_mul_permutationGL_mul_diagGL_mul {b b' : GL (Fin n) k}
    (hb : b ∈ upperTriangularGroup (Fin n) k) (hb' : b' ∈ upperTriangularGroup (Fin n) k)
    (w : Equiv.Perm (Fin n)) (d : Fin n → kˣ) :
    bruhatPerm (b * (permutationGL w * GeneralLinearGroup.diagonal d) * b') = w := by
  rw [← mul_assoc, mul_assoc _ _ b',
    bruhatPerm_mul_mul hb (mul_mem (diagGL_mem_upperTriangularGroup d) hb'),
    bruhatPerm_permutationGL]

end Matrix.GeneralLinearGroup
