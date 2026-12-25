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
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular
-- `diagGL_mem_normalizer`: the diagonal torus normalizes the upper-unitriangular subgroup.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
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

## Main results

* `TauCeti.gl2WeylElement_eq_permutationGL_swap`: the Bruhat Weyl element is the permutation
  matrix of the transposition.
* `TauCeti.gl2WeylElement_mem_normalizer_diagonalTorus`: the Weyl element normalizes the diagonal
  torus.
* `TauCeti.diagonalNormalizerPerm_gl2WeylElement`: the Weyl element induces the transposition on
  the coordinate lines.
* `TauCeti.UpperTriangularGroup.inf_monomialGL_eq`: in every dimension, the intersection of the
  upper-triangular subgroup with the monomial subgroup is the diagonal torus.
* `TauCeti.UpperTriangularGroup.inf_normalizer_diagonalTorus_eq`: in every dimension, the
  intersection of the upper-triangular subgroup with the diagonal normalizer is the diagonal
  torus.
* `TauCeti.UpperTriangularGroup.permutationGL_inv_mul_mul_permutationGL_mem_iff`: when a
  conjugate by a permutation matrix is upper triangular.
* `TauCeti.UpperTriangularGroup.conj_swap_mem_of_apply_eq_zero`: conjugation by an adjacent
  transposition `a ⋖ b` preserves upper triangularity when the `(a, b)` entry vanishes.
* `TauCeti.UpperUnitriangularGroup.conj_swap_mem_of_apply_eq_zero`: the same for the
  upper-unitriangular subgroup.
* `TauCeti.UpperUnitriangularGroup.transvectionWeylElement_mul_mul_mem`: conjugation by the Weyl
  element at two adjacent indices preserves the upper-unitriangular matrices whose entry there is
  zero.
* `TauCeti.isLowerTriangular_permutationGL_inv_mul_mul_iff`: when the conjugate of an
  upper-triangular matrix by a permutation matrix is lower triangular.
* `TauCeti.closure_upperTriangularGroup_union_range_permutationGL`: the upper-triangular
  subgroup and permutation matrices generate `GLₘ(k)`.
* `TauCeti.eq_top_of_upperUnitriangularGroup_le`: the upper-unitriangular subgroup, the diagonal
  matrices and the simple Weyl elements generate `GLₘ(k)`.
* `TauCeti.exists_mem_doubleCoset_permutationGL`: the Bruhat decomposition of `GLₘ(k)` over any
  field, every element lies in `B τ B` for a permutation `τ`.
* `TauCeti.permutationGL_mem_doubleCoset_permutationGL_iff` and
  `TauCeti.eq_of_mem_doubleCoset_permutationGL`: over a nontrivial commutative ring, the double
  cosets `B τ B` of distinct permutations are distinct, hence disjoint.
* `TauCeti.existsUnique_mem_doubleCoset_permutationGL`: over any field, every element of `GLₘ(k)`
  lies in `B τ B` for exactly one permutation `τ`.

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
  obtain ⟨d, σ, hfactor⟩ := mem_monomialGL_iff.mp hm
  have hupper := mem_iff.mp hg
  have hle (ι : Fin n) : σ ι ≤ ι := by
    by_contra h
    have hzero := hupper (lt_of_not_ge h)
    have hentry := congrArg
      (fun x : GL (Fin n) R ↦ (x : Matrix (Fin n) (Fin n) R) (σ ι) ι) hfactor
    rw [hzero] at hentry
    simp only [Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, permutationGL_coe,
        Matrix.diagonal_mul] at hentry
    have hperm : (σ⁻¹.permMatrix R) (σ ι) ι = 1 := by
      simp [Equiv.Perm.permMatrix]
    rw [hperm, mul_one] at hentry
    exact Units.ne_zero (d (σ ι)) hentry.symm
  have hσ : σ = 1 := by
    by_contra hne
    have hstrict : ∃ ι ∈ Finset.univ, (σ ι).val < ι.val := by
      have hnot : ¬ ∀ ι, σ ι = ι := by
        intro h
        apply hne
        apply Equiv.ext
        intro ι
        simpa using h ι
      obtain ⟨ι, hι⟩ := not_forall.mp hnot
      exact ⟨ι, Finset.mem_univ _,
        lt_of_le_of_ne (hle ι) fun hval ↦ hι (Fin.ext hval)⟩
    have hsum : (∑ ι : Fin n, (σ ι).val) = ∑ ι : Fin n, ι.val :=
      Equiv.sum_comp σ fun ι : Fin n ↦ ι.val
    have hsumlt : (∑ ι : Fin n, (σ ι).val) < ∑ ι : Fin n, ι.val :=
      Finset.sum_lt_sum (fun ι _ ↦ hle ι) hstrict
    exact hsumlt.ne hsum
  rw [hσ, map_one, mul_one] at hfactor
  exact mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, hfactor.symm⟩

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

section Uniqueness

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {R : Type*} [CommRing R] [Nontrivial R]

/-- The permutation matrix of `v` lies in the double coset `B P_w B` of the upper-triangular
subgroup only for `v = w`. -/
@[simp]
theorem permutationGL_mem_doubleCoset_permutationGL_iff {v w : Equiv.Perm ι} :
    permutationGL (k := R) v ∈ DoubleCoset.doubleCoset (permutationGL (k := R) w)
      (upperTriangularGroup ι R) (upperTriangularGroup ι R) ↔ v = w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ DoubleCoset.mem_doubleCoset_self _ _ _⟩
  obtain ⟨b, hb, c, hc, hvw⟩ := DoubleCoset.mem_doubleCoset.mp h
  -- Compare the `(v i, i)` entries of `b⁻¹ P_v = P_w c`: the left one is the diagonal entry of
  -- `b⁻¹` at `v i`, a unit, and the right one is the entry of `c` at `(w⁻¹ (v i), i)`.
  have hle (i : ι) : w.symm (v i) ≤ i := by
    by_contra! hi
    have heq : b⁻¹ * permutationGL (k := R) v = permutationGL (k := R) w * c := by
      rw [hvw]; group
    have hentry := congrArg (fun g : GL ι R ↦ (g : Matrix ι ι R) (v i) i) heq
    simp only [coe_mul_permutationGL_apply] at hentry
    refine (UpperTriangularGroup.diag ⟨b⁻¹, inv_mem hb⟩ (v i)).ne_zero ?_
    rw [UpperTriangularGroup.diag_apply_val]
    refine hentry.trans ?_
    simpa [Matrix.mul_apply, permutationGL_coe, Equiv.Perm.permMatrix] using
      UpperTriangularGroup.mem_iff.mp hc hi
  have hid : ⇑(v.trans w.symm) = id :=
    (v.trans w.symm).injective.eq_id_of_le_id hle
  exact Equiv.ext fun i ↦ (Equiv.symm_apply_eq w).mp (congrFun hid i)

/-- An invertible matrix lies in the double coset `B P_w B` for at most one permutation `w`. -/
theorem eq_of_mem_doubleCoset_permutationGL {v w : Equiv.Perm ι} {g : GL ι R}
    (hv : g ∈ DoubleCoset.doubleCoset (permutationGL (k := R) v)
      (upperTriangularGroup ι R) (upperTriangularGroup ι R))
    (hw : g ∈ DoubleCoset.doubleCoset (permutationGL (k := R) w)
      (upperTriangularGroup ι R) (upperTriangularGroup ι R)) : v = w := by
  rw [← permutationGL_mem_doubleCoset_permutationGL_iff (R := R),
    ← DoubleCoset.doubleCoset_eq_of_mem hw, DoubleCoset.doubleCoset_eq_of_mem hv]
  exact DoubleCoset.mem_doubleCoset_self _ _ _

end Uniqueness

section Adjacent

variable {k : Type u} [Field k]

/-- An upper-triangular matrix is a product of one whose `(a, b)` entry vanishes and a
transvection at `(a, b)`. -/
private theorem exists_mul_transvectionUnit {ι : Type*} [Fintype ι] [LinearOrder ι] {a b : ι}
    (hab : a < b) {x : GL ι k} (hx : x ∈ upperTriangularGroup ι k) :
    ∃ y ∈ upperTriangularGroup ι k, (y : Matrix ι ι k) a b = 0 ∧
      ∃ c : k, x = y * transvectionUnit hab.ne c := by
  let t := UpperTriangularGroup.diag ⟨x, hx⟩ a
  have ht : (t : k) = (x : Matrix ι ι k) a a := UpperTriangularGroup.diag_apply_val _ _
  let c : k := ↑t⁻¹ * (x : Matrix ι ι k) a b
  refine ⟨x * transvectionUnit hab.ne (-c), (upperTriangularGroup ι k).mul_mem hx
    (transvectionUnit_mem_upperTriangularGroup hab _), ?_, c, ?_⟩
  · rw [Units.val_mul, coe_transvectionUnit_eq_one_add_single]
    exact Matrix.mul_one_add_single_neg_inv_mul_apply_eq_zero (x : Matrix ι ι k) ht.symm
  · rw [mul_assoc, ← transvectionUnit_add, neg_add_cancel, transvectionUnit_zero, mul_one]

/-- The rank-one Bruhat factorization: for `c ≠ 0`, the lower transvection `x_{ba}(c)` lies in
`B s x_{ab}(c⁻¹)`, where `s` is the transposition of `a` and `b`. -/
private theorem transvectionUnit_mul_transvectionUnit_mul_permutationGL_mem {ι : Type*} [Fintype ι]
    [LinearOrder ι] {a b : ι} (hab : a < b) {c : k} (hc : c ≠ 0) :
    transvectionUnit hab.ne.symm c * transvectionUnit hab.ne (-c⁻¹) *
        permutationGL (k := k) (Equiv.swap a b) ∈ upperTriangularGroup ι k := by
  let u : kˣ := (Units.mk0 c hc)⁻¹
  have hfac := permutationGL_swap_mul_transvectionUnit hab.ne u
  have hmem : permutationGL (k := k) (Equiv.swap a b) * transvectionUnit hab.ne (u : k) *
      transvectionUnit hab.ne.symm (-(u⁻¹ : kˣ) : k) ∈ upperTriangularGroup ι k := by
    rw [hfac, mul_assoc, ← transvectionUnit_add, add_neg_cancel, transvectionUnit_zero, mul_one]
    exact mul_mem (transvectionUnit_mem_upperTriangularGroup hab _)
      (UpperTriangularGroup.mem_iff.mpr
        (by rw [GeneralLinearGroup.coe_diagonal_apply]; exact Matrix.blockTriangular_diagonal _))
  have hinv := (upperTriangularGroup ι k).inv_mem hmem
  simpa only [_root_.mul_inv_rev, transvectionUnit_inv, neg_neg, permutationGL_swap_inv,
    mul_assoc, u, inv_inv, Units.val_inv_eq_inv_val, Units.val_mk0] using hinv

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
  obtain ⟨y, hy, hy0, c, rfl⟩ := exists_mul_transvectionUnit hab.lt hx
  have hsys := UpperTriangularGroup.conj_swap_mem_of_apply_eq_zero hab hy hy0
  set s := permutationGL (k := k) (Equiv.swap a b) with hs
  set P := permutationGL (k := k) τ with hP
  set u := transvectionUnit hab.ne c with hu
  have hsinv : s⁻¹ = s := permutationGL_swap_inv
  have hss (z : GL ι k) : s * (s * z) = z := by
    rw [← mul_assoc, permutationGL_swap_mul_self, one_mul]
  rcases lt_or_gt_of_ne (τ.symm.injective.ne hab.ne) with hτ | hτ
  · -- `τ` keeps `a` before `b`, so `u` moves past `τ` into `B`.
    left
    have huP : P⁻¹ * u * P ∈ upperTriangularGroup ι k := by
      rw [hP, hu, permutationGL_inv_mul_transvectionUnit_mul_permutationGL]
      exact transvectionUnit_mem_upperTriangularGroup hτ c
    refine DoubleCoset.mem_doubleCoset.mpr ⟨s * y * s, hsys, P⁻¹ * u * P, huP, ?_⟩
    simp only [mul_assoc, hss, mul_inv_cancel_left]
  · by_cases hc : c = 0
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
        exact transvectionUnit_mul_transvectionUnit_mul_permutationGL_mem hab.lt hc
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

/-- **Bruhat decomposition with uniqueness**: over any field, including `𝔽₂`, every invertible
matrix lies in the double coset `B τ B` of exactly one permutation `τ`. -/
theorem existsUnique_mem_doubleCoset_permutationGL (g : GL (Fin m) k) :
    ∃! τ : Equiv.Perm (Fin m), g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) τ)
      (upperTriangularGroup (Fin m) k) (upperTriangularGroup (Fin m) k) := by
  obtain ⟨τ, hτ⟩ := exists_mem_doubleCoset_permutationGL g
  exact ⟨τ, hτ, fun _ hσ ↦ eq_of_mem_doubleCoset_permutationGL hσ hτ⟩

end Adjacent

end TauCeti
