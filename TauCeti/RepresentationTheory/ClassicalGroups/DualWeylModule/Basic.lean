/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.Combinatorics.Young.ColumnStrictFilling
public import TauCeti.Combinatorics.Young.Sum
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft
import TauCeti.Algebra.MvPolynomial.AevalConstX
import TauCeti.Algebra.Polynomial.Map.Basic
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal
import TauCeti.RingTheory.MvPolynomial.MultiHomogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The polynomial model of the dual Weyl modules of `GL_N`

Let `R` be a commutative semiring and `x = (x_{a,s})` an `N × n` matrix of variables, with `a` the
row and `s` the column. For a vector `d : Fin n → ℕ` of column degrees, the **dual Weyl module**
`TauCeti.dualWeylModule R N d` is the submodule of `R[x]` of the polynomials that are homogeneous of
degree `d s` in the column `s` for every `s`, and invariant under every column operation
`x ↦ x·(1 + T·e_{st})` with `s < t` (the column `t` replaced by itself plus `T` times the column
`s`), as an identity in `R[x][T]`. For the row lengths `d s = ν_s` of a partition `ν` with at most
`N` and at most `n` rows it is the polynomial model of the dual Weyl module `∇_R(ν)` of `GL_N` of
highest weight `ν`, the group acting on the rows. Over a field of characteristic zero `∇(ν)` is
the irreducible polynomial representation of highest weight `ν`; in positive characteristic it
need not be irreducible.

The operations are evaluated through `TauCeti.DualWeylModule.aeval_ite_mul_eq_pow_mul_aeval`
and `TauCeti.DualWeylModule.aeval_add_ite_mul_eq_aeval`: in every commutative `R`-algebra `S` and
at every matrix over `S`, scaling a column by `c` multiplies a member by `c` to the power of the
degree of that column, and adding `c` times an earlier column to a later one does not change its
value.

The group acts on the rows: for an `N' × N` matrix `z`, replacing the `N' × n` matrix of variables
by the `N' × n` matrix `z * x`, `x` the `N × n` matrix of variables (`Matrix.mvPolynomialMulLeft`),
keeps the column degrees and commutes with the column operations, so it maps the dual Weyl module
in `N'` rows into the one in `N` rows
(`TauCeti.DualWeylModule.mvPolynomialMulLeft_mem_dualWeylModule`).

The minor of `x` on any `k` rows and the first `k` columns lies in the module of the column degrees
`(1, …, 1, 0, …, 0)` (`k` ones), and the modules form a graded monoid. So the **bideterminant**
`TauCeti.DualWeylModule.bideterminant` of a filling `T` of a Young diagram `μ` by rows of `x`, the
product over the columns `j` of `μ` of the minor on the rows listed in the column `j` of `T` and
the first `μ.colLen j` columns of `x`, lies in the module of the column degrees given by the row
lengths of `μ` (`TauCeti.DualWeylModule.bideterminant_mem_dualWeylModule`).

## Main definitions

* `TauCeti.DualWeylModule.fillingWeight`: the content of a filling, the number of its cells
  holding each row.
* `TauCeti.DualWeylModule.columnOperation`: the column operation `x ↦ x·(1 + T·e_{st})`.
* `TauCeti.dualWeylModule`: the dual Weyl module of column degrees `d`.
* `TauCeti.DualWeylModule.columnMinor` and `TauCeti.DualWeylModule.bideterminant`: the minor of a
  filling of a Young diagram at one of its columns, and the bideterminant, their product.

## Main results

* `TauCeti.DualWeylModule.isWeightedHomogeneous_bideterminant_fillingWeight` and
  `TauCeti.DualWeylModule.mvPolynomialMulLeft_diagonal_bideterminant_filling`: the bideterminant
  of every filling is a weight vector, the diagonal matrices acting through its content.
* `TauCeti.mem_dualWeylModule`: the defining conditions, as two statements about the monomials
  and about the column operations.
* `TauCeti.DualWeylModule.monomial_mem_dualWeylModule_of_degree_eq`: single-column monomials of
  degree `d` lie in `dualWeylModule R N (fun _ : Fin 1 ↦ d)` over any commutative semiring `R`.
* `TauCeti.DualWeylModule.aeval_ite_mul_eq_pow_mul_aeval` and
  `TauCeti.DualWeylModule.aeval_add_ite_mul_eq_aeval`: the conditions specialised to any matrix
  over any commutative algebra.
* `TauCeti.DualWeylModule.mem_dualWeylModule_of_forall_aeval_mul_of_isUpperTriangular`:
  over a commutative ring `R`, a polynomial satisfying
  `f(Y * B) = (∏ i, B i i ^ d i) * f(Y)` for every upper triangular `B` over every
  commutative `R`-algebra in the universe of `R` belongs to the dual Weyl module of degrees `d`.
* `TauCeti.DualWeylModule.map_mem_dualWeylModule_iff`: saturation, `∇_R(d) = ∇_S(d) ∩ R[x]` for
  an injective change of coefficients `R → S`.
* `TauCeti.DualWeylModule.isTorsionFree_quotient_dualWeylModule`: over any commutative ring `R`,
  `MvPolynomial (Fin N × Fin n) R ⧸ dualWeylModule R N d` is torsion-free over `R`.
* `TauCeti.DualWeylModule.columnOperation_mvPolynomialMulLeft` and
  `TauCeti.DualWeylModule.mvPolynomialMulLeft_mem_dualWeylModule`: the row action of rectangular
  matrices commutes with the column operations and maps dual Weyl modules into dual Weyl modules.
* `TauCeti.DualWeylModule.mvPolynomialMinor_mem_dualWeylModule`,
  `TauCeti.DualWeylModule.det_map_mul_submatrix_castLE_mvPolynomialX_mem_dualWeylModule`, and
  `TauCeti.DualWeylModule.det_map_mul_submatrix_equiv_mvPolynomialX_mem_dualWeylModule`:
  minors on
  initial columns and determinants of constant matrices times initial or relabelled variable
  columns are members.
* `TauCeti.DualWeylModule.bideterminant_mem_dualWeylModule`: bideterminants are members.
* `TauCeti.DualWeylModule.bideterminant_mul_bideterminant_mem_dualWeylModule`: the product of
  bideterminants of shapes `μ` and `μ'` is a member for the sum of the two shapes.
* `TauCeti.DualWeylModule.exists_bideterminant_eq_mul`: the bideterminant of a filling of a sum of
  two shapes is the product of bideterminants of fillings of the two shapes.
* `TauCeti.DualWeylModule.rename_bideterminant`: bideterminants do not depend on the number of
  columns of the matrix of variables.
* `TauCeti.DualWeylModule.bideterminant_filling` and
  `TauCeti.DualWeylModule.eval_bideterminant_filling`: the bideterminant of a column-strict filling
  (`TauCeti.ColumnStrictFilling`) is the product over the columns of the minors on its column sets,
  and its value at a matrix is the product of the corresponding minors of that matrix.

## References

For an `N × N` matrix and the column degrees of a normalised dominant weight this is the dual Weyl
lattice `TauCeti.dualWeylLattice` of the weight. The membership of minors and bideterminants is
adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC),
`src/Lib/GLn/SchurModule/Basic.lean` (`New.minor_mem_nabla`, `New.tableauPoly`), where the module
is defined as the semi-invariants of a Borel subgroup instead. The factorisation of the
bideterminants of a sum of shapes (`TauCeti.DualWeylModule.exists_bideterminant_eq_mul`) is adapted
from the proof of `New.GL.hasLeftInv_comulMatrix` in the file
`grh/src/Lib/GLn/SchurModule/GramMatrix.lean` of grh-lean. The conventions follow
* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.
-/

public section

universe u

namespace TauCeti

open MvPolynomial Finset

namespace DualWeylModule

variable (R : Type*) [CommSemiring R] {N n : ℕ}

/-- The **column operation** `x ↦ x·(1 + T·e_{st})` on the polynomials in an `N × n` matrix of
variables: the column `t` is replaced by itself plus `T` times the column `s`, as an algebra map
from `R[x]` to `R[x][T]`. -/
noncomputable def columnOperation (s t : Fin n) :
    MvPolynomial (Fin N × Fin n) R →ₐ[R] Polynomial (MvPolynomial (Fin N × Fin n) R) :=
  aeval fun p => Polynomial.C (X p) + if p.2 = t then Polynomial.X * Polynomial.C (X (p.1, s))
    else 0

theorem columnOperation_def (s t : Fin n) :
    columnOperation (N := N) R s t = aeval fun p => Polynomial.C (X p) +
      if p.2 = t then Polynomial.X * Polynomial.C (X (p.1, s)) else 0 :=
  (rfl)

@[simp]
theorem columnOperation_X (s t : Fin n) (p : Fin N × Fin n) :
    columnOperation R s t (X p) =
      Polynomial.C (X p) + if p.2 = t then Polynomial.X * Polynomial.C (X (p.1, s)) else 0 :=
  aeval_X _ _

/-- At `T = 0` the column operation is the identity: the constant coefficient of
`columnOperation R s t g` is `g`. -/
@[simp]
theorem coeff_zero_columnOperation (s t : Fin n) (g : MvPolynomial (Fin N × Fin n) R) :
    (columnOperation R s t g).coeff 0 = g := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have h : (Polynomial.evalRingHom 0).comp (columnOperation (N := N) R s t).toRingHom =
      RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r => by simp [Polynomial.algebraMap_apply])
      fun p => by by_cases hp : p.2 = t <;> simp [hp]
  exact congr($h g)

end DualWeylModule

open DualWeylModule

variable (R : Type*) [CommSemiring R] {N n : ℕ}

/-- The **dual Weyl module** `∇_R(d)` of column degrees `d : Fin n → ℕ`: the polynomials over `R`
in the `N × n` matrix of variables `x_{a,s}` that are homogeneous of degree `d s` in the column `s`
for every `s`, and invariant under every column operation `x ↦ x·(1 + T·e_{st})` with `s < t`, as
an identity in `R[x][T]`. -/
noncomputable def dualWeylModule (N : ℕ) (d : Fin n → ℕ) :
    Submodule R (MvPolynomial (Fin N × Fin n) R) :=
  restrictSupport R {m | ∀ s, ∑ a, m (a, s) = d s} ⊓
    ⨅ (s : Fin n) (t : Fin n) (_ : s < t),
      LinearMap.eqLocus (columnOperation R s t).toLinearMap
        (Polynomial.CAlgHom (R := R) (A := MvPolynomial (Fin N × Fin n) R)).toLinearMap

variable {R} {d e : Fin n → ℕ} {f g : MvPolynomial (Fin N × Fin n) R}

/-- Membership in the dual Weyl module: every monomial has the column degrees `d`, and every
column operation `x ↦ x·(1 + T·e_{st})` with `s < t` fixes the polynomial. -/
theorem mem_dualWeylModule :
    f ∈ dualWeylModule R N d ↔
      (∀ m ∈ f.support, ∀ s, ∑ a, m (a, s) = d s) ∧
        ∀ s t : Fin n, s < t → columnOperation R s t f = Polynomial.C f := by
  simp [dualWeylModule, mem_restrictSupport_iff, Set.subset_def]

namespace DualWeylModule

/-- Every monomial of degree `d` in the single-column polynomial ring
`MvPolynomial (Fin N × Fin 1) R` lies in `dualWeylModule R N (fun _ : Fin 1 ↦ d)`, over every
commutative semiring `R`. -/
theorem monomial_mem_dualWeylModule_of_degree_eq {R : Type*} [CommSemiring R] {N d : ℕ}
    {δ : Fin N × Fin 1 →₀ ℕ} (c : R) (hδ : δ.degree = d) :
    monomial δ c ∈ dualWeylModule R N (fun _ : Fin 1 ↦ d) := by
  refine mem_dualWeylModule.mpr
    ⟨fun m hm s ↦ ?_, fun s t hst ↦ (hst.ne (Subsingleton.elim s t)).elim⟩
  obtain rfl : m = δ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  obtain rfl : s = 0 := Subsingleton.elim s 0
  simpa only [Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_unique,
    Fin.default_eq_zero] using hδ

open Matrix in
/-- The upper triangular semi-invariance identity over commutative algebras in the
coefficient ring's universe detects the elementary column-operation and column-degree conditions,
for any degree vector. -/
theorem mem_dualWeylModule_of_forall_aeval_mul_of_isUpperTriangular
    {R : Type u} [CommRing R]
    {d : Fin n → ℕ} {f : MvPolynomial (Fin N × Fin n) R}
    (hf : ∀ (S : Type u) [CommRing S] [Algebra R S]
      (Y : Matrix (Fin N) (Fin n) S) (B : Matrix (Fin n) (Fin n) S),
      B.IsUpperTriangular → aeval (fun p => (Y * B) p.1 p.2) f =
        (∏ i : Fin n, B i i ^ d i) * aeval (fun p => Y p.1 p.2) f) :
    f ∈ dualWeylModule R N d := by
  classical
  let A := Polynomial (MvPolynomial (Fin N × Fin n) R)
  let Y : Matrix (Fin N) (Fin n) A := fun i j => Polynomial.C (X (i, j))
  have hC : aeval (fun p : Fin N × Fin n => Y p.1 p.2) f = Polynomial.C f :=
    aeval_C_X f
  rw [mem_dualWeylModule]
  constructor
  · intro m hm t
    have h := hf A Y (diagonal fun i => if i = t then Polynomial.X else 1)
      (blockTriangular_diagonal _)
    have hscale : aeval (fun p : Fin N × Fin n =>
        Polynomial.C (X p) * Polynomial.X ^ (if p.2 = t then 1 else 0)) f =
        Polynomial.X ^ d t * Polynomial.C f := by
      simp only [mul_diagonal, diagonal_apply_eq, hC] at h
      simpa only [Y, pow_ite, pow_one, pow_zero, mul_one, ite_pow, one_pow,
        Finset.prod_ite_eq', Finset.mem_univ, ite_true] using h
    rw [mul_comm (Polynomial.X ^ d t) (Polynomial.C f)] at hscale
    have hdeg := isWeightedHomogeneous_of_aeval_C_X_mul_X_pow_eq hscale
    have hweight := hdeg (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type] using hweight
  · intro s t hst
    have h := hf A Y (transvection s t (Polynomial.X : A))
      (blockTriangular_transvection hst.le _)
    have hdiag : Matrix.diag (transvection s t (Polynomial.X : A)) = 1 := by
      simp [Matrix.transvection, Matrix.diag_add, hst.ne]
    have hchar : (∏ i : Fin n, transvection s t (Polynomial.X : A) i i ^ d i) = 1 := by
      simp only [← Matrix.diag_apply, hdiag, Pi.one_apply, one_pow, Finset.prod_const_one]
    rw [hchar, one_mul, hC] at h
    simp only [transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply,
      Matrix.mul_single_apply] at h
    simpa only [Y, mul_comm, columnOperation_def] using h

/-- The monomials of a member of the dual Weyl module have the column degrees `d`. -/
theorem sum_apply_eq_of_mem_support (hf : f ∈ dualWeylModule R N d) {m : Fin N × Fin n →₀ ℕ}
    (hm : m ∈ f.support) (s : Fin n) : ∑ a, m (a, s) = d s :=
  (mem_dualWeylModule.mp hf).1 m hm s

/-- A member of the dual Weyl module is fixed by the column operations `x ↦ x·(1 + T·e_{st})`
with `s < t`. -/
theorem columnOperation_eq_C (hf : f ∈ dualWeylModule R N d) {s t : Fin n} (hst : s < t) :
    columnOperation R s t f = Polynomial.C f :=
  (mem_dualWeylModule.mp hf).2 s t hst

variable {S : Type*} [CommSemiring S] [Algebra R S]

/-- **Scaling a column.** If every monomial of `f` has degree `d t` in the column `t`, then
multiplying the column `t` of a matrix `M` over a commutative `R`-algebra by `c` multiplies the
value of `f` at `M` by `c ^ d t`. -/
theorem aeval_ite_mul_eq_pow_mul_aeval {t : Fin n}
    (hf : ∀ m ∈ f.support, ∑ a, m (a, t) = d t) (M : Fin N × Fin n → S) (c : S) :
    aeval (fun p => (if p.2 = t then c else 1) * M p) f = c ^ d t * aeval M f := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  -- The factor contributed by the column `t` is `c` to the power of the degree of `m` there.
  have h_col : (m.prod fun p e => (if p.2 = t then c else 1) ^ e) = c ^ d t := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type, ← hf m hm,
      ← Finset.prod_pow_eq_pow_sum, Finset.prod_comm]
    simp
  rw [← h_col]
  simp only [mul_pow, Finsupp.prod_mul]
  ring

/-- **Adding a multiple of a column.** If the column operation `x ↦ x·(1 + T·e_{st})` fixes `f`,
then adding `c` times the column `s` of a matrix `M` over a commutative `R`-algebra to its column
`t` does not change the value of `f` at `M`. -/
theorem aeval_add_ite_mul_eq_aeval {s t : Fin n} (hf : columnOperation R s t f = Polynomial.C f)
    (M : Fin N × Fin n → S) (c : S) :
    aeval (fun p => M p + if p.2 = t then c * M (p.1, s) else 0) f = aeval M f := by
  -- Evaluate the identity `hf` in `R[x][T]` at `x = M` and `T = c`.
  let ev : Polynomial (MvPolynomial (Fin N × Fin n) R) →ₐ[R] S :=
    Polynomial.eval₂AlgHom (aeval M) c fun _ => Commute.all _ _
  have h_comp : ev.comp (columnOperation R s t) =
      aeval fun p => M p + if p.2 = t then c * M (p.1, s) else 0 := by
    refine algHom_ext fun p => ?_
    by_cases hp : p.2 = t <;> simp [ev, hp]
    ring
  rw [← h_comp, AlgHom.comp_apply, hf]
  simp [ev]

end DualWeylModule

/-- The dual Weyl modules form a graded monoid: the product of members of column degrees `d` and
`e` is a member of column degrees `d + e`, and `1` is a member of column degrees `0`. -/
instance : SetLike.GradedMonoid (dualWeylModule R N : (Fin n → ℕ) → _) where
  one_mem := by
    rw [mem_dualWeylModule]
    refine ⟨fun m hm s => ?_, fun s t _ => by simp⟩
    rw [← C_1, mem_support_iff, coeff_C] at hm
    obtain rfl : m = 0 := by by_contra h; exact hm (ite_eq_right_iff.mpr fun h' => absurd h' h)
    simp
  mul_mem := by
    classical
    intro d e f g hf hg
    rw [mem_dualWeylModule] at hf hg ⊢
    refine ⟨fun m hm s => ?_, fun s t hst => by simp [hf.2 s t hst, hg.2 s t hst]⟩
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul f g hm)
    simp [Finset.sum_add_distrib, hf.1 m₁ hm₁ s, hg.1 m₂ hm₂ s]

namespace DualWeylModule

section Map

variable {S : Type*} [CommSemiring S] (φ : R →+* S)

/-- The column operations commute with a change of coefficients. -/
theorem columnOperation_map (s t : Fin n) (f : MvPolynomial (Fin N × Fin n) R) :
    columnOperation S s t (map φ f) = Polynomial.map (map φ) (columnOperation R s t f) := by
  have h : (columnOperation S s t).toRingHom.comp (map φ) =
      (Polynomial.mapRingHom (map φ)).comp (columnOperation (N := N) R s t).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [Polynomial.algebraMap_apply])
      fun p => by by_cases hp : p.2 = t <;> simp [hp]
  exact congr($h f)

/-- A change of coefficients maps the dual Weyl module over `R` into the one over `S`. -/
theorem map_mem_dualWeylModule (hf : f ∈ dualWeylModule R N d) :
    map φ f ∈ dualWeylModule S N d := by
  rw [mem_dualWeylModule] at hf ⊢
  refine ⟨fun m hm => hf.1 m (support_map_subset φ f hm), fun s t hst => ?_⟩
  rw [columnOperation_map, hf.2 s t hst, Polynomial.map_C]

/-- **Saturation.** For an injective change of coefficients `φ : R → S`, a polynomial over `R`
lies in the dual Weyl module over `R` as soon as its image lies in the one over `S`. For
`ℤ → ℚ` this is `∇_ℤ(d) = ∇_ℚ(d) ∩ ℤ[x]`. -/
theorem map_mem_dualWeylModule_iff {φ : R →+* S} (hφ : Function.Injective φ) :
    map φ f ∈ dualWeylModule S N d ↔ f ∈ dualWeylModule R N d := by
  refine ⟨fun hf => ?_, map_mem_dualWeylModule φ⟩
  rw [mem_dualWeylModule] at hf ⊢
  exact ⟨fun m hm => hf.1 m (by rwa [support_map_of_injective f hφ]), fun s t hst =>
    (Polynomial.map_eq_C_iff_of_injective (map_injective φ hφ)).1 <|
      (columnOperation_map φ s t f).symm.trans (hf.2 s t hst)⟩

/-- Over any commutative ring `R`, the dual Weyl module is saturated in
`MvPolynomial (Fin N × Fin n) R`, so its quotient is torsion-free over `R`. -/
theorem isTorsionFree_quotient_dualWeylModule (R : Type*) [CommRing R]
    (N : ℕ) {n : ℕ} (d : Fin n → ℕ) :
    Module.IsTorsionFree R (MvPolynomial (Fin N × Fin n) R ⧸ dualWeylModule R N d) :=
  Submodule.isTorsionFree_quotient_iff.mpr fun k f hk hkf ↦ by
    rw [mem_dualWeylModule] at hkf ⊢
    refine ⟨fun m hm ↦ hkf.1 m (mem_support_iff.mpr fun h0 ↦ ?_), fun s t hst ↦ ?_⟩
    · rw [smul_eq_C_mul, coeff_C_mul] at h0
      exact mem_support_iff.mp hm (hk.left (h0.trans (mul_zero k).symm))
    · have h := hkf.2 s t hst
      rw [map_smul, ← Polynomial.smul_C] at h
      ext p m
      rcases eq_or_ne p 0 with rfl | hp
      · simp
      · have hpm := congr_arg (fun q ↦ (q.coeff p).coeff m) h
        simp [Polynomial.coeff_C_of_ne_zero hp, smul_eq_C_mul, coeff_C_mul] at hpm
        simpa [Polynomial.coeff_C_of_ne_zero hp] using hk.left (hpm.trans (mul_zero k).symm)

section BaseChange

/-- **Change of coefficients on the dual Weyl module**: the `R`-linear map from the dual Weyl
module over `R` to the one over the `R`-algebra `S` that applies `algebraMap R S` to the
coefficients (`TauCeti.DualWeylModule.map_mem_dualWeylModule`). -/
noncomputable def baseChangeMap (R S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] (N : ℕ) {n : ℕ} (d : Fin n → ℕ) :
    dualWeylModule R N d →ₗ[R] dualWeylModule S N d :=
  (MvPolynomial.mapAlgHom (Algebra.ofId R S)).toLinearMap.restrict
    (q := (dualWeylModule S N d).restrictScalars R) fun _ hf =>
      map_mem_dualWeylModule _ hf

@[simp]
theorem coe_baseChangeMap_apply [Algebra R S] (f : dualWeylModule R N d) :
    (baseChangeMap R S N d f : MvPolynomial (Fin N × Fin n) S) = map (algebraMap R S) f :=
  (rfl)

end BaseChange

end Map

section RowAction

variable {N' : ℕ}

/-- Replacing the `N' × n` matrix of variables by `z * x` commutes with the column operations,
which act on the columns: `columnOperation` of the image is the image of `columnOperation` under
the coefficientwise substitution. -/
theorem columnOperation_mvPolynomialMulLeft (z : Matrix (Fin N') (Fin N) R) (s t : Fin n)
    (f : MvPolynomial (Fin N' × Fin n) R) :
    columnOperation R s t (Matrix.mvPolynomialMulLeft z f) =
      Polynomial.mapAlgHom (Matrix.mvPolynomialMulLeft (n := Fin n) z)
        (columnOperation R s t f) := by
  have h : (columnOperation R s t).comp (Matrix.mvPolynomialMulLeft (n := Fin n) z) =
      (Polynomial.mapAlgHom (Matrix.mvPolynomialMulLeft z)).comp
        (columnOperation (N := N') R s t) :=
    MvPolynomial.algHom_ext fun p => by
      by_cases hp : p.2 = t <;>
        simp [hp, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  exact congr($h f)

/-- **The row action preserves the dual Weyl module.** For every `N' × N` matrix `z`, replacing the
`N' × n` matrix of variables by `z * x`, `x` the `N × n` matrix of variables, maps the dual Weyl
module of column degrees `d` in `N'` rows into the one in `N` rows: it keeps the column degrees
and commutes with the column operations. -/
theorem mvPolynomialMulLeft_mem_dualWeylModule (z : Matrix (Fin N') (Fin N) R) {d : Fin n → ℕ}
    {f : MvPolynomial (Fin N' × Fin n) R} (hf : f ∈ dualWeylModule R N' d) :
    Matrix.mvPolynomialMulLeft z f ∈ dualWeylModule R N d := by
  rw [mem_dualWeylModule] at hf ⊢
  refine ⟨isWeightedHomogeneous_pi_single_snd_iff.mp ?_, fun s t hst => ?_⟩
  · rw [Matrix.mvPolynomialMulLeft_def]
    refine (isWeightedHomogeneous_pi_single_snd_iff.mpr hf.1).aeval fun p => ?_
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply]
    exact IsWeightedHomogeneous.sum _ _ _ fun a _ => by
      simpa using (isWeightedHomogeneous_C _ (z p.1 a)).mul (isWeightedHomogeneous_X R _ (a, p.2))
  · rw [columnOperation_mvPolynomialMulLeft, hf.2 s t hst, Polynomial.coe_mapAlgHom,
      Polynomial.map_C, AlgHom.coe_toRingHom]

end RowAction

end DualWeylModule

namespace DualWeylModule

section Minor

variable (R : Type*) [CommRing R] {N n : ℕ}

/-- The column degrees `(1, …, 1, 0, …, 0)`, with `k` ones, of a minor on the first `k`
columns. -/
def initialColumns (n k : ℕ) (s : Fin n) : ℕ := if (s : ℕ) < k then 1 else 0

@[simp]
theorem initialColumns_apply (n k : ℕ) (s : Fin n) :
    initialColumns n k s = if (s : ℕ) < k then 1 else 0 :=
  (rfl)

/-- Every monomial of a minor on the first `k` columns uses each of these columns once. -/
theorem mvPolynomialMinor_mem_restrictSupport {k : ℕ} (hk : k ≤ n) (r : Fin k → Fin N) :
    Matrix.mvPolynomialMinor R r (Fin.castLE hk) ∈
      restrictSupport R {m | ∀ s, ∑ a, m (a, s) = initialColumns n k s} := by
  classical
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => Submodule.smul_of_tower_mem _ _ ?_
  have h_prod : ∏ i, (Matrix.mvPolynomialX (Fin N) (Fin n) R).submatrix r (Fin.castLE hk)
      (σ i) i = monomial (∑ i, Finsupp.single (r (σ i), Fin.castLE hk i) 1) (1 : R) := by
    simp [monomial_sum_one, X]
  rw [h_prod, monomial_mem_restrictSupport]
  refine Or.inl fun s => ?_
  simp only [sum_apply, Finsupp.single_apply, Prod.mk.injEq]
  rw [Finset.sum_comm]
  have h_inner (i : Fin k) : (∑ a, if a = r (σ i) ∧ s = Fin.castLE hk i then 1 else 0) =
      if s = Fin.castLE hk i then 1 else 0 := by
    by_cases h : s = Fin.castLE hk i <;> simp [h]
  simp only [h_inner, Finset.sum_boole, initialColumns]
  split_ifs with hs
  · rw [Nat.cast_eq_one, Finset.card_eq_one]
    exact ⟨⟨s, hs⟩, by ext i; simp [Fin.ext_iff, eq_comm]⟩
  · simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ h => hs (h ▸ i.isLt)

/-- A column operation fixes a minor on the first `k` columns: on these columns it adds `T` times
the column `s` to the column `t`, or it changes nothing. -/
private theorem columnOperation_mvPolynomialMinor {k : ℕ} (hk : k ≤ n) (r : Fin k → Fin N)
    {s t : Fin n} (hst : s < t) :
    columnOperation R s t (Matrix.mvPolynomialMinor R r (Fin.castLE hk)) =
      Polynomial.C (Matrix.mvPolynomialMinor R r (Fin.castLE hk)) := by
  let A : Matrix (Fin N) (Fin n) (Polynomial (MvPolynomial (Fin N × Fin n) R)) :=
    Matrix.of fun a b => Polynomial.C (X (a, b)) +
      if b = t then Polynomial.X * Polynomial.C (X (a, s)) else 0
  let B := ((Matrix.mvPolynomialX (Fin N) (Fin n) R).submatrix r (Fin.castLE hk)).map
    (Polynomial.C (R := MvPolynomial (Fin N × Fin n) R))
  have h_eval : columnOperation R s t = aeval fun p : Fin N × Fin n => A p.1 p.2 :=
    columnOperation_def R s t
  have h_C : Polynomial.C (Matrix.mvPolynomialMinor R r (Fin.castLE hk)) = B.det := by
    rw [Matrix.mvPolynomialMinor_eq_det_submatrix, RingHom.map_det, RingHom.mapMatrix_apply]
  rw [h_eval, Matrix.aeval_mvPolynomialMinor, h_C]
  by_cases htk : (t : ℕ) < k
  · have hsk : (s : ℕ) < k := lt_trans hst htk
    have h_upd : A.submatrix r (Fin.castLE hk) = B.updateCol ⟨t, htk⟩
        fun a => B a ⟨t, htk⟩ + (Polynomial.X : Polynomial (MvPolynomial (Fin N × Fin n) R)) •
          B a ⟨s, hsk⟩ := by
      ext a b
      by_cases hb : b = ⟨t, htk⟩
      · subst hb
        simp [A, B, Matrix.updateCol_self]
      · have hb' : Fin.castLE hk b ≠ t := fun h => hb (Fin.ext (by simpa [Fin.ext_iff] using h))
        simp [A, B, hb, hb']
    rw [h_upd, Matrix.det_updateCol_add_smul_self _ (fun h => hst.ne' (by
      simpa [Fin.ext_iff] using h))]
  · congr 1
    ext a b
    have hb : Fin.castLE hk b ≠ t := fun h => htk (h ▸ b.isLt)
    simp [A, B, hb]

/-- **Minors on initial columns are dual Weyl vectors.** The minor of `x` on any `k` rows `r` and
the first `k` columns lies in the dual Weyl module of the column degrees `(1, …, 1, 0, …, 0)`, with
`k` ones: a column operation either adds a multiple of one of these columns to another, which does
not change the determinant, or does not touch them. -/
theorem mvPolynomialMinor_mem_dualWeylModule {k : ℕ} (hk : k ≤ n) (r : Fin k → Fin N) :
    Matrix.mvPolynomialMinor R r (Fin.castLE hk) ∈ dualWeylModule R N (initialColumns n k) :=
  mem_dualWeylModule.mpr ⟨fun _ hm s => mvPolynomialMinor_mem_restrictSupport R hk r hm s,
    fun _ _ hst => columnOperation_mvPolynomialMinor R hk r hst⟩

/-- The determinant of a `k × N` matrix `c` times the first `k` columns of the `N × n` matrix of
variables lies in `dualWeylModule R N (initialColumns n k)`. -/
theorem det_map_mul_submatrix_castLE_mvPolynomialX_mem_dualWeylModule {R : Type*} [CommRing R]
    {N n k : ℕ}
    (hk : k ≤ n) (c : Matrix (Fin k) (Fin N) R) :
    (c.map C * (Matrix.mvPolynomialX (Fin N) (Fin n) R).submatrix id (Fin.castLE hk)).det ∈
      dualWeylModule R N (initialColumns n k) := by
  rw [← Matrix.mvPolynomialMulLeft_mvPolynomialMinor_id_eq_det]
  exact mvPolynomialMulLeft_mem_dualWeylModule c (mvPolynomialMinor_mem_dualWeylModule R hk id)

/-- For an equivalence `e : p ≃ Fin k`, the determinant of a `p × N` constant matrix `c` times the
`N × k` variable matrix with columns relabelled by `e` lies in
`dualWeylModule R N (initialColumns k k)`. -/
theorem det_map_mul_submatrix_equiv_mvPolynomialX_mem_dualWeylModule {R : Type*} [CommRing R]
    {N k : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (e : p ≃ Fin k) (c : Matrix p (Fin N) R) :
    (c.map C * (Matrix.mvPolynomialX (Fin N) (Fin k) R).submatrix id e).det ∈
      dualWeylModule R N (initialColumns k k) := by
  rw [← Matrix.det_submatrix_equiv_self e.symm]
  simpa [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_map,
    Matrix.submatrix_submatrix, Equiv.self_comp_symm, Fin.castLE_rfl] using
    det_map_mul_submatrix_castLE_mvPolynomialX_mem_dualWeylModule le_rfl (c.submatrix e.symm id)

/-- The weight `w_a` counting the variables of the row `a`: a monomial is weighted homogeneous of
degree `k` for it when it has degree `k` in the row `a`. -/
def rowWeight (a : Fin N) (p : Fin N × Fin n) : ℕ := if p.1 = a then 1 else 0

@[simp]
theorem rowWeight_apply (a : Fin N) (p : Fin N × Fin n) :
    rowWeight a p = if p.1 = a then 1 else 0 :=
  (rfl)

/-- **Minors are weight vectors.** A minor of `x` on the rows `r` has degree `#{i | r i = a}` in
the row `a`, the number of times `r` lists `a`. -/
theorem isWeightedHomogeneous_mvPolynomialMinor {k : Type*} [Fintype k] [DecidableEq k]
    (a : Fin N) (r : k → Fin N) (c : k → Fin n) :
    IsWeightedHomogeneous (rowWeight a) (Matrix.mvPolynomialMinor R r c)
      (Finset.univ.filter fun i => r i = a).card := by
  classical
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_apply,
    ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun σ _ => Submodule.smul_of_tower_mem _ _ ?_
  rw [mem_weightedHomogeneousSubmodule]
  have h := IsWeightedHomogeneous.prod Finset.univ (fun i =>
    (X (r (σ i), c i) : MvPolynomial (Fin N × Fin n) R)) (fun i => rowWeight a (r (σ i), c i))
    (w := rowWeight a) fun i _ => isWeightedHomogeneous_X R _ _
  have h_deg : ∑ i, rowWeight a (r (σ i), c i) = (Finset.univ.filter fun i => r i = a).card := by
    simp only [rowWeight, Finset.sum_boole, Nat.cast_id]
    exact Finset.card_bij (fun i _ => σ i) (by simp) (fun _ _ _ _ h => σ.injective h)
      fun i hi => ⟨σ.symm i, by simpa using hi, by simp⟩
  rwa [h_deg] at h

/-- Summed over the columns `j` of a Young diagram `μ` (or over any longer range), the column
degrees of the minors on the first `μ.colLen j` columns are the row lengths of `μ`. -/
theorem sum_initialColumns_colLen (μ : YoungDiagram) {K : ℕ} (hK : μ.rowLen 0 ≤ K) :
    ∑ j ∈ range K, initialColumns n (μ.colLen j) = fun s : Fin n => μ.rowLen s := by
  classical
  ext s
  simp [initialColumns, Finset.sum_boole, μ.filter_range_lt_colLen hK s]

/-- The minor of a filling `T` of the Young diagram `μ` at its column `j`: the minor of the
`N × n` matrix of variables `x` on the rows `T (0, j), …, T (μ.colLen j - 1, j)` listed in the
column `j` of `T` and the first `μ.colLen j` columns of `x`. -/
noncomputable def columnMinor (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (j : ℕ) : MvPolynomial (Fin N × Fin n) R :=
  Matrix.mvPolynomialMinor R
    (fun a : Fin (μ.colLen j) => T a j (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt))
    (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ))

theorem columnMinor_def (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (j : ℕ) :
    columnMinor R μ hμ T j = Matrix.mvPolynomialMinor R
      (fun a : Fin (μ.colLen j) => T a j (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt))
      (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ)) :=
  (rfl)

/-- Evaluating a column minor at a matrix `A` gives the determinant of the corresponding
submatrix of `A`. -/
theorem eval_columnMinor (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (j : ℕ) (A : Matrix (Fin N) (Fin n) R) :
    eval (fun p ↦ A p.fst p.snd) (columnMinor R μ hμ T j) =
      (A.submatrix
        (fun a : Fin (μ.colLen j) ↦ T a j (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt))
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ))).det := by
  rw [columnMinor_def, ← aeval_eq_eval, Matrix.aeval_mvPolynomialMinor]

/-- The minor of a filling at a column outside the Young diagram is the empty minor `1`. -/
theorem columnMinor_eq_one_of_rowLen_le (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) {j : ℕ} (hj : μ.rowLen 0 ≤ j) :
    columnMinor R μ hμ T j = 1 := by
  have h0 : μ.colLen j = 0 := by
    by_contra h
    have := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero h))
    exact absurd hj (not_le.mpr this)
  have : IsEmpty (Fin (μ.colLen j)) := by rw [h0]; infer_instance
  exact Matrix.mvPolynomialMinor_zero _ _

/-- The **bideterminant** `B_T` of a filling `T` of the Young diagram `μ` by rows of the `N × n`
matrix of variables `x`: the product over the columns `j` of `μ` of the minor of `x` on the rows
`T (0, j), …, T (μ.colLen j - 1, j)` listed in the column `j` of `T` and the first `μ.colLen j`
columns of `x` (`TauCeti.DualWeylModule.columnMinor`). The row `s` of `μ` corresponds to the
column `s` of `x`, so `μ` has at most `n` rows. -/
noncomputable def bideterminant (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) : MvPolynomial (Fin N × Fin n) R :=
  ∏ j ∈ range (μ.rowLen 0), columnMinor R μ hμ T j

/-- The bideterminant is the product of the column minors over any range of columns containing
those of `μ`: the further columns are empty and contribute the empty minor `1`. -/
theorem bideterminant_eq_prod_range (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) {K : ℕ} (hK : μ.rowLen 0 ≤ K) :
    bideterminant R μ hμ T = ∏ j ∈ range K, columnMinor R μ hμ T j := by
  rw [bideterminant, ← Finset.prod_range_mul_prod_Ico _ hK,
    Finset.prod_eq_one (s := Ico _ _) (fun j hj => columnMinor_eq_one_of_rowLen_le R μ hμ T
      (Finset.mem_Ico.mp hj).1), mul_one]

/-- The bideterminant is the product of the column minors over the columns `Fin (μ.rowLen 0)` of
`μ`. -/
theorem bideterminant_eq_prod_univ (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    bideterminant R μ hμ T = ∏ j : Fin (μ.rowLen 0), columnMinor R μ hμ T j :=
  (Fin.prod_univ_eq_prod_range _ _).symm

/-- The bideterminant of an empty Young diagram (`μ.colLen 0 = 0`) is `1`. -/
theorem bideterminant_eq_one_of_colLen_eq_zero (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (h0 : μ.colLen 0 = 0) :
    bideterminant R μ hμ T = 1 := by
  rw [bideterminant, YoungDiagram.rowLen_eq_zero_iff.mpr h0.le, Finset.range_zero,
    Finset.prod_empty]

/-- **Bideterminants are dual Weyl vectors.** The bideterminant of a filling of a Young diagram
`μ` lies in the dual Weyl module whose column degrees are the row lengths of `μ`. -/
theorem bideterminant_mem_dualWeylModule (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    bideterminant R μ hμ T ∈ dualWeylModule R N fun s : Fin n => μ.rowLen s := by
  rw [← sum_initialColumns_colLen μ le_rfl, bideterminant]
  exact SetLike.prod_mem_graded _ _ _ fun j _ => mvPolynomialMinor_mem_dualWeylModule R _ _

/-- The product of a bideterminant of shape `μ` and a bideterminant of shape `μ'` lies in the dual
Weyl module of every shape `ν` whose first `n` rows are those of `μ` and `μ'` added up. -/
theorem bideterminant_mul_bideterminant_mem_dualWeylModule {μ μ' ν : YoungDiagram}
    (h : ∀ i : Fin n, ν.rowLen i = μ.rowLen i + μ'.rowLen i) (hμ : μ.colLen 0 ≤ n)
    (hμ' : μ'.colLen 0 ≤ n) (F : ∀ i j : ℕ, (i, j) ∈ μ → Fin N)
    (F' : ∀ i j : ℕ, (i, j) ∈ μ' → Fin N) :
    bideterminant R μ hμ F * bideterminant R μ' hμ' F' ∈
      dualWeylModule R N fun s : Fin n => ν.rowLen s := by
  have hd : ((fun s : Fin n => μ.rowLen s) + fun s : Fin n => μ'.rowLen s) =
      fun s : Fin n => ν.rowLen s := funext fun s => (h s).symm
  exact hd ▸ SetLike.mul_mem_graded (bideterminant_mem_dualWeylModule R μ hμ F)
    (bideterminant_mem_dualWeylModule R μ' hμ' F')

/-- **Bideterminants of a sum of shapes factor.** If the rows of `ν` are those of `μ` and `μ'`
added up, the bideterminant of every filling of `ν` is the product of the bideterminant of a
filling of `μ` and the bideterminant of a filling of `μ'`: these are the columns of the filling
of `ν`, sorted into those matched with the columns of `μ` and those matched with the columns of
`μ'`. -/
theorem exists_bideterminant_eq_mul {μ μ' ν : YoungDiagram}
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) (hν : ν.colLen 0 ≤ n)
    (G : ∀ i j : ℕ, (i, j) ∈ ν → Fin N) :
    ∃ (F : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (F' : ∀ i j : ℕ, (i, j) ∈ μ' → Fin N),
      bideterminant R ν hν G =
        bideterminant R μ ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hν) F *
        bideterminant R μ' ((YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0).trans hν) F' := by
  obtain ⟨e, he, he'⟩ := YoungDiagram.exists_equiv_colLen_of_rowLen_eq_add h
  -- a cell `(i, j)` of `μ` lies in the column `j < μ.rowLen 0`, and `(i, e j)` is a cell of `ν`
  have hlt : ∀ {κ : YoungDiagram} {i j : ℕ}, (i, j) ∈ κ → j < κ.rowLen 0 := fun {κ} _ _ hc =>
    (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (YoungDiagram.rowLen_anti κ 0 _ (Nat.zero_le _))
  have hmem : ∀ {κ : YoungDiagram} {c : Fin (κ.rowLen 0) → Fin (ν.rowLen 0)}
      (_ : ∀ j, ν.colLen (c j) = κ.colLen j) {i j : ℕ} (hc : (i, j) ∈ κ),
      (i, (c ⟨j, hlt hc⟩ : ℕ)) ∈ ν := fun hcol _ _ hc => by
    rw [YoungDiagram.mem_iff_lt_colLen, hcol]
    exact YoungDiagram.mem_iff_lt_colLen.mp hc
  -- the column `c j` of the filling of `ν` is the column `j` of the filling of `κ`
  have hminor : ∀ {κ : YoungDiagram} (hκ : κ.colLen 0 ≤ n) {c : Fin (κ.rowLen 0) → Fin (ν.rowLen 0)}
      (hcol : ∀ j, ν.colLen (c j) = κ.colLen j) (j : Fin (κ.rowLen 0)),
      columnMinor R ν hν G (c j) = columnMinor R κ hκ (fun i _ hc => G i _ (hmem hcol hc)) j := by
    intro κ hκ c hcol j
    rw [columnMinor_def, columnMinor_def]
    exact (Matrix.mvPolynomialMinor_castLE_congr (hcol j).symm (fun _ => rfl) _ _).symm
  refine ⟨fun i j hc => G i _ (hmem he hc), fun i j hc => G i _ (hmem he' hc), ?_⟩
  -- split the product over the columns of `ν` along `e`
  rw [bideterminant_eq_prod_univ, bideterminant_eq_prod_univ, bideterminant_eq_prod_univ,
    ← e.prod_comp, Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => hminor _ he j)
    (Finset.prod_congr rfl fun j _ => hminor _ he' j)

/-- Bideterminants commute with a change of coefficients. -/
@[simp]
theorem map_bideterminant {S : Type*} [CommRing S] (φ : R →+* S) (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n) (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    map φ (bideterminant R μ hμ T) = bideterminant S μ hμ T := by
  simp only [bideterminant_eq_prod_range _ μ hμ T le_rfl, map_prod, columnMinor_def,
    Matrix.map_mvPolynomialMinor]

/-- **Bideterminants do not depend on the number of columns of the matrix of variables.** The
bideterminant of a filling in the `N × k` matrix of variables, renamed along the first `k` columns
of the `N × n` matrix, is the bideterminant in the `N × n` matrix. -/
@[simp]
theorem rename_bideterminant (μ : YoungDiagram) {k : ℕ} (hμ : μ.colLen 0 ≤ k) (hk : k ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    rename (Prod.map id (Fin.castLE hk)) (bideterminant R μ hμ T) =
      bideterminant R μ (hμ.trans hk) T := by
  simp only [bideterminant, map_prod, columnMinor_def, Matrix.mvPolynomialMinor_eq_det_submatrix,
    AlgHom.map_det]
  refine Finset.prod_congr rfl fun j _ => congrArg Matrix.det ?_
  ext a b
  simp [Matrix.mvPolynomialX_apply]

variable {R} in
/-- The bideterminant of a column-strict filling is the product over the columns `j` of `μ` of the
minors of the matrix of variables on the rows `S j` and the first `μ.colLen j` columns. -/
theorem bideterminant_filling {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    (S : ColumnStrictFilling N μ) :
    bideterminant R μ hμ S.filling = ∏ j : Fin (μ.rowLen 0),
      Matrix.mvPolynomialMinor R (Set.powersetCard.ofFinEmbEquiv.symm (S j))
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ)) := by
  rw [bideterminant_eq_prod_range R μ hμ _ le_rfl, Finset.prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [columnMinor_def, ColumnStrictFilling.filling_apply]

variable {R} in
/-- The value of the bideterminant of a column-strict filling at a matrix `x`: the product over the
columns `j` of `μ` of the minors of `x` on the rows `S j` and the first `μ.colLen j` columns. -/
theorem eval_bideterminant_filling {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    (S : ColumnStrictFilling N μ) (x : Matrix (Fin N) (Fin n) R) :
    eval (fun p ↦ x p.1 p.2) (bideterminant R μ hμ S.filling) = ∏ j : Fin (μ.rowLen 0),
      (x.submatrix (Set.powersetCard.ofFinEmbEquiv.symm (S j))
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))).det := by
  simp [bideterminant_filling, ← coe_aeval_eq_eval]

/-- The monomial exponent contributed by a tuple `s` of column permutations in the permutation
expansion of `bideterminant R μ hμ T`. -/
noncomputable def bideterminantExponent (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N)
    (s : ∀ j : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen j))) : Fin N × Fin n →₀ ℕ :=
  ∑ j : Fin (μ.rowLen 0), ∑ a : Fin (μ.colLen j),
    Finsupp.single (T (s j a) j (YoungDiagram.mem_iff_lt_colLen.mpr (s j a).isLt),
      Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ) a) 1

/-- The sign contributed by a tuple `s` of column permutations in the permutation expansion of
`bideterminant R μ hμ T`. -/
def bideterminantSign (μ : YoungDiagram)
    (s : ∀ j : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen j))) : ℤˣ :=
  ∏ j : Fin (μ.rowLen 0), (s j).sign

/-- Every monomial in the permutation expansion of a bideterminant of shape `μ` has total degree
`μ.card`. -/
theorem degree_bideterminantExponent (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N)
    (s : ∀ j : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen j))) :
    (bideterminantExponent μ hμ T s).degree = μ.card := by
  simp [bideterminantExponent, YoungDiagram.sum_colLen_eq_card μ le_rfl]

/-- Expanding each column minor over permutations expresses a bideterminant as a sum of signed
monomials indexed by tuples of column permutations. -/
theorem bideterminant_eq_sum_monomial (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    bideterminant R μ hμ T =
      ∑ s : ∀ j : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen j)),
        monomial (bideterminantExponent μ hμ T s) ((bideterminantSign μ s : ℤ) : R) := by
  simp only [bideterminant_eq_prod_univ, columnMinor_def,
    Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_apply, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Matrix.submatrix_apply, Matrix.mvPolynomialX_apply,
    MvPolynomial.X, ← MvPolynomial.monomial_sum_one, MvPolynomial.smul_monomial]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← MvPolynomial.monomial_sum_prod]
  simp [bideterminantExponent, bideterminantSign, Units.smul_def]

end Minor

section FillingWeight

variable {R : Type*} [CommRing R] {N n : ℕ} {μ : YoungDiagram}

/-- The **content** of a filling `T` of the Young diagram `μ` by the rows of the `N × n` matrix of
variables: at the row `a`, the number of cells of `μ` that `T` fills with `a`, counted column by
column. -/
def fillingWeight (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (a : Fin N) : ℕ :=
  ∑ j ∈ range (μ.rowLen 0), (univ.filter fun i : Fin (μ.colLen j) =>
    T i j (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt) = a).card

/-- The defining formula of `TauCeti.DualWeylModule.fillingWeight`: the number of cells filled
with `a`, counted column by column. -/
theorem fillingWeight_apply (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (a : Fin N) :
    fillingWeight T a = ∑ j ∈ range (μ.rowLen 0), (univ.filter fun i : Fin (μ.colLen j) =>
      T i j (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt) = a).card :=
  (rfl)

/-- The content monomial of a filling is the product of its entries, column by column. -/
theorem prod_pow_fillingWeight {M : Type*} [CommMonoid M]
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (u : Fin N → M) :
    (∏ a, u a ^ fillingWeight T a) =
      ∏ j ∈ range (μ.rowLen 0), ∏ i : Fin (μ.colLen j),
        u (T i j (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)) := by
  classical
  simp only [fillingWeight, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  simpa only [Finset.prod_const] using
    (Finset.prod_fiberwise' (univ : Finset (Fin (μ.colLen j)))
      (fun i => T i j (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)) u)

/-- **Bideterminants are weight vectors.** The bideterminant of a filling `T` is weighted
homogeneous of degree `fillingWeight T a` for the row weight `rowWeight a`. -/
theorem isWeightedHomogeneous_bideterminant_fillingWeight (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (a : Fin N) :
    IsWeightedHomogeneous (rowWeight a) (bideterminant R μ hμ T) (fillingWeight T a) := by
  rw [bideterminant_eq_prod_range R μ hμ T le_rfl, fillingWeight]
  exact IsWeightedHomogeneous.prod _ _ _ fun j _ => by
    rw [columnMinor_def]
    exact isWeightedHomogeneous_mvPolynomialMinor R a _ _

/-- **The torus acts on bideterminants by their content.** Replacing the matrix of variables `x`
by `diagonal t * x` multiplies the bideterminant of a filling `T` by `∏ a, t a ^ c_a`,
`c_a = fillingWeight T a`. -/
theorem mvPolynomialMulLeft_diagonal_bideterminant_filling (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (t : Fin N → R) :
    Matrix.mvPolynomialMulLeft (Matrix.diagonal t) (bideterminant R μ hμ T) =
      (∏ a, t a ^ fillingWeight T a) • bideterminant R μ hμ T := by
  rw [Matrix.mvPolynomialMulLeft_diagonal]
  refine IsMultiHomogeneous.rescale_eq_prod_pow_smul
    (isMultiHomogeneous_iff_forall_isWeightedHomogeneous.mpr fun a => ?_) t
  rw [← funext (rowWeight_apply (n := n) a)]
  exact isWeightedHomogeneous_bideterminant_fillingWeight hμ T a

end FillingWeight

end DualWeylModule

end TauCeti
