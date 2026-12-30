/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.Order.Hom.PowersetCard
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import TauCeti.RingTheory.MvPolynomial.Rescale

import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic

/-!
# Substituting `z * X` for a rectangular generic matrix

Let `R` be a commutative semiring and `z : Matrix m' m R` a rectangular matrix. Write `X` for the
generic `m × n` matrix, whose entries are the variables of `MvPolynomial (m × n) R`. The algebra
map `Matrix.mvPolynomialMulLeft z` from `MvPolynomial (m' × n) R` to `MvPolynomial (m × n) R`
replaces the variables of the generic `m' × n` matrix by the entries of the `m' × n` matrix
`z * X`. It acts on the rows only, so it commutes with renaming the columns, and it turns a product
`g * z` into the composite of the two substitutions in the opposite order. Evaluating the image of
`f` at a matrix `Y` evaluates `f` at `z * Y`.

This is the action of matrices on the rows of the polynomial model of the dual Weyl modules
(`TauCeti.DualWeylModule.mvPolynomialMulLeft_mem_dualWeylModule`).

## Main definitions

* `Matrix.mvPolynomialMulLeft z`: the algebra map from `MvPolynomial (m' × n) R` to
  `MvPolynomial (m × n) R` replacing the generic `m' × n` matrix by `z * X`.
* `Matrix.prodMvPolynomialMulLeft z`: the multi-place blockwise left matrix action on
  `MvPolynomial (Σ τ : Φ, m' τ × n τ) R`.

## Main results

* `Matrix.aeval_mvPolynomialMulLeft`, `Matrix.mvPolynomialMulLeft_mul` and
  `Matrix.map_mvPolynomialMulLeft`: evaluation, composition and change of coefficients.
* `Matrix.pderiv_mvPolynomialMulLeft`: the chain rule, summed over the rows in the
  differentiated column.
* `Matrix.mvPolynomialMulLeft_diagonal`: a diagonal matrix rescales the rows.
* `Matrix.mvPolynomialMulLeft_mvPolynomialMinor`,
  `Matrix.mvPolynomialMulLeft_mvPolynomialMinor_id_eq_det`,
  `Matrix.rename_sigmaMk_mvPolynomialMulLeft_mvPolynomialMinor_id`, and
  `Matrix.rename_sigmaMk_mvPolynomialMinor`: a square `g` multiplies a maximal minor by `det g`, a
  rectangular `g` sends the all-rows minor on columns `c` to the determinant of the square product
  `g.map C * (mvPolynomialX m n R).submatrix id c`, and the same identities lift to a single place
  of a multi-place polynomial ring.
* `Matrix.mvPolynomialMulLeft_mvPolynomialMinor_eq_sum`: by the Cauchy–Binet formula, a
  rectangular `g` sends a minor to a combination of minors, with the minors of `g` as coefficients.
* `Matrix.coeff_mvPolynomialMulLeft_eq_of_support_subset`: if `g` agrees with the identity matrix
  on columns in `S` and `δ` is supported on rows in `S`, then `Matrix.mvPolynomialMulLeft g`
  preserves the `δ`-coefficient of every polynomial.
* `Matrix.prodMvPolynomialMulLeft_def`, `Matrix.prodMvPolynomialMulLeft_X`,
  `Matrix.prodMvPolynomialMulLeft_one`, `Matrix.prodMvPolynomialMulLeft_mul`, and
  `Matrix.prodMvPolynomialMulLeft_rename`: definition, identity, composition, and evaluation of
  `Matrix.prodMvPolynomialMulLeft` on variables and on single-place renamed polynomials.
* `MvPolynomial.pderiv_prodMvPolynomialMulLeft`: the chain rule for
  `Matrix.prodMvPolynomialMulLeft`, the multi-place analogue of
  `Matrix.pderiv_mvPolynomialMulLeft`.
-/

public section

open MvPolynomial

namespace Matrix

variable {R : Type*} [CommSemiring R] {m m' m'' n n' : Type*} [Fintype m]

/-- The substitution of `z * X` for a rectangular matrix `z : Matrix m' m R`, `X` the generic
`m × n` matrix: the algebra map from `MvPolynomial (m' × n) R` to `MvPolynomial (m × n) R` replacing
the variable `X (b, s)` of the generic `m' × n` matrix by the entry `∑ a, z b a * X (a, s)` of
`z * X`. -/
noncomputable def mvPolynomialMulLeft (z : Matrix m' m R) :
    MvPolynomial (m' × n) R →ₐ[R] MvPolynomial (m × n) R :=
  aeval fun p ↦ (z.map C * mvPolynomialX m n R : Matrix m' n (MvPolynomial (m × n) R)) p.1 p.2

/-- The defining formula of `Matrix.mvPolynomialMulLeft`. -/
theorem mvPolynomialMulLeft_def (z : Matrix m' m R) :
    mvPolynomialMulLeft (n := n) z = aeval fun p ↦
      (z.map C * mvPolynomialX m n R : Matrix m' n (MvPolynomial (m × n) R)) p.1 p.2 :=
  (rfl)

/-- The substitution of `z * X` replaces the variable `X (b, s)` by `∑ a, z b a * X (a, s)`. -/
@[simp]
theorem mvPolynomialMulLeft_X (z : Matrix m' m R) (p : m' × n) :
    mvPolynomialMulLeft z (X p) = ∑ a, C (z p.1 a) * X (a, p.2) := by
  simp [mvPolynomialMulLeft_def, Matrix.mul_apply]

/-- In the chain rule for substituting `g * X`, differentiation with respect to the variable
`X i` only uses derivatives of the input polynomial in column `i.2`. -/
theorem pderiv_mvPolynomialMulLeft [Fintype m'] (g : Matrix m' m R) (i : m × n)
    (q : MvPolynomial (m' × n) R) :
    pderiv i (g.mvPolynomialMulLeft q) =
      ∑ a, g a i.1 • g.mvPolynomialMulLeft (pderiv (a, i.2) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add q r hq hr => simp [hq, hr, smul_add, Finset.sum_add_distrib]
  | mul_X q j hq =>
    -- Only the substituted variables in the differentiated column contribute.
    have hX : pderiv i (g.mvPolynomialMulLeft (X j)) =
        if j.2 = i.2 then C (g j.1 i.1) else 0 := by
      by_cases h : j.2 = i.2 <;>
        simp [mvPolynomialMulLeft_X, pderiv_X, Pi.single_apply, Prod.ext_iff, h, mul_ite]
    simp only [map_mul, Derivation.leibniz, hq, map_add, smul_eq_mul, smul_add, hX,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · by_cases h : j.2 = i.2 <;>
        simp [pderiv_X, Pi.single_apply, Prod.ext_iff, h, eq_comm, smul_ite,
          smul_eq_C_mul, mul_comm]
    · exact Finset.sum_congr rfl fun a _ ↦ mul_smul_comm _ _ _

/-- Evaluating `f (z * X)` at a matrix `Y` over an `R`-algebra evaluates `f` at `z * Y`. -/
theorem aeval_mvPolynomialMulLeft {S : Type*} [CommSemiring S] [Algebra R S] (z : Matrix m' m R)
    (Y : Matrix m n S) (f : MvPolynomial (m' × n) R) :
    aeval (fun p ↦ Y p.1 p.2) (mvPolynomialMulLeft z f) =
      aeval (fun p ↦ (z.map (algebraMap R S) * Y) p.1 p.2) f := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun p ↦ ?_
  simp [Matrix.mul_apply]

/-- Evaluating `f (z * X)` at a matrix `Y` over `R` evaluates `f` at `z * Y`. -/
theorem eval_mvPolynomialMulLeft (z : Matrix m' m R) (Y : Matrix m n R)
    (f : MvPolynomial (m' × n) R) :
    eval (fun p ↦ Y p.1 p.2) (mvPolynomialMulLeft z f) = eval (fun p ↦ (z * Y) p.1 p.2) f := by
  simpa using aeval_mvPolynomialMulLeft z Y f

/-- Substituting `1 * X` is the identity. -/
@[simp]
theorem mvPolynomialMulLeft_one [DecidableEq m] :
    mvPolynomialMulLeft (n := n) (1 : Matrix m m R) = AlgHom.id R (MvPolynomial (m × n) R) :=
  algHom_ext fun p ↦ by simp [Matrix.one_apply]

/-- Substituting `g * X` and then `z * X` substitutes `(g * z) * X`. -/
theorem mvPolynomialMulLeft_mul [Fintype m'] (g : Matrix m'' m' R) (z : Matrix m' m R) :
    mvPolynomialMulLeft (n := n) (g * z) = (mvPolynomialMulLeft z).comp (mvPolynomialMulLeft g) :=
  algHom_ext fun p ↦ by
    simp only [mvPolynomialMulLeft_X, AlgHom.comp_apply, map_sum, map_mul, algHom_C,
      algebraMap_eq, Matrix.mul_apply, map_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

/-- Changing coefficients commutes with the substitution of `z * X`. -/
theorem map_mvPolynomialMulLeft {S : Type*} [CommSemiring S] (φ : R →+* S) (z : Matrix m' m R)
    (f : MvPolynomial (m' × n) R) :
    MvPolynomial.map φ (mvPolynomialMulLeft z f) =
      mvPolynomialMulLeft (z.map φ) (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [mvPolynomialMulLeft_def]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f p hf => simp [hf]

/-- Renaming the columns commutes with the substitution of `z * X`, which acts on the rows. -/
theorem mvPolynomialMulLeft_rename (z : Matrix m' m R) (e : n → n')
    (f : MvPolynomial (m' × n) R) :
    mvPolynomialMulLeft z (rename (Prod.map id e) f) =
      rename (Prod.map id e) (mvPolynomialMulLeft z f) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun p ↦ ?_
  simp

/-- Substituting `diagonal x * X` rescales the variables of the row `a` by `x a`. -/
theorem mvPolynomialMulLeft_diagonal [DecidableEq m] (x : m → R) :
    mvPolynomialMulLeft (n := n) (diagonal x) = rescale fun p ↦ x p.1 :=
  algHom_ext fun p ↦ by simp [diagonal_apply, apply_ite C, ite_mul, Finset.sum_ite_eq]

/-- Substituting `g * X` for a square matrix `g` multiplies the minor of `X` on all rows and the
columns `c` by `det g`. -/
theorem mvPolynomialMulLeft_mvPolynomialMinor {R : Type*} [CommRing R] [DecidableEq m]
    (g : Matrix m m R) (c : m → n) :
    mvPolynomialMulLeft g (mvPolynomialMinor R id c) = C g.det * mvPolynomialMinor R id c := by
  rw [mvPolynomialMulLeft_def, aeval_mvPolynomialMinor,
    submatrix_mul _ _ _ id _ Function.bijective_id, det_mul]
  simp [mvPolynomialMinor_eq_det_submatrix, RingHom.map_det]

/-- Substituting `g * X` for a rectangular matrix `g : Matrix m' m R` sends the minor of the
generic `m' × n` matrix on all rows and the columns `c` to the determinant of the square product
`g.map C * (mvPolynomialX m n R).submatrix id c`. -/
theorem mvPolynomialMulLeft_mvPolynomialMinor_id_eq_det {R : Type*} [CommRing R]
    [Fintype m'] [DecidableEq m'] (g : Matrix m' m R) (c : m' → n) :
    mvPolynomialMulLeft g (mvPolynomialMinor R id c) =
      (g.map C * (mvPolynomialX m n R).submatrix id c).det := by
  rw [mvPolynomialMulLeft_def, aeval_mvPolynomialMinor,
    submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]

/-- The single-place image under `rename (Sigma.mk τ)` of
`mvPolynomialMulLeft ξ (mvPolynomialMinor R id c)` equals the determinant of the square product
`ξ.map C * Matrix.of (fun i l ↦ X ⟨τ, i, c l⟩)` in the multi-place polynomial ring. -/
theorem rename_sigmaMk_mvPolynomialMulLeft_mvPolynomialMinor_id {R Φ : Type*} [CommRing R]
    {m n : Φ → Type*} {k : Type*} {τ : Φ} [Fintype (m τ)] [Fintype k] [DecidableEq k]
    (ξ : Matrix k (m τ) R) (c : k → n τ) :
    rename (Sigma.mk τ) (mvPolynomialMulLeft ξ (mvPolynomialMinor R id c)) =
      (ξ.map C * Matrix.of fun (i : m τ) (l : k) ↦
        (X ⟨τ, i, c l⟩ : MvPolynomial (Σ τ, m τ × n τ) R)).det := by
  rw [mvPolynomialMulLeft_mvPolynomialMinor_id_eq_det, AlgHom.map_det_map_C_mul,
    MvPolynomial.algebraMap_eq, map_rename_sigmaMk_submatrix_mvPolynomialX]
  simp only [id_eq]

/-- The single-place image under `rename (Sigma.mk τ)` of `mvPolynomialMinor R r c` equals the
determinant of the square product `((1 : Matrix (m τ) (m τ) R).submatrix r id).map C * Matrix.of
(fun i l ↦ X ⟨τ, i, c l⟩)` in the multi-place polynomial ring. -/
theorem rename_sigmaMk_mvPolynomialMinor {R Φ : Type*} [CommRing R] {m n : Φ → Type*}
    {k : Type*} {τ : Φ} [Fintype (m τ)] [DecidableEq (m τ)] [Fintype k] [DecidableEq k]
    (r : k → m τ) (c : k → n τ) :
    rename (Sigma.mk τ) (mvPolynomialMinor R r c) =
      (((1 : Matrix (m τ) (m τ) R).submatrix r id).map C *
        Matrix.of fun (i : m τ) (l : k) ↦
          (X ⟨τ, i, c l⟩ : MvPolynomial (Σ τ, m τ × n τ) R)).det := by
  have hrow : (((1 : Matrix (m τ) (m τ) R).submatrix r id).map C *
        Matrix.of fun (i : m τ) (l : k) ↦
          (X ⟨τ, i, c l⟩ : MvPolynomial (Σ τ, m τ × n τ) R)) =
      Matrix.of fun (i : k) (l : k) ↦
        (X ⟨τ, r i, c l⟩ : MvPolynomial (Σ τ, m τ × n τ) R) := by
    rw [← Matrix.submatrix_map, Matrix.map_one C (map_zero C) (map_one C)]
    have h1 := Matrix.one_submatrix_mul r (Equiv.refl (m τ))
      (Matrix.of fun (i : m τ) (l : k) ↦
        (X ⟨τ, i, c l⟩ : MvPolynomial (Σ τ, m τ × n τ) R))
    simp only [Equiv.coe_refl, Equiv.refl_symm, Function.id_comp] at h1
    rw [h1]
    ext i l
    simp
  simp [hrow, mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det, AlgHom.mapMatrix_apply,
    map_rename_sigmaMk_submatrix_mvPolynomialX]

/-- **Substitution in a minor, by the Cauchy–Binet formula.** Substituting `g * X` for a rectangular
matrix `g : Matrix m' m R` sends the minor of the generic `m' × n` matrix on the rows `row` and the
columns `col` to the sum, over the `r`-subsets `T` of `m`, of the minor of `g` on the rows `row`
and the columns `T` times the minor of the generic `m × n` matrix on the rows `T` and the columns
`col`, the subsets listed in increasing order. -/
theorem mvPolynomialMulLeft_mvPolynomialMinor_eq_sum {R : Type*} [CommRing R] [LinearOrder m]
    {r : ℕ} (g : Matrix m' m R) (row : Fin r → m') (col : Fin r → n) :
    mvPolynomialMulLeft g (mvPolynomialMinor R row col) =
      ∑ T : Set.powersetCard m r, C (g.submatrix row (Set.powersetCard.ofFinEmbEquiv.symm T)).det *
        mvPolynomialMinor R (Set.powersetCard.ofFinEmbEquiv.symm T) col := by
  rw [mvPolynomialMulLeft_def, aeval_mvPolynomialMinor, det_submatrix_mul_eq_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, submatrix_map, mvPolynomialMinor_eq_det_submatrix]

/-- The multi-place left matrix action `(z y)_{(τ, b), i} = ∑ a, z τ b a * y_{(τ, a), i}` as an
`R`-algebra homomorphism on `MvPolynomial`. -/
noncomputable def prodMvPolynomialMulLeft {Φ : Type*} {m m' n : Φ → Type*} [∀ τ, Fintype (m τ)]
    (z : ∀ τ : Φ, Matrix (m' τ) (m τ) R) :
    MvPolynomial (Σ τ : Φ, m' τ × n τ) R →ₐ[R] MvPolynomial (Σ τ : Φ, m τ × n τ) R :=
  aeval fun p ↦ ∑ a : m p.fst, C (z p.fst p.snd.fst a) * X ⟨p.fst, a, p.snd.snd⟩

/-- The defining formula of `Matrix.prodMvPolynomialMulLeft`. -/
theorem prodMvPolynomialMulLeft_def {Φ : Type*} {m m' n : Φ → Type*} [∀ τ, Fintype (m τ)]
    (z : ∀ τ : Φ, Matrix (m' τ) (m τ) R) :
    prodMvPolynomialMulLeft (n := n) z =
      aeval fun p ↦ ∑ a : m p.fst, C (z p.fst p.snd.fst a) * X ⟨p.fst, a, p.snd.snd⟩ := by
  rfl

/-- The multi-place substitution of `z * X` replaces the variable `X ⟨τ, b, i⟩` by
`∑ a, z τ b a * X ⟨τ, a, i⟩`. -/
@[simp]
theorem prodMvPolynomialMulLeft_X {Φ : Type*} {m m' n : Φ → Type*} [∀ τ, Fintype (m τ)]
    (z : ∀ τ : Φ, Matrix (m' τ) (m τ) R) (p : Σ τ : Φ, m' τ × n τ) :
    prodMvPolynomialMulLeft z (X p) =
      ∑ a : m p.fst, C (z p.fst p.snd.fst a) * X ⟨p.fst, a, p.snd.snd⟩ :=
  aeval_X _ p

/-- Multi-place substitution by identity matrices is the identity. -/
@[simp]
theorem prodMvPolynomialMulLeft_one {Φ : Type*} {m n : Φ → Type*}
    [∀ τ, Fintype (m τ)] [∀ τ, DecidableEq (m τ)] :
    prodMvPolynomialMulLeft (n := n) (fun τ : Φ ↦ (1 : Matrix (m τ) (m τ) R)) =
      AlgHom.id R (MvPolynomial (Σ τ : Φ, m τ × n τ) R) :=
  algHom_ext fun p ↦ by simp [Matrix.one_apply]

/-- Multi-place substitution of `g * X` followed by `z * X` substitutes `(g * z) * X`. -/
theorem prodMvPolynomialMulLeft_mul {Φ : Type*} {m m' m'' n : Φ → Type*}
    [∀ τ, Fintype (m τ)] [∀ τ, Fintype (m' τ)]
    (g : ∀ τ : Φ, Matrix (m'' τ) (m' τ) R) (z : ∀ τ : Φ, Matrix (m' τ) (m τ) R) :
    prodMvPolynomialMulLeft (n := n) (fun τ ↦ g τ * z τ) =
      (prodMvPolynomialMulLeft z).comp (prodMvPolynomialMulLeft g) :=
  algHom_ext fun p ↦ by
    simp only [prodMvPolynomialMulLeft_X, AlgHom.comp_apply, map_sum, map_mul, algHom_C,
      algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

/-- On variables from a single place `τ`, `Matrix.prodMvPolynomialMulLeft z` agrees with the
one-place action `Matrix.mvPolynomialMulLeft (z τ)`. -/
@[simp]
theorem prodMvPolynomialMulLeft_rename {Φ : Type*} {m m' n : Φ → Type*} [∀ τ, Fintype (m τ)]
    (z : ∀ τ : Φ, Matrix (m' τ) (m τ) R) (τ : Φ) (f : MvPolynomial (m' τ × n τ) R) :
    prodMvPolynomialMulLeft z (rename (Sigma.mk τ) f) =
      rename (Sigma.mk τ) (mvPolynomialMulLeft (z τ) f) := by
  have h : (prodMvPolynomialMulLeft (n := n) z).comp (rename (Sigma.mk τ)) =
      (rename (Sigma.mk τ)).comp (mvPolynomialMulLeft (z τ)) := by
    apply MvPolynomial.algHom_ext
    intro ⟨b, i⟩
    simp [mvPolynomialMulLeft_X, map_sum, map_mul]
  exact AlgHom.congr_fun h f

/-- If `g : Matrix m m R` agrees with the identity matrix on columns in `S` and `δ : m × n →₀ ℕ`
is supported on rows in `S`, then `Matrix.mvPolynomialMulLeft g` preserves the `δ`-coefficient of
every polynomial `P`. -/
theorem coeff_mvPolynomialMulLeft_eq_of_support_subset {m n : Type*} [Fintype m] [DecidableEq m]
    {S : Set m} {g : Matrix m m R} (hg : ∀ a ∈ S, ∀ b : m, g b a = if b = a then 1 else 0)
    {δ : m × n →₀ ℕ} (hδ : ∀ p ∈ δ.support, p.1 ∈ S) (P : MvPolynomial (m × n) R) :
    (mvPolynomialMulLeft g P).coeff δ = P.coeff δ := by
  classical
  let ι : {p : m × n // p.1 ∈ S} → m × n := Subtype.val
  have hι : Function.Injective ι := Subtype.val_injective
  -- `killCompl hι` keeps the variables with first coordinate in `S` and kills the others.
  have hk (p : m × n) :
      killCompl hι (X p : MvPolynomial (m × n) R) = if hp : p.1 ∈ S then X ⟨p, hp⟩ else 0 := by
    split_ifs with hp
    · exact killCompl_X hι ⟨p, hp⟩
    · exact killCompl_X_of_notMem_range hι (by rintro ⟨q, rfl⟩; exact hp q.property)
  have hcomp : (killCompl hι).comp (mvPolynomialMulLeft g) = killCompl hι := by
    apply MvPolynomial.algHom_ext
    rintro ⟨b, j⟩
    simp only [AlgHom.comp_apply, mvPolynomialMulLeft_X, map_sum, map_mul, algHom_C,
      algebraMap_eq, hk]
    by_cases hb : b ∈ S
    · rw [dite_eq_left hb, Finset.sum_eq_single b]
      · simp [hg b hb b, hb]
      · intro c _ hcb
        by_cases hc : c ∈ S
        · simp [hg c hc b, Ne.symm hcb]
        · simp [hc]
      · intro h; exact absurd (Finset.mem_univ b) h
    · rw [dite_eq_right hb]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : c ∈ S
      · have hne : b ≠ c := fun h ↦ hb (h ▸ hc)
        simp [hg c hc b, hne]
      · simp [hc]
  have hsub : (δ.support : Set (m × n)) ⊆ Set.range ι := fun p hp ↦ ⟨⟨p, hδ p hp⟩, rfl⟩
  have hmap : (δ.comapDomain ι hι.injOn).mapDomain ι = δ := δ.mapDomain_comapDomain ι hι hsub
  rw [← hmap, ← coeff_killCompl (hf := hι), ← coeff_killCompl (hf := hι)]
  exact congrArg (fun Q ↦ Q.coeff (δ.comapDomain ι hι.injOn)) (DFunLike.congr_fun hcomp P)

end Matrix

namespace MvPolynomial

open Matrix Finset

/-- Partial derivative of a multi-place left matrix substitution `Matrix.prodMvPolynomialMulLeft z`
along variable `⟨τ, a, j⟩`.

Provenance: developed for the first-column coordinates port whose attribution is
recorded in `TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.FirstColsCoord`
(grh-lean revision `72fead1`, Apache 2.0); moved here beside
`Matrix.pderiv_mvPolynomialMulLeft` and the `Matrix.prodMvPolynomialMulLeft` family. -/
theorem pderiv_prodMvPolynomialMulLeft {Φ : Type*} {m m' n : Φ → Type*}
    [∀ τ, Fintype (m τ)] [∀ τ, Fintype (m' τ)]
    {R : Type*} [CommSemiring R] (z : ∀ τ : Φ, Matrix (m' τ) (m τ) R)
    (q : MvPolynomial (Σ τ : Φ, m' τ × n τ) R) (τ : Φ) (a : m τ) (j : n τ) :
    pderiv ⟨τ, a, j⟩ (Matrix.prodMvPolynomialMulLeft z q) =
      ∑ b : m' τ, C (z τ b a) * Matrix.prodMvPolynomialMulLeft z (pderiv ⟨τ, b, j⟩ q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add q₁ q₂ h₁ h₂ => simp [h₁, h₂, mul_add, Finset.sum_add_distrib]
  | mul_X q p hq =>
    rcases p with ⟨τ', b', j'⟩
    rw [map_mul, Derivation.leibniz, hq, prodMvPolynomialMulLeft_X]
    simp only [smul_eq_mul]
    have hX : pderiv ⟨τ, a, j⟩ (∑ a' : m τ', C (z τ' b' a') * X ⟨τ', a', j'⟩) =
        ∑ b : m' τ, C (z τ b a) *
          Matrix.prodMvPolynomialMulLeft z (pderiv ⟨τ, b, j⟩ (X ⟨τ', b', j'⟩)) := by
      simp only [map_sum, Derivation.leibniz, pderiv_C, pderiv_X]
      by_cases hτ : τ = τ'
      · subst hτ
        by_cases hj : j = j'
        · subst hj
          simp [smul_eq_mul, Pi.single_apply]
        · simp [Sigma.ext_iff, hj]
      · simp [Sigma.ext_iff, hτ]
    rw [hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, prodMvPolynomialMulLeft_X]
    ring

end MvPolynomial
