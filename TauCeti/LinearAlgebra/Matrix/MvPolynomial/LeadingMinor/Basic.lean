/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Subst
public import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal

/-!
# Products of leading principal minors as highest weight vectors

Let `R` be a commutative ring and `ι` a finite linearly ordered index type. The group
`GL_ι(R) × GL_ι(R)` acts on the polynomial functions `MvPolynomial (ι × ι) R` in the entries of a
matrix by `((g₁, g₂) • f)(X) = f (g₁⁻¹ * X * g₂)` (`TauCeti.mvPolynomialMatrixRep`).

Over a field of characteristic zero, the homogeneous components of this representation carry the
Cauchy decomposition `⊕_λ F_λ^∨ ⊗ F_λ` into tensor products of irreducible representations, and
with respect to the lower triangular Borel subgroup in the first factor and the upper triangular
Borel subgroup in the second, the highest weight line of the summand indexed by
`λ = (c₁ ≥ c₂ ≥ ⋯)` is spanned by the product of leading principal minors

`Δ_λ = ∏ᵢ Δᵢ ^ (cᵢ - cᵢ₊₁)`,

where `Δᵢ` is the determinant of the upper left `i × i` block of the generic matrix. Over a general
commutative ring there is only a filtration. This file proves neither statement; it shows, over an
arbitrary `R`, that `Δ_λ` is a Borel weight vector of weight `(-c, c)` and normalizes its diagonal
coefficient.

We index these products by the exponents: for `m : ι → ℕ`, `TauCeti.leadingMinorProd R m` is the
product over `a : ι` of the minors on `{j | j ≤ a}` raised to the power `m a`, and its weight is
`TauCeti.leadingMinorWeight m j = ∑_{a ≥ j} m a`, which is antitone in `j`. Conversely, every
antitone `c : ι → ℕ` is the weight of exactly one exponent vector,
`TauCeti.leadingMinorExponent c`. For `ι = Fin u` and `λ = (c₁ ≥ ⋯ ≥ c_u)` the exponents are
`m i = cᵢ - cᵢ₊₁` with `c_{u+1} = 0` (`TauCeti.leadingMinorExponent_of_covBy` and
`TauCeti.leadingMinorExponent_of_isMax`).

For a lower triangular `A` and an upper triangular `B`, the minor on an initial segment `p` of
`X ↦ A * X * B` is the product of the minors of `A`, `X` and `B` on `p`. Hence substitution
multiplies a leading minor by the diagonal entries of `A` and `B` on that segment, and `Δ_λ` by
`∏ⱼ (A j j * B j j) ^ cⱼ`.

## Main definitions

* `TauCeti.leadingMinorProd R m`: the product of leading principal minors with exponents `m`.
* `TauCeti.leadingMinorWeight m`: its weight `c`, with `c j = ∑_{a ≥ j} m a`.
* `TauCeti.leadingMinorExponent c`: the exponents of the product of weight `c`.

## Main results

* `Matrix.mvPolynomialSubst_mvPolynomialMinor_of_isLowerTriangular_of_isUpperTriangular`: the
  minor on a down-closed set of indices is a weight vector for the two triangular Borel subgroups.
* `TauCeti.leadingMinorProd_zero`, `TauCeti.leadingMinorProd_add`,
  `TauCeti.leadingMinorWeight_zero` and `TauCeti.leadingMinorWeight_add`: `Δ_λ` and its weight are
  multiplicative, respectively additive, in the exponents.
* `TauCeti.leadingMinorWeight_leadingMinorExponent` and
  `TauCeti.leadingMinorExponent_leadingMinorWeight`: exponents and antitone weights correspond
  bijectively; in particular `TauCeti.leadingMinorWeight_injective`.
* `TauCeti.leadingMinorExponent_of_covBy` and `TauCeti.leadingMinorExponent_of_isMax`: for an
  antitone `c` the exponents are the differences `cᵢ - cᵢ₊₁`, and `c` itself at a maximal index.
* `TauCeti.leadingMinorExponent_zero` and `TauCeti.leadingMinorExponent_add`: on partitions the
  exponents are additive.
* `TauCeti.leadingMinorProd_leadingMinorExponent_one`: for the partition with all parts `1`,
  `Δ_λ` is the determinant of the generic matrix.
* `TauCeti.map_leadingMinorProd` and `TauCeti.eval_leadingMinorProd_one`: `Δ_λ` has integer
  coefficients, and it takes the value `1` at the identity matrix.
* `TauCeti.mvPolynomialMatrixRep_leadingMinorProd`: `(g₁, g₂) • Δ_λ` is the multiple of `Δ_λ` by
  `∏ⱼ ((g₁⁻¹) j j * g₂ j j) ^ cⱼ` for lower triangular `g₁` and upper triangular `g₂`;
  `TauCeti.mvPolynomialMatrixRep_leadingMinorProd_of_unitriangular` (both unipotent
  radicals fix `Δ_λ`) and `TauCeti.mvPolynomialMatrixRep_diagGL_leadingMinorProd` (the torus acts
  through the weight `(-c, c)`) are the two halves of this statement.
* `TauCeti.aeval_leadingMinorProd_mul_mul`: the same weight property for the values of `Δ_λ`
  at matrices with entries in a commutative `R`-algebra, with its one-sided forms
  `TauCeti.aeval_leadingMinorProd_mul_of_isLowerTriangular` and
  `TauCeti.aeval_leadingMinorProd_mul_of_isUpperTriangular`.
* `TauCeti.aeval_leadingMinorProd_transpose`: `Δ_λ` takes the same value at a matrix and at its
  transpose.
* `TauCeti.isHomogeneous_leadingMinorProd`: `Δ_λ` is homogeneous of degree `∑ⱼ cⱼ`.
* `TauCeti.monic_rename_toLex_leadingMinorProd` and
  `TauCeti.degree_rename_toLex_leadingMinorProd`: for the row-major lexicographic order, `Δ_λ` is
  monic with leading monomial the diagonal monomial `∏ⱼ X (j, j) ^ cⱼ`.
* `TauCeti.coeff_diag_leadingMinorProd`: the diagonal monomial has coefficient `1` in `Δ_λ`; in
  particular `Δ_λ ≠ 0` over a nontrivial ring (`TauCeti.leadingMinorProd_ne_zero`).
* `TauCeti.aeval_leadingMinorProd_of_isLowerTriangular` and
  `TauCeti.aeval_leadingMinorProd_of_isUpperTriangular`: the value of `Δ_λ` at a triangular
  matrix `T` is `∏ⱼ (T j j) ^ cⱼ`.
* `TauCeti.det_mvPolynomialX_pow_dvd_leadingMinorProd_iff`: over a nonzero ring, the `s`-th power
  of the determinant of the generic matrix divides `Δ_λ` exactly when every `cⱼ` is at least `s`.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), Lemma 4.4.8 and (100).
-/

public section

open MvPolynomial Finset

namespace Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]

/-- **Generic minors on initial segments are Borel weight vectors.** For a lower triangular `A`,
an upper triangular `B` and a set of indices `{j | p j}` closed under passing to smaller indices,
substituting `A * X * B` for the generic matrix multiplies the minor on `{j | p j}` by the
diagonal entries of `A` and `B` on that set. -/
theorem mvPolynomialSubst_mvPolynomialMinor_of_isLowerTriangular_of_isUpperTriangular
    {A B : Matrix ι ι R} (hA : A.IsLowerTriangular) (hB : B.IsUpperTriangular) {p : ι → Prop}
    [DecidablePred p] (hp : ∀ ⦃i j⦄, j ≤ i → p i → p j) :
    mvPolynomialSubst A B
        (mvPolynomialMinor R (Subtype.val : {j // p j} → ι) Subtype.val) =
      (∏ j with p j, A j j * B j j) • mvPolynomialMinor R (Subtype.val : {j // p j} → ι)
        Subtype.val := by
  have hp' : ∀ ⦃i j⦄, id j ≤ id i → p i → p j := hp
  have hval : StrictMono (Subtype.val : {j // p j} → ι) := Subtype.val_strictMono _
  rw [mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det, AlgHom.mapMatrix_apply, ← submatrix_map,
    mvPolynomialX_map_mvPolynomialSubst, ← toSquareBlockProp_eq_submatrix _ p,
    det_toSquareBlockProp_mul_mul (b := id) (hA.map C) (hB.map C) hp']
  simp only [toSquareBlockProp_eq_submatrix]
  rw [det_of_isLowerTriangular ((A.map C).submatrix Subtype.val Subtype.val)
      fun _ _ h ↦ (hA.map C) (hval h),
    det_of_isUpperTriangular (M := (B.map C).submatrix Subtype.val Subtype.val)
      fun _ _ h ↦ (hB.map C) (hval h), ← prod_subtype_eq_prod_filter,
    subtype_univ]
  simp [smul_eq_C_mul, prod_mul_distrib, mul_right_comm]

end Matrix

namespace TauCeti

open Matrix

/-! ### Products of leading principal minors -/

variable {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]

variable (R) in
/-- The product of leading principal minors of the generic matrix with exponents `m`: the
product over `a : ι` of the minor on the initial segment `{j | j ≤ a}`, raised to the power
`m a`. -/
noncomputable def leadingMinorProd (m : ι → ℕ) : MvPolynomial (ι × ι) R :=
  ∏ a, mvPolynomialMinor R (Subtype.val : {j // j ≤ a} → ι) Subtype.val ^ m a

/-- The defining formula of `TauCeti.leadingMinorProd`. -/
theorem leadingMinorProd_def (m : ι → ℕ) :
    leadingMinorProd R m =
      ∏ a, mvPolynomialMinor R (Subtype.val : {j // j ≤ a} → ι) Subtype.val ^ m a := (rfl)

/-- The weight `c` of the product of leading principal minors with exponents `m`:
`c j = ∑_{a ≥ j} m a` is the number of minors in the product, counted with multiplicity, that
involve the `j`-th row and column. -/
def leadingMinorWeight (m : ι → ℕ) (j : ι) : ℕ :=
  ∑ a with j ≤ a, m a

/-- The defining formula of `TauCeti.leadingMinorWeight`. -/
theorem leadingMinorWeight_def (m : ι → ℕ) (j : ι) :
    leadingMinorWeight m j = ∑ a with j ≤ a, m a := (rfl)

/-- With all exponents zero, the product of leading principal minors is `1`. -/
@[simp]
theorem leadingMinorProd_zero : leadingMinorProd R (0 : ι → ℕ) = 1 := by
  simp [leadingMinorProd]

/-- Adding exponents multiplies the products of leading principal minors. -/
theorem leadingMinorProd_add (m m' : ι → ℕ) :
    leadingMinorProd R (m + m') = leadingMinorProd R m * leadingMinorProd R m' := by
  simp only [leadingMinorProd, Pi.add_apply, pow_add, prod_mul_distrib]

/-- The products of leading principal minors have integer coefficients: mapping coefficients
along a ring homomorphism sends each to the product with the same exponents over the target. -/
@[simp]
theorem map_leadingMinorProd {S : Type*} [CommRing S] (f : R →+* S) (m : ι → ℕ) :
    MvPolynomial.map f (leadingMinorProd R m) = leadingMinorProd S m := by
  simp [leadingMinorProd, map_mvPolynomialMinor]

/-- The products of leading principal minors take the value `1` at the identity matrix. -/
@[simp]
theorem eval_leadingMinorProd_one (m : ι → ℕ) :
    eval (fun ij : ι × ι ↦ (1 : Matrix ι ι R) ij.1 ij.2) (leadingMinorProd R m) = 1 := by
  simp [leadingMinorProd, ← aeval_eq_eval, submatrix_one _ Subtype.val_injective]

/-- With all exponents zero, the weight is zero. -/
@[simp]
theorem leadingMinorWeight_zero : leadingMinorWeight (0 : ι → ℕ) = 0 := by
  ext
  simp [leadingMinorWeight]

/-- The weight is additive in the exponents. -/
theorem leadingMinorWeight_add (m m' : ι → ℕ) :
    leadingMinorWeight (m + m') = leadingMinorWeight m + leadingMinorWeight m' := by
  ext
  simp only [leadingMinorWeight, Pi.add_apply, sum_add_distrib]

/-- The weight of a product of leading principal minors is a partition: it decreases along `ι`. -/
theorem antitone_leadingMinorWeight (m : ι → ℕ) : Antitone (leadingMinorWeight m) :=
  fun _ _ hij ↦ sum_le_sum_of_subset_of_nonneg
    (fun _ ha ↦ by simpa using hij.trans (by simpa using ha)) fun _ _ _ ↦ Nat.zero_le _

/-- The weight at `j` is the exponent at `j` plus the largest weight at a later index (`0` if
there is none). -/
theorem leadingMinorWeight_eq_add_sup (m : ι → ℕ) (j : ι) :
    leadingMinorWeight m j = m j + (univ.filter fun a ↦ j < a).sup (leadingMinorWeight m) := by
  rw [leadingMinorWeight, ← add_sum_erase _ _ (mem_filter.2 ⟨mem_univ j, le_rfl⟩)]
  congr 1
  rw [show (univ.filter fun a ↦ j ≤ a).erase j = univ.filter fun a ↦ j < a by
    ext a
    simp [lt_iff_le_and_ne, ne_comm, and_comm]]
  rcases (univ.filter fun a ↦ j < a).eq_empty_or_nonempty with h | h
  · simp [h]
  -- The later indices form the initial segment from the first of them.
  have hb := min'_mem _ h
  have hseg : (univ.filter fun a ↦ (univ.filter fun a ↦ j < a).min' h ≤ a) =
      univ.filter fun a ↦ j < a := by
    ext a
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact ⟨hb.trans_le, fun ha ↦ min'_le _ _ (by simpa using ha)⟩
  calc ∑ a with j < a, m a = leadingMinorWeight m ((univ.filter fun a ↦ j < a).min' h) := by
        rw [leadingMinorWeight, hseg]
    _ = _ := le_antisymm (le_sup hb)
        (Finset.sup_le fun a ha ↦ antitone_leadingMinorWeight m (min'_le _ _ ha))

/-- The exponents of the product of leading principal minors of weight `c`: `c a` minus the
largest value of `c` at a later index (`0` if there is none). For an antitone `c` indexed by
`Fin u` these are the differences `cᵢ - cᵢ₊₁`, with `c_{u+1} = 0`. -/
def leadingMinorExponent (c : ι → ℕ) (a : ι) : ℕ :=
  c a - (univ.filter fun b ↦ a < b).sup c

/-- The defining formula of `TauCeti.leadingMinorExponent`. -/
theorem leadingMinorExponent_def (c : ι → ℕ) (a : ι) :
    leadingMinorExponent c a = c a - (univ.filter fun b ↦ a < b).sup c := (rfl)

/-- For an antitone `c`, the exponent at `a` is the difference `c a - c b` with the successor `b`
of `a`, as in `cᵢ - cᵢ₊₁`. -/
theorem leadingMinorExponent_of_covBy {c : ι → ℕ} (hc : Antitone c) {a b : ι} (h : a ⋖ b) :
    leadingMinorExponent c a = c a - c b := by
  rw [leadingMinorExponent_def]
  congr 1
  exact le_antisymm (Finset.sup_le fun x hx ↦ hc (h.lt_iff_le_right.1 (mem_filter.1 hx).2))
    (le_sup (f := c) (mem_filter.2 ⟨mem_univ b, h.lt⟩))

/-- At a maximal index the exponent is the weight itself: the convention `c_{u+1} = 0`. -/
theorem leadingMinorExponent_of_isMax (c : ι → ℕ) {a : ι} (h : IsMax a) :
    leadingMinorExponent c a = c a := by
  simp [leadingMinorExponent_def, filter_eq_empty_iff.2 fun b _ ↦ h.not_lt (b := b)]

/-- Every partition is the weight of a product of leading principal minors: the one with exponents
`TauCeti.leadingMinorExponent c`. -/
theorem leadingMinorWeight_leadingMinorExponent {c : ι → ℕ} (hc : Antitone c) :
    leadingMinorWeight (leadingMinorExponent c) = c := by
  ext j
  induction j using WellFoundedGT.induction with
  | _ j ih =>
    rw [leadingMinorWeight_eq_add_sup, sup_congr rfl fun b hb ↦ ih b (by simpa using hb),
      leadingMinorExponent_def,
      Nat.sub_add_cancel (Finset.sup_le fun b hb ↦ hc (mem_filter.1 hb).2.le)]

/-- The exponents are recovered from the weight. -/
@[simp]
theorem leadingMinorExponent_leadingMinorWeight (m : ι → ℕ) :
    leadingMinorExponent (leadingMinorWeight m) = m := by
  ext j
  rw [leadingMinorExponent_def, leadingMinorWeight_eq_add_sup m j, Nat.add_sub_cancel]

/-- Products of leading principal minors with different exponents have different weights. -/
theorem leadingMinorWeight_injective :
    Function.Injective (leadingMinorWeight : (ι → ℕ) → ι → ℕ) :=
  Function.LeftInverse.injective leadingMinorExponent_leadingMinorWeight

/-- The zero partition has zero exponents. -/
@[simp]
theorem leadingMinorExponent_zero : leadingMinorExponent (0 : ι → ℕ) = 0 := by
  ext
  simp [leadingMinorExponent_def]

/-- On partitions the exponents are additive. -/
theorem leadingMinorExponent_add {c c' : ι → ℕ} (hc : Antitone c) (hc' : Antitone c') :
    leadingMinorExponent (c + c') = leadingMinorExponent c + leadingMinorExponent c' :=
  leadingMinorWeight_injective <| by
    rw [leadingMinorWeight_add, leadingMinorWeight_leadingMinorExponent hc,
      leadingMinorWeight_leadingMinorExponent hc',
      leadingMinorWeight_leadingMinorExponent (c := c + c') (hc.add hc')]

/-- **The partition with all parts `1` gives the determinant**: its product of leading principal
minors is the full minor, the determinant of the generic matrix. -/
theorem leadingMinorProd_leadingMinorExponent_one :
    leadingMinorProd R (leadingMinorExponent (1 : ι → ℕ)) = (mvPolynomialX ι ι R).det := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [leadingMinorProd]
  | inr _ =>
    set t := (univ : Finset ι).max' univ_nonempty
    have ht (j : ι) : j ≤ t := le_max' _ _ (mem_univ j)
    rw [leadingMinorProd, prod_eq_single t (fun a _ hat ↦ ?_) (by simp),
      leadingMinorExponent_of_isMax _ fun b _ ↦ ht b, Pi.one_apply, pow_one,
      mvPolynomialMinor_eq_det_submatrix]
    · exact det_submatrix_equiv_self (Equiv.subtypeUnivEquiv ht) _
    · have hle : 1 ≤ (univ.filter fun b ↦ a < b).sup (1 : ι → ℕ) :=
        le_sup (f := (1 : ι → ℕ)) (mem_filter.2 ⟨mem_univ t, (ht a).lt_of_ne hat⟩)
      rw [leadingMinorExponent_def, Pi.one_apply, Nat.sub_eq_zero_of_le hle, pow_zero]

/-- In a product of products over initial segments, each `x j` occurs with exponent
`leadingMinorWeight m j`, the sum of `m a` over the segments ending at `a ≥ j`. -/
@[to_additive /-- In a sum of sums over initial segments, each `x j` is counted with multiplicity
`leadingMinorWeight m j`, the sum of `m a` over the segments ending at `a ≥ j`. -/]
theorem prod_prod_le_pow_eq_prod_pow_leadingMinorWeight {M : Type*} [CommMonoid M]
    (x : ι → M) (m : ι → ℕ) :
    ∏ a, (∏ j with j ≤ a, x j) ^ m a = ∏ j, x j ^ leadingMinorWeight m j :=
  calc ∏ a, (∏ j with j ≤ a, x j) ^ m a = ∏ a, ∏ j with j ≤ a, x j ^ m a := by
        simp only [prod_pow]
    _ = ∏ j, ∏ a with j ≤ a, x j ^ m a := prod_comm' (by simp)
    _ = ∏ j, x j ^ leadingMinorWeight m j := by
        simp only [prod_pow_eq_pow_sum, leadingMinorWeight]

/-- **Products of leading principal minors are Borel weight vectors.** For a lower triangular `A`
and an upper triangular `B`, substituting `A * X * B` multiplies `Δ_λ` by
`∏ⱼ (A j j * B j j) ^ cⱼ`. -/
theorem mvPolynomialSubst_leadingMinorProd {A B : Matrix ι ι R} (hA : A.IsLowerTriangular)
    (hB : B.IsUpperTriangular) (m : ι → ℕ) :
    mvPolynomialSubst A B (leadingMinorProd R m) =
      (∏ j, (A j j * B j j) ^ leadingMinorWeight m j) • leadingMinorProd R m := by
  rw [leadingMinorProd, map_prod, smul_eq_C_mul, ← prod_prod_le_pow_eq_prod_pow_leadingMinorWeight,
    map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ ↦ ?_
  rw [map_pow, mvPolynomialSubst_mvPolynomialMinor_of_isLowerTriangular_of_isUpperTriangular hA hB
    fun _ _ hji hi ↦ hji.trans hi, smul_eq_C_mul, mul_pow, map_pow]

/-- **Products of leading principal minors at a product of matrices.** For a lower triangular
`L` and an upper triangular `U` with entries in a commutative `R`-algebra, the value of `Δ_λ` at
`L * Z * U` is `∏ⱼ (L j j * U j j) ^ cⱼ` times its value at `Z`. -/
theorem aeval_leadingMinorProd_mul_mul {S : Type*} [CommRing S] [Algebra R S]
    {L U : Matrix ι ι S} (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (Z : Matrix ι ι S)
    (m : ι → ℕ) :
    aeval (fun ij : ι × ι ↦ (L * Z * U) ij.1 ij.2) (leadingMinorProd R m) =
      (∏ j, (L j j * U j j) ^ leadingMinorWeight m j) *
        aeval (fun ij : ι × ι ↦ Z ij.1 ij.2) (leadingMinorProd R m) := by
  -- Evaluate the substitution identity over `S` at `Z`; `Δ_λ` has integer coefficients.
  have h := congr(aeval (fun ij : ι × ι ↦ Z ij.1 ij.2)
    $(mvPolynomialSubst_leadingMinorProd hL hU m))
  rw [← map_leadingMinorProd (algebraMap R S)] at h
  simpa [-map_leadingMinorProd, aeval_mvPolynomialSubst, aeval_map_algebraMap] using h

/-- **Products of leading principal minors at a product with a lower triangular left factor.**
For a lower triangular `L` with entries in a commutative `R`-algebra, the value of `Δ_λ` at
`L * Z` is `∏ⱼ L j j ^ cⱼ` times its value at `Z`. -/
theorem aeval_leadingMinorProd_mul_of_isLowerTriangular {S : Type*} [CommRing S] [Algebra R S]
    {L : Matrix ι ι S} (hL : L.IsLowerTriangular) (Z : Matrix ι ι S) (m : ι → ℕ) :
    aeval (fun ij : ι × ι ↦ (L * Z) ij.1 ij.2) (leadingMinorProd R m) =
      (∏ j, L j j ^ leadingMinorWeight m j) *
        aeval (fun ij : ι × ι ↦ Z ij.1 ij.2) (leadingMinorProd R m) := by
  simpa using aeval_leadingMinorProd_mul_mul (R := R) hL blockTriangular_one Z m

/-- **Products of leading principal minors at a product with an upper triangular right factor.**
For an upper triangular `U` with entries in a commutative `R`-algebra, the value of `Δ_λ` at
`Z * U` is `∏ⱼ U j j ^ cⱼ` times its value at `Z`. -/
theorem aeval_leadingMinorProd_mul_of_isUpperTriangular {S : Type*} [CommRing S] [Algebra R S]
    {U : Matrix ι ι S} (hU : U.IsUpperTriangular) (Z : Matrix ι ι S) (m : ι → ℕ) :
    aeval (fun ij : ι × ι ↦ (Z * U) ij.1 ij.2) (leadingMinorProd R m) =
      (∏ j, U j j ^ leadingMinorWeight m j) *
        aeval (fun ij : ι × ι ↦ Z ij.1 ij.2) (leadingMinorProd R m) := by
  simpa using aeval_leadingMinorProd_mul_mul (R := R) blockTriangular_one hU Z m

/-- **Products of leading principal minors at the transpose.** The value of `Δ_λ` at the
transpose of a matrix with entries in a commutative `R`-algebra is its value at the matrix. -/
theorem aeval_leadingMinorProd_transpose {S : Type*} [CommRing S] [Algebra R S]
    (Z : Matrix ι ι S) (m : ι → ℕ) :
    aeval (fun ij : ι × ι ↦ Zᵀ ij.1 ij.2) (leadingMinorProd R m) =
      aeval (fun ij : ι × ι ↦ Z ij.1 ij.2) (leadingMinorProd R m) := by
  -- A leading principal minor of the transpose is the determinant of the transpose of a leading
  -- principal submatrix.
  simp only [leadingMinorProd_def, map_prod, map_pow, aeval_mvPolynomialMinor,
    ← transpose_submatrix, det_transpose]

/-- **The highest weight vectors `Δ_λ`.** For `g₁` lower triangular and `g₂` upper triangular,
`(g₁, g₂) • Δ_λ = ∏ⱼ ((g₁⁻¹) j j * g₂ j j) ^ cⱼ • Δ_λ`. -/
theorem mvPolynomialMatrixRep_leadingMinorProd {g : GL ι R × GL ι R}
    (h₁ : (g.1 : Matrix ι ι R).IsLowerTriangular) (h₂ : (g.2 : Matrix ι ι R).IsUpperTriangular)
    (m : ι → ℕ) :
    mvPolynomialMatrixRep R ι g (leadingMinorProd R m) =
      (∏ j, ((g.1⁻¹ : GL ι R) j j * g.2 j j) ^ leadingMinorWeight m j) •
        leadingMinorProd R m := by
  rw [mvPolynomialMatrixRep_apply, mvPolynomialSubst_leadingMinorProd ?_ h₂]
  rw [coe_units_inv]
  exact blockTriangular_inv_of_blockTriangular h₁

/-- **Both unipotent radicals fix `Δ_λ`.** A lower unitriangular `g₁` and an upper
unitriangular `g₂` fix every product of leading principal minors. -/
theorem mvPolynomialMatrixRep_leadingMinorProd_of_unitriangular {g : GL ι R × GL ι R}
    (h₁ : (g.1 : Matrix ι ι R).IsLowerTriangular) (h₁' : ∀ j, g.1 j j = 1)
    (h₂ : (g.2 : Matrix ι ι R).IsUpperUnitriangular) (m : ι → ℕ) :
    mvPolynomialMatrixRep R ι g (leadingMinorProd R m) = leadingMinorProd R m := by
  have hdiag (j : ι) : (g.1⁻¹ : GL ι R) j j = 1 := by
    rw [coe_units_inv]
    exact inv_apply_diag_of_isLowerTriangular h₁ (h₁' j)
  simp [mvPolynomialMatrixRep_leadingMinorProd h₁ h₂.isUpperTriangular, hdiag, h₂.apply_diag]

/-- **The torus weight of `Δ_λ`.** The diagonal torus acts on `Δ_λ` through the weight
`(-c, c)`: `(diag t₁, diag t₂) • Δ_λ = ∏ⱼ (t₁ⱼ⁻¹ t₂ⱼ) ^ cⱼ • Δ_λ`. -/
theorem mvPolynomialMatrixRep_diagGL_leadingMinorProd (t₁ t₂ : ι → Rˣ) (m : ι → ℕ) :
    mvPolynomialMatrixRep R ι (GeneralLinearGroup.diagonal t₁,
        GeneralLinearGroup.diagonal t₂) (leadingMinorProd R m) =
      (∏ j, (((t₁ j)⁻¹ * t₂ j : Rˣ) : R) ^ leadingMinorWeight m j) • leadingMinorProd R m := by
  rw [mvPolynomialMatrixRep_leadingMinorProd
      (by rw [GeneralLinearGroup.coe_diagonal_apply]; exact blockTriangular_diagonal _)
    (by rw [GeneralLinearGroup.coe_diagonal_apply]; exact blockTriangular_diagonal _),
        ← map_inv GeneralLinearGroup.diagonal t₁]
  simp only [GeneralLinearGroup.coe_diagonal_apply_apply, ite_true, Pi.inv_apply, Units.val_mul]

/-- **`Δ_λ` is homogeneous of degree `∑ⱼ cⱼ`.** -/
theorem isHomogeneous_leadingMinorProd (m : ι → ℕ) :
    (leadingMinorProd R m).IsHomogeneous (∑ j, leadingMinorWeight m j) := by
  have h := sum_sum_le_nsmul_eq_sum_nsmul_leadingMinorWeight (fun _ ↦ (1 : ℕ)) m
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [← h, leadingMinorProd]
  refine IsHomogeneous.prod _ _ _ fun a _ ↦ ?_
  rw [mul_comm, ← Fintype.card_subtype]
  exact (isHomogeneous_mvPolynomialMinor R _ _).pow _

section Normalization

open MonomialOrder

/- The lexicographic lemmas on minors use the decidable equality of `{j // j ≤ a}` coming from its
linear order; `convert` identifies it with the one used in `leadingMinorProd`. -/

private theorem monic_rename_toLex_mvPolynomialMinor_le (a : ι) : lex.Monic (rename toLex
    (mvPolynomialMinor R (Subtype.val : {j // j ≤ a} → ι) Subtype.val)) := by
  have hval : StrictMono (Subtype.val : {j // j ≤ a} → ι) := Subtype.val_strictMono _
  convert monic_rename_toLex_mvPolynomialMinor R hval hval

private theorem degree_rename_toLex_mvPolynomialMinor_le [Nontrivial R] (a : ι) :
    lex.degree (rename toLex (mvPolynomialMinor R (Subtype.val : {j // j ≤ a} → ι) Subtype.val)) =
      ∑ j with j ≤ a, Finsupp.single (toLex (j, j)) 1 := by
  rw [sum_subtype (p := fun j ↦ j ≤ a) (F := inferInstance) _ (by simp)]
  have hval : StrictMono (Subtype.val : {j // j ≤ a} → ι) := Subtype.val_strictMono _
  convert degree_rename_toLex_mvPolynomialMinor R hval hval

/-- For the row-major lexicographic order on the variables, `Δ_λ` is monic. -/
theorem monic_rename_toLex_leadingMinorProd (m : ι → ℕ) :
    lex.Monic (rename toLex (leadingMinorProd R m)) := by
  rw [leadingMinorProd, map_prod]
  exact Monic.prod fun a _ ↦ by
    rw [map_pow]
    exact (monic_rename_toLex_mvPolynomialMinor_le a).pow

/-- For the row-major lexicographic order on the variables, the leading monomial of `Δ_λ` is the
diagonal monomial `∏ⱼ X (j, j) ^ cⱼ`. -/
theorem degree_rename_toLex_leadingMinorProd [Nontrivial R] (m : ι → ℕ) :
    lex.degree (rename toLex (leadingMinorProd R m)) =
      ∑ j, Finsupp.single (toLex (j, j)) (leadingMinorWeight m j) := by
  have hnil (a : ι) : ¬IsNilpotent (lex.leadingCoeff (rename toLex
      (mvPolynomialMinor R (Subtype.val : {j // j ≤ a} → ι) Subtype.val))) := by
    rw [(monic_rename_toLex_mvPolynomialMinor_le a).leadingCoeff_eq_one]
    exact not_isNilpotent_one
  rw [leadingMinorProd, map_prod, degree_prod_of_regular fun a _ ↦ by
    rw [map_pow, (monic_rename_toLex_mvPolynomialMinor_le a).pow.leadingCoeff_eq_one]
    exact isRegular_one]
  simp_rw [map_pow, degree_pow_of_not_isNilpotent _ (hnil _),
    degree_rename_toLex_mvPolynomialMinor_le, sum_sum_le_nsmul_eq_sum_nsmul_leadingMinorWeight,
    Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **Normalization of `Δ_λ`.** The diagonal monomial `∏ⱼ X (j, j) ^ cⱼ` occurs in the product
of leading principal minors with coefficient `1`. -/
theorem coeff_diag_leadingMinorProd (m : ι → ℕ) :
    (leadingMinorProd R m).coeff (∑ j, Finsupp.single (j, j) (leadingMinorWeight m j)) = 1 := by
  nontriviality R
  rw [← coeff_rename_mapDomain toLex toLex.injective, Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single]
  rw [← degree_rename_toLex_leadingMinorProd (R := R)]
  exact (monic_rename_toLex_leadingMinorProd m).coeff_degree

/-- Over a nontrivial ring, the products of leading principal minors are nonzero. -/
theorem leadingMinorProd_ne_zero [Nontrivial R] (m : ι → ℕ) : leadingMinorProd R m ≠ 0 :=
  fun h ↦ by simpa [h] using coeff_diag_leadingMinorProd (R := R) m

end Normalization

/-! ### Values at triangular matrices and divisibility by the determinant -/

/-- The products of leading principal minors take the value `1` at the identity matrix with
entries in a commutative `R`-algebra. -/
@[simp]
theorem aeval_leadingMinorProd_one {S : Type*} [CommRing S] [Algebra R S] (m : ι → ℕ) :
    aeval (fun ij : ι × ι ↦ (1 : Matrix ι ι S) ij.1 ij.2) (leadingMinorProd R m) = 1 := by
  rw [aeval_def, eval₂_eq_eval_map, map_leadingMinorProd, eval_leadingMinorProd_one]

/-- **Products of leading principal minors at a lower triangular matrix.** The value of `Δ_λ` at
a lower triangular matrix `L` with entries in a commutative `R`-algebra is `∏ⱼ L j j ^ cⱼ`. -/
theorem aeval_leadingMinorProd_of_isLowerTriangular {S : Type*} [CommRing S] [Algebra R S]
    {L : Matrix ι ι S} (hL : L.IsLowerTriangular) (m : ι → ℕ) :
    aeval (fun ij : ι × ι ↦ L ij.1 ij.2) (leadingMinorProd R m) =
      ∏ j, L j j ^ leadingMinorWeight m j := by
  simpa using aeval_leadingMinorProd_mul_of_isLowerTriangular (R := R) hL 1 m

/-- **Products of leading principal minors at an upper triangular matrix.** The value of `Δ_λ` at
an upper triangular matrix `U` with entries in a commutative `R`-algebra is `∏ⱼ U j j ^ cⱼ`. -/
theorem aeval_leadingMinorProd_of_isUpperTriangular {S : Type*} [CommRing S] [Algebra R S]
    {U : Matrix ι ι S} (hU : U.IsUpperTriangular) (m : ι → ℕ) :
    aeval (fun ij : ι × ι ↦ U ij.1 ij.2) (leadingMinorProd R m) =
      ∏ j, U j j ^ leadingMinorWeight m j := by
  simpa using aeval_leadingMinorProd_mul_of_isUpperTriangular (R := R) hU 1 m

/-- **The powers of the determinant dividing `Δ_λ`.** Over a nonzero commutative ring, the `s`-th
power of the determinant of the generic matrix divides the product of leading principal minors of
weight `c` if and only if every entry of `c` is at least `s`. -/
theorem det_mvPolynomialX_pow_dvd_leadingMinorProd_iff [Nontrivial R] (m : ι → ℕ) (s : ℕ) :
    (mvPolynomialX ι ι R).det ^ s ∣ leadingMinorProd R m ↔ ∀ i, s ≤ leadingMinorWeight m i := by
  refine ⟨fun ⟨p, hp⟩ i ↦ ?_, fun h ↦ ?_⟩
  · -- Evaluate at the diagonal matrix with entry `X` at `i` and `1` elsewhere: there `Δ_λ` is
    -- `X ^ cᵢ` and the determinant is `X`.
    have hX := congr(aeval (fun ij : ι × ι ↦ diagonal
      (Function.update (1 : ι → Polynomial R) i Polynomial.X) ij.1 ij.2) $hp)
    rw [aeval_leadingMinorProd_of_isLowerTriangular (blockTriangular_diagonal _), map_mul,
      map_pow, AlgHom.map_det, mvPolynomialX_mapMatrix_aeval, det_diagonal,
      prod_update_of_mem (mem_univ i)] at hX
    simp only [diagonal_apply_eq, Function.update_apply, Pi.one_apply, ite_pow, one_pow,
      prod_ite_eq', mem_univ, ite_true, prod_const_one, mul_one] at hX
    -- As `X ^ s` divides `X ^ cᵢ`, the exponent `s` is at most `cᵢ`.
    by_contra hlt
    have hcoeff := Polynomial.X_pow_dvd_iff.mp (Dvd.intro _ hX.symm) (leadingMinorWeight m i)
      (by omega)
    rw [Polynomial.coeff_X_pow_self] at hcoeff
    exact one_ne_zero hcoeff
  · -- Each factor `det` of `Δ_λ` lowers every entry of the weight by one.
    induction s generalizing m with
    | zero => simp
    | succ s ih =>
      have hc : Antitone fun i ↦ leadingMinorWeight m i - 1 := fun i j hij ↦
        Nat.sub_le_sub_right (antitone_leadingMinorWeight m hij) 1
      have hm : leadingMinorExponent (fun i ↦ leadingMinorWeight m i - 1) +
          leadingMinorExponent 1 = m := by
        rw [← leadingMinorExponent_add (c' := 1) hc antitone_const,
          show (fun i ↦ leadingMinorWeight m i - 1) + 1 = leadingMinorWeight m from
            funext fun i ↦ Nat.sub_add_cancel ((Nat.le_add_left 1 s).trans (h i)),
          leadingMinorExponent_leadingMinorWeight]
      rw [← hm, leadingMinorProd_add, leadingMinorProd_leadingMinorExponent_one, pow_succ]
      refine mul_dvd_mul_right (ih _ fun i ↦ ?_) _
      rw [leadingMinorWeight_leadingMinorExponent hc]
      exact Nat.le_sub_one_of_lt (h i)

end TauCeti
