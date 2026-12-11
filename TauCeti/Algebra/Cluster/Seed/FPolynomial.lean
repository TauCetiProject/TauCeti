/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.GVector
public import TauCeti.Algebra.Cluster.Seed.Classical
public import TauCeti.Algebra.Cluster.Seed.Separation

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Group.Units.Basic

/-!
# Integral F-polynomials and g-vector factorization

Regrouping the integral principal Laurent coordinates `X_{j;t} ∈ ℤ[u_i^{±1}, x_i^{±1}]` inside
`ℤ[u_i][x_i^{±1}]` (`ExchangeMatrix.principalLaurentPoly`) and setting the mutable variables `x_i`
to one yields the integral F-polynomials `F_{j;t} ∈ ℤ[u_i]` (`ExchangeMatrix.fPolynomial`).

In the fraction field `FractionRing (MvPolynomial K ℤ)`, `F_{j;t}` agrees with the
subtraction-free representative `B.principalFPolynomial w j` (`algebraMap_fPolynomial`),
so `F_{j;t} ≠ 0` and its specialization at any addition-closed unit subgroup agrees with
subtraction-free semifield evaluation. Moreover the exchange recurrence of `B.principalLaurent`
specializes to the normalized polynomial exchange recurrence of `B.fPolynomial`, making each
`F_{k;t}` divide the corresponding exchange numerator in `ℤ[u_i]`; after one mutation in
direction `k`, `F_{k;[k]} = 1 + u_k`.

Introducing the hatted principal variables `û_l = u_l ∏_i x_i^{(B₀)_{il}}`, the `g`-vector
recurrence yields the factorization `X_{j;t}(x, u) = x^{g_{j;t}} F_{j;t}(û)`
(`ExchangeMatrix.principalLaurent_eq_prod_gMatrix_mul_aeval_fPolynomial`), which implies
homogeneity of `X_{j;t}` of degree `g_{j;t}`
(`ExchangeMatrix.principalDegree_eq_gMatrix_col_of_mem_support`), the subtraction-free
`g`-vector factorization in any coefficient semifield, and the `g`-vector separation formula
for generating normalized binomial seeds over `ℤ[P]`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  Theorem 3.7, Propositions 3.6, 5.1, 6.1, 6.6, and Corollary 6.3.
-/

public section

noncomputable section

namespace TauCeti

namespace ExchangeMatrix

open Matrix
open scoped BigOperators

variable {K : Type*} [Fintype K] [DecidableEq K]

/-! ### Regrouped principal Laurent polynomials and integral F-polynomials -/

/-- The principal Laurent coordinate regrouped as a Laurent polynomial in the mutable variables
with coefficients in the ordinary polynomial ring `ℤ[u_i]`. -/
def principalLaurentPoly (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) (j : K) :
    LaurentRing (MvPolynomial K ℤ) K :=
  LaurentRing.polynomialLaurentSumAlgEquiv ℤ K K
    ⟨B.principalLaurent w j, B.principalLaurent_mem_partiallyLaurent w j⟩

theorem principalLaurentPoly_def (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (j : K) :
    B.principalLaurentPoly w j =
      LaurentRing.polynomialLaurentSumAlgEquiv ℤ K K
        ⟨B.principalLaurent w j, B.principalLaurent_mem_partiallyLaurent w j⟩ :=
  (rfl)

@[simp]
theorem mapAlgHom_principalLaurentPoly (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (j : K) :
    AddMonoidAlgebra.mapAlgHom (K →₀ ℤ) MvPolynomial.toLaurent (B.principalLaurentPoly w j) =
      LaurentRing.sumAlgEquiv ℤ K K (B.principalLaurent w j) :=
  LaurentRing.mapAlgHom_polynomialLaurentSumAlgEquiv
    ⟨B.principalLaurent w j, B.principalLaurent_mem_partiallyLaurent w j⟩

@[simp]
theorem principalLaurentPoly_nil (B : ExchangeMatrix (Function.Embedding.refl K)) (j : K) :
    B.principalLaurentPoly [] j = LaurentRing.X j := by
  apply AddMonoidAlgebra.mapRingHom_injective MvPolynomial.toLaurent_injective
  have h : AddMonoidAlgebra.mapAlgHom (K →₀ ℤ) MvPolynomial.toLaurent
        (B.principalLaurentPoly [] j) =
      AddMonoidAlgebra.mapAlgHom (K →₀ ℤ) MvPolynomial.toLaurent (LaurentRing.X j) := by
    rw [mapAlgHom_principalLaurentPoly, principalLaurent_nil, LaurentRing.sumAlgEquiv_X_inl]
    ext m
    simp [LaurentRing.X_def]
  exact h

@[simp]
theorem principalLaurentPoly_append_singleton_of_ne
    (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) {j k : K} (h : j ≠ k) :
    B.principalLaurentPoly (w ++ [k]) j = B.principalLaurentPoly w j := by
  simp [principalLaurentPoly_def, h]

/-- The integral F-polynomial `F_{j;t} ∈ ℤ[u_i]`, obtained by setting every initial mutable
variable in `principalLaurentPoly` to `1`. -/
def fPolynomial (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) (j : K) :
    MvPolynomial K ℤ :=
  LaurentRing.aeval (fun _ : K ↦ (1 : (MvPolynomial K ℤ)ˣ)) (B.principalLaurentPoly w j)

theorem fPolynomial_def (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) (j : K) :
    B.fPolynomial w j =
      LaurentRing.aeval (fun _ : K ↦ (1 : (MvPolynomial K ℤ)ˣ)) (B.principalLaurentPoly w j) :=
  (rfl)

/-- Viewing `fPolynomial` inside `LaurentRing ℤ K` agrees with evaluating `principalLaurent` at
`x_i ↦ 1` and `u_j ↦ u_j`. -/
theorem toLaurent_fPolynomial (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (j : K) :
    MvPolynomial.toLaurent (B.fPolynomial w j) =
      LaurentRing.aeval (Sum.elim (fun _ : K ↦ (1 : (LaurentRing ℤ K)ˣ)) LaurentRing.unitX)
        (B.principalLaurent w j) := by
  rw [fPolynomial_def, LaurentRing.toLaurent_aeval_one, mapAlgHom_principalLaurentPoly,
    LaurentRing.aeval_one_sumAlgEquiv]

/-- In `FractionRing (MvPolynomial K ℤ)`, the integral F-polynomial agrees with the
subtraction-free F-polynomial `principalFPolynomial`. -/
@[simp]
theorem algebraMap_fPolynomial (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (j : K) :
    algebraMap (MvPolynomial K ℤ) (FractionRing (MvPolynomial K ℤ)) (B.fPolynomial w j) =
      QsfZero.toFractionRing K (B.principalFPolynomial w j) := by
  let φ : QsfZero (K ⊕ K) →+* FractionRing (MvPolynomial K ℤ) :=
    (QsfZero.toFractionRing K).comp (QsfZero.eval (Sum.elim (fun _ ↦ 1) Qsf.X))
  let g : LaurentRing ℤ (K ⊕ K) →+* FractionRing (MvPolynomial K ℤ) :=
    LaurentRing.toPolynomialFractionRing.toRingHom.comp
      (LaurentRing.aeval (R := ℤ)
        (Sum.elim (fun _ : K ↦ (1 : (LaurentRing ℤ K)ˣ)) LaurentRing.unitX)).toRingHom
  have hg (i : K ⊕ K) : g (LaurentRing.X i) = φ (QsfZero.X i) := by
    cases i <;> simp [g, φ, Qsf.val_X]
  rw [← LaurentRing.toPolynomialFractionRing_toLaurent, toLaurent_fPolynomial]
  exact (QsfZero.apply_eq_of_toFractionRing_eq g φ hg
    (B.toPolynomialFractionRing_principalLaurent w j)).trans
    (by simp only [φ, RingHom.comp_apply, ← Qsf.val_eval, ExchangeMatrix.eval_one_principalPoint])

/-- In `FractionRing (MvPolynomial K ℤ)`, the Laurent image of `fPolynomial` agrees with
`principalFPolynomial`. -/
theorem toPolynomialFractionRing_toLaurent_fPolynomial
    (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) (j : K) :
    LaurentRing.toPolynomialFractionRing (MvPolynomial.toLaurent (B.fPolynomial w j)) =
      QsfZero.toFractionRing K (B.principalFPolynomial w j) := by
  rw [LaurentRing.toPolynomialFractionRing_toLaurent, B.algebraMap_fPolynomial w j]

/-- Every integral F-polynomial is nonzero. -/
theorem fPolynomial_ne_zero (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (j : K) : B.fPolynomial w j ≠ 0 := by
  intro h0
  have h := B.algebraMap_fPolynomial w j
  rw [h0, map_zero] at h
  exact ((B.principalFPolynomial w j).isUnit.map (QsfZero.toFractionRing K)).ne_zero h.symm

/-- `fPolynomial` is the unique polynomial mapping to `principalFPolynomial` in the fraction
field. -/
theorem fPolynomial_unique (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (j : K) {p : MvPolynomial K ℤ}
    (hp : algebraMap (MvPolynomial K ℤ) (FractionRing (MvPolynomial K ℤ)) p =
      QsfZero.toFractionRing K (B.principalFPolynomial w j)) :
    p = B.fPolynomial w j :=
  IsFractionRing.injective (MvPolynomial K ℤ) (FractionRing (MvPolynomial K ℤ))
    (hp.trans (B.algebraMap_fPolynomial w j).symm)

@[simp]
theorem fPolynomial_nil (B : ExchangeMatrix (Function.Embedding.refl K)) (j : K) :
    B.fPolynomial [] j = 1 := by
  symm
  exact B.fPolynomial_unique [] j (by simp)

@[simp]
theorem fPolynomial_append_singleton_of_ne (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) {j k : K} (h : j ≠ k) :
    B.fPolynomial (w ++ [k]) j = B.fPolynomial w j := by
  symm
  apply B.fPolynomial_unique (w ++ [k]) j
  rw [principalFPolynomial_append_singleton_of_ne B w h, B.algebraMap_fPolynomial]

/-- Evaluating an integral F-polynomial at elements of an addition-closed subgroup `G ≤ Rˣ`
agrees with subtraction-free semifield evaluation of `principalFPolynomial` in `G`. -/
theorem aeval_fPolynomial_eq_eval_principalFPolynomial {R : Type*} [CommRing R]
    {G : Subgroup Rˣ} [G.IsAddClosed]
    (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → G) (w : List K) (j : K) :
    MvPolynomial.aeval (fun i ↦ ((y i : Rˣ) : R)) (B.fPolynomial w j) =
      ((Qsf.eval y (B.principalFPolynomial w j) : Rˣ) : R) := by
  rw [← LaurentRing.aeval_toLaurent (R := ℤ) (fun i ↦ (y i : Rˣ))]
  exact Qsf.aeval_eq_eval y (B.toPolynomialFractionRing_toLaurent_fPolynomial w j)

/-- Evaluating an integral F-polynomial at elements of an addition-closed subgroup of `Rˣ`
always produces a unit in `R`. -/
theorem isUnit_aeval_fPolynomial {R : Type*} [CommRing R] {G : Subgroup Rˣ} [G.IsAddClosed]
    (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → G) (w : List K) (j : K) :
    IsUnit (MvPolynomial.aeval (fun i ↦ ((y i : Rˣ) : R)) (B.fPolynomial w j)) := by
  rw [B.aeval_fPolynomial_eq_eval_principalFPolynomial y w j]
  exact Units.isUnit _

/-! ### Exchange recurrences and divisibility -/

/-- The integral exchange recurrence satisfied by `fPolynomial` in `ℤ[u_i]`. -/
theorem fPolynomial_append_singleton_mul (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (k : K) :
    B.fPolynomial (w ++ [k]) k * B.fPolynomial w k =
      (∏ j : K, MvPolynomial.X j ^ (B.cMatrix w j k)⁺.toNat) *
          (∏ i : K, B.fPolynomial w i ^ ((B.mutationWord w).matrix i k)⁺.toNat) +
        (∏ j : K, MvPolynomial.X j ^ (B.cMatrix w j k)⁻.toNat) *
          (∏ i : K, B.fPolynomial w i ^ ((B.mutationWord w).matrix i k)⁻.toNat) := by
  apply MvPolynomial.toLaurent_injective
  let e : LaurentRing ℤ (K ⊕ K) →ₐ[ℤ] LaurentRing ℤ K :=
    LaurentRing.aeval (Sum.elim (fun _ : K ↦ (1 : (LaurentRing ℤ K)ˣ)) LaurentRing.unitX)
  have h := congrArg e (B.principalLaurent_append_singleton_mul w k)
  simpa only [e, map_mul, map_add, map_prod, map_pow, LaurentRing.aeval_X, Sum.elim_inr,
    LaurentRing.val_unitX, MvPolynomial.toLaurent_X, toLaurent_fPolynomial] using h

/-- Every integral F-polynomial divides the normalized binomial exchange numerator in `ℤ[u_i]`. -/
theorem fPolynomial_dvd_prod_add_prod (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (k : K) :
    B.fPolynomial w k ∣
      (∏ j : K, MvPolynomial.X j ^ (B.cMatrix w j k)⁺.toNat) *
          (∏ i : K, B.fPolynomial w i ^ ((B.mutationWord w).matrix i k)⁺.toNat) +
        (∏ j : K, MvPolynomial.X j ^ (B.cMatrix w j k)⁻.toNat) *
          (∏ i : K, B.fPolynomial w i ^ ((B.mutationWord w).matrix i k)⁻.toNat) :=
  ⟨B.fPolynomial (w ++ [k]) k, (B.fPolynomial_append_singleton_mul w k).symm.trans (mul_comm _ _)⟩

/-- The first mutation in direction `k` gives the F-polynomial `F_{k;[k]} = 1 + u_k`. -/
theorem fPolynomial_singleton_self (B : ExchangeMatrix (Function.Embedding.refl K)) (k : K) :
    B.fPolynomial [k] k = 1 + MvPolynomial.X k := by
  have h := B.fPolynomial_append_singleton_mul [] k
  simp only [List.nil_append, fPolynomial_nil, mul_one, one_pow, Finset.prod_const_one,
    cMatrix_nil] at h
  have hpos : ∏ i : K, MvPolynomial.X (R := ℤ) i ^ ((1 : Matrix K K ℤ) i k)⁺.toNat =
      MvPolynomial.X k := by
    rw [Fintype.prod_eq_single k fun i hi ↦ by rw [Matrix.one_apply_ne hi]; simp]
    simp
  have hneg : ∏ i : K, MvPolynomial.X (R := ℤ) i ^ ((1 : Matrix K K ℤ) i k)⁻.toNat = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      by_cases hi : i = k
      · rw [hi, Matrix.one_apply_eq]; simp
      · rw [Matrix.one_apply_ne hi]; simp
  rw [h, hpos, hneg, add_comm]

/-! ### Hatted principal variables, g-vector factorization, and homogeneity -/

/-- The hatted principal coefficient monomial `û_j = u_j ∏_i x_i^{(B₀)_{ij}}` as a unit in
`LaurentRing ℤ (K ⊕ K)`. -/
def principalHatVar (B : ExchangeMatrix (Function.Embedding.refl K)) (j : K) :
    (LaurentRing ℤ (K ⊕ K))ˣ :=
  LaurentRing.unitX (R := ℤ) (Sum.inr j) *
    ∏ i : K, LaurentRing.unitX (R := ℤ) (Sum.inl i) ^ B.matrix i j

omit [DecidableEq K] in
theorem principalHatVar_def (B : ExchangeMatrix (Function.Embedding.refl K)) (j : K) :
    B.principalHatVar j =
      LaurentRing.unitX (R := ℤ) (Sum.inr j) *
        ∏ i : K, LaurentRing.unitX (R := ℤ) (Sum.inl i) ^ B.matrix i j :=
  (rfl)

private def mutableUnitPow (v : K → ℤ) : (LaurentRing ℤ (K ⊕ K))ˣ :=
  ∏ i : K, LaurentRing.unitX (R := ℤ) (Sum.inl i) ^ v i

omit [DecidableEq K] in
private theorem mutableUnitPow_add (v w : K → ℤ) :
    mutableUnitPow (v + w) = mutableUnitPow v * mutableUnitPow w := by
  simp [mutableUnitPow, zpow_add, Finset.prod_mul_distrib]

omit [DecidableEq K] in
private theorem mutableUnitPow_sub (v w : K → ℤ) :
    mutableUnitPow (v - w) = mutableUnitPow v * (mutableUnitPow w)⁻¹ := by
  simp [mutableUnitPow, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

omit [DecidableEq K] in
private theorem mutableUnitPow_mulVec (M : Matrix K K ℤ) (c : K → ℤ) :
    mutableUnitPow (M *ᵥ c) = ∏ l : K, mutableUnitPow (M.col l) ^ c l := by
  simp only [mutableUnitPow, Matrix.mulVec, dotProduct]
  rw [Finset.prod_congr rfl fun i _ ↦ (Finset.prod_zpow_eq_zpow_sum Finset.univ _ _).symm,
    Finset.prod_comm]
  simp_rw [← Finset.prod_zpow, ← zpow_mul, Matrix.col_apply]

omit [DecidableEq K] in
private theorem prod_principalHatVar_pow (B : ExchangeMatrix (Function.Embedding.refl K))
    (n : K → ℕ) :
    (∏ l : K, B.principalHatVar l ^ n l : (LaurentRing ℤ (K ⊕ K))ˣ) =
      (∏ l : K, LaurentRing.unitX (R := ℤ) (Sum.inr l) ^ n l) *
        mutableUnitPow (B.matrix *ᵥ fun l ↦ (n l : ℤ)) := by
  simp_rw [principalHatVar_def, mul_pow, Finset.prod_mul_distrib]
  congr 1
  rw [mutableUnitPow_mulVec]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  simp only [mutableUnitPow, Matrix.col_apply, zpow_natCast]

private theorem gMatrix_col_add_eq_pos (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (k : K) :
    (B.gMatrix (w ++ [k])).col k + (B.gMatrix w).col k =
      B.gMatrix w *ᵥ (fun i ↦ ((B.mutationWord w).matrix i k)⁺) -
        B.matrix *ᵥ (fun l ↦ (B.cMatrix w l k)⁺) := by
  rw [B.gMatrix_col_append_singleton_self w k]
  abel

private theorem gMatrix_col_add_eq_neg (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (k : K) :
    (B.gMatrix (w ++ [k])).col k + (B.gMatrix w).col k =
      B.gMatrix w *ᵥ (fun i ↦ ((B.mutationWord w).matrix i k)⁻) -
        B.matrix *ᵥ (fun l ↦ (B.cMatrix w l k)⁻) := by
  rw [B.gMatrix_col_add_eq_pos w k]
  have hcol := congrArg (fun M : Matrix K K ℤ ↦ M.col k) (B.gMatrix_mul_mutationWord_matrix_eq w)
  simp only [Matrix.col_mul_eq_mulVec_col] at hcol
  have hsplit (M : Matrix K K ℤ) :
      M.col k = (fun i ↦ (M i k)⁺) - fun i ↦ (M i k)⁻ := by
    ext i
    simp [posPart_sub_negPart]
  rw [hsplit ((B.mutationWord w).matrix), hsplit (B.cMatrix w),
    Matrix.mulVec_sub, Matrix.mulVec_sub] at hcol
  ext i
  have hi := congrFun hcol i
  dsimp at hi ⊢
  omega

private theorem prod_gMatrix_summand_step (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (k : K) (b c : K → ℤ) (hb : ∀ i, 0 ≤ b i) (hc : ∀ l, 0 ≤ c l)
    (hcol : (B.gMatrix (w ++ [k])).col k + (B.gMatrix w).col k = B.gMatrix w *ᵥ b - B.matrix *ᵥ c)
    (ih : ∀ i, B.principalLaurent w i =
      (mutableUnitPow ((B.gMatrix w).col i) : LaurentRing ℤ (K ⊕ K)) *
        MvPolynomial.aeval (fun l ↦ (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)))
          (B.fPolynomial w i)) :
    (mutableUnitPow ((B.gMatrix (w ++ [k])).col k + (B.gMatrix w).col k) : LaurentRing ℤ (K ⊕ K)) *
        MvPolynomial.aeval (fun l ↦ (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)))
          ((∏ l : K, MvPolynomial.X l ^ (c l).toNat) *
            ∏ i : K, B.fPolynomial w i ^ (b i).toNat) =
      (∏ l : K, LaurentRing.X (Sum.inr l) ^ (c l).toNat) *
        ∏ i : K, B.principalLaurent w i ^ (b i).toNat := by
  have hprod_b : (∏ i : K, B.principalLaurent w i ^ (b i).toNat) =
      (mutableUnitPow (B.gMatrix w *ᵥ b) : LaurentRing ℤ (K ⊕ K)) *
        ∏ i : K, MvPolynomial.aeval (fun l ↦ (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)))
          (B.fPolynomial w i) ^ (b i).toNat := by
    simp_rw [ih, mul_pow, Finset.prod_mul_distrib, ← Units.val_pow_eq_pow_val, ← Units.coe_prod,
      mutableUnitPow_mulVec]
    congr 1
    refine congrArg Units.val (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [← zpow_natCast, Int.toNat_of_nonneg (hb i)]
  have hprod_c := congrArg Units.val (prod_principalHatVar_pow B fun l ↦ (c l).toNat)
  have hcnat : (fun l ↦ ((c l).toNat : ℤ)) = c := funext fun l ↦ Int.toNat_of_nonneg (hc l)
  rw [hcnat] at hprod_c
  rw [hcol, mutableUnitPow_sub, Units.val_mul, map_mul, map_prod, map_prod]
  simp only [map_pow, MvPolynomial.aeval_X, ← Units.val_pow_eq_pow_val, ← Units.coe_prod]
    at hprod_c ⊢
  rw [hprod_c, hprod_b, Units.val_mul]
  have hcancel :
      (((mutableUnitPow (B.matrix *ᵥ c))⁻¹ : (LaurentRing ℤ (K ⊕ K))ˣ) : LaurentRing ℤ (K ⊕ K)) *
          (mutableUnitPow (B.matrix *ᵥ c) : LaurentRing ℤ (K ⊕ K)) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc
    _ = ((∏ l : K, LaurentRing.unitX (R := ℤ) (Sum.inr l) ^ (c l).toNat :
              (LaurentRing ℤ (K ⊕ K))ˣ) : LaurentRing ℤ (K ⊕ K)) *
            ((mutableUnitPow (B.gMatrix w *ᵥ b) : LaurentRing ℤ (K ⊕ K)) *
              ∏ i : K, MvPolynomial.aeval (fun l ↦ (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)))
                (B.fPolynomial w i) ^ (b i).toNat) *
            ((((mutableUnitPow (B.matrix *ᵥ c))⁻¹ : (LaurentRing ℤ (K ⊕ K))ˣ) :
                LaurentRing ℤ (K ⊕ K)) *
              (mutableUnitPow (B.matrix *ᵥ c) : LaurentRing ℤ (K ⊕ K))) := by
          ring
    _ = _ := by
      rw [hcancel, mul_one, ← hprod_b]
      simp [Units.coe_prod, Units.val_pow_eq_pow_val]

private theorem principalLaurent_eq_mutableUnitPow_mul_aeval_fPolynomial
    (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) (j : K) :
    B.principalLaurent w j =
      (mutableUnitPow ((B.gMatrix w).col j) : LaurentRing ℤ (K ⊕ K)) *
        MvPolynomial.aeval (fun l : K ↦ (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)))
          (B.fPolynomial w j) := by
  induction w using List.reverseRecOn generalizing j with
  | nil =>
    simp [mutableUnitPow, Matrix.col_apply, Matrix.one_apply, LaurentRing.X_def]
  | append_singleton w k ih =>
    by_cases hjk : j = k
    · subst hjk
      apply mul_right_cancel₀ (B.principalLaurent_ne_zero w j)
      rw [B.principalLaurent_append_singleton_mul w j]
      have hmul :
          ((mutableUnitPow ((B.gMatrix (w ++ [j])).col j) : LaurentRing ℤ (K ⊕ K)) *
              MvPolynomial.aeval (fun l : K ↦ (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)))
                (B.fPolynomial (w ++ [j]) j)) * B.principalLaurent w j =
            (mutableUnitPow ((B.gMatrix (w ++ [j])).col j + (B.gMatrix w).col j) :
                LaurentRing ℤ (K ⊕ K)) *
              MvPolynomial.aeval (fun l : K ↦ (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)))
                (B.fPolynomial (w ++ [j]) j * B.fPolynomial w j) := by
        conv_lhs => rw [ih j]
        rw [mutableUnitPow_add, Units.val_mul, map_mul]
        ring
      rw [hmul, B.fPolynomial_append_singleton_mul w j, map_add]
      rw [mul_add, prod_gMatrix_summand_step B w j _ _ (fun _ ↦ posPart_nonneg _)
        (fun _ ↦ posPart_nonneg _) (B.gMatrix_col_add_eq_pos w j) ih,
        prod_gMatrix_summand_step B w j _ _ (fun _ ↦ negPart_nonneg _) (fun _ ↦ negPart_nonneg _)
        (B.gMatrix_col_add_eq_neg w j) ih]
    · simp only [principalLaurent_append_singleton_of_ne B w hjk,
        gMatrix_col_append_singleton_of_ne B w hjk,
        fPolynomial_append_singleton_of_ne B w hjk, ih j]

/-- **g-vector factorization of principal Laurent coordinates** (FZ IV, Corollary 6.3):
`X_{j;t}(x, u) = x^{g_{j;t}} F_{j;t}(û)` in `LaurentRing ℤ (K ⊕ K)`. -/
theorem principalLaurent_eq_prod_gMatrix_mul_aeval_fPolynomial
    (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) (j : K) :
    B.principalLaurent w j =
      ((∏ i : K, LaurentRing.unitX (R := ℤ) (Sum.inl i) ^ B.gMatrix w i j :
          (LaurentRing ℤ (K ⊕ K))ˣ) : LaurentRing ℤ (K ⊕ K)) *
        MvPolynomial.aeval (fun l : K ↦ (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)))
          (B.fPolynomial w j) :=
  B.principalLaurent_eq_mutableUnitPow_mul_aeval_fPolynomial w j

private theorem principalHatVar_eq_single (B : ExchangeMatrix (Function.Embedding.refl K)) (l : K) :
    (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)) =
      AddMonoidAlgebra.single
        (Finsupp.equivFunOnFinite.symm (B.principalExtension.matrix.col l)) 1 := by
  rw [principalHatVar_def, Units.val_mul, LaurentRing.val_unitX, LaurentRing.X_def,
    LaurentRing.val_prod_unitX_zpow, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  ext (i | i)
  · simp [principalExtension_matrix, Finsupp.single_apply]
  · simp [principalExtension_matrix, Finsupp.single_apply, Matrix.one_apply, eq_comm]

private theorem principalDegree_aeval_principalHatVar
    (B : ExchangeMatrix (Function.Embedding.refl K)) (p : MvPolynomial K ℤ)
    {m : K ⊕ K →₀ ℤ}
    (hm : m ∈ (MvPolynomial.aeval (fun l ↦ (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)))
      p).coeff.support) :
    B.principalDegree [] m = 0 := by
  induction p using MvPolynomial.induction_on' generalizing m with
  | add p q hp hq =>
    rw [map_add] at hm
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with hm' | hm'
    · exact hp hm'
    · exact hq hm'
  | monomial d a =>
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)] at hm
    have hm' : m ∈ (∏ x ∈ (Finset.univ : Finset K),
        (B.principalHatVar x : LaurentRing ℤ (K ⊕ K)) ^ d x).coeff.support := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        AddMonoidAlgebra.coeff_smul, Finsupp.mem_support_iff] at hm
      rw [Finsupp.mem_support_iff]
      exact fun h0 ↦ hm (by simp [h0])
    have hsub (s : Finset K) {m : K ⊕ K →₀ ℤ}
        (hms : m ∈ (∏ l ∈ s, (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)) ^ d l).coeff.support) :
        B.principalDegree [] m = 0 := by
      induction s using Finset.induction generalizing m with
      | empty =>
        rw [Finset.prod_empty] at hms
        obtain rfl := Finset.mem_singleton.mp (AddMonoidAlgebra.support_coeff_one_subset hms)
        exact map_zero _
      | insert l s hl ih =>
        rw [Finset.prod_insert hl] at hms
        have hpow : (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)) ^ d l =
            AddMonoidAlgebra.single
              (d l • Finsupp.equivFunOnFinite.symm (B.principalExtension.matrix.col l)) 1 := by
          rw [principalHatVar_eq_single, AddMonoidAlgebra.single_pow, one_pow]
        rw [hpow] at hms
        obtain ⟨m', hm'', rfl⟩ := Finset.mem_image.mp
          (AddMonoidAlgebra.support_coeff_single_mul_subset _ _ _ hms)
        have hcol := B.principalDegree_column_eq_zero [] l
        rw [mutationWord_nil] at hcol
        rw [map_add, map_nsmul, hcol, smul_zero, zero_add]
        exact ih hm''
    exact hsub Finset.univ hm'

/-- Every monomial appearing in `B.principalLaurent w j` has principal degree equal to the
`j`-th `g`-vector `(B.gMatrix w).col j` (homogeneity, FZ IV Proposition 6.1). -/
theorem principalDegree_eq_gMatrix_col_of_mem_support
    (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) (j : K)
    {m : K ⊕ K →₀ ℤ} (hm : m ∈ (B.principalLaurent w j).coeff.support) :
    B.principalDegree [] m = (B.gMatrix w).col j := by
  rw [B.principalLaurent_eq_prod_gMatrix_mul_aeval_fPolynomial w j,
    LaurentRing.val_prod_unitX_zpow] at hm
  obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp
    (AddMonoidAlgebra.support_coeff_single_mul_subset _ _ _ hm)
  have hterm (i : K) (n : ℤ) :
      B.principalDegree [] (Finsupp.single (Sum.inl i) n) = n • (1 : Matrix K K ℤ).col i := by
    rw [← Finsupp.smul_single_one, map_zsmul, ← gMatrix_col, gMatrix_nil]
  rw [map_add, principalDegree_aeval_principalHatVar B _ hm', add_zero, map_sum,
    Finset.sum_congr rfl fun i _ ↦ hterm i _]
  ext l
  simp [Matrix.one_apply]

/-- Subtraction-free `g`-vector factorization in `Qsf (K ⊕ K)`:
`X_{j;t} = x^{g_{j;t}} F^+_{j;t}(û)`. -/
theorem principalPoint_eq_prod_gMatrix_mul_eval_principalFPolynomial
    (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) (j : K) :
    B.principalPoint w j =
      (∏ i : K, Qsf.X (Sum.inl i) ^ B.gMatrix w i j) *
        Qsf.eval (fun l ↦ Qsf.X (Sum.inr l) * ∏ i : K, Qsf.X (Sum.inl i) ^ B.matrix i l)
          (B.principalFPolynomial w j) := by
  apply Units.ext
  apply QsfZero.toFractionRing_injective (K := K ⊕ K)
  rw [← B.toPolynomialFractionRing_principalLaurent w j,
    B.principalLaurent_eq_prod_gMatrix_mul_aeval_fPolynomial w j]
  have hx (v : K → ℤ) : LaurentRing.toPolynomialFractionRing
      ((∏ i : K, LaurentRing.unitX (R := ℤ) (Sum.inl i) ^ v i :
        (LaurentRing ℤ (K ⊕ K))ˣ) : LaurentRing ℤ (K ⊕ K)) =
      QsfZero.toFractionRing (K ⊕ K)
        ((∏ i : K, Qsf.X (Sum.inl i) ^ v i : Qsf (K ⊕ K)) : QsfZero (K ⊕ K)) := by
    rw [LaurentRing.toPolynomialFractionRing_prod_unitX_zpow]
    simp [Units.coe_prod, Units.val_zpow_eq_zpow_val, Qsf.val_X]
  let uhat : K → Qsf (K ⊕ K) :=
    fun l ↦ Qsf.X (Sum.inr l) * ∏ i : K, Qsf.X (Sum.inl i) ^ B.matrix i l
  let φ : QsfZero K →+* FractionRing (MvPolynomial (K ⊕ K) ℤ) :=
    (QsfZero.toFractionRing (K ⊕ K)).comp (QsfZero.eval fun l ↦ uhat l)
  have hright :
      LaurentRing.toPolynomialFractionRing
          (MvPolynomial.aeval (fun l : K ↦ (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)))
            (B.fPolynomial w j)) =
        QsfZero.toFractionRing (K ⊕ K) ((Qsf.eval uhat (B.principalFPolynomial w j) :
          Qsf (K ⊕ K)) : QsfZero (K ⊕ K)) := by
    let f : MvPolynomial K ℤ →+* FractionRing (MvPolynomial (K ⊕ K) ℤ) :=
      LaurentRing.toPolynomialFractionRing.toRingHom.comp
        (MvPolynomial.aeval (fun l : K ↦ (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)))).toRingHom
    have hf (l : K) : f (MvPolynomial.X l) = φ (QsfZero.X l) := by
      simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, principalHatVar_def, Units.val_mul, LaurentRing.val_unitX,
        map_mul, LaurentRing.toPolynomialFractionRing_X, φ, QsfZero.eval_X, uhat]
      rw [hx]
      simp [Qsf.val_X]
    exact (QsfZero.apply_eq_of_toFractionRing_toLaurent_eq f φ hf
      (B.toPolynomialFractionRing_toLaurent_fPolynomial w j)).trans
      (by simp only [φ, RingHom.comp_apply, ← Qsf.val_eval])
  rw [map_mul, hx, hright, Units.val_mul, map_mul]

/-- Evaluating a subtraction-free principal coordinate in any coefficient semifield `Q`
factors as the initial `g`-vector monomial times the evaluated F-polynomial at hatted arguments. -/
theorem eval_principalPoint_eq_prod_gMatrix_mul_eval_principalFPolynomial
    {Q : Type*} [CoefficientSemifield Q]
    (B : ExchangeMatrix (Function.Embedding.refl K)) (x y : K → Q) (w : List K) (j : K) :
    Qsf.eval (Sum.elim x y) (B.principalPoint w j) =
      (∏ i : K, x i ^ B.gMatrix w i j) *
        Qsf.eval (fun l ↦ y l * ∏ i : K, x i ^ B.matrix i l) (B.principalFPolynomial w j) := by
  have h := congrArg (Qsf.eval (Sum.elim x y))
    (B.principalPoint_eq_prod_gMatrix_mul_eval_principalFPolynomial w j)
  simpa only [map_mul, map_prod, map_zpow, Qsf.eval_X, Sum.elim_inl, Qsf.map_eval,
    Function.comp_def, Sum.elim_inr] using h

end ExchangeMatrix

namespace YSeed

open ExchangeMatrix

/-- **Subtraction-free `g`-vector separation formula** (FZ IV, Corollary 6.3):
for any Y-seed over `P` and coefficient map `φ : P →* Q`, word transport of `x : K → Q` factors
into the `g`-vector monomial times the quotient of evaluated F-polynomials. -/
theorem pointMutationWordEquiv_eq_prod_gMatrix_mul_eval_div
    {K P Q : Type*} [Fintype K] [DecidableEq K]
    [CoefficientSemifield P] [CoefficientSemifield Q]
    (s : YSeed K P) (φ : P →* Q) (x : K → Q) (w : List K) (j : K) :
    s.pointMutationWordEquiv φ w x j =
      (∏ i : K, x i ^ s.exchangeMatrix.gMatrix w i j) *
        Qsf.eval (fun l ↦ φ (s.coefficient l) * ∏ i : K, x i ^ s.exchangeMatrix.matrix i l)
          (s.exchangeMatrix.principalFPolynomial w j) /
        φ (Qsf.eval s.coefficient (s.exchangeMatrix.principalFPolynomial w j)) := by
  rw [s.pointMutationWordEquiv_eq_eval_principalPoint_div φ x w j,
    s.exchangeMatrix.eval_principalPoint_eq_prod_gMatrix_mul_eval_principalFPolynomial]
  simp only [Function.comp_apply]

end YSeed

namespace Seed

/-! ### The g-vector separation formula for generating normalized binomial seeds -/

section GVectorSeparation

variable {P K F : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]
  [CommRing F] [Algebra (MonoidAlgebra ℤ P) F]

/-- Evaluation of integral Laurent polynomials in `K ⊕ K` through the Laurent chart of `s`,
sending each `x_i` to the initial cluster variable and each `u_k` to the coefficient `y_k`. -/
private def chartEval
    (s : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F) (y : K → P) :
    LaurentRing ℤ (K ⊕ K) →+* F :=
  s.laurentChart.toRingHom.comp (LaurentRing.aeval (R := ℤ) (Sum.elim LaurentRing.unitX fun k ↦
    Units.map (algebraMap (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) K)).toMonoidHom
      ((MonoidAlgebra.of ℤ P).toHomUnits (y k)))).toRingHom

private theorem chartEval_apply
    (s : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F) (y : K → P)
    (p : LaurentRing ℤ (K ⊕ K)) :
    chartEval s y p = s.laurentChart (LaurentRing.aeval (R := ℤ) (Sum.elim LaurentRing.unitX
      fun k ↦ Units.map (algebraMap (MonoidAlgebra ℤ P)
        (LaurentRing (MonoidAlgebra ℤ P) K)).toMonoidHom
          ((MonoidAlgebra.of ℤ P).toHomUnits (y k))) p) :=
  (rfl)

private theorem chartEval_prod_unitX_inl_zpow
    (s : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F) (y : K → P)
    (v : K → ℤ) :
    chartEval s y ((∏ i : K, LaurentRing.unitX (R := ℤ) (Sum.inl i) ^ v i :
        (LaurentRing ℤ (K ⊕ K))ˣ) : LaurentRing ℤ (K ⊕ K)) =
      ((∏ i : K, s.chart.monomial (Finsupp.single i 1) ^ v i : Fˣ) : F) := by
  rw [Units.coe_prod, Units.coe_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ Units.map_val_zpow (by simp [chartEval]) (v i)

@[simp]
private theorem chartEval_principalHatVar
    {s : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    (hs : s.IsGenerating) (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P) (l : K) :
    chartEval s y (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)) =
      (((hs.hatYSeed B y).coefficient l : Fˣ) : F) := by
  rw [hs.coe_hatYSeed_coefficient, ExchangeMatrix.principalHatVar_def, Units.val_mul, map_mul,
    chartEval_prod_unitX_inl_zpow, Units.val_mul]
  congr 1
  simp [chartEval, Algebra.smul_def]

private theorem chartEval_aeval_principalHatVar
    {s : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    (hs : s.IsGenerating) (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P)
    (p : MvPolynomial K ℤ) :
    chartEval s y
        (MvPolynomial.aeval (fun l : K ↦ (B.principalHatVar l : LaurentRing ℤ (K ⊕ K))) p) =
      MvPolynomial.aeval (fun l : K ↦ (((hs.hatYSeed B y).coefficient l : Fˣ) : F)) p := by
  have hcomp : (chartEval s y).comp
      (MvPolynomial.aeval (R := ℤ)
        (fun l : K ↦ (B.principalHatVar l : LaurentRing ℤ (K ⊕ K)))).toRingHom =
      (MvPolynomial.aeval
        (fun l : K ↦ (((hs.hatYSeed B y).coefficient l : Fˣ) : F))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro l; simpa using chartEval_principalHatVar hs B y l
  exact RingHom.congr_fun hcomp p

/-- **g-vector separation formula (cleared denominator)** (FZ IV, Corollary 6.3):
for a generating normalized binomial seed over `ℤ[P]`, the product of a mutated cluster
coordinate and its realized F-polynomial equals `x^{g_{j;t}}` times the evaluated integral
F-polynomial `F_{j;t}(hat y)`. -/
theorem IsMutationWord.coordinate_mul_principalFPolynomial_eq_prod_gMatrix_mul_aeval_fPolynomial
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (j : K) :
    (t.chart.monomial (Finsupp.single j 1) : F) *
        algebraMap (MonoidAlgebra ℤ P) F
          (MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))) =
      ((∏ i : K, s.chart.monomial (Finsupp.single i 1) ^ B.gMatrix w i j : Fˣ) : F) *
        MvPolynomial.aeval (fun l : K ↦ (((hs.hatYSeed B y).coefficient l : Fˣ) : F))
          (B.fPolynomial w j) := by
  rw [← h.laurentChart_aeval_eq_coordinate_mul_principalFPolynomial hs hstate
      (B.toPolynomialFractionRing_principalLaurent w j), ← chartEval_apply,
    B.principalLaurent_eq_prod_gMatrix_mul_aeval_fPolynomial w j, map_mul,
    chartEval_prod_unitX_inl_zpow, chartEval_aeval_principalHatVar hs]

/-- **g-vector separation formula (unit-inverse form)** over any commutative ring `F`:
`x_{j;t} = x^{g_{j;t}} F_{j;t}(hat y) / F_{j;t}|_P(y)` written with multiplication by the inverse
denominator unit. -/
theorem IsMutationWord.coordinate_eq_prod_gMatrix_mul_aeval_fPolynomial_mul_inv
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (j : K) :
    (t.chart.monomial (Finsupp.single j 1) : F) =
      ((∏ i : K, s.chart.monomial (Finsupp.single i 1) ^ B.gMatrix w i j : Fˣ) : F) *
        MvPolynomial.aeval (fun l : K ↦ (((hs.hatYSeed B y).coefficient l : Fˣ) : F))
          (B.fPolynomial w j) *
        algebraMap (MonoidAlgebra ℤ P) F
          (MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))⁻¹) := by
  have hmul := congrArg
    (· * algebraMap (MonoidAlgebra ℤ P) F
      (MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))⁻¹))
    (h.coordinate_mul_principalFPolynomial_eq_prod_gMatrix_mul_aeval_fPolynomial hs hstate j)
  have hinv : algebraMap (MonoidAlgebra ℤ P) F
        (MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))) *
      algebraMap (MonoidAlgebra ℤ P) F
        (MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  simpa only [mul_assoc, hinv, mul_one] using hmul

/-- **g-vector separation formula** (FZ IV, Corollary 6.3) in a field `F`:
`x_{j;t} = x^{g_{j;t}} · F_{j;t}(hat y) / F_{j;t}|_P(y)`. -/
theorem IsMutationWord.coordinate_eq_prod_gMatrix_mul_aeval_fPolynomial_div
    {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (j : K) :
    (t.chart.monomial (Finsupp.single j 1) : F) =
      ((∏ i : K, s.chart.monomial (Finsupp.single i 1) ^ B.gMatrix w i j : Fˣ) : F) *
        MvPolynomial.aeval (fun l : K ↦ (((hs.hatYSeed B y).coefficient l : Fˣ) : F))
          (B.fPolynomial w j) /
        algebraMap (MonoidAlgebra ℤ P) F
          (MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))) := by
  have hne : algebraMap (MonoidAlgebra ℤ P) F
      (MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))) ≠ 0 :=
    ((Units.map (algebraMap (MonoidAlgebra ℤ P) F).toMonoidHom
      ((MonoidAlgebra.of ℤ P).toHomUnits _)).isUnit).ne_zero
  exact (eq_div_iff hne).mpr
    (h.coordinate_mul_principalFPolynomial_eq_prod_gMatrix_mul_aeval_fPolynomial hs hstate j)

end GVectorSeparation

end Seed

end TauCeti
