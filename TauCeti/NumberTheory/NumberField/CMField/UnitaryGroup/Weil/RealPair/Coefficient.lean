/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.HarmonicCoefficient
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MatchedPoly
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair
public import TauCeti.RepresentationTheory.DiscreteSeries.HolomorphicWeight
import TauCeti.Algebra.MvPolynomial.Supported
import TauCeti.Analysis.HeisenbergModel.Fock.NegBlock
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# Matrix coefficients of polynomial vectors under the real Weil action

For the real Weil action `ω_∞ = TauCeti.realPairWeil Φ s s' γ γ'` of `G_∞(s) × G_∞(s′)` and a
polynomial `P` in the variables `X_{w,a,b}`, the **matrix coefficient**
`TauCeti.polyMatrixCoeff Φ s s' γ γ' P p = ⟨v_P, ω_∞(p) v_P⟩` pairs the Fock vector `v_P` with its
translate by `p`. It is conjugated by inversion of `p` and continuous in `p`.

These are the archimedean polynomial inputs to the reproducing formula by theta lifts to a large
definite unitary group. The coefficient formula computes, along the first group, the matrix
coefficient of a polynomial in the variables of sign `1` that the sign-block-diagonal substitutions
`X_w ↦ X_w * B w` on the side of the first group scale, as a constant times one quotient of minors
`holMinorsPi` and the conjugate of another, the form in which the reproducing formula uses it. The
span statement shows that the translates by the definite second group of the vector of
`∏ w, M_w ^ d w`, for `M_w` one minor of `X_w` in fixed rows and in fixed columns of sign `1`, are
combinations of the vectors of products of minors of `Y w * X_w`, for every choice of invertible
`Y w`.

When `P` is a polynomial in the variables of sign `1` that the substitutions `X_w ↦ X_w * B w`
by matrices not mixing the signs of `s` only scale, by powers of the determinants of the two
diagonal blocks of `B w`, the coefficient on the first group is an explicit product of powers of
the determinants of the components of `x` and of their two diagonal blocks. Equivalently it is
the product of the quotient of minors `TauCeti.DiscreteSeries.holMinorsPi` of one weight and the
conjugate of that of another.

On the second group, for a definite `s′ = 1`, the translates of the product over the places `w`
of the `d w`-th powers of one minor (fixed rows, and fixed columns of sign `1`) are combinations of
products of minors of `Y w * X_w`, for any invertible matrices `Y w`.

## Main definitions

* `TauCeti.polyMatrixCoeff`: the matrix coefficient `p ↦ ⟨v_P, ω_∞(p) v_P⟩`.

## Main results

* `TauCeti.polyMatrixCoeff_inv`, `TauCeti.continuous_polyMatrixCoeff`: the coefficient at `p⁻¹` is
  the conjugate of that at `p`, and the coefficient is continuous.
* `TauCeti.polyMatrixCoeff_mk_one_eq`: the coefficient on the first group, as a product of powers
  of determinants.
* `TauCeti.polyMatrixCoeff_mk_one_eq_holMinorsPi_mul_conj`: the same through `holMinorsPi`.
* `TauCeti.realPairWeil_one_mk_polyVector_prod_variableMinor_pow_mem_span`: the translates by the
  definite group of the vector of `∏ w, M_w ^ d w` (`M_w` one minor in columns of sign `1`) lie in
  the span of the vectors of products of minors of `Y w * X_w`.

## Attribution

Adapted from `New.polyMatrixCoeff` in `src/Lib/Weil/DualPair/HolomorphicData.lean` and from
`New.Rows.principalMinor_pairHomInf_neg`, `New.Rows.polyMatrixCoeff_eq_of_linSubst_eq_smul`,
`New.Rows.polyMatrixCoeff_eq_holMinorsPi_mul_conj` and
`New.Rows.realPairWeil_mem_span_pairedDetProd` in `src/Lib/SiegelWeil/Reproduction.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There
`realPairWeil_one_mk_polyVector_prod_variableMinor_pow_mem_span` is stated with
`New.pairedDetProd`, one exponent and rows of one matrix `Y` over `E`; here the exponents depend on
the place, the matrices `Y w` are complex, and the coefficient is computed for every family of signs
`s′`.
-/

public section

open NumberField Matrix MvPolynomial Finset
open scoped ComplexConjugate

namespace TauCeti

open Fock

section Coefficient

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (Φ : CMType E) (s : n → ℤˣ) (s' : n' → ℤˣ) (γ γ' : InfinitePlace E → ℤ)

/-- The **matrix coefficient** `p ↦ ⟨v_P, ω_∞(p) v_P⟩` of the Fock vector of a polynomial `P`
under the real Weil action `TauCeti.realPairWeil` with weights `γ`, `γ'`. -/
noncomputable def polyMatrixCoeff (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') : ℂ :=
  ReproducingModel.innerSL (polyVector (blockSign (InfinitePlace E) (pairSigns s' s)) P)
    (realPairWeil Φ s s' γ γ' p (polyVector _ P))

/-- Unfolding lemma for `TauCeti.polyMatrixCoeff`. -/
theorem polyMatrixCoeff_def (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') :
    polyMatrixCoeff Φ s s' γ γ' P p =
      ReproducingModel.innerSL (polyVector (blockSign (InfinitePlace E) (pairSigns s' s)) P)
        (realPairWeil Φ s s' γ γ' p (polyVector _ P)) :=
  (rfl)

/-- At the identity the matrix coefficient is the squared norm `⟨v_P, v_P⟩`. -/
@[simp]
theorem polyMatrixCoeff_one (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    polyMatrixCoeff Φ s s' γ γ' P 1 =
      ReproducingModel.innerSL (polyVector (blockSign (InfinitePlace E) (pairSigns s' s)) P)
        (polyVector _ P) := by
  simp [polyMatrixCoeff_def]

/-- The matrix coefficient at `p⁻¹` is the conjugate of that at `p`, as the real Weil action
preserves the bounded positive definite form. -/
theorem polyMatrixCoeff_inv (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') :
    polyMatrixCoeff Φ s s' γ γ' P p⁻¹ = conj (polyMatrixCoeff Φ s s' γ γ' P p) := by
  have h : realPairWeil Φ s s' γ γ' p (realPairWeil Φ s s' γ γ' p⁻¹ (polyVector _ P)) =
      polyVector (blockSign (InfinitePlace E) (pairSigns s' s)) P := by
    simpa using congrArg (· (polyVector _ P)) (map_mul (realPairWeil Φ s s' γ γ') p p⁻¹).symm
  rw [polyMatrixCoeff_def, polyMatrixCoeff_def, ReproducingModel.conj_innerSL,
    ← innerSL_realPairWeil Φ s s' γ γ' p (polyVector _ P), h]

/-- The matrix coefficient is continuous. -/
@[fun_prop]
theorem continuous_polyMatrixCoeff (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    Continuous (polyMatrixCoeff Φ s s' γ γ' P) := by
  rw [show polyMatrixCoeff Φ s s' γ γ' P = fun p ↦ ReproducingModel.innerSL
      (polyVector (blockSign (InfinitePlace E) (pairSigns s' s)) P)
      (realPairWeil Φ s s' γ γ' p (polyVector _ P)) from funext (polyMatrixCoeff_def Φ s s' γ γ' P)]
  fun_prop

variable {Φ s s' γ γ'}

/-- **The coefficient along the first group.** Let `P` be a polynomial in the variables of sign
`1` such that, for every family `B` of matrices that do not mix the signs of `s`, substituting
`X_w ↦ X_w * B w` multiplies `P` by `∏ w, det (B w)₊₊ ^ ν w * det (B w)₋₋ ^ c w`, where `₊₊` and
`₋₋` are the blocks of signs `1` and `-1`. Then the coefficient at `(x, 1)` is the coefficient at
`1` times `∏ w, det g_w ^ (-γ′ w) / (det g₊₊ ^ ν w * det g₋₋ ^ c w * conj (det g₊₊) ^ r₋ *
conj (det g₋₋) ^ r₊)`, where `g_w` is the component of `x` at `w` read through `Φ` and `r₊`, `r₋`
count the signs `1`, `-1` of `s′`. -/
theorem polyMatrixCoeff_mk_one_eq {P : MvPolynomial (InfinitePlace E × n' × n) ℂ}
    (hP : P ∈ supported ℂ {i | blockSign (InfinitePlace E) (pairSigns s' s) i = 1})
    {ν c : InfinitePlace E → ℕ}
    (hscale : ∀ B : InfinitePlace E → Matrix n n ℂ, (∀ w k k', s k ≠ s k' → B w k k' = 0) →
      familyMvPolynomialSubst 1 B P =
        (∏ w, ((B w).toSquareBlock s 1).det ^ ν w * ((B w).toSquareBlock s (-1)).det ^ c w) • P)
    (x : infiniteAdelicUnitaryGroup E s) :
    polyMatrixCoeff Φ s s' γ γ' P (x, 1) = polyMatrixCoeff Φ s s' γ γ' P 1 *
      ∏ w, ((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ).det ^ (-γ' w) /
        ((((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ).toSquareBlock s 1).det ^ ν w *
          (((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ).toSquareBlock s (-1)).det ^ c w *
          conj (((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ).toSquareBlock s 1).det ^
            Fintype.card {r // s' r = -1} *
          conj (((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ).toSquareBlock s (-1)).det ^
            Fintype.card {r // s' r = 1}) := by
  set g : InfinitePlace E → unitaryGroup s := fun w ↦ fockUnitaryAt Φ w s x
  -- On the variables of sign `1`, the complex-linear part of the action of `(x, 1)` substitutes
  -- `X_w ↦ X_w * B w`, with `B w` the part of `(g_w⁻¹)ᵀ` between columns of equal sign.
  set B : InfinitePlace E → Matrix n n ℂ := fun w ↦ Matrix.of fun k k' ↦
    if s k = s k' then ((((g w)⁻¹ : unitaryGroup s) : GL n ℂ) : Matrix n n ℂ) k' k else 0
  have hB (w : InfinitePlace E) (k k' : n) (h : s k ≠ s k') : B w k k' = 0 := by simp [B, h]
  have hB_block (w : InfinitePlace E) (σ : ℤˣ) : ((B w).toSquareBlock s σ).det =
      conj ((((g w : GL n ℂ) : Matrix n n ℂ)).toSquareBlock s σ).det := by
    have h : (B w).toSquareBlock s σ =
        ((((((g w)⁻¹ : unitaryGroup s) : GL n ℂ) : Matrix n n ℂ)).toSquareBlock s σ)ᵀ := by
      ext i j
      simp [B, toSquareBlock_def, i.property, j.property]
    rw [h, det_transpose, toSquareBlock_inv, det_conjTranspose, Complex.star_def]
  have h_subst :=
    (polynomialAction_complexLinearPart_piPairHom_one_left (InfinitePlace E) g hP).trans
      (hscale B hB)
  rw [polyMatrixCoeff_def, realPairWeil_apply]
  simp only [map_one]
  -- `fockUnitaryAt Φ w s' 1 = 1` has been simplified, leaving the constant family `1`.
  rw [show ((fun _ ↦ 1, fun w ↦ fockUnitaryAt Φ w s x) :
      (InfinitePlace E → unitaryGroup s') × (InfinitePlace E → unitaryGroup s)) = (1, g) from rfl,
    piPairWeil_def, FunLike.coe_smul, Pi.smul_apply, map_smul,
    innerSL_polyVector_weilRep_polyVector_of_polynomialAction_eq_smul _
      (fun i j h ↦ pderiv_pderiv_eq_zero_of_mem_supported hP fun ⟨hi, hj⟩ ↦
        h (Eq.trans hi (Eq.symm hj))) h_subst]
  have h_ne : (1 : ℤˣ) ≠ -1 := by decide
  -- Collect the scalars: the character, `det (u₋₋)⁻¹` and `conj t⁻¹` are products over the places.
  simp only [det_negBlock_piPairHom_one_left, polyMatrixCoeff_one, hB_block, piPairCharacter_apply,
    Units.coe_prod, pairCharacter_apply, UnitsInt.univ, Finset.prod_pair h_ne, neg_neg, map_prod,
    map_mul, map_pow, map_inv₀, Complex.conj_conj, Pi.one_apply, smul_eq_mul,
    ← Finset.prod_inv_distrib]
  rw [← Finset.prod_mul_distrib, ← mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
  refine congrArg _ (Finset.prod_congr rfl fun w _ ↦ ?_)
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, GeneralLinearGroup.val_det_apply,
    OneMemClass.coe_one, Units.val_one, det_one, _root_.one_zpow, one_mul, Pi.neg_apply, g]
  ring

/-- `TauCeti.polyMatrixCoeff_mk_one_eq` through the minor quotients `holMinorsPi`: the coefficient
at `(x, 1)` is the value at `1` times `holMinorsPi s v x` times the conjugate of
`holMinorsPi s k x`, for `v = (-ν; r₊) + r₋ - γ'` and `k = (0; c + r₋)`. Here `r₊`, `r₋` count the
signs `1`, `-1` of `s'` and `(a; b)` has entries `a` where `s = 1` and `b` elsewhere. -/
theorem polyMatrixCoeff_mk_one_eq_holMinorsPi_mul_conj
    {P : MvPolynomial (InfinitePlace E × n' × n) ℂ}
    (hP : P ∈ supported ℂ {i | blockSign (InfinitePlace E) (pairSigns s' s) i = 1})
    {ν c : InfinitePlace E → ℕ}
    (hscale : ∀ B : InfinitePlace E → Matrix n n ℂ, (∀ w k k', s k ≠ s k' → B w k k' = 0) →
      familyMvPolynomialSubst 1 B P =
        (∏ w, ((B w).toSquareBlock s 1).det ^ ν w * ((B w).toSquareBlock s (-1)).det ^ c w) • P)
    (x : infiniteAdelicUnitaryGroup E s) :
    polyMatrixCoeff Φ s s' γ γ' P (x, 1) = polyMatrixCoeff Φ s s' γ γ' P 1 *
      DiscreteSeries.holMinorsPi s (fun w i ↦ if s i = 1
          then -(ν w : ℤ) + (Fintype.card {r // s' r = -1} - γ' w)
          else Fintype.card {r // s' r = 1} + (Fintype.card {r // s' r = -1} - γ' w))
        (fockUnitaryEquiv Φ s x) *
      conj (DiscreteSeries.holMinorsPi s
        (fun w i ↦ if s i = 1 then 0 else (c w + Fintype.card {r // s' r = -1} : ℕ))
        (fockUnitaryEquiv Φ s x)) := by
  rw [polyMatrixCoeff_mk_one_eq hP hscale x, mul_assoc]
  refine congrArg _ ?_
  simp only [DiscreteSeries.holMinorsPi_def, fockUnitaryEquiv_apply, map_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [DiscreteSeries.holMinors_ite_sign, DiscreteSeries.holMinors_ite_sign]
  set g := fockUnitaryAt Φ w s x
  set D := ((g : GL n ℂ) : Matrix n n ℂ).det
  set Pp := (((g : GL n ℂ) : Matrix n n ℂ).toSquareBlock s 1).det
  set Pm := (((g : GL n ℂ) : Matrix n n ℂ).toSquareBlock s (-1)).det
  have hD : D ≠ 0 := GeneralLinearGroup.det_ne_zero _
  have hD' : conj D ≠ 0 := (map_ne_zero _).2 hD
  have hPp : Pp ≠ 0 := det_toSquareBlock_ne_zero g 1
  have hPp' : conj Pp ≠ 0 := (map_ne_zero _).2 hPp
  have hPm : Pm = conj Pp / conj D := by
    rw [eq_div_iff hD', show Pp = D * conj Pm from det_toSquareBlock_one_eq g, map_mul,
      Complex.conj_conj]
    ring
  have hPm' : conj Pm = Pp / D := by
    rw [hPm, map_div₀, Complex.conj_conj, Complex.conj_conj]
  have hDD : conj D = D⁻¹ := eq_inv_of_mul_eq_one_left (conj_det_mul_det g)
  rw [hPm', hPm, map_div₀, map_zpow₀, map_zpow₀, hDD]
  simp only [sub_zero, zpow_sub₀ hD, zpow_sub₀ hPp, zpow_add₀ hD, zpow_add₀ hPp, zpow_add₀ hPp',
    zpow_add₀ (inv_ne_zero hD), _root_.zpow_neg, zpow_natCast,
    Nat.cast_add, inv_pow, div_pow]
  field_simp

/-- **Translates of powers of a minor by a definite group.** Let `c` pick columns of sign `1` and
let `Y w` be invertible matrices. For `y` in the definite group `G_∞(1)`, the action of `(1, y)`
sends the vector of `∏ w, M_w ^ d w`, where `M_w` is the minor of the variables at `w` in the rows
`i` and the columns `c`, into the span of the vectors of the products over `w` and `k < d w` of
`det (Y w|_{I w k} * X_w|_c)`, the determinants of the rows `I w k` of `Y w` times the columns `c`
of the matrix of variables at `w`. -/
theorem realPairWeil_one_mk_polyVector_prod_variableMinor_pow_mem_span {l : Type*} [Fintype l]
    [DecidableEq l] (i : l → n') {c : l → n} (hc : ∀ b, s (c b) = 1)
    {Y : InfinitePlace E → Matrix n' n' ℂ} (hY : ∀ w, IsUnit (Y w)) (d : InfinitePlace E → ℕ)
    (y : infiniteAdelicUnitaryGroup E (1 : n' → ℤˣ)) :
    realPairWeil Φ s 1 γ γ' (1, y)
        (polyVector (blockSign (InfinitePlace E) (pairSigns (1 : n' → ℤˣ) s))
          (∏ w, variableMinor w i c ^ d w)) ∈
      Submodule.span ℂ (Set.range fun I : (w : InfinitePlace E) → Fin (d w) → l → n' ↦
        polyVector (blockSign (InfinitePlace E) (pairSigns (1 : n' → ℤˣ) s))
          (∏ w, ∏ k, (((Y w).submatrix (I w k) id).map C *
            of fun a b ↦ (X (w, a, c b) : MvPolynomial (InfinitePlace E × n' × n) ℂ)).det)) := by
  rw [realPairWeil_polyVector_of_signBlocks _ _ _ _ _ _ _ (fun w a b h ↦ by
    simp [one_apply_ne fun e : a = b ↦ h (e ▸ rfl)])
    (fun w a b h ↦ (h rfl).elim)]
  refine Submodule.smul_mem _ _ ?_
  generalize hσ : (MvPolynomial.linearSubst _ : MvPolynomial (InfinitePlace E × n' × n) ℂ →ₐ[ℂ]
    MvPolynomial (InfinitePlace E × n' × n) ℂ) = σ
  set g : InfinitePlace E → Matrix n' n' ℂ :=
    fun w ↦ ((fockUnitaryAt Φ w (1 : n' → ℤˣ) y : GL n' ℂ) : Matrix n' n' ℂ)
  -- On the variables of the columns of sign `1`, `σ` multiplies the matrix of variables by `g wᵀ`.
  have h_entry (w : InfinitePlace E) (a : n') (b : l) :
      σ (X (w, a, c b)) = ∑ a', C (g w a' a) * X (w, a', c b) := by
    simp only [← hσ, linearSubst_X, of_apply, hc b, Pi.one_apply, ↓reduceIte, Fintype.sum_prod_type,
      map_one, inv_one, OneMemClass.coe_one, Units.val_one]
    rw [Finset.sum_eq_single w (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.sum_eq_single (c b) (fun x _ hx ↦ by simp [Matrix.one_apply_ne' hx]) (by simp)]
    simp [g]
  have h_minor (w : InfinitePlace E) : σ (variableMinor w i c) =
      ∑ r : l → n', (∏ a, (((g w)ᵀ.submatrix i id) * (Y w)⁻¹) a (r a)) •
        (((Y w).submatrix r id).map (algebraMap ℂ _) *
          of fun a b ↦ (X (w, a, c b) : MvPolynomial (InfinitePlace E × n' × n) ℂ)).det := by
    rw [← det_map_mul_mul_eq_sum_smul,
      nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (hY w)), variableMinor_def,
      mvPolynomialMinor_eq_det_submatrix, ← AlgHom.comp_apply, AlgHom.map_det]
    refine congrArg det (Matrix.ext fun a b ↦ ?_)
    simp [h_entry, Matrix.mul_apply, mvPolynomialX_apply]
  simp only [MvPolynomial.algebraMap_eq] at h_minor
  simp only [← Fin.prod_const, map_prod σ, h_minor, prod_univ_sum, prod_smul, map_sum, map_smul]
  exact Submodule.sum_mem _ fun I _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)

end Coefficient

end TauCeti
