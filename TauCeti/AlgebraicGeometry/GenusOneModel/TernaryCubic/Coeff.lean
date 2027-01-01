/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.Data.Finsupp.Weight
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Transvection.Invariant
import TauCeti.RingTheory.MvPolynomial.LinearSubst.BaseChange

/-!
# The ten coefficients of a ternary cubic

A ternary cubic form over a commutative semiring is determined by ten coefficients. Following
Fisher, they are listed in the order `(a, b, c, a₂, a₃, b₁, b₃, c₁, c₂, m)`, so that with
`x = X 0`, `y = X 1` and `z = X 2` the cubic is

`a x³ + b y³ + c z³ + a₂ x²y + a₃ x²z + b₁ xy² + b₃ y²z + c₁ xz² + c₂ yz² + m xyz`.

The coordinates are the linear equivalence `TauCeti.GenusOneModel.TernaryCubic.coeffEquiv` between
the ternary cubic forms and `Fin 10 → R`. They reduce identities between covariants and invariants
of ternary cubics to identities between polynomials in ten variables.

## Main definitions

* `TauCeti.GenusOneModel.TernaryCubic.coeffEquiv`: the coefficients of a ternary cubic, a linear
  equivalence with `Fin 10 → R`.

## Main results

* `TauCeti.GenusOneModel.TernaryCubic.coeffEquiv_apply`: the coordinates as polynomial coefficients.
* `TauCeti.GenusOneModel.TernaryCubic.coe_coeffEquiv_symm`: the cubic with given coefficients,
  written out.
* `TauCeti.GenusOneModel.TernaryCubic.coeffEquiv_mapHomogeneousSubmodule`,
  `TauCeti.GenusOneModel.TernaryCubic.mapHomogeneousSubmodule_coeffEquiv_symm`: the coordinates
  commute with base change.
* `TauCeti.GenusOneModel.TernaryCubic.coe_linearSubstRep_transvection`: the cubic with given
  coefficients after an elementary substitution.
* `TauCeti.GenusOneModel.TernaryCubic.coeffEquiv_linearSubstRep_zero`: the coefficient of `x³` after
  the substitution by `M` is the value at the first column of `M`.
* `TauCeti.GenusOneModel.TernaryCubic.eq_zero_of_coeffEquiv_linearSubstRep_zero`: over a domain
  with at least three elements, a cubic is zero if these coefficients vanish for all `M` with
  `det M ≠ 0`.
* `TauCeti.GenusOneModel.TernaryCubic.exists_mapHomogeneousSubmodule_eq`: a linear change of
  variables in a ternary cubic is specialised from one over a domain of characteristic zero.

## References

* T. Fisher, *The invariants of a genus one curve*, Proc. Lond. Math. Soc. (3) 97 (2008),
  753–782, §7.2.
-/

public section

open MvPolynomial Matrix MulOpposite

namespace TauCeti.GenusOneModel.TernaryCubic

/-- The exponents of the cubic monomials in three variables, in Fisher's order
`x³, y³, z³, x²y, x²z, xy², y²z, xz², yz², xyz`. -/
private noncomputable def exponent (i : Fin 10) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (![![3, 0, 0], ![0, 3, 0], ![0, 0, 3], ![2, 1, 0], ![2, 0, 1], ![1, 2, 0], ![0, 2, 1],
      ![1, 0, 2], ![0, 1, 2], ![1, 1, 1]] i)

private theorem degree_exponent (i : Fin 10) : (exponent i).degree = 3 := by
  fin_cases i <;> simp [Finsupp.degree_eq_sum, Fin.sum_univ_three, exponent]

private theorem bijective_exponent :
    Function.Bijective fun i ↦ (⟨exponent i, degree_exponent i⟩ :
      {s : Fin 3 →₀ ℕ // s.degree = 3}) := by
  have hcard : Nat.card {s : Fin 3 →₀ ℕ // s.degree = 3} = 10 :=
    (Nat.card_coe_set_eq _).trans <| (Finsupp.ncard_setOf_degree_eq 3).trans <| by
      rw [Fintype.card_fin, Nat.multichoose_eq]; rfl
  have : Finite {s : Fin 3 →₀ ℕ // s.degree = 3} := Nat.finite_of_card_ne_zero (by lia)
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨fun i j h ↦ ?_, by rw [hcard, Nat.card_fin]⟩
  exact (Finsupp.equivFunOnFinite.symm.injective.comp (by decide)) (congrArg Subtype.val h)

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

variable (R) in
/-- The **coefficients of a ternary cubic** in Fisher's order
`(a, b, c, a₂, a₃, b₁, b₃, c₁, c₂, m)`, the coefficients of `x³, y³, z³, x²y, x²z, xy², y²z, xz²,
yz², xyz`: the coordinates in the monomial basis, listed in this order. The cubic with given
coefficients is written out in `TernaryCubic.coe_coeffEquiv_symm`. -/
noncomputable def coeffEquiv : homogeneousSubmodule (Fin 3) R 3 ≃ₗ[R] (Fin 10 → R) :=
  ((homogeneousMonomialBasis 3).reindex (Equiv.ofBijective _ bijective_exponent).symm).equivFun

/-- The coordinates of a ternary cubic are its coefficients at
`x³, y³, z³, x²y, x²z, xy², y²z, xz², yz², xyz`, in this order. -/
theorem coeffEquiv_apply (U : homogeneousSubmodule (Fin 3) R 3) :
    coeffEquiv R U =
      let p : MvPolynomial (Fin 3) R := U
      let x := Finsupp.single (0 : Fin 3) 1
      let y := Finsupp.single (1 : Fin 3) 1
      let z := Finsupp.single (2 : Fin 3) 1
      ![p.coeff (3 • x), p.coeff (3 • y), p.coeff (3 • z), p.coeff (2 • x + y),
        p.coeff (2 • x + z), p.coeff (x + 2 • y), p.coeff (2 • y + z), p.coeff (x + 2 • z),
        p.coeff (y + 2 • z), p.coeff (x + y + z)] := by
  have h (i : Fin 10) : coeffEquiv R U i = (U : MvPolynomial (Fin 3) R).coeff (exponent i) := by
    simp [coeffEquiv]
  ext i
  rw [h]
  fin_cases i <;>
    exact congrArg (fun s ↦ (U : MvPolynomial (Fin 3) R).coeff s) <| Finsupp.ext fun j ↦ by
      fin_cases j <;> simp [exponent]

/-- The ternary cubic with given coefficients, written out. -/
theorem coe_coeffEquiv_symm (v : Fin 10 → R) :
    ((coeffEquiv R).symm v : MvPolynomial (Fin 3) R) =
      C (v 0) * X 0 ^ 3 + C (v 1) * X 1 ^ 3 + C (v 2) * X 2 ^ 3 + C (v 3) * X 0 ^ 2 * X 1 +
        C (v 4) * X 0 ^ 2 * X 2 + C (v 5) * X 0 * X 1 ^ 2 + C (v 6) * X 1 ^ 2 * X 2 +
        C (v 7) * X 0 * X 2 ^ 2 + C (v 8) * X 1 * X 2 ^ 2 + C (v 9) * X 0 * X 1 * X 2 := by
  simp [coeffEquiv, Fin.sum_univ_succ, smul_eq_C_mul, monomial_eq,
    Finsupp.prod_fintype, Fin.prod_univ_three, exponent]
  ring

/-- The coefficients of a ternary cubic commute with base change along a ring homomorphism. -/
@[simp]
theorem coeffEquiv_mapHomogeneousSubmodule (φ : R →+* S) (U : homogeneousSubmodule (Fin 3) R 3) :
    coeffEquiv S (mapHomogeneousSubmodule φ 3 U) = φ ∘ coeffEquiv R U := by
  ext
  simp [coeffEquiv, coeff_map]

/-- Base change of the ternary cubic with given coefficients. -/
@[simp]
theorem mapHomogeneousSubmodule_coeffEquiv_symm (φ : R →+* S) (v : Fin 10 → R) :
    mapHomogeneousSubmodule φ 3 ((coeffEquiv R).symm v) = (coeffEquiv S).symm (φ ∘ v) := by
  simp [LinearEquiv.eq_symm_apply]

/-- The coefficient of `x³` after the substitution by `M` is the value at the first column of
`M`. -/
theorem coeffEquiv_linearSubstRep_zero (M : Matrix (Fin 3) (Fin 3) R)
    (U : homogeneousSubmodule (Fin 3) R 3) :
    coeffEquiv R (linearSubstRep (Fin 3) R 3 (op M) U) 0 =
      eval (M.col 0) (U : MvPolynomial (Fin 3) R) := by
  have hU := (mem_homogeneousSubmodule 3 _).mp (linearSubstRep (Fin 3) R 3 (op M) U).property
  simp only [coeffEquiv_apply, cons_val_zero, Finsupp.smul_single_one]
  rw [hU.coeff_single_eq_eval, coe_linearSubstRep_apply, unop_op, eval_linearSubst,
    mulVec_single_one]

/-- The cubic with coefficients `v` after the substitution `X i ← X i + t X j`. -/
theorem coe_linearSubstRep_transvection {R : Type*} [CommRing R] (i j : Fin 3) (t : R)
    (v : Fin 10 → R) :
    (linearSubstRep (Fin 3) R 3 (op (transvection i j t)) ((coeffEquiv R).symm v) :
      MvPolynomial (Fin 3) R) =
      let X' : Fin 3 → MvPolynomial (Fin 3) R := fun k ↦ X k + if k = i then C t * X j else 0
      C (v 0) * X' 0 ^ 3 + C (v 1) * X' 1 ^ 3 + C (v 2) * X' 2 ^ 3 + C (v 3) * X' 0 ^ 2 * X' 1 +
        C (v 4) * X' 0 ^ 2 * X' 2 + C (v 5) * X' 0 * X' 1 ^ 2 + C (v 6) * X' 1 ^ 2 * X' 2 +
        C (v 7) * X' 0 * X' 2 ^ 2 + C (v 8) * X' 1 * X' 2 ^ 2 +
        C (v 9) * X' 0 * X' 1 * X' 2 := by
  have hC : (transvection i j t).map C = transvection i j (C t : MvPolynomial (Fin 3) R) := by
    rw [transvection, Matrix.map_add _ (map_add C), Matrix.map_one _ C_0 C_1, Matrix.map_single,
      transvection]
  have h (k : Fin 3) : ∑ l, C (transvection i j t k l) * (X l : MvPolynomial (Fin 3) R) =
      X k + if k = i then C t * X j else 0 := by
    have hk := congrFun (transvection_mulVec i j (C t) (X : Fin 3 → MvPolynomial (Fin 3) R)) k
    rw [← hC] at hk
    simpa only [mulVec_apply_eq_sum, map_apply, Pi.add_apply, Pi.single_apply] using hk
  simp [coe_coeffEquiv_symm, linearSubst_X, h]

/-- A cubic over a domain with at least three elements is zero if the coefficient of `x³` vanishes
after every substitution with nonzero determinant. -/
theorem eq_zero_of_coeffEquiv_linearSubstRep_zero {R : Type*} [CommRing R] [IsDomain R]
    (hcard : 3 ≤ Cardinal.mk R) {W : homogeneousSubmodule (Fin 3) R 3}
    (h : ∀ M : Matrix (Fin 3) (Fin 3) R, M.det ≠ 0 →
      coeffEquiv R (linearSubstRep (Fin 3) R 3 (op M) W) 0 = 0) : W = 0 := by
  have hW := (mem_homogeneousSubmodule 3 _).mp W.property
  refine Subtype.ext <| hW.eq_zero_of_forall_eval_eq_zero_of_le_card (fun p ↦ ?_) (mod_cast hcard)
  obtain rfl | hp := eq_or_ne p 0
  · rw [eval_zero, constantCoeff_eq]
    exact hW.coeff_eq_zero (by simp)
  · -- Some coordinate `p i` is nonzero: replace column `i` of the identity by `p`, and swap it
    -- with column `0`.
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
    let M := ((1 : Matrix (Fin 3) (Fin 3) R).updateCol i p).submatrix id (Equiv.swap 0 i)
    have hM : M.det ≠ 0 := by
      rw [det_permute', det_one_updateCol]
      exact mul_ne_zero ((Equiv.Perm.sign _).isUnit.map (Int.castRingHom R)).ne_zero hi
    have hcol : M.col 0 = p := by
      ext j
      simp [M]
    rw [← hcol, ← coeffEquiv_linearSubstRep_zero]
    exact h M hM

/-- **Reduction to characteristic zero.** Every pair of a matrix and a ternary cubic over a
commutative ring is the base change of a pair over a domain of characteristic zero, in which the
matrix has nonzero determinant; and this base change commutes with the substitution. -/
theorem exists_mapHomogeneousSubmodule_eq {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 3) R) (U : homogeneousSubmodule (Fin 3) R 3) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : CharZero A) (φ : A →+* R)
      (M₀ : Matrix (Fin 3) (Fin 3) A) (U₀ : homogeneousSubmodule (Fin 3) A 3),
      M₀.det ≠ 0 ∧ M₀.map φ = M ∧ φ M₀.det = M.det ∧ mapHomogeneousSubmodule φ 3 U₀ = U ∧
        ∀ V, mapHomogeneousSubmodule φ 3 (linearSubstRep (Fin 3) A 3 (op M₀) V) =
          linearSubstRep (Fin 3) R 3 (op M) (mapHomogeneousSubmodule φ 3 V) := by
  let A := MvPolynomial (Fin 10) ℤ
  let φ : MvPolynomial (Fin 3 × Fin 3) A →+* R :=
    eval₂Hom (aeval (coeffEquiv R U) : A →ₐ[ℤ] R).toRingHom fun p ↦ M p.1 p.2
  let U₀ := (coeffEquiv (MvPolynomial (Fin 3 × Fin 3) A)).symm fun i ↦ C (X i)
  have hM : (Matrix.mvPolynomialX (Fin 3) (Fin 3) A).map φ = M :=
    Matrix.mvPolynomialX_map_eval₂ _ M
  have hU : mapHomogeneousSubmodule φ 3 U₀ = U := by
    refine (coeffEquiv R).injective (funext fun i ↦ ?_)
    simp only [coeffEquiv_mapHomogeneousSubmodule, U₀, LinearEquiv.apply_symm_apply,
      Function.comp_apply, φ, eval₂Hom_C]
    exact aeval_X (coeffEquiv R U) i
  refine ⟨_, inferInstance, inferInstance, inferInstance, φ, Matrix.mvPolynomialX (Fin 3) (Fin 3) A,
    U₀, Matrix.det_mvPolynomialX_ne_zero (Fin 3) A, hM, ?_, hU,
    fun V ↦ ?_⟩
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, hM]
  · rw [mapHomogeneousSubmodule_linearSubstRep, hM]

end TauCeti.GenusOneModel.TernaryCubic
