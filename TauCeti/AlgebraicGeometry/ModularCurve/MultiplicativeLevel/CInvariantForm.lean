/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ArithmeticForm.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ScalarExtension
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.CInvariantExpansion
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Arithmetic modular forms from polynomials in `c₄` and `c₆`

Let `K` be a commutative ring and `N ≥ 1`. A polynomial `p` in two variables over `K` defines the
rule `X ↦ p(c₄(X), c₆(X))` on `μ_N`-marked Weierstrass curves (`TauCeti.cInvariantForm`).

* If `p` is weighted homogeneous of weight `k`, for the weights `4` and `6` of `c₄` and `c₆`, the
  rule is a weak arithmetic modular form of weight `k`
  (`TauCeti.isWeakArithmeticForm_cInvariantForm`), and an arithmetic modular form if `K` is a field
  in which `N` is invertible (`TauCeti.isArithmeticForm_cInvariantForm`). It is then a cusp form if
  and only if `p(1, -1) = 0` (`TauCeti.isArithmeticCuspForm_cInvariantForm_iff`).
* Conversely, if the rule of `p` is a weak form of weight `k`, it is the rule of the component of
  weight `k` of `p` (`TauCeti.IsWeakArithmeticForm.cInvariantForm_weightedHomogeneousComponent`).
* Extension of scalars of the rule of `p` is applied to the coefficients of `p`
  (`TauCeti.extendScalarsRule_cInvariantForm`).
* `c₄³ - c₆²` has the rule `1728Δ` (`TauCeti.cInvariantForm_X_pow_three_sub_X_sq_mul`).

In level one these are all the arithmetic modular forms over a field in which `6` is invertible, and
over a ring in which `6` is invertible the weak forms are these divided by powers of `Δ`: see
`TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Level.One`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.1.
-/

public section

open CategoryTheory WeierstrassCurve TauCeti.WeierstrassCurve TauCeti.MuMarkedWeierstrassCurve
open scoped LaurentSeries PowerSeries MatrixGroups

universe u

namespace TauCeti

section CommRing

variable {K : Type u} [CommRing K] {N : ℕ} [NeZero N] {k : ℤ}

variable (K N) in
/-- **The rule of a polynomial in `c₄` and `c₆`**: its value at a marked curve `X` is
`p(c₄(X), c₆(X))`. The variables `0` and `1` stand for `c₄` and `c₆`. -/
noncomputable def cInvariantForm : MvPolynomial (Fin 2) K →ₐ[K]
    (∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A) :=
  MvPolynomial.aeval ![fun _ X ↦ X.curve.c₄, fun _ X ↦ X.curve.c₆]

/-- The value of the rule of `p` at a marked curve `X` is `p(c₄(X), c₆(X))`. -/
@[simp]
theorem cInvariantForm_apply (p : MvPolynomial (Fin 2) K) (A : CommAlgCat.{u} K)
    (X : MuMarkedWeierstrassCurve A N) :
    cInvariantForm K N p A X = MvPolynomial.aeval ![X.curve.c₄, X.curve.c₆] p := by
  have h := MvPolynomial.comp_aeval_apply (R := K)
    (f := ![fun _ X ↦ X.curve.c₄, fun _ X ↦ X.curve.c₆])
    ((Pi.evalAlgHom K (fun _ : MuMarkedWeierstrassCurve A N ↦ (A : Type u)) X).comp
      (Pi.evalAlgHom K (fun A : CommAlgCat.{u} K ↦ MuMarkedWeierstrassCurve A N → A) A)) p
  rw [AlgHom.comp_apply, Pi.evalAlgHom_apply, Pi.evalAlgHom_apply] at h
  rw [cInvariantForm, h]
  congr 2
  ext1 i
  fin_cases i <;> simp

@[simp]
theorem cInvariantForm_X_zero :
    cInvariantForm K N (.X 0) = fun _ X ↦ X.curve.c₄ := by
  simp [cInvariantForm]

@[simp]
theorem cInvariantForm_X_one :
    cInvariantForm K N (.X 1) = fun _ X ↦ X.curve.c₆ := by
  simp [cInvariantForm]

/-- The rule of `(c₄³ - c₆²) q` is `Δ` times that of `1728 q`. -/
theorem cInvariantForm_X_pow_three_sub_X_sq_mul (q : MvPolynomial (Fin 2) K) :
    cInvariantForm K N ((.X 0 ^ 3 - .X 1 ^ 2) * q) =
      (fun _ X ↦ X.curve.Δ) * cInvariantForm K N (.C 1728 * q) := by
  ext A X
  rw [Pi.mul_apply, Pi.mul_apply, cInvariantForm_apply, cInvariantForm_apply]
  simp only [map_mul, map_sub, map_pow, MvPolynomial.aeval_X, map_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -MvPolynomial.aeval ![X.curve.c₄, X.curve.c₆] q * X.curve.c_relation

/-- A weighted homogeneous polynomial in `c₄` and `c₆` is a weak arithmetic modular form of every
level `N`. -/
theorem isWeakArithmeticForm_cInvariantForm {p : MvPolynomial (Fin 2) K}
    (hp : p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) k) :
    IsWeakArithmeticForm k (cInvariantForm K N p) :=
  mem_weakArithmeticForms.mp <| hp.aeval_mem (𝒜 := weakArithmeticForms K N) fun i ↦ by
    fin_cases i
    · exact mem_weakArithmeticForms.mpr isWeakArithmeticForm_c₄
    · exact mem_weakArithmeticForms.mpr isWeakArithmeticForm_c₆

/-- Extension of scalars of the rule of a polynomial in `c₄` and `c₆` is applied to the coefficients
of the polynomial. -/
@[simp]
theorem extendScalarsRule_cInvariantForm (K' : Type u) [CommRing K'] [Algebra K K']
    (p : MvPolynomial (Fin 2) K) :
    weakArithmeticForms.extendScalarsRule K' (cInvariantForm K N p) =
      cInvariantForm K' N (p.map (algebraMap K K')) := by
  ext A X
  rw [weakArithmeticForms.extendScalarsRule_apply, cInvariantForm_apply, cInvariantForm_apply,
    MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  exact congrArg (MvPolynomial.eval₂ · _ p)
    (RingHom.ext (CommAlgCat.algebraMap_restrictScalarsObj (algebraMap K K') A))

/-- If the rule of a polynomial in `c₄` and `c₆` is a weak arithmetic modular form of weight `k`,
it is the rule of the component of weight `k` of the polynomial. -/
theorem IsWeakArithmeticForm.cInvariantForm_weightedHomogeneousComponent
    {p : MvPolynomial (Fin 2) K} (hp : IsWeakArithmeticForm k (cInvariantForm K N p)) :
    cInvariantForm K N (MvPolynomial.weightedHomogeneousComponent (![4, 6] : Fin 2 → ℤ) k p) =
      cInvariantForm K N p := by
  ext A X
  -- scale `X` by the variable `T` of `A[T;T⁻¹]` and compare the coefficients of `T ^ k`
  let C : VariableChange (LaurentPolynomial A) := ⟨(LaurentPolynomial.genericUnit A)⁻¹, 0, 0, 0⟩
  have h1 := (hp.hasWeight (.of K (LaurentPolynomial A))).apply_smul C (X.map LaurentPolynomial.C)
  rw [hp.apply_map_of_comp_algebraMap (LaurentPolynomial.C (R := A))
    (RingHom.ext fun a ↦ (LaurentPolynomial.algebraMap_apply a).symm) X, cInvariantForm_apply] at h1
  have hs : ![(C • X.map LaurentPolynomial.C).curve.c₄, (C • X.map LaurentPolynomial.C).curve.c₆] =
      fun i ↦ AddMonoidAlgebra.single ((![4, 6] : Fin 2 → ℤ) i) (![X.curve.c₄, X.curve.c₆] i) := by
    ext1 i
    fin_cases i <;> simp [variableChange_c₄, variableChange_c₆, C, LaurentPolynomial.T_pow,
      LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T_mul]
  have hu : (↑(C.u ^ (-k)) : LaurentPolynomial A) * .C (cInvariantForm K N p A X) =
      .single k (cInvariantForm K N p A X) := by
    simp [C, LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T_mul]
  have h2 := congrArg (fun q : LaurentPolynomial A ↦ q.coeff k) (h1.trans hu)
  rw [hs, MvPolynomial.coeff_aeval_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h2
  rw [cInvariantForm_apply]
  exact h2

end CommRing

section Field

variable {K : Type u} [Field K] {N : ℕ} [NeZero N] [NeZero (N : K)] {k : ℤ}
  {p : MvPolynomial (Fin 2) K}

/-- A weighted homogeneous polynomial in `c₄` and `c₆` is an arithmetic modular form of every level
`N` which is invertible in `K`. -/
theorem isArithmeticForm_cInvariantForm
    (hp : p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) k) :
    IsArithmeticForm k (cInvariantForm K N p) :=
  mem_arithmeticForms.mp <| hp.aeval_mem (𝒜 := arithmeticForms K N) fun i ↦ by
    fin_cases i
    · exact mem_arithmeticForms.mpr (by
        simpa using isIntegralModularForm_c₄.isArithmeticForm (K := K) (N := N))
    · exact mem_arithmeticForms.mpr (by
        simpa using isIntegralModularForm_c₆.isArithmeticForm (K := K) (N := N))

/-- The rule of a weighted homogeneous polynomial `p` in `c₄` and `c₆` is an arithmetic cusp form of
level `N`, for `N` invertible in `K`, exactly when `p(1, -1) = 0`. -/
theorem isArithmeticCuspForm_cInvariantForm_iff
    (hp : p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) k) :
    IsArithmeticCuspForm k (cInvariantForm K N p) ↔ MvPolynomial.aeval ![(1 : K), -1] p = 0 := by
  let L := AlgebraicClosure K
  have : NeZero (N : L) := .nat_of_injective (algebraMap K L).injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L N
  -- at every cusp the value is the Tate expansion of `p` in the parameter `X ^ N`
  have h (γ : SL(2, ℤ)) : cInvariantForm K N p (.of K L⸨X⸩) (cuspTateMarkedCurve hζ γ) =
      _root_.LaurentSeries.expand L N.toPNat'
        (cInvariantExpansion L (p.map (algebraMap K L)) : L⸨X⸩) := by
    rw [cInvariantForm_apply, cuspTateMarkedCurve_curve, map_c₄, map_c₆, coe_cInvariantExpansion,
      MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_map_algebraMap]
    congr 2
    ext1 i
    fin_cases i <;> simp
  have h0 : MvPolynomial.aeval ![(1 : L), -1] p =
      algebraMap K L (MvPolynomial.aeval ![(1 : K), -1] p) := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 2
    ext1 i
    fin_cases i <;> simp
  rw [(isWeakArithmeticForm_cInvariantForm hp).isArithmeticCuspForm_iff hζ]
  simp only [h, _root_.LaurentSeries.orderTop_expand, nsmul_pos_iff (PNat.ne_zero _),
    PowerSeries.zero_lt_orderTop_coe_iff, constantCoeff_cInvariantExpansion,
    MvPolynomial.aeval_map_algebraMap, h0, map_eq_zero, forall_const]

end Field

end TauCeti
