/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.CInvariantExpansion
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.CanonicalTateExpansion
public import TauCeti.Data.Nat.Cast.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.JacobianCurve
import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.MvPolynomial.RestrictSupport
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Arithmetic modular forms of level one

Let `K` be a field in which `6` is invertible, of any characteristic. At level `N = 1` a marking
`μ₁ ↪ E[1]` is no datum, so an arithmetic modular form of level one (`TauCeti.IsArithmeticForm`) is
a rule on elliptic curves. This file determines these forms, and proves the `q`-expansion principle
for them.

* **Modular forms** (`TauCeti.isArithmeticForm_iff_exists_eq_cInvariantForm`,
  `TauCeti.arithmeticFormsOneEquiv`): the arithmetic modular forms of level one and weight `k` are
  the polynomials in `c₄` and `c₆` which are weighted homogeneous of weight `k`, for the weights `4`
  and `6`. So the products `c₄ᵃ c₆ᵇ` with `4a + 6b = k` are a basis
  (`TauCeti.arithmeticFormsOneBasis`), the space is finite dimensional, and it is zero exactly if
  `k` is odd, negative or `2` (`TauCeti.arithmeticForms_one_eq_bot_iff`).
* **Cusp forms** (`TauCeti.isArithmeticCuspForm_iff_exists_eq_Δ_mul`,
  `TauCeti.arithmeticCuspFormsOneEquiv`): the arithmetic cusp forms of level one and weight `k` are
  `Δ` times the arithmetic modular forms of weight `k - 12`.

The results on weak forms hold over every commutative ring `K` in which `6` is invertible.

* **Weak forms** (`TauCeti.isWeakArithmeticForm_iff_exists_Δ_pow_mul_eq`): they are the weighted
  homogeneous polynomials in `c₄` and `c₆` divided by powers of `Δ`.
* **The `q`-expansion principle** (`TauCeti.MuMarkedWeierstrassCurve.eval_ofCurve_tateCurveLaurent_injective`,
  `TauCeti.weakArithmeticForms.mem_range_extendScalars_iff_coeff_tateCurveLaurent`): a weak form over `K` is determined by its
  value at the Tate curve over `K⸨q⸩`, and a weak form over any `K`-algebra `K'` comes from `K` if
  and only if the coefficients of its value at the Tate curve over `K'⸨q⸩` do. Here `K → K'` is not
  assumed to be flat or injective, so reduction `ℤ[1/6] → 𝔽_p` for a prime `p ≥ 5` is
  allowed. Over a field this value is the
  canonical Tate expansion (`TauCeti.canonicalTateExpansion_levelOne_apply`), which is therefore
  injective (`TauCeti.canonicalTateExpansion_levelOne_injective`).

## Proof

If `6` is invertible, the change of variables `(6, 3b₂, 3a₁, 108a₃)` carries the curve
`Y² = X³ - 27c₄X - 54c₆` to the given one. So a weak form is determined by its value at this curve
over `K[c₄, c₆][1 / (c₄³ - c₆²)]`, and is a polynomial in `c₄` and `c₆` divided by a power of `Δ`.
Scaling by the variable of a Laurent polynomial ring shows that the polynomial can be taken to be
homogeneous. If the expansion of the form at the Tate curve has no pole, that of the polynomial is
divisible by `Δ(q)`, and then the polynomial is divisible by `c₄³ - c₆² = 1728Δ`
(`TauCeti.constantCoeff_cInvariantExpansion_eq_zero_iff`).

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §§1.1, 1.2 and 1.6.
* P. Deligne, *Courbes elliptiques : formulaire d'après J. Tate*, in *Modular functions of one
  variable IV*, Lecture Notes in Math. 476, Springer, 1975.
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

/-- The value of a polynomial in `c₄` and `c₆` at the Tate curve is its Tate expansion. -/
theorem cInvariantForm_ofCurve_tateCurveLaurent (p : MvPolynomial (Fin 2) K) (A : Type u)
    [CommRing A] [Algebra K A] :
    cInvariantForm K 1 p (.of K A⸨X⸩) (ofCurve (tateCurveLaurent A)) =
      (cInvariantExpansion A (p.map (algebraMap K A)) : A⸨X⸩) := by
  rw [cInvariantForm_apply, coe_cInvariantExpansion, MvPolynomial.aeval_map_algebraMap,
    ofCurve_curve]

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
  let T : (LaurentPolynomial A)ˣ := Units.map (AddMonoidAlgebra.of A ℤ) (toUnits (.ofAdd 1))
  have hT (m : ℤ) : (↑(T ^ m) : LaurentPolynomial A) = .single m 1 := by
    simp only [T, ← map_zpow, ← ofAdd_zsmul, Units.coe_map, val_toUnits_apply,
      AddMonoidAlgebra.of_apply, toAdd_ofAdd, smul_eq_mul, mul_one]
  let C : VariableChange (LaurentPolynomial A) := ⟨T⁻¹, 0, 0, 0⟩
  have h1 := (hp.hasWeight (.of K (LaurentPolynomial A))).apply_smul C (X.map LaurentPolynomial.C)
  rw [hp.apply_map_of_comp_algebraMap (LaurentPolynomial.C (R := A))
    (RingHom.ext fun a ↦ (LaurentPolynomial.algebraMap_apply a).symm) X, cInvariantForm_apply] at h1
  have hs : ![(C • X.map LaurentPolynomial.C).curve.c₄, (C • X.map LaurentPolynomial.C).curve.c₆] =
      fun i ↦ AddMonoidAlgebra.single ((![4, 6] : Fin 2 → ℤ) i) (![X.curve.c₄, X.curve.c₆] i) := by
    have h4 : (T : LaurentPolynomial A) ^ 4 = .T 4 := by simpa using hT 4
    have h6 : (T : LaurentPolynomial A) ^ 6 = .T 6 := by simpa using hT 6
    ext1 i
    fin_cases i
    · simp [variableChange_c₄, C, h4]
    · simp [variableChange_c₆, C, h6]
  have h2 := congrArg (fun q : LaurentPolynomial A ↦ q.coeff k) h1
  simp only [hs, C, inv_zpow', neg_neg, hT, ← LaurentPolynomial.single_eq_C] at h2
  rw [MvPolynomial.coeff_aeval_single, AddMonoidAlgebra.single_mul_single, add_zero, one_mul,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
  rw [cInvariantForm_apply]
  exact h2

/-- If `6` is invertible, a weak arithmetic modular form of level one is a polynomial in `c₄` and
`c₆`, not necessarily homogeneous, divided by a power of `Δ`. -/
private theorem IsWeakArithmeticForm.exists_Δ_pow_mul_apply_eq_aeval (h6 : IsUnit (6 : K))
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A}
    (hf : IsWeakArithmeticForm k f) :
    ∃ (n : ℕ) (p : MvPolynomial (Fin 2) K), ∀ (A : Type u) [CommRing A] [Algebra K A]
      (X : MuMarkedWeierstrassCurve A 1), X.curve.Δ ^ n * f (.of K A) X =
        MvPolynomial.aeval ![X.curve.c₄, X.curve.c₆] p := by
  obtain ⟨v, hv⟩ := h6
  have h2 : IsUnit (2 : K) := isUnit_of_dvd_unit ⟨3, by norm_num⟩ (hv ▸ v.isUnit)
  have h3 : IsUnit (3 : K) := isUnit_of_dvd_unit ⟨2, by norm_num⟩ (hv ▸ v.isUnit)
  obtain ⟨w, hw⟩ : IsUnit (1728 : K) :=
    isUnit_of_dvd_unit ⟨27, by norm_num⟩ ((hv ▸ v.isUnit).pow 6)
  -- the curve with invariants `6⁴c₄` and `6⁶c₆` over `K[c₄, c₆][1 / (c₄³ - c₆²)]`
  let D : MvPolynomial (Fin 2) K := .X 0 ^ 3 - .X 1 ^ 2
  let B := Localization.Away D
  let x := algebraMap (MvPolynomial (Fin 2) K) B
  have hE : (jacobianCurve (x (.X 0)) (x (.X 1))).IsElliptic := by
    rw [isElliptic_jacobianCurve_iff_isUnit _ _ (map_ofNat (algebraMap K B) 2 ▸ h2.map _)
      (map_ofNat (algebraMap K B) 3 ▸ h3.map _), ← map_pow, ← map_pow, ← map_sub]
    exact IsLocalization.Away.algebraMap_isUnit D
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj D
    (f (.of K B) (ofCurve (jacobianCurve (x (.X 0)) (x (.X 1)))))
  refine ⟨n, .C (↑(v ^ (-k)) * ↑(w⁻¹ ^ n)) * p, fun A _ _ X ↦ ?_⟩
  -- it maps to the curve with invariants `6⁴c₄(X)` and `6⁶c₆(X)`, which is isomorphic to `X`
  have hD : MvPolynomial.aeval (R := K) ![X.curve.c₄, X.curve.c₆] D = 1728 * X.curve.Δ := by
    simp [D, X.curve.c_relation]
  let φ : B →ₐ[K] A := IsLocalization.liftAlgHom (M := .powers D)
    (f := MvPolynomial.aeval ![X.curve.c₄, X.curve.c₆]) <| by
      rintro ⟨_, m, rfl⟩
      rw [map_pow, hD, ← map_ofNat (algebraMap K A), ← hw]
      exact ((w.isUnit.map _).mul X.curve.isUnit_Δ).pow m
  have hφ (q : MvPolynomial (Fin 2) K) :
      φ (x q) = MvPolynomial.aeval ![X.curve.c₄, X.curve.c₆] q :=
    (IsLocalization.liftAlgHom_apply _ _).trans (IsLocalization.lift_eq _ q)
  have hX : (⟨v.map (algebraMap K A), 3 * X.curve.b₂, 3 * X.curve.a₁, 108 * X.curve.a₃⟩ :
      VariableChange A) • (ofCurve (jacobianCurve (x (.X 0)) (x (.X 1)))).map (φ : B →+* A) =
        X := by
    refine eq_of_curve_eq ?_
    rw [smul_curve, map_curve, ofCurve_curve, map_jacobianCurve]
    simpa [hφ] using smul_jacobianCurve_c₄_c₆ (v := v.map (algebraMap K A))
      (by simp [hv, map_ofNat]) X.curve
  have hfX := (hf.hasWeight (.of K A)).apply_smul
    ⟨v.map (algebraMap K A), 3 * X.curve.b₂, 3 * X.curve.a₁, 108 * X.curve.a₃⟩
    ((ofCurve (jacobianCurve (x (.X 0)) (x (.X 1)))).map (φ : B →+* A))
  have hp' := congrArg φ hp
  rw [map_mul, map_pow, hφ, hφ, hD] at hp'
  rw [hX, hf.apply_map (A := .of K B) (B := .of K A) φ] at hfX
  rw [hfX, map_mul, ← hp', mul_pow, MvPolynomial.aeval_C, map_mul]
  have hw' : algebraMap K A ↑(w⁻¹ ^ n) * 1728 ^ n = 1 := by
    have h : (↑(w⁻¹ ^ n) : K) * 1728 ^ n = 1 := by
      rw [← hw, Units.val_pow_eq_pow_val, ← mul_pow, Units.inv_mul, one_pow]
    simpa [map_ofNat] using congrArg (algebraMap K A) h
  have hv' : (↑(v.map (algebraMap K A : K →* A) ^ (-k)) : A) = algebraMap K A ↑(v ^ (-k)) := by
    rw [← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
  rw [hv']
  linear_combination (-X.curve.Δ ^ n * algebraMap K A ↑(v ^ (-k)) *
    φ (f (.of K B) (ofCurve (jacobianCurve (x (.X 0)) (x (.X 1)))))) * hw'

/-- If `6` is invertible, a weak arithmetic modular form of level one is a weighted homogeneous
polynomial in `c₄` and `c₆` divided by a power of `Δ`. -/
private theorem IsWeakArithmeticForm.exists_Δ_pow_mul_eq (h6 : IsUnit (6 : K))
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A}
    (hf : IsWeakArithmeticForm k f) :
    ∃ (n : ℕ) (p : MvPolynomial (Fin 2) K),
      p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) (k + 12 * n) ∧
        (fun _ X ↦ X.curve.Δ) ^ n * f = cInvariantForm K 1 p := by
  obtain ⟨n, p, hp⟩ := hf.exists_Δ_pow_mul_apply_eq_aeval h6
  have h : (fun _ X ↦ X.curve.Δ) ^ n * f = cInvariantForm K 1 p := by
    ext A X
    rw [Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, cInvariantForm_apply]
    -- the object `A` of `CommAlgCat K` is `.of K A` by definition
    exact hp A X
  have hg : IsWeakArithmeticForm (k + 12 * n) (cInvariantForm K 1 p) := by
    rw [← h]
    have hΔ := SetLike.pow_mem_graded n
      (mem_weakArithmeticForms.mpr (isWeakArithmeticForm_Δ (K := K) (N := 1)))
    simpa [add_comm, mul_comm] using (mem_weakArithmeticForms.mp hΔ).mul hf
  exact ⟨n, MvPolynomial.weightedHomogeneousComponent _ (k + 12 * n) p,
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _,
    h.trans hg.cInvariantForm_weightedHomogeneousComponent.symm⟩

/-- **Weak arithmetic modular forms of level one, over a ring in which `6` is invertible.** They are
the rules which become a weighted homogeneous polynomial in `c₄` and `c₆` after multiplication by
a power of `Δ`. -/
theorem isWeakArithmeticForm_iff_exists_Δ_pow_mul_eq (h6 : IsUnit (6 : K))
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A} :
    IsWeakArithmeticForm k f ↔ ∃ (n : ℕ) (p : MvPolynomial (Fin 2) K),
      p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) (k + 12 * n) ∧
        (fun _ X ↦ X.curve.Δ) ^ n * f = cInvariantForm K 1 p := by
  refine ⟨fun hf ↦ hf.exists_Δ_pow_mul_eq h6, fun ⟨n, p, hp, h⟩ ↦ ?_⟩
  have hp' := isWeakArithmeticForm_cInvariantForm (N := 1) hp
  have h' (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A 1) :
      X.curve.Δ ^ n * f A X = cInvariantForm K 1 p A X := congrFun₂ h A X
  refine ⟨fun A ↦ hasWeight_iff.mpr fun C X ↦ ?_, fun {A B} φ X ↦ ?_⟩
  · refine ((C • X).curve.isUnit_Δ.pow n).mul_left_cancel ?_
    have hu : (↑C.u⁻¹ ^ 12 : A) ^ n * ↑(C.u ^ (-k)) = ↑(C.u ^ (-(k + 12 * n))) := by
      have h1 : (C.u⁻¹ ^ 12) ^ n * C.u ^ (-k) = C.u ^ (-(k + 12 * n)) := by group
      simpa using congrArg Units.val h1
    rw [h', (hp'.hasWeight A).apply_smul, ← h', smul_curve, variableChange_Δ, ← hu]
    ring
  · refine ((X.map (φ : A →+* B)).curve.isUnit_Δ.pow n).mul_left_cancel ?_
    rw [h', hp'.apply_map, ← h', map_curve, map_Δ, map_mul, map_pow, RingHom.coe_coe]

/-! ### The expansion principle -/

/-- The value at the Tate curve of a weak form of level one, times `Δ(q) ^ n`. -/
private theorem coe_map_Δ_pow_mul_eq {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A}
    {n : ℕ} {p : MvPolynomial (Fin 2) K}
    (h : (fun _ X ↦ X.curve.Δ) ^ n * f = cInvariantForm K 1 p) :
    ((PowerSeries.map (Int.castRingHom K) (tateCurve.Δ ^ n) : K⟦X⟧) : K⸨X⸩) *
      f (.of K K⸨X⸩) (ofCurve (tateCurveLaurent K)) = (cInvariantExpansion K p : K⸨X⸩) := by
  have h1 := congrFun₂ h (.of K K⸨X⸩) (ofCurve (tateCurveLaurent K))
  rw [cInvariantForm_ofCurve_tateCurveLaurent, Algebra.algebraMap_self, MvPolynomial.map_id] at h1
  rw [← h1, Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, ofCurve_curve,
    tateCurveLaurent_Δ, map_pow, map_pow]

/-- **The `q`-expansion principle in level one.** If `6` is invertible in `K`, a weak arithmetic
modular form over `K` of level one is determined by its value at the Tate curve over `K⸨q⸩`. -/
theorem MuMarkedWeierstrassCurve.eval_ofCurve_tateCurveLaurent_injective (h6 : IsUnit (6 : K)) :
    Function.Injective ((ofCurve (tateCurveLaurent K)).eval K k) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, p, hp, h⟩ := (mem_weakArithmeticForms.mp f.property).exists_Δ_pow_mul_eq h6
  have h1 := coe_map_Δ_pow_mul_eq h
  rw [eval_apply] at hf
  rw [hf, mul_zero, eq_comm, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective] at h1
  rw [eq_zero_of_cInvariantExpansion_eq_zero h6.isRegular hp h1, map_zero] at h
  ext A X
  have h2 := congrFun₂ h A X
  rw [Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply] at h2
  exact ((X.curve.isUnit_Δ.pow n).mul_right_eq_zero).mp h2

/-- A polynomial in `c₄` and `c₆` is determined by its values at all elliptic curves, over a ring in
which `6` is not a zero divisor. -/
theorem cInvariantForm_injective (h6 : IsRegular (6 : K)) :
    Function.Injective (cInvariantForm K 1) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [← MvPolynomial.sum_weightedHomogeneousComponent (![4, 6] : Fin 2 → ℤ) p]
  refine finsum_eq_zero_of_forall_eq_zero fun m ↦ eq_zero_of_cInvariantExpansion_eq_zero h6
    (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous m p) ?_
  have h : cInvariantForm K 1 (MvPolynomial.weightedHomogeneousComponent ![4, 6] m p) = 0 := by
    have hw : IsWeakArithmeticForm m (cInvariantForm K 1 p) := hp ▸ .zero
    rw [hw.cInvariantForm_weightedHomogeneousComponent, hp]
  have h1 := cInvariantForm_ofCurve_tateCurveLaurent
    (MvPolynomial.weightedHomogeneousComponent ![4, 6] m p) K
  rw [h, Algebra.algebraMap_self, MvPolynomial.map_id, eq_comm] at h1
  exact (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).mp h1

section Descent

variable (K' : Type u) [CommRing K'] [Algebra K K']

/-- The value at the Tate curve of the extension of scalars of a weak form of level one is obtained
by mapping the coefficients of the value of the form. -/
theorem weakArithmeticForms.eval_extendScalars_ofCurve_tateCurveLaurent (f : weakArithmeticForms K 1 k) :
    (ofCurve (tateCurveLaurent K')).eval K' k (weakArithmeticForms.extendScalars K' k f) =
      HahnSeries.mapRingHom (algebraMap K K') ((ofCurve (tateCurveLaurent K)).eval K k f) := by
  have h : ofCurve (tateCurveLaurent K') =
      (ofCurve (tateCurveLaurent K)).map (HahnSeries.mapRingHom (algebraMap K K')) :=
    eq_of_curve_eq (by simp)
  rw [weakArithmeticForms.eval_extendScalars, h, eval_apply, eval_apply]
  simpa only [Algebra.toRingHom_ofId] using
    (mem_weakArithmeticForms.mp f.property).apply_map_mapRingHom (Algebra.ofId K K') _

/-- **Descent of coefficients in level one.** Let `6` be invertible in `K` and let `K'` be any
`K`-algebra. A weak arithmetic modular form over `K'` of level one comes from `K` if and only if
the coefficients of its value at the Tate curve come from `K`. -/
theorem weakArithmeticForms.mem_range_extendScalars_iff_coeff_tateCurveLaurent (h6 : IsUnit (6 : K))
    (g : weakArithmeticForms K' 1 k) :
    g ∈ Set.range (weakArithmeticForms.extendScalars (K := K) K' k) ↔
      ∀ i, ((ofCurve (tateCurveLaurent K')).eval K' k g).coeff i ∈
        Set.range (algebraMap K K') := by
  constructor
  · rintro ⟨f, rfl⟩ i
    rw [weakArithmeticForms.eval_extendScalars_ofCurve_tateCurveLaurent]
    exact ⟨_, (HahnSeries.coeff_mapRingHom _ _ _).symm⟩
  · intro hg
    obtain ⟨n, p, hp, h⟩ := (mem_weakArithmeticForms.mp g.property).exists_Δ_pow_mul_eq
      (map_ofNat (algebraMap K K') 6 ▸ h6.map _)
    have h1 := coe_map_Δ_pow_mul_eq h
    -- the coefficients of `Δ(q) ^ n * g(q)` come from `K`, so those of `p` do
    obtain ⟨q, hq, rfl⟩ := exists_map_eq_of_coeff_cInvariantExpansion_mem_range h6 hp fun i ↦ by
      rw [← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ), ← h1, HahnSeries.coeff_mul]
      refine sum_mem (S := (algebraMap K K').range) fun x _ ↦ mul_mem ?_ ?_
      · rw [← PowerSeries.map_map_intCastRingHom (algebraMap K K'), ← HahnSeries.map_ofPowerSeries,
          HahnSeries.map_coeff]
        exact ⟨_, rfl⟩
      · rw [← eval_apply]
        exact hg _
    -- divide the form of the polynomial over `K` by `Δ ^ n`
    let f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A :=
      fun A X ↦ ↑(X.curve.Δ'⁻¹ ^ n) * cInvariantForm K 1 q A X
    have hf : (fun _ X ↦ X.curve.Δ) ^ n * f = cInvariantForm K 1 q := by
      ext A X
      simp only [f, Pi.mul_apply, Pi.pow_apply, ← coe_Δ', ← Units.val_pow_eq_pow_val, inv_pow,
        Units.mul_inv_cancel_left]
    refine ⟨⟨f, mem_weakArithmeticForms.mpr
      ((isWeakArithmeticForm_iff_exists_Δ_pow_mul_eq h6).mpr ⟨n, q, hq, hf⟩)⟩,
      eval_ofCurve_tateCurveLaurent_injective (map_ofNat (algebraMap K K') 6 ▸ h6.map _) ?_⟩
    rw [weakArithmeticForms.eval_extendScalars_ofCurve_tateCurveLaurent, eval_apply, eval_apply]
    have hu : IsUnit ((PowerSeries.map (Int.castRingHom K') (tateCurve.Δ ^ n) : K'⟦X⟧) :
        K'⸨X⸩) := by
      rw [map_pow, map_pow, ← tateCurveLaurent_Δ]
      exact (tateCurveLaurent K').isUnit_Δ.pow n
    refine hu.mul_left_cancel ?_
    rw [h1, ← PowerSeries.map_map_intCastRingHom (algebraMap K K'), ← HahnSeries.map_ofPowerSeries,
      ← HahnSeries.mapRingHom_apply, ← map_mul, coe_map_Δ_pow_mul_eq hf, cInvariantExpansion_map,
      HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries]

end Descent

end CommRing

section Field

variable {K : Type u} [Field K] {k : ℤ}

/-- In level one the marked Tate curves at the cusps are all the Tate curve over `K⸨q⸩`. -/
theorem cuspTateMarkedCurve_one_eq_ofCurve {ζ : K} (hζ : IsPrimitiveRoot ζ 1) (γ : SL(2, ℤ)) :
    cuspTateMarkedCurve hζ γ = ofCurve (tateCurveLaurent K) := eq_of_curve_eq <| by
  rw [cuspTateMarkedCurve_curve, show (1 : ℕ).toPNat' = 1 from rfl, _root_.LaurentSeries.expand_one,
    AlgHom.id_toRingHom, WeierstrassCurve.map_id, ofCurve_curve]

/-- **Holomorphy at the cusp in level one.** A weak arithmetic modular form of level one is an
arithmetic modular form if and only if its value at the Tate curve over `K⸨q⸩` has no negative
powers of `q`. -/
theorem IsWeakArithmeticForm.isArithmeticForm_iff_zero_le_orderTop
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A}
    (hf : IsWeakArithmeticForm k f) :
    IsArithmeticForm k f ↔
      0 ≤ HahnSeries.orderTop (f (.of K K⸨X⸩) (ofCurve (tateCurveLaurent K))) := by
  rw [hf.isArithmeticForm_iff (L := K) (N := 1) IsPrimitiveRoot.one]
  simp only [cuspTateMarkedCurve_one_eq_ofCurve, forall_const]

/-- **The cusp condition in level one.** A weak arithmetic modular form of level one is an
arithmetic cusp form if and only if its value at the Tate curve over `K⸨q⸩` has only positive
powers of `q`. -/
theorem IsWeakArithmeticForm.isArithmeticCuspForm_iff_zero_lt_orderTop
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A}
    (hf : IsWeakArithmeticForm k f) :
    IsArithmeticCuspForm k f ↔
      0 < HahnSeries.orderTop (f (.of K K⸨X⸩) (ofCurve (tateCurveLaurent K))) := by
  rw [hf.isArithmeticCuspForm_iff (L := K) (N := 1) IsPrimitiveRoot.one]
  simp only [cuspTateMarkedCurve_one_eq_ofCurve, forall_const]

/-- A weighted homogeneous polynomial in `c₄` and `c₆` is an arithmetic modular form of every level
`N` which is invertible in `K`. -/
theorem isArithmeticForm_cInvariantForm {N : ℕ} [NeZero N] [NeZero (N : K)]
    {p : MvPolynomial (Fin 2) K} (hp : p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) k) :
    IsArithmeticForm k (cInvariantForm K N p) :=
  mem_arithmeticForms.mp <| hp.aeval_mem (𝒜 := arithmeticForms K N) fun i ↦ by
    fin_cases i
    · exact mem_arithmeticForms.mpr (by
        simpa using isIntegralModularForm_c₄.isArithmeticForm (K := K) (N := N))
    · exact mem_arithmeticForms.mpr (by
        simpa using isIntegralModularForm_c₆.isArithmeticForm (K := K) (N := N))

/-- **Arithmetic modular forms of level one are the weighted homogeneous polynomials in `c₄` and
`c₆`**, over a field in which `6` is invertible. -/
theorem isArithmeticForm_iff_exists_eq_cInvariantForm (h6 : (6 : K) ≠ 0)
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A} :
    IsArithmeticForm k f ↔ ∃ p : MvPolynomial (Fin 2) K,
      p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) k ∧ f = cInvariantForm K 1 p := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨n, p, hp, h⟩ :=
      hf.toIsWeakArithmeticForm.exists_Δ_pow_mul_eq (isUnit_iff_ne_zero.mpr h6)
    have hq := hf.toIsWeakArithmeticForm.isArithmeticForm_iff_zero_le_orderTop.mp hf
    obtain ⟨P, hP⟩ : f (.of K K⸨X⸩) (ofCurve (tateCurveLaurent K)) ∈
        Set.range (HahnSeries.ofPowerSeries ℤ K) :=
      LaurentSeries.mem_range_ofPowerSeries_iff.mpr fun m hm ↦
        HahnSeries.le_orderTop_iff_forall.mp hq m (by exact_mod_cast hm)
    induction n generalizing p with
    | zero => exact ⟨p, by simpa using hp, by simpa using h⟩
    | succ n ih =>
      -- the expansion of `p` is divisible by `Δ(q)`, so `p` is divisible by `c₄³ - c₆² = 1728Δ`
      have h1 := coe_map_Δ_pow_mul_eq h
      rw [← hP, ← map_mul, HahnSeries.ofPowerSeries_injective.eq_iff] at h1
      obtain ⟨q, hq, rfl⟩ := (constantCoeff_cInvariantExpansion_eq_zero_iff hp).mp <| by
        rw [← h1, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
        simp
      refine ih (.C 1728 * q) ?_ ?_
      · simpa [add_sub_assoc, mul_add] using
          (MvPolynomial.isWeightedHomogeneous_C _ (1728 : K)).mul hq
      · refine Δ_mul_right_injective ?_
        rw [cInvariantForm_X_pow_three_sub_X_sq_mul, pow_succ', mul_assoc] at h
        exact h
  · rintro ⟨p, hp, rfl⟩
    exact isArithmeticForm_cInvariantForm hp

/-- The arithmetic modular forms of level one and weight `k` are the image of the polynomials of
weight `k` in `c₄` and `c₆`, over a field in which `6` is invertible. -/
theorem arithmeticForms_one_eq_map (h6 : (6 : K) ≠ 0) (k : ℤ) :
    arithmeticForms K 1 k =
      (MvPolynomial.weightedHomogeneousSubmodule K (![4, 6] : Fin 2 → ℤ) k).map
        (cInvariantForm K 1).toLinearMap := by
  ext f
  rw [mem_arithmeticForms, isArithmeticForm_iff_exists_eq_cInvariantForm h6]
  simp [eq_comm]

/-- **The space of arithmetic modular forms of level one**: the polynomials of weight `k` in `c₄`
and `c₆` are identified with the arithmetic modular forms of level one and weight `k`, over a field
in which `6` is invertible. -/
noncomputable def arithmeticFormsOneEquiv (h6 : (6 : K) ≠ 0) (k : ℤ) :
    MvPolynomial.weightedHomogeneousSubmodule K (![4, 6] : Fin 2 → ℤ) k ≃ₗ[K]
      arithmeticForms K 1 k :=
  .ofBijective ((cInvariantForm K 1).toLinearMap.restrict fun _ hp ↦
    mem_arithmeticForms.mpr (isArithmeticForm_cInvariantForm hp)) <| by
    refine ⟨fun p q h ↦ Subtype.ext ?_, fun f ↦ ?_⟩
    · exact cInvariantForm_injective (isUnit_iff_ne_zero.mpr h6).isRegular (congrArg Subtype.val h)
    · obtain ⟨p, hp, h⟩ := (isArithmeticForm_iff_exists_eq_cInvariantForm h6).mp
        (mem_arithmeticForms.mp f.property)
      exact ⟨⟨p, hp⟩, Subtype.ext h.symm⟩

@[simp]
theorem coe_arithmeticFormsOneEquiv (h6 : (6 : K) ≠ 0)
    (p : MvPolynomial.weightedHomogeneousSubmodule K (![4, 6] : Fin 2 → ℤ) k) :
    (arithmeticFormsOneEquiv h6 k p : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A) =
      cInvariantForm K 1 p :=
  (rfl)

/-! ### The monomial basis -/

/-- The exponent vectors of weight `k` for the weights `4` and `6` are the pairs `(a, b)` with
`4a + 6b = k`. -/
private noncomputable def weightEquiv (k : ℤ) :
    {d : Fin 2 →₀ ℕ | Finsupp.weight (![4, 6] : Fin 2 → ℤ) d = k} ≃
      {x : ℕ × ℕ // 4 * (x.1 : ℤ) + 6 * x.2 = k} :=
  (Finsupp.equivFunOnFinite.trans (finTwoArrowEquiv ℕ)).subtypeEquiv fun d ↦ by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, mul_comm]

/-- **The monomial basis of the arithmetic modular forms of level one.** The forms `c₄ᵃ c₆ᵇ` with
`4a + 6b = k` are a basis of the space of weight `k`, over a field in which `6` is invertible. -/
noncomputable def arithmeticFormsOneBasis (h6 : (6 : K) ≠ 0) (k : ℤ) :
    Module.Basis {x : ℕ × ℕ // 4 * (x.1 : ℤ) + 6 * x.2 = k} K (arithmeticForms K 1 k) :=
  ((MvPolynomial.basisRestrictSupport K {d | Finsupp.weight (![4, 6] : Fin 2 → ℤ) d = k}).map
    ((LinearEquiv.ofEq _ _
      (MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported K _ k).symm).trans
        (arithmeticFormsOneEquiv h6 k))).reindex (weightEquiv k)

@[simp]
theorem coe_arithmeticFormsOneBasis (h6 : (6 : K) ≠ 0)
    (x : {x : ℕ × ℕ // 4 * (x.1 : ℤ) + 6 * x.2 = k}) :
    (arithmeticFormsOneBasis h6 k x : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A) =
      fun _ X ↦ X.curve.c₄ ^ x.val.1 * X.curve.c₆ ^ x.val.2 := by
  obtain ⟨d, rfl⟩ := (weightEquiv k).surjective x
  have h : (arithmeticFormsOneBasis h6 k (weightEquiv k d) :
      ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A) =
        cInvariantForm K 1 (.monomial d.val 1) := by
    rw [arithmeticFormsOneBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    -- `restrictSupport K s` is `AddMonoidAlgebra.supported K K s` by definition
    exact (congrArg Subtype.val (Module.Basis.map_apply _ _ d)).trans <|
      (coe_arithmeticFormsOneEquiv h6 _).trans <|
        congrArg (cInvariantForm K 1) (MvPolynomial.basisRestrictSupport_apply_coe d)
  ext A X
  rw [h, MvPolynomial.monomial_fin_two]
  simp [weightEquiv]

/-- There are finitely many pairs of natural numbers `(a, b)` with `4a + 6b = k`. -/
private theorem finite_weightPairs (k : ℤ) : Finite {x : ℕ × ℕ // 4 * (x.1 : ℤ) + 6 * x.2 = k} :=
  .of_injective (β := Set.Iic k.toNat × Set.Iic k.toNat)
    (fun x ↦ (⟨x.val.1, by have := x.property; simp only [Set.mem_Iic]; omega⟩,
      ⟨x.val.2, by have := x.property; simp only [Set.mem_Iic]; omega⟩))
    fun x y h ↦ by simpa [Subtype.ext_iff, Prod.ext_iff] using h

/-- The space of arithmetic modular forms of level one of a given weight is finite dimensional,
over a field in which `6` is invertible. -/
theorem finite_arithmeticForms_one (h6 : (6 : K) ≠ 0) (k : ℤ) :
    Module.Finite K (arithmeticForms K 1 k) :=
  have := finite_weightPairs k
  .of_basis (arithmeticFormsOneBasis h6 k)

/-- The dimension of the space of arithmetic modular forms of level one and weight `k` is the number
of pairs of natural numbers `(a, b)` with `4a + 6b = k`, over a field in which `6` is invertible. -/
theorem finrank_arithmeticForms_one (h6 : (6 : K) ≠ 0) (k : ℤ) :
    Module.finrank K (arithmeticForms K 1 k) =
      Nat.card {x : ℕ × ℕ // 4 * (x.1 : ℤ) + 6 * x.2 = k} :=
  Module.finrank_eq_nat_card_basis (arithmeticFormsOneBasis h6 k)

/-- There are no nonzero arithmetic modular forms of level one and weight `k` exactly when `k` is
odd, negative or `2`, over a field in which `6` is invertible. -/
theorem arithmeticForms_one_eq_bot_iff (h6 : (6 : K) ≠ 0) :
    arithmeticForms K 1 k = ⊥ ↔ Odd k ∨ k < 0 ∨ k = 2 := by
  have := finite_arithmeticForms_one h6 k
  have := finite_weightPairs k
  rw [← Submodule.finrank_eq_zero (R := K), finrank_arithmeticForms_one h6, Finite.card_eq_zero_iff,
    isEmpty_subtype]
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · have h0 := h ((k / 4).toNat, 0)
    have h1 := h (((k - 6) / 4).toNat, 1)
    rw [Int.odd_iff]
    push_cast at h0 h1
    omega
  · rw [Int.odd_iff] at h
    omega

/-! ### Cusp forms -/

/-- A weighted homogeneous polynomial `p(c₄, c₆)` is an arithmetic cusp form of level one exactly
when `p(1, -1) = 0`. -/
theorem isArithmeticCuspForm_cInvariantForm_iff {p : MvPolynomial (Fin 2) K}
    (hp : p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) k) :
    IsArithmeticCuspForm k (cInvariantForm K 1 p) ↔ MvPolynomial.aeval ![(1 : K), -1] p = 0 := by
  rw [(isWeakArithmeticForm_cInvariantForm hp).isArithmeticCuspForm_iff_zero_lt_orderTop,
    cInvariantForm_ofCurve_tateCurveLaurent, Algebra.algebraMap_self, MvPolynomial.map_id,
    PowerSeries.zero_lt_orderTop_coe_iff, constantCoeff_cInvariantExpansion]

/-- **Arithmetic cusp forms of level one are `Δ` times arithmetic modular forms** of weight smaller
by `12`, over a field in which `6` is invertible. -/
theorem isArithmeticCuspForm_iff_exists_eq_Δ_mul (h6 : (6 : K) ≠ 0)
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A} :
    IsArithmeticCuspForm k f ↔ ∃ g : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A,
      IsArithmeticForm (k - 12) g ∧ f = (fun _ X ↦ X.curve.Δ) * g := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (isArithmeticForm_iff_exists_eq_cInvariantForm h6).mp hf.isArithmeticForm
    obtain ⟨q, hq, rfl⟩ := (constantCoeff_cInvariantExpansion_eq_zero_iff hp).mp <| by
      rwa [constantCoeff_cInvariantExpansion, ← isArithmeticCuspForm_cInvariantForm_iff hp]
    exact ⟨_, isArithmeticForm_cInvariantForm
      (by simpa using (MvPolynomial.isWeightedHomogeneous_C _ (1728 : K)).mul hq),
      cInvariantForm_X_pow_three_sub_X_sq_mul q⟩
  · rintro ⟨g, hg, rfl⟩
    simpa using isArithmeticCuspForm_Δ.mul hg

/-- **Multiplication by `Δ`** identifies the arithmetic modular forms of level one and weight
`k - 12` with the arithmetic cusp forms of level one and weight `k`, over a field in which `6` is
invertible. -/
noncomputable def arithmeticCuspFormsOneEquiv (h6 : (6 : K) ≠ 0) (k : ℤ) :
    arithmeticForms K 1 (k - 12) ≃ₗ[K] arithmeticCuspForms K 1 k :=
  .ofBijective ((LinearMap.mulLeft K (fun _ X ↦ X.curve.Δ)).restrict fun g hg ↦
    mem_arithmeticCuspForms.mpr <| (isArithmeticCuspForm_iff_exists_eq_Δ_mul h6).mpr
      ⟨g, mem_arithmeticForms.mp hg, rfl⟩) <| by
    refine ⟨fun f g h ↦ Subtype.ext (Δ_mul_right_injective (congrArg Subtype.val h)), fun f ↦ ?_⟩
    obtain ⟨g, hg, h⟩ := (isArithmeticCuspForm_iff_exists_eq_Δ_mul h6).mp
      (mem_arithmeticCuspForms.mp f.property)
    exact ⟨⟨g, mem_arithmeticForms.mpr hg⟩, Subtype.ext h.symm⟩

@[simp]
theorem coe_arithmeticCuspFormsOneEquiv (h6 : (6 : K) ≠ 0) (g : arithmeticForms K 1 (k - 12)) :
    (arithmeticCuspFormsOneEquiv h6 k g :
      ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A) =
        (fun _ X ↦ X.curve.Δ) * g.val :=
  (rfl)

/-! ### The canonical Tate expansion -/

/-- In level one the canonical Tate expansion of a weak form is its value at the Tate curve over
`K⸨q⸩`. -/
theorem canonicalTateExpansion_levelOne_apply (f : weakArithmeticForms K 1 k) :
    canonicalTateExpansion K 1 k f = (ofCurve (tateCurveLaurent K)).eval K k f := by
  have h := mapRingHom_canonicalTateExpansion (L := K) IsPrimitiveRoot.one f
  rw [Algebra.algebraMap_self, HahnSeries.mapRingHom_id, RingHom.id_apply] at h
  rw [h, eval_apply, eq_of_curve_eq (X := canonicalTateMarkedCurveOfRoot IsPrimitiveRoot.one)
    (Y := ofCurve (tateCurveLaurent K)) (by simp)]

/-- **The canonical Tate expansion is injective in level one**, on weak forms over a field in which
`6` is invertible. This is the hypothesis of the descent of coefficients in
`TauCeti.arithmeticForms.mem_range_extendScalars_iff_coeff` and
`TauCeti.arithmeticCuspForms.mem_range_extendScalars_iff_coeff`. -/
theorem canonicalTateExpansion_levelOne_injective (h6 : (6 : K) ≠ 0) :
    Function.Injective (canonicalTateExpansion K 1 k) := by
  intro f g h
  rw [canonicalTateExpansion_levelOne_apply, canonicalTateExpansion_levelOne_apply] at h
  exact eval_ofCurve_tateCurveLaurent_injective (isUnit_iff_ne_zero.mpr h6) h

end Field

end TauCeti
