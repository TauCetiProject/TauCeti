/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.CInvariantExpansion
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.CInvariantForm
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.CanonicalTateExpansion
public import TauCeti.Data.Nat.Cast.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Fin
import TauCeti.AlgebraicGeometry.EllipticCurve.JacobianCurve
import TauCeti.Data.Fin.VecNotation
import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.PNat.Basic
import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.MvPolynomial.RestrictSupport
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Arithmetic modular forms of level one

Let `K` be a field in which `6` is invertible, of any characteristic. At level `N = 1` a marking
`μ₁ ↪ E[1]` is no datum, so an arithmetic modular form of level one (`TauCeti.IsArithmeticForm`) is
a rule on elliptic curves. This file determines these forms, and proves the `q`-expansion principle
for them.

* **Modular forms** (`TauCeti.isArithmeticForm_one_iff_exists_eq_cInvariantForm`,
  `TauCeti.arithmeticFormsOneEquiv`): the arithmetic modular forms of level one and weight `k` are
  the polynomials in `c₄` and `c₆` which are weighted homogeneous of weight `k`, for the weights `4`
  and `6`. So the products `c₄ᵃ c₆ᵇ` with `4a + 6b = k` are a basis
  (`TauCeti.arithmeticFormsOneBasis`), the space is finite dimensional, and it is zero exactly if
  `k` is odd, negative or `2` (`TauCeti.arithmeticForms_one_eq_bot_iff`).
* **Cusp forms** (`TauCeti.isArithmeticCuspForm_one_iff_exists_eq_Δ_mul`,
  `TauCeti.arithmeticCuspFormsOneEquiv`): the arithmetic cusp forms of level one and weight `k` are
  `Δ` times the arithmetic modular forms of weight `k - 12`. This holds over every field.

The results on weak forms hold over commutative rings `K`, with a condition on `6`.

* **Weak forms** (`TauCeti.isWeakArithmeticForm_one_iff_exists_Δ_pow_mul_eq`): if `6` is invertible
  in `K`, they are the weighted homogeneous polynomials in `c₄` and `c₆` divided by powers of `Δ`.
* **The `q`-expansion principle**
  (`TauCeti.MuMarkedWeierstrassCurve.eval_ofCurve_tateCurveLaurent_injective`,
  `TauCeti.weakArithmeticForms.mem_range_extendScalars_iff_coeff_tateCurveLaurent`): if `6`
  is not a zero divisor in `K`, for example if `K = ℤ`, a weak form over `K` is determined by its
  value at the Tate curve over `K⸨q⸩`. A weak form over a `K`-algebra `K'` comes from `K` if and
  only if the coefficients of its value at the Tate curve over `K'⸨q⸩` do. For this `6` needs an
  inverse in `K'` coming from `K`, and `K → K'` is not assumed to be flat or injective, so reduction
  `ℤ → 𝔽_p` for a prime `p ≥ 5` is allowed. Over a field, the value at the Tate curve is the
  canonical Tate expansion (`TauCeti.canonicalTateExpansion_levelOne_apply`), which is therefore
  injective if `6` is invertible (`TauCeti.canonicalTateExpansion_levelOne_injective`).

## Proof

If `6` is invertible, the change of variables `(6, 3b₂, 3a₁, 108a₃)` carries the curve
`Y² = X³ - 27c₄X - 54c₆` to the given one. So a weak form is determined by its value at this curve
over `K[c₄, c₆][1 / (c₄³ - c₆²)]`, and is a polynomial in `c₄` and `c₆` divided by a power of `Δ`.
Scaling by the variable of a Laurent polynomial ring shows that the polynomial can be taken to be
homogeneous, and then it is determined by its expansion. If `6` is only not a zero divisor, a weak
form is determined by its extension of scalars to `K[1/6]`.

If the expansion of the form at the Tate curve has no pole, that of the polynomial is divisible by
`Δ(q)`, and then the polynomial is divisible by `c₄³ - c₆² = 1728Δ`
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

/-- The value of a polynomial in `c₄` and `c₆` at the Tate curve is its Tate expansion. -/
theorem cInvariantForm_ofCurve_tateCurveLaurent (p : MvPolynomial (Fin 2) K) (A : Type u)
    [CommRing A] [Algebra K A] :
    cInvariantForm K 1 p (.of K A⸨X⸩) (ofCurve (tateCurveLaurent A)) =
      (cInvariantExpansion A (p.map (algebraMap K A)) : A⸨X⸩) := by
  rw [cInvariantForm_apply, coe_cInvariantExpansion, MvPolynomial.aeval_map_algebraMap,
    ofCurve_curve]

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
  let E : MuMarkedWeierstrassCurve B 1 := ofCurve (jacobianCurve (x (.X 0)) (x (.X 1)))
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj D (f (.of K B) E)
  refine ⟨n, .C (↑(v ^ (-k)) * ↑(w⁻¹ ^ n)) * p, fun A _ _ X ↦ ?_⟩
  -- it maps to the curve with invariants `6⁴c₄(X)` and `6⁶c₆(X)`, which is isomorphic to `X`
  have hD : MvPolynomial.aeval (R := K) ![X.curve.c₄, X.curve.c₆] D = 1728 * X.curve.Δ := by
    simp [D, X.curve.c_relation]
  have hDu : IsUnit (MvPolynomial.aeval (R := K) ![X.curve.c₄, X.curve.c₆] D) := by
    rw [hD, ← map_ofNat (algebraMap K A), ← hw]
    exact (w.isUnit.map _).mul X.curve.isUnit_Δ
  let φ : B →ₐ[K] A := IsLocalization.Away.liftAlgHom D hDu
  have hφ (q : MvPolynomial (Fin 2) K) :
      φ (x q) = MvPolynomial.aeval ![X.curve.c₄, X.curve.c₆] q :=
    (IsLocalization.Away.liftAlgHom_apply D hDu _).trans (IsLocalization.Away.lift_eq D hDu q)
  let C : VariableChange A :=
    ⟨v.map (algebraMap K A), 3 * X.curve.b₂, 3 * X.curve.a₁, 108 * X.curve.a₃⟩
  have hX : C • E.map (φ : B →+* A) = X := by
    refine eq_of_curve_eq ?_
    rw [smul_curve, map_curve, ofCurve_curve, map_jacobianCurve]
    simpa [hφ] using smul_jacobianCurve_c₄_c₆ (v := v.map (algebraMap K A))
      (by simp [hv, map_ofNat]) X.curve
  have hfX := (hf.hasWeight (.of K A)).apply_smul C (E.map (φ : B →+* A))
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
  linear_combination (-X.curve.Δ ^ n * algebraMap K A ↑(v ^ (-k)) * φ (f (.of K B) E)) * hw'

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
    rwa [← h, isWeakArithmeticForm_Δ_pow_mul_iff]
  exact ⟨n, MvPolynomial.weightedHomogeneousComponent _ (k + 12 * n) p,
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _,
    h.trans hg.cInvariantForm_weightedHomogeneousComponent.symm⟩

/-- **Weak arithmetic modular forms of level one, over a ring in which `6` is invertible.** They are
the rules which become a weighted homogeneous polynomial in `c₄` and `c₆` after multiplication by
a power of `Δ`. -/
theorem isWeakArithmeticForm_one_iff_exists_Δ_pow_mul_eq (h6 : IsUnit (6 : K))
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A} :
    IsWeakArithmeticForm k f ↔ ∃ (n : ℕ) (p : MvPolynomial (Fin 2) K),
      p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) (k + 12 * n) ∧
        (fun _ X ↦ X.curve.Δ) ^ n * f = cInvariantForm K 1 p := by
  refine ⟨fun hf ↦ hf.exists_Δ_pow_mul_eq h6, fun ⟨n, p, hp, h⟩ ↦ ?_⟩
  rw [← isWeakArithmeticForm_Δ_pow_mul_iff (n := n), h]
  exact isWeakArithmeticForm_cInvariantForm hp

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

/-- The value at the Tate curve of the extension of scalars of a weak form of level one is obtained
by mapping the coefficients of the value of the form. -/
theorem weakArithmeticForms.eval_extendScalars_ofCurve_tateCurveLaurent (K' : Type u) [CommRing K']
    [Algebra K K'] (f : weakArithmeticForms K 1 k) :
    (ofCurve (tateCurveLaurent K')).eval K' k (weakArithmeticForms.extendScalars K' k f) =
      HahnSeries.mapRingHom (algebraMap K K') ((ofCurve (tateCurveLaurent K)).eval K k f) := by
  have h : ofCurve (tateCurveLaurent K') =
      (ofCurve (tateCurveLaurent K)).map (HahnSeries.mapRingHom (algebraMap K K')) :=
    eq_of_curve_eq (by simp)
  rw [weakArithmeticForms.eval_extendScalars, h, eval_apply, eval_apply]
  simpa only [Algebra.toRingHom_ofId] using
    (mem_weakArithmeticForms.mp f.property).apply_map_mapRingHom (Algebra.ofId K K') _

/-- **The `q`-expansion principle in level one.** If `6` is not a zero divisor in `K`, for example
if `K = ℤ`, a weak arithmetic modular form over `K` of level one is determined by its value at the
Tate curve over `K⸨q⸩`. -/
theorem MuMarkedWeierstrassCurve.eval_ofCurve_tateCurveLaurent_injective (h6 : IsRegular (6 : K)) :
    Function.Injective ((ofCurve (tateCurveLaurent K)).eval K k) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  -- extend scalars to `K[1/6]`, where the form is a polynomial divided by a power of `Δ`
  let K' := Localization.Away (6 : K)
  have h6' : IsUnit (6 : K') :=
    map_ofNat (algebraMap K K') 6 ▸ IsLocalization.Away.algebraMap_isUnit (6 : K)
  have : FaithfulSMul K K' := (faithfulSMul_iff_algebraMap_injective K K').mpr <|
    IsLocalization.injective K' (Submonoid.powers_le.mpr h6.mem_nonZeroDivisors)
  refine (map_eq_zero_iff _ (weakArithmeticForms.extendScalars_injective K' (by simp))).mp ?_
  obtain ⟨n, p, hp, h⟩ := (mem_weakArithmeticForms.mp
    (weakArithmeticForms.extendScalars K' k f).property).exists_Δ_pow_mul_eq h6'
  have h1 := coe_map_Δ_pow_mul_eq h
  rw [← eval_apply, weakArithmeticForms.eval_extendScalars_ofCurve_tateCurveLaurent, hf, map_zero,
    mul_zero, eq_comm, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective] at h1
  rw [eq_zero_of_cInvariantExpansion_eq_zero h6'.isRegular hp h1, map_zero] at h
  exact Subtype.ext (((isUnit_fun_Δ K' 1).pow n).mul_right_eq_zero.mp h)

/-- A polynomial in `c₄` and `c₆` is determined by its values at all elliptic curves, over a ring in
which `6` is not a zero divisor. -/
theorem cInvariantForm_one_injective (h6 : IsRegular (6 : K)) :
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

/-- For `a` in a `K`-algebra `K'`, the weak form `a • Δ` of level one over `K'` comes from `K` if
and only if `a` does. -/
theorem weakArithmeticForms.smul_Δ_mem_range_extendScalars_one_iff (a : K') :
    a • (⟨_, mem_weakArithmeticForms.mpr isWeakArithmeticForm_Δ⟩ : weakArithmeticForms K' 1 12) ∈
      Set.range (weakArithmeticForms.extendScalars (K := K) K' 12) ↔
        a ∈ Set.range (algebraMap K K') := by
  constructor
  · rintro ⟨f, hf⟩
    have h1 := congrArg (fun g ↦ ((ofCurve (tateCurveLaurent K')).eval K' 12 g).coeff (1 : ℕ)) hf
    rw [weakArithmeticForms.eval_extendScalars_ofCurve_tateCurveLaurent,
      HahnSeries.coeff_mapRingHom] at h1
    refine ⟨_, h1.trans ?_⟩
    rw [eval_apply, SetLike.val_smul, smul_apply_laurentSeries, HahnSeries.coeff_smul]
    simp only [ofCurve_curve, tateCurveLaurent_Δ, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, coeff_one_tateCurve_Δ, map_one, smul_eq_mul, mul_one]
  · rintro ⟨b, rfl⟩
    refine ⟨b • ⟨_, mem_weakArithmeticForms.mpr isWeakArithmeticForm_Δ⟩, ?_⟩
    rw [map_smulₛₗ]
    congr 1
    ext A X
    rw [weakArithmeticForms.coe_extendScalars, weakArithmeticForms.extendScalarsRule_apply]

/-- **Descent of coefficients in level one.** Let `K'` be a `K`-algebra in which `6` has an inverse
coming from `K`. For example, `6` is invertible in `K`, or `K = ℤ` and `K' = 𝔽_p` with `p ≥ 5`. A
weak arithmetic modular form over `K'` of level one comes from `K` if and only if the coefficients
of its value at the Tate curve come from `K`. -/
theorem weakArithmeticForms.mem_range_extendScalars_iff_coeff_tateCurveLaurent
    (h6 : ∃ b : K, algebraMap K K' b * 6 = 1) (g : weakArithmeticForms K' 1 k) :
    g ∈ Set.range (weakArithmeticForms.extendScalars (K := K) K' k) ↔
      ∀ i, ((ofCurve (tateCurveLaurent K')).eval K' k g).coeff i ∈
        Set.range (algebraMap K K') := by
  constructor
  · rintro ⟨f, rfl⟩ i
    rw [weakArithmeticForms.eval_extendScalars_ofCurve_tateCurveLaurent]
    exact ⟨_, (HahnSeries.coeff_mapRingHom _ _ _).symm⟩
  · intro hg
    obtain ⟨b, hb⟩ := h6
    have h6' : IsUnit (6 : K') := .of_mul_eq_one_right _ hb
    obtain ⟨n, p, hp, h⟩ := (mem_weakArithmeticForms.mp g.property).exists_Δ_pow_mul_eq h6'
    have h1 := coe_map_Δ_pow_mul_eq h
    have hR (a : K') (ha : (6 : K) • a ∈ LinearMap.range (Algebra.linearMap K K')) :
        a ∈ LinearMap.range (Algebra.linearMap K K') := by
      obtain ⟨c, hc⟩ := ha
      rw [Algebra.linearMap_apply, Algebra.smul_def, map_ofNat] at hc
      exact ⟨b * c, by rw [Algebra.linearMap_apply, map_mul, hc, ← mul_assoc, hb, one_mul]⟩
    -- the coefficients of `Δ(q) ^ n * g(q)` come from `K`, so those of `p` do
    obtain ⟨q, hq, rfl⟩ := exists_map_eq_of_coeff_cInvariantExpansion_mem_range hR hp fun i ↦ by
      rw [← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ), ← h1, HahnSeries.coeff_mul]
      refine sum_mem (S := (algebraMap K K').range) fun x _ ↦ mul_mem ?_ ?_
      · rw [← PowerSeries.map_map_intCastRingHom (algebraMap K K'), ← HahnSeries.map_ofPowerSeries,
          HahnSeries.map_coeff]
        exact ⟨_, rfl⟩
      · rw [← eval_apply]
        exact hg _
    -- divide the form of the polynomial over `K` by `Δ ^ n`
    obtain ⟨f, hf⟩ := ((isUnit_fun_Δ K 1).pow n).dvd (a := cInvariantForm K 1 q)
    refine ⟨⟨f, mem_weakArithmeticForms.mpr (isWeakArithmeticForm_Δ_pow_mul_iff.mp
      (hf ▸ isWeakArithmeticForm_cInvariantForm hq))⟩,
      eval_ofCurve_tateCurveLaurent_injective h6'.isRegular ?_⟩
    rw [weakArithmeticForms.eval_extendScalars_ofCurve_tateCurveLaurent, eval_apply, eval_apply]
    have hu : IsUnit ((PowerSeries.map (Int.castRingHom K') (tateCurve.Δ ^ n) : K'⟦X⟧) :
        K'⸨X⸩) := by
      rw [map_pow, map_pow, ← tateCurveLaurent_Δ]
      exact (tateCurveLaurent K').isUnit_Δ.pow n
    have hΔ : ((PowerSeries.map (Int.castRingHom K') (tateCurve.Δ ^ n) : K'⟦X⟧) : K'⸨X⸩) =
        HahnSeries.mapRingHom (algebraMap K K')
          ((PowerSeries.map (Int.castRingHom K) (tateCurve.Δ ^ n) : K⟦X⟧) : K⸨X⸩) := by
      rw [HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries,
        PowerSeries.map_map_intCastRingHom]
    refine hu.mul_left_cancel ?_
    rw [h1, hΔ, ← map_mul, coe_map_Δ_pow_mul_eq hf.symm]
    simp only [cInvariantExpansion_map, HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries]

end Descent

end CommRing

section Field

variable {K : Type u} [Field K] {k : ℤ}

/-- In level one the marked Tate curves at the cusps are all the Tate curve over `K⸨q⸩`. -/
@[simp]
theorem cuspTateMarkedCurve_one_eq_ofCurve {ζ : K} (hζ : IsPrimitiveRoot ζ 1) (γ : SL(2, ℤ)) :
    cuspTateMarkedCurve hζ γ = ofCurve (tateCurveLaurent K) := eq_of_curve_eq <| by
  rw [cuspTateMarkedCurve_curve, Nat.toPNat'_one, _root_.LaurentSeries.expand_one,
    AlgHom.id_toRingHom, WeierstrassCurve.map_id, ofCurve_curve]

/-- **Holomorphy at the cusp in level one.** A weak arithmetic modular form of level one is an
arithmetic modular form if and only if its value at the Tate curve over `K⸨q⸩` has no negative
powers of `q`. -/
theorem IsWeakArithmeticForm.isArithmeticForm_one_iff_zero_le_orderTop
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A}
    (hf : IsWeakArithmeticForm k f) :
    IsArithmeticForm k f ↔
      0 ≤ HahnSeries.orderTop (f (.of K K⸨X⸩) (ofCurve (tateCurveLaurent K))) := by
  rw [hf.isArithmeticForm_iff (L := K) (N := 1) IsPrimitiveRoot.one]
  simp only [cuspTateMarkedCurve_one_eq_ofCurve, forall_const]

/-- **The cusp condition in level one.** A weak arithmetic modular form of level one is an
arithmetic cusp form if and only if its value at the Tate curve over `K⸨q⸩` has only positive
powers of `q`. -/
theorem IsWeakArithmeticForm.isArithmeticCuspForm_one_iff_zero_lt_orderTop
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A}
    (hf : IsWeakArithmeticForm k f) :
    IsArithmeticCuspForm k f ↔
      0 < HahnSeries.orderTop (f (.of K K⸨X⸩) (ofCurve (tateCurveLaurent K))) := by
  rw [hf.isArithmeticCuspForm_iff (L := K) (N := 1) IsPrimitiveRoot.one]
  simp only [cuspTateMarkedCurve_one_eq_ofCurve, forall_const]

/-- **Arithmetic modular forms of level one are the weighted homogeneous polynomials in `c₄` and
`c₆`**, over a field in which `6` is invertible. -/
theorem isArithmeticForm_one_iff_exists_eq_cInvariantForm (h6 : (6 : K) ≠ 0)
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A} :
    IsArithmeticForm k f ↔ ∃ p : MvPolynomial (Fin 2) K,
      p.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) k ∧ f = cInvariantForm K 1 p := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨n, p, hp, h⟩ :=
      hf.toIsWeakArithmeticForm.exists_Δ_pow_mul_eq (isUnit_iff_ne_zero.mpr h6)
    have hq := hf.toIsWeakArithmeticForm.isArithmeticForm_one_iff_zero_le_orderTop.mp hf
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
      · refine (isUnit_fun_Δ K 1).mul_right_injective ?_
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
  rw [mem_arithmeticForms, isArithmeticForm_one_iff_exists_eq_cInvariantForm h6]
  simp [eq_comm]

/-- **The space of arithmetic modular forms of level one**: the polynomials of weight `k` in `c₄`
and `c₆` are identified with the arithmetic modular forms of level one and weight `k`, over a field
in which `6` is invertible. -/
noncomputable def arithmeticFormsOneEquiv (h6 : (6 : K) ≠ 0) (k : ℤ) :
    MvPolynomial.weightedHomogeneousSubmodule K (![4, 6] : Fin 2 → ℤ) k ≃ₗ[K]
      arithmeticForms K 1 k :=
  (Submodule.equivMapOfInjective (cInvariantForm K 1).toLinearMap
    (by simpa using cInvariantForm_one_injective (isUnit_iff_ne_zero.mpr h6).isRegular) _).trans
      (.ofEq _ _ (arithmeticForms_one_eq_map h6 k).symm)

@[simp]
theorem coe_arithmeticFormsOneEquiv (h6 : (6 : K) ≠ 0)
    (p : MvPolynomial.weightedHomogeneousSubmodule K (![4, 6] : Fin 2 → ℤ) k) :
    (arithmeticFormsOneEquiv h6 k p : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A) =
      cInvariantForm K 1 p := by
  rw [arithmeticFormsOneEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Submodule.coe_equivMapOfInjective_apply, AlgHom.toLinearMap_apply]

/-! ### The monomial basis -/

/-- The exponent vectors of weight `k` for the weights `4` and `6` are the pairs `(a, b)` with
`4a + 6b = k`. -/
private noncomputable def weightEquiv (k : ℤ) :
    {d : Fin 2 →₀ ℕ | Finsupp.weight (![4, 6] : Fin 2 → ℤ) d = k} ≃
      {x : ℕ × ℕ // 4 * (x.1 : ℤ) + 6 * x.2 = k} :=
  (finTwoArrowEquiv' ℕ).subtypeEquiv fun d ↦ by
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

/-- There are finitely many pairs of natural numbers `(a, b)` with `4a + 6b = k`. They are the
indices of the basis `TauCeti.arithmeticFormsOneBasis`. -/
instance finite_four_mul_add_six_mul_eq (k : ℤ) :
    Finite {x : ℕ × ℕ // 4 * (x.1 : ℤ) + 6 * x.2 = k} := by
  have h := Finsupp.finite_natCast_weight_eq ![4, 6] (by simp [Fin.forall_fin_two]) k
  simp_rw [← Nat.coe_castAddMonoidHom, ← Finsupp.weight_comp, Matrix.comp_vec2,
    Nat.coe_castAddMonoidHom, Nat.cast_ofNat] at h
  rw [← Set.coe_ofPred] at h
  exact .of_equiv _ (weightEquiv k)

/-- The space of arithmetic modular forms of level one of a given weight is finite dimensional,
over a field in which `6` is invertible. -/
theorem finite_arithmeticForms_one (h6 : (6 : K) ≠ 0) (k : ℤ) :
    Module.Finite K (arithmeticForms K 1 k) :=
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

/-- **Arithmetic cusp forms of level one are `Δ` times arithmetic modular forms** of weight smaller
by `12`, over every field. -/
theorem isArithmeticCuspForm_one_iff_exists_eq_Δ_mul
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A} :
    IsArithmeticCuspForm k f ↔ ∃ g : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A,
      IsArithmeticForm (k - 12) g ∧ f = (fun _ X ↦ X.curve.Δ) * g := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := (isUnit_fun_Δ K 1).dvd (a := f)
    have hg : IsWeakArithmeticForm (k - 12) g := by
      rw [← isWeakArithmeticForm_Δ_pow_mul_iff (n := 1)]
      simpa using hf.toIsWeakArithmeticForm
    refine ⟨g, hg.isArithmeticForm_one_iff_zero_le_orderTop.mpr ?_, rfl⟩
    -- `Δ(q)` has order `1`, so `g` has no pole if `Δ g` vanishes at the cusp
    have h := hf.toIsWeakArithmeticForm.isArithmeticCuspForm_one_iff_zero_lt_orderTop.mp hf
    have hΔ : HahnSeries.orderTop (tateCurveLaurent K).Δ ≤ (1 : ℤ) :=
      HahnSeries.orderTop_le_of_coeff_ne_zero <| by
        rw [tateCurveLaurent_Δ, ← Nat.cast_one, HahnSeries.ofPowerSeries_apply_coeff]
        simp [PowerSeries.coeff_map, coeff_one_tateCurve_Δ]
    rw [Pi.mul_apply, Pi.mul_apply, ofCurve_curve, HahnSeries.orderTop_mul] at h
    have h1 := h.trans_le (add_le_add_left hΔ _)
    generalize HahnSeries.orderTop (g (.of K K⸨X⸩) (ofCurve (tateCurveLaurent K))) = m at h1 ⊢
    cases m with
    | top => exact le_top
    | coe m =>
      norm_cast at h1 ⊢
      omega
  · rintro ⟨g, hg, rfl⟩
    simpa using isArithmeticCuspForm_Δ.mul hg

/-- The arithmetic cusp forms of level one and weight `k` are the image of the arithmetic modular
forms of weight `k - 12` under multiplication by `Δ`, over every field. -/
theorem arithmeticCuspForms_one_eq_map (k : ℤ) :
    arithmeticCuspForms K 1 k =
      (arithmeticForms K 1 (k - 12)).map (LinearMap.mulLeft K (fun _ X ↦ X.curve.Δ)) := by
  ext f
  rw [mem_arithmeticCuspForms, isArithmeticCuspForm_one_iff_exists_eq_Δ_mul]
  simp [eq_comm]

/-- **Multiplication by `Δ`** identifies the arithmetic modular forms of level one and weight
`k - 12` with the arithmetic cusp forms of level one and weight `k`, over every field. -/
noncomputable def arithmeticCuspFormsOneEquiv (k : ℤ) :
    arithmeticForms K 1 (k - 12) ≃ₗ[K] arithmeticCuspForms K 1 k :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft K (fun _ X ↦ X.curve.Δ))
    (by simpa [Function.Injective] using (isUnit_fun_Δ K 1).mul_right_injective) _).trans
      (.ofEq _ _ (arithmeticCuspForms_one_eq_map k).symm)

@[simp]
theorem coe_arithmeticCuspFormsOneEquiv (g : arithmeticForms K 1 (k - 12)) :
    (arithmeticCuspFormsOneEquiv k g :
      ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A 1 → A) =
        (fun _ X ↦ X.curve.Δ) * g.val := by
  rw [arithmeticCuspFormsOneEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Submodule.coe_equivMapOfInjective_apply, LinearMap.mulLeft_apply]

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
  exact eval_ofCurve_tateCurveLaurent_injective (isUnit_iff_ne_zero.mpr h6).isRegular h

end Field

end TauCeti
