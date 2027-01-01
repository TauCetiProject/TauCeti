/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import TauCeti.AlgebraicGeometry.HyperellipticCurve.Smooth
public import TauCeti.AlgebraicGeometry.HyperellipticCurve.WeierstrassCurve
public import TauCeti.RingTheory.Valuation.Discrete.Order
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime

/-!
# Integral and minimal models of hyperelliptic curves over a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K`. A Weierstrass model
`y² + h(x) y = f(x)` of genus `g` over `K` is *integral* over `R` (`Model.IsIntegral`) when the
coefficients of `f` and `h` lie in `R`. Every model over `K` (indeed over the fraction field of any
valuation ring) is equivalent under `CoordChange K g` to an integral one, by scaling `y` alone
(`Model.exists_isIntegral`). An integral model has integral discriminant, and a change of
coordinates defined over `R` preserves both integrality and the discriminant valuation.

For an arbitrary `ℤᵐ⁰`-valued valuation `w` of `K`, the discriminant transformation law changes
`w.ord Δ` by `-4(2g+1) w.ord e + (2g+1)(2g+2) w.ord (det M)`, which is always a multiple of the
*valuation step* `valuationStep g = gcd(4(2g+1), (2g+1)(2g+2)) = 2(2g+1) gcd(2, g+1)` (so `12`,
`10`, `28` at `g = 1, 2, 3`), and every multiple is attained when `w` admits a uniformizer.

A model is *minimal* over `R` (`Model.IsMinimal`) when it is integral and no integral model in its
`CoordChange K g`-orbit has smaller discriminant valuation, stated division-free as the existence
of `r : R` with `(γ • W).Δ = algebraMap R K r * W.Δ`. Every model over `K` has a minimal model in
its orbit (`Model.exists_isMinimal`), and an integral model whose discriminant valuation is
strictly below `valuationStep g` (in particular, a unit discriminant) is already minimal. At genus
`1`, minimality agrees with Mathlib's `WeierstrassCurve.IsMinimal`
(`Model.isMinimal_ofWeierstrass_iff`), even though `WeierstrassCurve.VariableChange` is a proper
subgroup of `CoordChange K 1`: an integral coordinate change can be moved to fix `∞` by `SL₂(R)`,
its quadratic shear removed integrally, and any valuation drop pulled back to a `VariableChange`.

## Main definitions

* `TauCeti.HyperellipticCurve.valuationStep`: the discriminant valuation step
  `2 * (2 * g + 1) * Nat.gcd 2 (g + 1)`.
* `TauCeti.HyperellipticCurve.Model.IsIntegral`: a model over `K` whose coefficients lie in the
  image of `R`.
* `TauCeti.HyperellipticCurve.Model.integralModel`: a lift of an integral model to `Model R g`.
* `TauCeti.HyperellipticCurve.Model.IsMinimal`: an integral model minimizing the discriminant
  valuation among integral models in its `CoordChange K g`-orbit.

## Main results

* `valuationStep_eq_gcd`, `ord_Δ_smul`, `valuationStep_dvd_ord_Δ_smul_sub`,
  `exists_coordChange_ord_Δ_smul_eq`: the discriminant valuation step and its exact image.
* `Model.isIntegral_iff_exists_baseChange`, `Model.exists_isIntegral`: characterization and
  existence of integral models.
* `CoordChange.isIntegral_map_smul_iff`, `CoordChange.valuation_Δ_map_smul`: invariance of
  integrality and discriminant valuation under integral changes of coordinates.
* `Model.isMinimal_iff_valuation_le`, `Model.exists_isMinimal`,
  `Model.isMinimal_of_valuation_Δ_gt`, `Model.isMinimal_baseChange_of_not_pow_dvd_Δ`:
  characterization, existence, and sufficient criteria for minimal models.
* `Model.isMinimal_ofWeierstrass_iff`: agreement with Mathlib's `WeierstrassCurve.IsMinimal` at
  genus `1`.

## References

* P. Lockhart, *On the discriminant of a hyperelliptic curve*, Trans. Amer. Math. Soc. 342
  (1994), §1.
* Q. Liu, *Conducteur et discriminant minimal de courbes de genre 2*, Compositio Math. 94 (1994),
  51–79, §1.2.
* T. Dokchitser, V. Dokchitser, C. Maistret, A. Morgan, *Arithmetic of hyperelliptic curves over
  local fields*, Math. Ann. 385 (2023), Definition 1.21 and Remark 1.22.
-/

public section

open Polynomial

namespace TauCeti.HyperellipticCurve

/-! ### The discriminant valuation step -/

/-- The **discriminant valuation step** `N_g = 2(2g + 1) gcd(2, g + 1)`: the positive generator of
the subgroup of `ℤ` spanned by the exponents `4(2g + 1)` and `(2g + 1)(2g + 2)` in the
discriminant transformation law (`valuationStep_eq_gcd`). It equals `12`, `10`, `28` at
`g = 1, 2, 3`. -/
def valuationStep (g : ℕ) : ℕ :=
  2 * (2 * g + 1) * Nat.gcd 2 (g + 1)

theorem valuationStep_def (g : ℕ) :
    valuationStep g = 2 * (2 * g + 1) * Nat.gcd 2 (g + 1) :=
  (rfl)

/-- `valuationStep g` equals `gcd(4(2g + 1), (2g + 1)(2g + 2))`. -/
theorem valuationStep_eq_gcd (g : ℕ) :
    valuationStep g = Nat.gcd (4 * (2 * g + 1)) ((2 * g + 1) * (2 * g + 2)) := by
  rw [valuationStep_def, show 4 * (2 * g + 1) = (2 * (2 * g + 1)) * 2 by ring,
    show (2 * g + 1) * (2 * g + 2) = (2 * (2 * g + 1)) * (g + 1) by ring, Nat.gcd_mul_left]

theorem valuationStep_pos (g : ℕ) : 0 < valuationStep g := by
  rw [valuationStep_def]
  exact Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_left _ (by omega))

@[simp]
theorem valuationStep_one : valuationStep 1 = 12 := by
  simp [valuationStep_def]

@[simp]
theorem valuationStep_two : valuationStep 2 = 10 := by
  simp [valuationStep_def]

@[simp]
theorem valuationStep_three : valuationStep 3 = 28 := by
  simp [valuationStep_def]

section Valuation

open scoped WithZero

variable {K : Type*} [Field K] {g : ℕ}

/-- **Effect of a change of coordinates on the additive discriminant valuation.** For any
`ℤᵐ⁰`-valued valuation `w` of `K` and any smooth model `W`, acting by `γ = (M, e, t)` adds
`-4(2g + 1) w.ord e + (2g + 1)(2g + 2) w.ord (det M)` to `w.ord W.Δ`. -/
theorem ord_Δ_smul (w : Valuation K ℤᵐ⁰) (γ : CoordChange K g) (W : Model K g) [W.IsSmooth] :
    w.ord (γ • W).Δ =
      w.ord W.Δ - 4 * (2 * g + 1) * w.ord (γ.e : K) +
        (2 * g + 1) * (2 * g + 2) * w.ord (γ.M : Matrix (Fin 2) (Fin 2) K).det := by
  have hdet : (γ.M : Matrix (Fin 2) (Fin 2) K).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp γ.M.isUnit).ne_zero
  have he : ((γ.e⁻¹ : Kˣ) : K) ≠ 0 := (γ.e⁻¹).ne_zero
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  rw [CoordChange.Δ_smul,
    Valuation.ord_mul w (w.ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hdet)))
      (w.ne_zero_iff.mpr hΔ),
    Valuation.ord_mul w (w.ne_zero_iff.mpr (pow_ne_zero _ he))
      (w.ne_zero_iff.mpr (pow_ne_zero _ hdet)),
    Valuation.ord_pow, Valuation.ord_pow, Units.val_inv_eq_inv_val, Valuation.ord_inv]
  push_cast
  ring

/-- Every change of coordinates shifts the additive discriminant valuation of a smooth model by a
multiple of `valuationStep g`. -/
theorem valuationStep_dvd_ord_Δ_smul_sub (w : Valuation K ℤᵐ⁰) (γ : CoordChange K g)
    (W : Model K g) [W.IsSmooth] :
    (valuationStep g : ℤ) ∣ w.ord (γ • W).Δ - w.ord W.Δ := by
  rw [ord_Δ_smul, valuationStep_eq_gcd]
  have hd₁ : (Nat.gcd (4 * (2 * g + 1)) ((2 * g + 1) * (2 * g + 2)) : ℤ) ∣ 4 * (2 * g + 1) := by
    exact_mod_cast Nat.gcd_dvd_left (4 * (2 * g + 1)) ((2 * g + 1) * (2 * g + 2))
  have hd₂ : (Nat.gcd (4 * (2 * g + 1)) ((2 * g + 1) * (2 * g + 2)) : ℤ) ∣
      (2 * g + 1) * (2 * g + 2) := by
    exact_mod_cast Nat.gcd_dvd_right (4 * (2 * g + 1)) ((2 * g + 1) * (2 * g + 2))
  rw [show w.ord W.Δ - 4 * (2 * g + 1) * w.ord (γ.e : K) +
      (2 * g + 1) * (2 * g + 2) * w.ord (γ.M : Matrix (Fin 2) (Fin 2) K).det - w.ord W.Δ =
      (2 * g + 1) * (2 * g + 2) * w.ord (γ.M : Matrix (Fin 2) (Fin 2) K).det -
        4 * (2 * g + 1) * w.ord (γ.e : K) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hd₂ _) (dvd_mul_of_dvd_left hd₁ _)

/-- If `w` admits a uniformizer (an element of order `1`), every integer multiple of
`valuationStep g` is realized as a discriminant valuation shift by a change of coordinates. -/
theorem exists_coordChange_ord_Δ_smul_eq (w : Valuation K ℤᵐ⁰) (hw : ∃ π : K, w.ord π = 1)
    (W : Model K g) [W.IsSmooth] (k : ℤ) :
    ∃ γ : CoordChange K g, w.ord (γ • W).Δ = w.ord W.Δ + k * valuationStep g := by
  obtain ⟨π, hπ⟩ := hw
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  let u : Kˣ := Units.mk0 π hπ0
  let A : ℕ := 4 * (2 * g + 1)
  let B : ℕ := (2 * g + 1) * (2 * g + 2)
  let a : ℤ := -(k * Nat.gcdA A B)
  let b : ℤ := k * Nat.gcdB A B
  let M : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![((u ^ b : Kˣ) : K), 0; 0, 1]
    (by simp [Matrix.det_fin_two])
  refine ⟨⟨M, u ^ a, 0, by simp⟩, ?_⟩
  rw [ord_Δ_smul]
  have hdet : (M : Matrix (Fin 2) (Fin 2) K).det = ((u ^ b : Kˣ) : K) := by
    simp [M, Matrix.det_fin_two]
  have he_ord : w.ord ((u ^ a : Kˣ) : K) = a := by
    rw [Units.val_zpow_eq_zpow_val, Valuation.ord_zpow, show (u : K) = π from rfl, hπ, mul_one]
  have hdet_ord : w.ord (M : Matrix (Fin 2) (Fin 2) K).det = b := by
    rw [hdet, Units.val_zpow_eq_zpow_val, Valuation.ord_zpow, show (u : K) = π from rfl, hπ,
      mul_one]
  rw [he_ord, hdet_ord, valuationStep_eq_gcd]
  have hbez := Nat.gcd_eq_gcd_ab A B
  dsimp only [A, B, a, b] at hbez ⊢
  push_cast at hbez ⊢
  linear_combination -k * hbez

end Valuation

/-! ### Integral models -/

namespace Model

section Integral

variable (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K] {g : ℕ}

/-- A model over `K` is **integral** over `R` when every coefficient of `f` and `h` lies in the
image of `algebraMap R K`. -/
@[mk_iff]
class IsIntegral (W : Model K g) : Prop where
  /-- Every coefficient of `f` lies in `R`. -/
  f_coeff_mem : ∀ i, W.f.coeff i ∈ (algebraMap R K).range
  /-- Every coefficient of `h` lies in `R`. -/
  h_coeff_mem : ∀ i, W.h.coeff i ∈ (algebraMap R K).range

/-- A model over `K` is integral over `R` if and only if it is the base change of a model over
`R`. -/
theorem isIntegral_iff_exists_baseChange (W : Model K g) :
    W.IsIntegral R ↔ ∃ W₀ : Model R g, W₀.baseChange K = W := by
  constructor
  · intro hW
    obtain ⟨f₀, hfmap, hfdeg⟩ := exists_natDegree_eq_of_mem_lifts
      ((lifts_iff_coeff_lifts W.f).mpr hW.f_coeff_mem)
    obtain ⟨h₀, hhmap, hhdeg⟩ := exists_natDegree_eq_of_mem_lifts
      ((lifts_iff_coeff_lifts W.h).mpr hW.h_coeff_mem)
    exact ⟨⟨f₀, h₀, hfdeg.trans_le W.natDegree_f_le, hhdeg.trans_le W.natDegree_h_le⟩,
      by ext : 1 <;> simpa [baseChange] using ‹_›⟩
  · rintro ⟨W₀, rfl⟩
    refine ⟨fun i ↦ ⟨W₀.f.coeff i, ?_⟩, fun i ↦ ⟨W₀.h.coeff i, ?_⟩⟩ <;> simp

/-- Every base change of a model over `R` is integral over `R`. -/
instance isIntegral_baseChange (W₀ : Model R g) : (W₀.baseChange K).IsIntegral R :=
  (isIntegral_iff_exists_baseChange R _).mpr ⟨W₀, rfl⟩

/-- An integral lift of an integral model to `Model R g`. When `algebraMap R K` is injective, it
is unique. -/
noncomputable def integralModel (W : Model K g) [hW : W.IsIntegral R] : Model R g :=
  ((isIntegral_iff_exists_baseChange R W).mp hW).choose

@[simp]
theorem baseChange_integralModel (W : Model K g) [hW : W.IsIntegral R] :
    (W.integralModel R).baseChange K = W :=
  ((isIntegral_iff_exists_baseChange R W).mp hW).choose_spec

theorem map_integralModel_Δ (W : Model K g) [W.IsIntegral R] :
    algebraMap R K (W.integralModel R).Δ = W.Δ := by
  rw [← map_Δ, show (W.integralModel R).map (algebraMap R K) = W from baseChange_integralModel R W]

/-- The discriminant of an integral model lies in the image of `algebraMap R K`. -/
theorem Δ_mem_range_of_isIntegral (W : Model K g) [W.IsIntegral R] :
    W.Δ ∈ (algebraMap R K).range :=
  ⟨(W.integralModel R).Δ, map_integralModel_Δ R W⟩

/-- The genus-one model of a Weierstrass curve is integral over `R` if and only if the Weierstrass
curve is integral over `R` in Mathlib's sense. -/
theorem isIntegral_ofWeierstrass_iff (E : WeierstrassCurve K) :
    (ofWeierstrass E).IsIntegral R ↔ WeierstrassCurve.IsIntegral R E := by
  constructor
  · intro h
    refine WeierstrassCurve.isIntegral_of_exists_lift R ?_ ?_ ?_ ?_ ?_
    · simpa [coeff_C, coeff_X] using h.h_coeff_mem 1
    · simpa [coeff_C, coeff_X_pow] using h.f_coeff_mem 2
    · simpa [coeff_C, coeff_X] using h.h_coeff_mem 0
    · simpa [coeff_C, coeff_X_pow] using h.f_coeff_mem 1
    · simpa [coeff_C, coeff_X_pow] using h.f_coeff_mem 0
  · intro h
    rw [isIntegral_iff_exists_baseChange]
    exact ⟨ofWeierstrass (E.integralModel R), by
      rw [baseChange, map_ofWeierstrass]
      exact congrArg ofWeierstrass (WeierstrassCurve.baseChange_integralModel_eq R E)⟩

end Integral

end Model

namespace CoordChange

variable (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K] {g : ℕ}

/-- An integral change of coordinates preserves integrality of models. -/
theorem isIntegral_map_smul (γ : CoordChange R g) {W : Model K g} [hW : W.IsIntegral R] :
    (map (algebraMap R K) γ • W).IsIntegral R := by
  rw [Model.isIntegral_iff_exists_baseChange]
  exact ⟨γ • W.integralModel R, by
    rw [Model.baseChange, map_smul, ← Model.baseChange, Model.baseChange_integralModel]⟩

/-- An integral change of coordinates preserves integrality in both directions. -/
@[simp]
theorem isIntegral_map_smul_iff (γ : CoordChange R g) (W : Model K g) :
    (map (algebraMap R K) γ • W).IsIntegral R ↔ W.IsIntegral R := by
  refine ⟨fun h ↦ ?_, fun h ↦ @isIntegral_map_smul R _ K _ _ g γ W h⟩
  have := @isIntegral_map_smul R _ K _ _ g γ⁻¹ (map (algebraMap R K) γ • W) h
  simpa [map_inv] using this

end CoordChange

namespace Model

section ExistsIntegral

variable (R : Type*) [CommRing R] [IsDomain R] [ValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {g : ℕ}

/-- Scaling `y` by `a` multiplies `f` by `a⁻²` and `h` by `a⁻¹`, preserving the degree bounds. -/
private theorem isIntegral_scaleY_of_val_le {W : Model K g} {a : K} (ha : a ≠ 0)
    (h1 : 1 ≤ ValuationRing.valuation R K a)
    (hf : ∀ i ∈ Finset.range (2 * g + 3),
      ValuationRing.valuation R K (W.f.coeff i) ≤ ValuationRing.valuation R K a)
    (hh : ∀ j ∈ Finset.range (g + 2),
      ValuationRing.valuation R K (W.h.coeff j) ≤ ValuationRing.valuation R K a) :
    ((⟨1, Units.mk0 a ha, 0, by simp⟩ : CoordChange K g) • W).IsIntegral R := by
  let γ : CoordChange K g := ⟨1, Units.mk0 a ha, 0, by simp⟩
  have hM : (γ.M : Matrix (Fin 2) (Fin 2) K) = 1 := rfl
  have hsq : ValuationRing.valuation R K a ≤ ValuationRing.valuation R K a ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_left h1 (zero_le (a := ValuationRing.valuation R K a))
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [CoordChange.smul_f, hM, homogSubst_one _ W.natDegree_f_le]
    have ht : γ.t = 0 := rfl
    rw [ht]
    simp only [zero_pow two_ne_zero, sub_zero, mul_zero, ← C_pow, coeff_C_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    by_cases hi : i < 2 * g + 3
    · refine (ValuationRing.mem_integer_iff R K _).mp ((Valuation.mem_integer_iff _ _).mpr ?_)
      simp only [map_mul, map_pow, map_inv₀]
      rw [inv_pow]
      exact inv_mul_le_one_of_le₀ ((hf i (Finset.mem_range.mpr hi)).trans hsq) zero_le
    · rw [coeff_eq_zero_of_natDegree_lt (by linarith [W.natDegree_f_le]), mul_zero]
      exact ⟨0, map_zero _⟩
  · rw [CoordChange.smul_h, hM, homogSubst_one _ W.natDegree_h_le]
    have ht : γ.t = 0 := rfl
    rw [ht]
    simp only [mul_zero, zero_add, coeff_C_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    by_cases hj : j < g + 2
    · refine (ValuationRing.mem_integer_iff R K _).mp ((Valuation.mem_integer_iff _ _).mpr ?_)
      simp only [map_mul, map_inv₀]
      exact inv_mul_le_one_of_le₀ (hh j (Finset.mem_range.mpr hj)) zero_le
    · rw [coeff_eq_zero_of_natDegree_lt (by linarith [W.natDegree_h_le]), mul_zero]
      exact ⟨0, map_zero _⟩

/-- **Every model over the fraction field of a valuation ring is equivalent to an integral model**
by scaling `y` alone (`(1, u, 0)`). -/
theorem exists_isIntegral (W : Model K g) :
    ∃ γ : CoordChange K g, (γ • W).IsIntegral R := by
  classical
  let coeffs : Finset K :=
    (Finset.range (2 * g + 3)).image W.f.coeff ∪ (Finset.range (g + 2)).image W.h.coeff
  have hne : coeffs.Nonempty := ⟨W.f.coeff 0, by
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))⟩
  obtain ⟨a, _, ha_max⟩ :=
    Finset.exists_max_image coeffs (ValuationRing.valuation R K) hne
  by_cases ha1 : ValuationRing.valuation R K a ≤ 1
  · refine ⟨1, ?_⟩
    rw [one_smul]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hi : i < 2 * g + 3
      · refine (ValuationRing.mem_integer_iff R K _).mp ((Valuation.mem_integer_iff _ _).mpr ?_)
        refine (ha_max _ ?_).trans ha1
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
      · rw [coeff_eq_zero_of_natDegree_lt (by have := W.natDegree_f_le; omega)]
        exact ⟨0, map_zero _⟩
    · by_cases hj : j < g + 2
      · refine (ValuationRing.mem_integer_iff R K _).mp ((Valuation.mem_integer_iff _ _).mpr ?_)
        refine (ha_max _ ?_).trans ha1
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
      · rw [coeff_eq_zero_of_natDegree_lt (by have := W.natDegree_h_le; omega)]
        exact ⟨0, map_zero _⟩
  · have h1 : 1 ≤ ValuationRing.valuation R K a := le_of_not_ge ha1
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha1
    refine ⟨⟨1, Units.mk0 a ha0, 0, by simp⟩,
      isIntegral_scaleY_of_val_le R ha0 h1 ?_ ?_⟩
    · intro i hi
      exact ha_max _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
    · intro j hj
      exact ha_max _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))

end ExistsIntegral

end Model

/-! ### Minimal models over a discrete valuation ring -/

section DVR

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
open scoped WithZero

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {g : ℕ}

/-- The discriminant of an integral model over a discrete valuation ring has valuation at most
`1`. -/
theorem Model.valuation_Δ_le_one_of_isIntegral (W : Model K g) [W.IsIntegral R] :
    valuation K (maximalIdeal R) W.Δ ≤ 1 := by
  rw [← Model.map_integralModel_Δ R W]
  exact valuation_le_one (maximalIdeal R) _

/-- An integral change of coordinates leaves the discriminant valuation unchanged. -/
@[simp]
theorem CoordChange.valuation_Δ_map_smul (γ : CoordChange R g) (W : Model K g) :
    valuation K (maximalIdeal R) (map (algebraMap R K) γ • W).Δ =
      valuation K (maximalIdeal R) W.Δ := by
  have hval_unit (u : Rˣ) : valuation K (maximalIdeal R) (algebraMap R K u) = 1 :=
    (maximalIdeal R).valuation_eq_one_iff_notMem.mpr (IsLocalRing.notMem_maximalIdeal.mpr u.isUnit)
  have hdet : IsUnit (γ.M : Matrix (Fin 2) (Fin 2) R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp γ.M.isUnit
  have hdet_val :
      valuation K (maximalIdeal R)
        (((map (algebraMap R K) γ).M : Matrix (Fin 2) (Fin 2) K).det) = 1 := by
    have hdet_eq :
        (((map (algebraMap R K) γ).M : Matrix (Fin 2) (Fin 2) K).det) =
          algebraMap R K (γ.M : Matrix (Fin 2) (Fin 2) R).det := by
      rw [map_M, Matrix.GeneralLinearGroup.val_map_apply, RingHom.map_det]
      rfl
    rw [hdet_eq]
    exact (maximalIdeal R).valuation_eq_one_iff_notMem.mpr
      (IsLocalRing.notMem_maximalIdeal.mpr hdet)
  rw [Δ_smul, map_mul, map_mul, map_pow, map_pow, hdet_val, one_pow, mul_one]
  simp only [map_e, Units.val_inv_eq_inv_val, map_inv₀,
    show ((Units.map (algebraMap R K : R →* K) γ.e : Kˣ) : K) = algebraMap R K γ.e from rfl,
    hval_unit, inv_one, one_pow, one_mul]

namespace Model

/-- A model over `K` is **minimal** over the discrete valuation ring `R` when it is integral and
every integral model in its `CoordChange K g`-orbit has discriminant divisible by `W.Δ` in `R`. -/
class IsMinimal (W : Model K g) : Prop extends IsIntegral R W where
  /-- Every integral coordinate change multiplies `Δ` by an element of `R`. -/
  minimal : ∀ γ : CoordChange K g, (γ • W).IsIntegral R →
    ∃ r : R, (γ • W).Δ = algebraMap R K r * W.Δ

/-- Minimality in terms of the multiplicative valuation: an integral model is minimal if and only
if its discriminant valuation is maximal among integral models in its `CoordChange K g`-orbit. -/
theorem isMinimal_iff_valuation_le (W : Model K g) :
    W.IsMinimal R ↔
      W.IsIntegral R ∧ ∀ γ : CoordChange K g, (γ • W).IsIntegral R →
        valuation K (maximalIdeal R) (γ • W).Δ ≤ valuation K (maximalIdeal R) W.Δ := by
  constructor
  · intro hW
    refine ⟨hW.toIsIntegral, fun γ hγ ↦ ?_⟩
    obtain ⟨r, hr⟩ := hW.minimal γ hγ
    rw [hr, map_mul]
    exact mul_le_of_le_one_left zero_le (valuation_le_one (maximalIdeal R) r)
  · rintro ⟨hW, hle⟩
    refine ⟨fun γ hγ ↦ ?_⟩
    by_cases hΔ : W.Δ = 0
    · refine ⟨0, ?_⟩
      simp [CoordChange.Δ_smul, hΔ]
    · have hdiv : valuation K (maximalIdeal R) ((γ • W).Δ / W.Δ) ≤ 1 := by
        rw [map_div₀]
        exact div_le_one_of_le₀ (hle γ hγ) zero_le
      obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hdiv
      refine ⟨r, ?_⟩
      rw [hr, div_mul_cancel₀ _ hΔ]

/-- Integral changes of coordinates preserve minimality. -/
@[simp]
theorem isMinimal_map_smul_iff (γ : CoordChange R g) (W : Model K g) :
    (CoordChange.map (algebraMap R K) γ • W).IsMinimal R ↔ W.IsMinimal R := by
  simp only [isMinimal_iff_valuation_le, CoordChange.isIntegral_map_smul_iff,
    CoordChange.valuation_Δ_map_smul]
  refine and_congr_right fun _ ↦ ⟨fun h δ hδ ↦ ?_, fun h δ hδ ↦ ?_⟩
  · have := h (δ * (CoordChange.map (algebraMap R K) γ)⁻¹) (by simpa [mul_smul] using hδ)
    simpa [mul_smul] using this
  · simpa [mul_smul] using h (δ * CoordChange.map (algebraMap R K) γ) (by simpa [mul_smul] using hδ)

/-- Two minimal models in the same `CoordChange K g`-orbit have equal discriminant valuation. -/
theorem valuation_Δ_eq_of_isMinimal_smul {W₁ W₂ : Model K g} [h₁ : W₁.IsMinimal R]
    [h₂ : W₂.IsMinimal R] (γ : CoordChange K g) (hγ : γ • W₁ = W₂) :
    valuation K (maximalIdeal R) W₂.Δ = valuation K (maximalIdeal R) W₁.Δ := by
  refine le_antisymm ?_ ?_
  · rw [← hγ]
    exact ((isMinimal_iff_valuation_le R W₁).mp h₁).2 γ (hγ ▸ h₂.toIsIntegral)
  · have hinv : γ⁻¹ • W₂ = W₁ := by rw [← hγ, inv_smul_smul]
    rw [← hinv]
    exact ((isMinimal_iff_valuation_le R W₂).mp h₂).2 γ⁻¹ (hinv ▸ h₁.toIsIntegral)

/-- Two minimal models in the same `CoordChange K g`-orbit have associated integral
discriminants. -/
theorem associated_integralModel_Δ_of_isMinimal_smul {W₁ W₂ : Model K g} [W₁.IsMinimal R]
    [W₂.IsMinimal R] (γ : CoordChange K g) (hγ : γ • W₁ = W₂) :
    Associated (W₁.integralModel R).Δ (W₂.integralModel R).Δ := by
  obtain ⟨u, hu⟩ := associated_of_valuation_eq W₁.Δ W₂.Δ
    (valuation_Δ_eq_of_isMinimal_smul R γ hγ).symm
  refine ⟨u, IsFractionRing.injective R K ?_⟩
  rw [map_mul, map_integralModel_Δ R W₁, map_integralModel_Δ R W₂]
  simpa [Units.smul_def, Algebra.smul_def, mul_comm] using hu

/-- An integral model attaining the same discriminant valuation as a minimal model in its orbit is
itself minimal. -/
theorem isMinimal_of_valuation_Δ_eq_of_isMinimal_smul {W₁ W₂ : Model K g} [h₁ : W₁.IsMinimal R]
    [h₂ : W₂.IsIntegral R] (γ : CoordChange K g) (hγ : γ • W₁ = W₂)
    (hval : valuation K (maximalIdeal R) W₂.Δ = valuation K (maximalIdeal R) W₁.Δ) :
    W₂.IsMinimal R := by
  rw [isMinimal_iff_valuation_le]
  refine ⟨h₂, fun δ hδ ↦ ?_⟩
  rw [hval, ← hγ, ← mul_smul]
  exact ((isMinimal_iff_valuation_le R W₁).mp h₁).2 (δ * γ) (by rwa [mul_smul, hγ])

/-- **Existence of minimal models.** Every model over the fraction field of a discrete valuation
ring is equivalent under `CoordChange K g` to a minimal model. -/
theorem exists_isMinimal (W : Model K g) :
    ∃ γ : CoordChange K g, (γ • W).IsMinimal R := by
  by_cases hΔ : W.Δ = 0
  · obtain ⟨γ, hγ⟩ := exists_isIntegral R W
    refine ⟨γ, ⟨fun δ _ ↦ ⟨0, ?_⟩⟩⟩
    simp [CoordChange.Δ_smul, hΔ]
  · let P : ℕ → Prop := fun n ↦
      ∃ (γ : CoordChange K g) (_ : (γ • W).IsIntegral R),
        addVal R ((γ • W).integralModel R).Δ = n
    have hne_of_int (γ : CoordChange K g) (hγ : (γ • W).IsIntegral R) :
        ((γ • W).integralModel R).Δ ≠ 0 := fun h0 ↦ by
      have hmap := congrArg (algebraMap R K) h0
      rw [map_zero, map_integralModel_Δ R (γ • W), CoordChange.Δ_smul] at hmap
      have hdet : ((γ.M : Matrix (Fin 2) (Fin 2) K).det) ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp γ.M.isUnit).ne_zero
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ γ.e⁻¹.ne_zero) (pow_ne_zero _ hdet)) hΔ hmap
    have hP : ∃ n, P n := by
      obtain ⟨γ, hγ⟩ := exists_isIntegral R W
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (addVal_eq_top_iff.not.mpr (hne_of_int γ hγ))
      exact ⟨n, γ, hγ, hn.symm⟩
    classical
    obtain ⟨γ, hγ, hmin⟩ := Nat.find_spec hP
    refine ⟨γ, (isMinimal_iff_valuation_le R (γ • W)).mpr ⟨hγ, fun δ hδ ↦ ?_⟩⟩
    have hδ' : ((δ * γ) • W).IsIntegral R := by rwa [mul_smul]
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
      (addVal_eq_top_iff.not.mpr (hne_of_int (δ * γ) hδ'))
    have hle : Nat.find hP ≤ m := Nat.find_min' hP ⟨δ * γ, hδ', hm.symm⟩
    rw [← map_integralModel_Δ R (δ • (γ • W)), ← map_integralModel_Δ R (γ • W)]
    rw [valuation_of_algebraMap, valuation_of_algebraMap,
      intValuation_maximalIdeal, intValuation_maximalIdeal, hmin,
      show addVal R ((δ • (γ • W)).integralModel R).Δ = m by simpa [mul_smul] using hm.symm]
    simp only [ENat.recTopCoe_natCast, ← WithZero.exp_eq_coe_ofAdd, WithZero.inv_exp,
      WithZero.exp_le_exp]
    omega

/-- **Sufficient criterion for minimality.** An integral model whose additive discriminant
valuation is strictly less than `valuationStep g` is minimal, because every change of coordinates
shifts the valuation by a multiple of `valuationStep g`. -/
theorem isMinimal_of_valuation_Δ_gt (W : Model K g) [hW : W.IsIntegral R]
    (hΔ : WithZero.exp (-(valuationStep g : ℤ)) < valuation K (maximalIdeal R) W.Δ) :
    W.IsMinimal R := by
  have hΔ0 : W.Δ ≠ 0 := fun h ↦ by
    simp [h] at hΔ
  have : W.IsSmooth := (isSmooth_iff_Δ_ne_zero W).mpr hΔ0
  rw [isMinimal_iff_valuation_le]
  refine ⟨hW, fun γ hγ ↦ ?_⟩
  let v := valuation K (maximalIdeal R)
  have hγ0 : (γ • W).Δ ≠ 0 :=
    ((CoordChange.isSmooth_smul_iff γ W).mpr inferInstance).isUnit.ne_zero
  have hW_lt : v.ord W.Δ < valuationStep g := by
    rw [← WithZero.exp_log (v.ne_zero_iff.mpr hΔ0), WithZero.exp_lt_exp] at hΔ
    rw [Valuation.ord_def]; omega
  have hγ_nonneg : 0 ≤ v.ord (γ • W).Δ := by
    have hle : v (γ • W).Δ ≤ 1 := valuation_Δ_le_one_of_isIntegral R (γ • W)
    rw [← WithZero.exp_log (v.ne_zero_iff.mpr hγ0), ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
    rw [Valuation.ord_def]; omega
  have hord_le : v.ord W.Δ ≤ v.ord (γ • W).Δ := by
    obtain ⟨m, hm⟩ := valuationStep_dvd_ord_Δ_smul_sub v γ W
    by_contra hlt
    have hm_neg : m < 0 := by nlinarith
    have : v.ord (γ • W).Δ < 0 := by nlinarith
    omega
  rw [← WithZero.exp_log (v.ne_zero_iff.mpr hγ0), ← WithZero.exp_log (v.ne_zero_iff.mpr hΔ0),
    WithZero.exp_le_exp]
  rw [Valuation.ord_def, Valuation.ord_def] at hord_le
  omega

/-- An integral model whose discriminant is a unit at the place is minimal. -/
theorem isMinimal_of_valuation_Δ_eq_one (W : Model K g) [W.IsIntegral R]
    (hΔ : valuation K (maximalIdeal R) W.Δ = 1) : W.IsMinimal R :=
  isMinimal_of_valuation_Δ_gt R W (by
    rw [hΔ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    exact_mod_cast (by have := valuationStep_pos g; omega : -(valuationStep g : ℤ) < 0))

/-- A model defined over `R` whose discriminant is not divisible by `ϖ ^ valuationStep g` is
minimal over `R`. -/
theorem isMinimal_baseChange_of_not_pow_dvd_Δ (W : Model R g) {ϖ : R} (hϖ : Irreducible ϖ)
    (h : ¬ ϖ ^ valuationStep g ∣ W.Δ) : (W.baseChange K).IsMinimal R := by
  refine isMinimal_of_valuation_Δ_gt R _ ?_
  have hΔ : W.Δ ≠ 0 := fun h₀ ↦ h (h₀ ▸ dvd_zero _)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (addVal_eq_top_iff.not.2 hΔ)
  have hlt : n < valuationStep g := by
    by_contra h'
    refine h (addVal_le_iff_dvd.1 ?_)
    rw [addVal_pow, addVal_uniformizer hϖ, ← hn, nsmul_one]
    exact_mod_cast not_lt.1 h'
  rw [baseChange, map_Δ, valuation_of_algebraMap, intValuation_maximalIdeal, ← hn,
    ENat.recTopCoe_natCast, ← WithZero.exp_eq_coe_ofAdd, WithZero.inv_exp, WithZero.exp_lt_exp]
  omega

/-! ### Comparison with Mathlib's `WeierstrassCurve.IsMinimal` at genus `1` -/

/-- For a matrix `M ∈ GL₂(K)`, there is a matrix `N ∈ SL₂(R)` such that the `(1, 0)` entry of
`M * N` vanishes (moving the preimage of `∞` back to `∞` integrally). -/
private theorem exists_sl2_mul_lowerLeft_eq_zero (M : GL (Fin 2) K) :
    ∃ N : GL (Fin 2) R,
      ((M * Matrix.GeneralLinearGroup.map (algebraMap R K) N : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
  let c : K := (M : Matrix (Fin 2) (Fin 2) K) 1 0
  let d : K := (M : Matrix (Fin 2) (Fin 2) K) 1 1
  by_cases hc : c = 0
  · exact ⟨1, by simpa [c] using hc⟩
  · by_cases hle : valuation K (maximalIdeal R) d ≤ valuation K (maximalIdeal R) c
    · obtain ⟨q, hq⟩ := IsDiscreteValuationRing.exists_lift_of_le_one
        (by rw [map_div₀]; exact div_le_one_of_le₀ hle zero_le :
          valuation K (maximalIdeal R) (d / c) ≤ 1)
      let N : GL (Fin 2) R := Matrix.GeneralLinearGroup.mk'' !![-q, -1; 1, 0]
        (by simp [Matrix.det_fin_two])
      refine ⟨N, ?_⟩
      simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.val_map_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
      rw [show (M : Matrix (Fin 2) (Fin 2) K) 1 0 = c from rfl,
        show (M : Matrix (Fin 2) (Fin 2) K) 1 1 = d from rfl,
        show (N : Matrix (Fin 2) (Fin 2) R) 0 0 = -q from rfl,
        show (N : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 from rfl,
        map_neg, map_one, mul_neg, mul_one, hq]
      field_simp [hc]
      ring
    · have hle' : valuation K (maximalIdeal R) c ≤ valuation K (maximalIdeal R) d :=
        le_of_not_ge hle
      have hd : d ≠ 0 := fun hd0 ↦ by rw [hd0, map_zero] at hle; exact hle zero_le
      obtain ⟨q, hq⟩ := IsDiscreteValuationRing.exists_lift_of_le_one
        (by rw [map_div₀]; exact div_le_one_of_le₀ hle' zero_le :
          valuation K (maximalIdeal R) (c / d) ≤ 1)
      let N : GL (Fin 2) R := Matrix.GeneralLinearGroup.mk'' !![1, 0; -q, 1]
        (by simp [Matrix.det_fin_two])
      refine ⟨N, ?_⟩
      simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.val_map_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
      rw [show (M : Matrix (Fin 2) (Fin 2) K) 1 0 = c from rfl,
        show (M : Matrix (Fin 2) (Fin 2) K) 1 1 = d from rfl,
        show (N : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 from rfl,
        show (N : Matrix (Fin 2) (Fin 2) R) 1 0 = -q from rfl,
        map_one, map_neg, mul_one, mul_neg, hq]
      field_simp [hd]
      ring

/-- In genus `1`, a coordinate change with Möbius part `[[a, b], [0, 1]]` sending a Weierstrass
curve to an integral model has its quadratic shear coefficient divisible by `e` in `R`. -/
private theorem exists_shear_lift_of_isIntegral {E : WeierstrassCurve K} {a b : K}
    (γ : CoordChange K 1)
    (hM : (γ.M : Matrix (Fin 2) (Fin 2) K) = !![a, b; 0, 1])
    (hint : (γ • ofWeierstrass E).IsIntegral R) :
    ∃ s : R, algebraMap R K s = -γ.t.coeff 2 / (γ.e : K) := by
  have hf4 : (γ • ofWeierstrass E).f.coeff 4 = -(γ.t.coeff 2 / (γ.e : K)) ^ 2 := by
    rw [CoordChange.smul_f, hM, homogSubst_eq_comp _ (ofWeierstrass E).natDegree_f_le,
      homogSubst_eq_comp _ (ofWeierstrass E).natDegree_h_le]
    have hFdeg : ((ofWeierstrass E).f.comp (C a * X + C b)).natDegree ≤ 3 := by
      simp only [ofWeierstrass_f, add_comp, mul_comp, pow_comp, C_comp, X_comp]
      compute_degree!
    have hHtdeg : ((ofWeierstrass E).h.comp (C a * X + C b) * γ.t).natDegree ≤ 3 := by
      refine natDegree_mul_le.trans ?_
      have hHdeg : ((ofWeierstrass E).h.comp (C a * X + C b)).natDegree ≤ 1 := by
        simp only [ofWeierstrass_h, add_comp, mul_comp, C_comp, X_comp]
        compute_degree!
      linarith [γ.natDegree_t_le]
    have ht2 : (γ.t ^ 2).coeff 4 = γ.t.coeff 2 ^ 2 := by
      simpa using coeff_pow_of_natDegree_le (m := 2) γ.natDegree_t_le
    simp only [coeff_C_mul, ← C_pow, coeff_sub,
      coeff_eq_zero_of_natDegree_lt (by omega :
        ((ofWeierstrass E).f.comp (C a * X + C b)).natDegree < 4),
      coeff_eq_zero_of_natDegree_lt (by omega :
        ((ofWeierstrass E).h.comp (C a * X + C b) * γ.t).natDegree < 4),
      ht2, Units.val_inv_eq_inv_val]
    ring
  obtain ⟨r, hr⟩ := hint.f_coeff_mem 4
  have hsq_mem : (-γ.t.coeff 2 / (γ.e : K)) ^ 2 = algebraMap R K (-r) := by
    rw [map_neg, hr, hf4]; ring
  exact IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 - C (-r), by monicity!, by simp [hsq_mem]⟩

/-- The `X³`-coefficient of `([[a, b], [0, 1]], e, t₁ X + t₀) • ofWeierstrass E` is `e⁻² a³`. -/
private theorem coeff_three_smul_ofWeierstrass (E : WeierstrassCurve K) {a b t₀ t₁ : K}
    (ha : a ≠ 0) (e : Kˣ) :
    ((⟨Matrix.GeneralLinearGroup.mk'' !![a, b; 0, 1] (by simp [Matrix.det_fin_two, ha]),
        e, C t₁ * X + C t₀, by compute_degree!⟩ : CoordChange K 1) • ofWeierstrass E).f.coeff 3 =
      (e : K)⁻¹ ^ 2 * a ^ 3 := by
  let γ : CoordChange K 1 :=
    ⟨Matrix.GeneralLinearGroup.mk'' !![a, b; 0, 1] (by simp [Matrix.det_fin_two, ha]),
      e, C t₁ * X + C t₀, by compute_degree!⟩
  have hM : (γ.M : Matrix (Fin 2) (Fin 2) K) = !![a, b; 0, 1] := rfl
  rw [CoordChange.smul_f, hM, homogSubst_eq_comp _ (ofWeierstrass E).natDegree_f_le,
    homogSubst_eq_comp _ (ofWeierstrass E).natDegree_h_le]
  simp only [Units.val_inv_eq_inv_val, ← C_pow, coeff_C_mul]
  have hsub1 : ((C t₁ * X + C t₀) ^ 2).natDegree < 3 := by compute_degree!
  have hsub2 : ((C E.a₁ * (C a * X + C b) + C E.a₃) * (C t₁ * X + C t₀)).natDegree < 3 := by
    compute_degree!
  have hlo : (C E.a₂ * (C a * X + C b) ^ 2 + C E.a₄ * (C a * X + C b) + C E.a₆).natDegree < 3 := by
    compute_degree!
  have hcube : (C a * X + C b) ^ 3 =
      C (a ^ 3) * X ^ 3 + C (3 * a ^ 2 * b) * X ^ 2 + C (3 * a * b ^ 2) * X + C (b ^ 3) := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [show (ofWeierstrass E).f.comp (C a * X + C b) =
        (C a * X + C b) ^ 3 + C E.a₂ * (C a * X + C b) ^ 2 + C E.a₄ * (C a * X + C b) + C E.a₆ by
        simp [ofWeierstrass_f],
      show (ofWeierstrass E).h.comp (C a * X + C b) = C E.a₁ * (C a * X + C b) + C E.a₃ by
        simp [ofWeierstrass_h],
      coeff_sub, coeff_sub, coeff_eq_zero_of_natDegree_lt hsub1,
      coeff_eq_zero_of_natDegree_lt hsub2, sub_zero, sub_zero,
      show (C a * X + C b) ^ 3 + C E.a₂ * (C a * X + C b) ^ 2 + C E.a₄ * (C a * X + C b) + C E.a₆ =
          (C a * X + C b) ^ 3 + (C E.a₂ * (C a * X + C b) ^ 2 + C E.a₄ * (C a * X + C b) + C E.a₆)
        by ring, coeff_add, coeff_eq_zero_of_natDegree_lt hlo, add_zero, hcube]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  rw [coeff_X_of_ne_one (by decide : 3 ≠ 1)]
  norm_num

/-- Extract integrality of a polynomial coefficient from the rescaled coefficient
`(w * c')⁻¹ ^ k * (p.coeff i * c' ^ i) ∈ R` when `v c' ≤ 1`, `v w = 1`, and `i ≤ k`. -/
private theorem val_coeff_le_one_of_diag_scale {p q : K[X]} {c' w : K} {k i : ℕ}
    (hc'0 : c' ≠ 0) (hw0 : w ≠ 0) (hi : i ≤ k)
    (hc' : valuation K (maximalIdeal R) c' ≤ 1)
    (hw : valuation K (maximalIdeal R) w = 1)
    (hcoeff : q.coeff i = (w * c')⁻¹ ^ k * (p.coeff i * c' ^ i))
    (hq : q.coeff i ∈ (algebraMap R K).range) :
    valuation K (maximalIdeal R) (p.coeff i) ≤ 1 := by
  have hsolve : p.coeff i = w ^ k * c' ^ (k - i) * q.coeff i := by
    rw [hcoeff]
    have hpow : c' ^ (k - i) * c' ^ i = c' ^ k := by rw [← pow_add, Nat.sub_add_cancel hi]
    calc p.coeff i
        = w ^ k * c' ^ k * ((w * c')⁻¹ ^ k * p.coeff i) := by
            rw [← mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (mul_ne_zero hw0 hc'0),
              one_pow, one_mul]
      _ = w ^ k * c' ^ (k - i) * ((w * c')⁻¹ ^ k * (p.coeff i * c' ^ i)) := by
            rw [← hpow]; ring
  obtain ⟨r, hr⟩ := hq
  rw [hsolve, ← hr, map_mul, map_mul, map_pow, map_pow, hw, one_pow, one_mul]
  exact mul_le_one (pow_le_one₀ zero_le hc') (valuation_le_one (maximalIdeal R) r)

/-- Scaling helper: if `C₀ = ([[c', 0], [0, 1]], w * c', 0)` with `v c' ≤ 1` and `v w = 1` carries
`ofWeierstrass E'` to an integral model, then `E'` is itself integral over `R`. -/
private theorem isIntegral_of_diag_scale {E' : WeierstrassCurve K} {c' w : K} (hc'0 : c' ≠ 0)
    (hw0 : w ≠ 0) (hc' : valuation K (maximalIdeal R) c' ≤ 1)
    (hw : valuation K (maximalIdeal R) w = 1)
    (hint : ((⟨Matrix.GeneralLinearGroup.mk'' !![c', 0; 0, 1] (by simp [Matrix.det_fin_two, hc'0]),
        Units.mk0 (w * c') (mul_ne_zero hw0 hc'0), 0, by simp⟩ : CoordChange K 1) •
      ofWeierstrass E').IsIntegral R) :
    WeierstrassCurve.IsIntegral R E' := by
  let C₀ : CoordChange K 1 :=
    ⟨Matrix.GeneralLinearGroup.mk'' !![c', 0; 0, 1] (by simp [Matrix.det_fin_two, hc'0]),
      Units.mk0 (w * c') (mul_ne_zero hw0 hc'0), 0, by simp⟩
  have hM : (C₀.M : Matrix (Fin 2) (Fin 2) K) = !![c', 0; 0, 1] := rfl
  have hf_val (i : ℕ) (hi : i ≤ 2) :
      valuation K (maximalIdeal R) ((ofWeierstrass E').f.coeff i) ≤ 1 := by
    refine val_coeff_le_one_of_diag_scale R hc'0 hw0 hi hc' hw ?_ (hint.f_coeff_mem i)
    rw [CoordChange.smul_f, hM, homogSubst_eq_comp _ (ofWeierstrass E').natDegree_f_le,
      show C₀.t = 0 from rfl, show C₀.e = Units.mk0 (w * c') (mul_ne_zero hw0 hc'0) from rfl]
    simp only [map_zero, add_zero, sub_zero, mul_zero, zero_pow two_ne_zero,
      Units.val_inv_eq_inv_val, Units.val_mk0, ← C_pow, coeff_C_mul, comp_C_mul_X_coeff]
  have hh_val (j : ℕ) (hj : j ≤ 1) :
      valuation K (maximalIdeal R) ((ofWeierstrass E').h.coeff j) ≤ 1 := by
    refine val_coeff_le_one_of_diag_scale R hc'0 hw0 hj hc' hw ?_ (hint.h_coeff_mem j)
    rw [CoordChange.smul_h, hM, homogSubst_eq_comp _ (ofWeierstrass E').natDegree_h_le,
      show C₀.t = 0 from rfl, show C₀.e = Units.mk0 (w * c') (mul_ne_zero hw0 hc'0) from rfl]
    simp only [map_zero, add_zero, zero_add, mul_zero, pow_one,
      Units.val_inv_eq_inv_val, Units.val_mk0, coeff_C_mul, comp_C_mul_X_coeff]
  refine WeierstrassCurve.isIntegral_of_exists_lift R ?_ ?_ ?_ ?_ ?_
  · exact IsDiscreteValuationRing.exists_lift_of_le_one
      (by simpa [coeff_C, coeff_X] using hh_val 1 le_rfl)
  · exact IsDiscreteValuationRing.exists_lift_of_le_one
      (by simpa [coeff_C, coeff_X_pow] using hf_val 2 le_rfl)
  · exact IsDiscreteValuationRing.exists_lift_of_le_one
      (by simpa [coeff_C, coeff_X] using hh_val 0 (by omega))
  · exact IsDiscreteValuationRing.exists_lift_of_le_one
      (by simpa [coeff_C, coeff_X_pow] using hf_val 1 (by omega))
  · exact IsDiscreteValuationRing.exists_lift_of_le_one
      (by simpa [coeff_C, coeff_X_pow] using hf_val 0 (by omega))

/-- Over a discrete valuation ring `R`, the image of a uniformizer in `K` has order `1`. -/
private theorem exists_ord_eq_one :
    ∃ π : K, (valuation K (maximalIdeal R)).ord π = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  refine ⟨algebraMap R K π, ?_⟩
  have hvπ : valuation K (maximalIdeal R) (algebraMap R K π) = WithZero.exp (-1 : ℤ) := by
    rw [valuation_of_algebraMap, intValuation_maximalIdeal, addVal_uniformizer hπ,
      ENat.recTopCoe_one, ← WithZero.exp_eq_coe_ofAdd, WithZero.inv_exp]; simp
  simp [Valuation.ord_def, hvπ]

/-- Algebraic factorization: for `c' = a / u²` and `w = e / (a * u)`, composing
`([[c', 0], [0, 1]], w * c', 0)` with `ofVariableChange (u, b, t₁ / a, t₀)` recovers
`([[a, b], [0, 1]], e, t₁ X + t₀)`. -/
private theorem diag_scale_mul_ofVariableChange {a b t₀ t₁ : K} (ha : a ≠ 0) (e u : Kˣ) :
    let c' : K := a / (u : K) ^ 2
    let w : K := (e : K) / (a * (u : K))
    let hc'0 : c' ≠ 0 := div_ne_zero ha (pow_ne_zero 2 u.ne_zero)
    let hw0 : w ≠ 0 := div_ne_zero e.ne_zero (mul_ne_zero ha u.ne_zero)
    (⟨Matrix.GeneralLinearGroup.mk'' !![c', 0; 0, 1] (by simp [Matrix.det_fin_two, hc'0]),
        Units.mk0 (w * c') (mul_ne_zero hw0 hc'0), 0, by simp⟩ : CoordChange K 1) *
      CoordChange.ofVariableChange ⟨u, b, t₁ / a, t₀⟩ =
    ⟨Matrix.GeneralLinearGroup.mk'' !![a, b; 0, 1] (by simp [Matrix.det_fin_two, ha]),
      e, C t₁ * X + C t₀, by compute_degree!⟩ := by
  intro c' w hc'0 hw0
  ext : 1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [c', Matrix.mul_apply, Fin.sum_univ_two, mul_div_cancel₀ _ (pow_ne_zero 2 u.ne_zero)]
  · ext
    simp only [CoordChange.mul_e, CoordChange.ofVariableChange_e, w, c',
      Units.val_mul, Units.val_mk0, Units.val_pow_eq_pow_val]
    field_simp [ha, u.ne_zero]
  · simp only [CoordChange.mul_t, CoordChange.ofVariableChange_t, mul_zero, zero_add]
    rw [show ((Matrix.GeneralLinearGroup.mk'' !![c', 0; 0, 1]
        (by simp [Matrix.det_fin_two, hc'0]) : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
        !![c', 0; 0, 1] from rfl, homogSubst_eq_comp _ (by compute_degree!)]
    simp only [map_zero, add_zero, add_comp, mul_comp, C_comp, X_comp]
    have : (t₁ / a) * (u : K) ^ 2 * c' = t₁ := by dsimp only [c']; field_simp [ha, u.ne_zero]
    rw [← mul_assoc, ← C_mul, this]

/-- When `v e < v a` and `v a³ ≤ v e²`, factor `([[a, b], [0, 1]], e, t₁ X + t₀)` through a
`VariableChange K` with `v u < 1` and a diagonal scaling `([[c', 0], [0, 1]], w * c', 0)` with
`v c' ≤ 1` and `v w = 1`. -/
private theorem exists_variableChange_factor_of_drop {a b t₀ t₁ : K} (ha : a ≠ 0) (e : Kˣ)
    (hlt : valuation K (maximalIdeal R) (e : K) < valuation K (maximalIdeal R) a)
    (ha3_le_e2 : valuation K (maximalIdeal R) a ^ 3 ≤ valuation K (maximalIdeal R) (e : K) ^ 2) :
    ∃ (vc : WeierstrassCurve.VariableChange K) (c' w : K) (hc'0 : c' ≠ 0) (hw0 : w ≠ 0),
      valuation K (maximalIdeal R) (vc.u : K) < 1 ∧
      valuation K (maximalIdeal R) c' ≤ 1 ∧
      valuation K (maximalIdeal R) w = 1 ∧
      (⟨Matrix.GeneralLinearGroup.mk'' !![c', 0; 0, 1] (by simp [Matrix.det_fin_two, hc'0]),
          Units.mk0 (w * c') (mul_ne_zero hw0 hc'0), 0, by simp⟩ : CoordChange K 1) *
        CoordChange.ofVariableChange vc =
      ⟨Matrix.GeneralLinearGroup.mk'' !![a, b; 0, 1] (by simp [Matrix.det_fin_two, ha]),
        e, C t₁ * X + C t₀, by compute_degree!⟩ := by
  let v := valuation K (maximalIdeal R)
  obtain ⟨π, hordπ⟩ := exists_ord_eq_one R (K := K)
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hordπ
  let m : ℤ := v.ord (e : K) - v.ord a
  have hm_pos : 0 < m := by
    rw [← WithZero.exp_log (v.ne_zero_iff.mpr e.ne_zero),
      ← WithZero.exp_log (v.ne_zero_iff.mpr ha), WithZero.exp_lt_exp] at hlt
    dsimp only [m]; rw [Valuation.ord_def, Valuation.ord_def]; omega
  have h3a_ge_2e : 2 * v.ord (e : K) ≤ 3 * v.ord a := by
    rw [← WithZero.exp_log (v.ne_zero_iff.mpr ha), ← WithZero.exp_log (v.ne_zero_iff.mpr e.ne_zero),
      ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_le_exp] at ha3_le_e2
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at ha3_le_e2
    rw [Valuation.ord_def, Valuation.ord_def]; omega
  let u : Kˣ := Units.mk0 π hπ0 ^ m
  have hu_ord : v.ord (u : K) = m := by
    rw [Units.val_zpow_eq_zpow_val, Valuation.ord_zpow,
      show (Units.mk0 π hπ0 : K) = π from rfl, hordπ, mul_one]
  refine ⟨⟨u, b, t₁ / a, t₀⟩, a / (u : K) ^ 2, (e : K) / (a * (u : K)),
    div_ne_zero ha (pow_ne_zero 2 u.ne_zero), div_ne_zero e.ne_zero (mul_ne_zero ha u.ne_zero),
    ?_, ?_, ?_, diag_scale_mul_ofVariableChange ha e u⟩
  · rw [← WithZero.exp_log (v.ne_zero_iff.mpr u.ne_zero), ← WithZero.exp_zero, WithZero.exp_lt_exp]
    rw [Valuation.ord_def] at hu_ord; omega
  · have : v.ord (a / (u : K) ^ 2) = v.ord a - 2 * m := by
      rw [Valuation.ord_div _ ha (pow_ne_zero 2 u.ne_zero), Valuation.ord_pow, hu_ord]
      push_cast; ring
    rw [← WithZero.exp_log (v.ne_zero_iff.mpr (div_ne_zero ha (pow_ne_zero 2 u.ne_zero))),
      ← WithZero.exp_zero, WithZero.exp_le_exp]
    rw [Valuation.ord_def] at this; omega
  · have : v.ord ((e : K) / (a * (u : K))) = v.ord (e : K) - (v.ord a + m) := by
      rw [Valuation.ord_div _ e.ne_zero (mul_ne_zero ha u.ne_zero),
        Valuation.ord_mul _ (v.ne_zero_iff.mpr ha) (v.ne_zero_iff.mpr u.ne_zero), hu_ord]
    rw [← WithZero.exp_log (v.ne_zero_iff.mpr (div_ne_zero e.ne_zero (mul_ne_zero ha u.ne_zero))),
      ← WithZero.exp_zero, WithZero.exp_inj]
    rw [Valuation.ord_def] at this; omega

/-- In genus `1`, a coordinate change with `M = [[a, b], [0, 1]]` and `deg t ≤ 1` carrying
`ofWeierstrass E` to an integral model cannot strictly decrease the discriminant valuation when
`E` is `WeierstrassCurve.IsMinimal R E`. -/
private theorem valuation_Δ_le_of_upperTriangular {E : WeierstrassCurve K}
    [hE : WeierstrassCurve.IsMinimal R E] {a b t₀ t₁ : K} (ha : a ≠ 0) (e : Kˣ)
    (hint : ((⟨Matrix.GeneralLinearGroup.mk'' !![a, b; 0, 1] (by simp [Matrix.det_fin_two, ha]),
        e, C t₁ * X + C t₀, by compute_degree!⟩ : CoordChange K 1) •
      ofWeierstrass E).IsIntegral R) :
    valuation K (maximalIdeal R)
        ((⟨Matrix.GeneralLinearGroup.mk'' !![a, b; 0, 1] (by simp [Matrix.det_fin_two, ha]),
          e, C t₁ * X + C t₀, by compute_degree!⟩ : CoordChange K 1) • ofWeierstrass E).Δ ≤
      valuation K (maximalIdeal R) E.Δ := by
  let v := valuation K (maximalIdeal R)
  by_cases hΔ0 : E.Δ = 0
  · simp [CoordChange.Δ_smul, Δ_ofWeierstrass, hΔ0]
  by_cases hle : v a ≤ v (e : K)
  · rw [CoordChange.Δ_smul, Δ_ofWeierstrass]
    simp only [Matrix.GeneralLinearGroup.val_mk'', Matrix.det_fin_two_of, mul_one, mul_zero,
      sub_zero, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
    refine mul_le_of_le_one_left zero_le ?_
    rw [← mul_pow]
    exact pow_le_one₀ zero_le (inv_mul_le_one_of_le₀ hle zero_le)
  have ha3_le_e2 : v a ^ 3 ≤ v (e : K) ^ 2 := by
    obtain ⟨r, hr⟩ := hint.f_coeff_mem 3
    have hval : v ((e : K)⁻¹ ^ 2 * a ^ 3) ≤ 1 := by
      rw [← coeff_three_smul_ofWeierstrass E ha e, ← hr]
      exact valuation_le_one (maximalIdeal R) r
    rw [map_mul, map_pow, map_pow, map_inv₀, inv_pow] at hval
    have he2_pos : 0 < v (e : K) ^ 2 := pow_pos (v.ne_zero_iff.mpr e.ne_zero).bot_lt 2
    rwa [inv_mul_le_iff₀ he2_pos, mul_one] at hval
  obtain ⟨vc, c', w, hc'0, hw0, hv_u_lt, hc'_le_one, hw_eq_one, hfac⟩ :=
    exists_variableChange_factor_of_drop R ha e (lt_of_not_ge hle) ha3_le_e2
  have hvc_int : WeierstrassCurve.IsIntegral R (vc • E) :=
    isIntegral_of_diag_scale R hc'0 hw0 hc'_le_one hw_eq_one
      (by rwa [ofWeierstrass_smul, ← mul_smul, hfac])
  have hdrop : v E.Δ < v (vc • E).Δ := by
    rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
    have hinv_gt : 1 < (v (vc.u : K))⁻¹ :=
      one_lt_inv_iff₀.mpr ⟨(v.ne_zero_iff.mpr vc.u.ne_zero).bot_lt, hv_u_lt⟩
    simpa using mul_lt_mul_of_pos_right (one_lt_pow₀ hinv_gt (by omega : 12 ≠ 0))
      (v.ne_zero_iff.mpr hΔ0).bot_lt
  have hle_aux : WeierstrassCurve.valuation_Δ_aux R E ≤
      WeierstrassCurve.valuation_Δ_aux R (vc • E) := by
    rw [← Subtype.coe_le_coe, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R E,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (vc • E)]
    exact hdrop.le
  have hmax_aux : WeierstrassCurve.valuation_Δ_aux R (vc • E) ≤
      WeierstrassCurve.valuation_Δ_aux R E := by
    simpa only [one_smul] using hE.val_Δ_maximal.2 hvc_int (by simpa only [one_smul] using hle_aux)
  have hmax : v (vc • E).Δ ≤ v E.Δ := by
    have := Subtype.coe_le_coe.mpr hmax_aux
    rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (vc • E),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R E] at this
  exact absurd hmax (not_le_of_gt hdrop)

/-- Normalize a genus-one coordinate change so that `M = [[a, b], [0, 1]]`, preserving
integrality and the discriminant valuation. -/
private theorem exists_upperTriangular_matrix {E : WeierstrassCurve K} (γ : CoordChange K 1)
    (hγ : (γ • ofWeierstrass E).IsIntegral R) :
    ∃ (γ₂ : CoordChange K 1) (a b : K), a ≠ 0 ∧
      (γ₂.M : Matrix (Fin 2) (Fin 2) K) = !![a, b; 0, 1] ∧
      (γ₂ • ofWeierstrass E).IsIntegral R ∧
      valuation K (maximalIdeal R) (γ₂ • ofWeierstrass E).Δ =
        valuation K (maximalIdeal R) (γ • ofWeierstrass E).Δ := by
  obtain ⟨N, hN⟩ := exists_sl2_mul_lowerLeft_eq_zero R γ.M
  let γ₁ : CoordChange K 1 := CoordChange.map (algebraMap R K) ⟨N, 1, 0, by simp⟩ * γ
  have hγ₁_c : (γ₁.M : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
    rw [show γ₁.M = γ.M * Matrix.GeneralLinearGroup.map (algebraMap R K) N by
      ext i j; simp [γ₁]]
    exact hN
  have hγ₁_d : (γ₁.M : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 0 := by
    have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp γ₁.M.isUnit).ne_zero
    rw [Matrix.det_fin_two, hγ₁_c, mul_zero, sub_zero] at hdet
    exact right_ne_zero_of_mul hdet
  let d : Kˣ := Units.mk0 ((γ₁.M : Matrix (Fin 2) (Fin 2) K) 1 1) hγ₁_d
  let γ₂ : CoordChange K 1 := γ₁ * CoordChange.scalar d⁻¹
  have hγ₂_smul : γ₂ • ofWeierstrass E = γ₁ • ofWeierstrass E := by
    rw [show γ₂ = γ₁ * CoordChange.scalar d⁻¹ from rfl, mul_smul, CoordChange.scalar_smul]
  have hγ₂_c : (γ₂.M : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
    rw [show γ₂.M = (CoordChange.scalar d⁻¹ : CoordChange K 1).M * γ₁.M from rfl,
      CoordChange.scalar_M, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_scalar]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hγ₁_c]
  have hγ₂_d : (γ₂.M : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := by
    rw [show γ₂.M = (CoordChange.scalar d⁻¹ : CoordChange K 1).M * γ₁.M from rfl,
      CoordChange.scalar_M, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_scalar]
    simp [Matrix.mul_apply, Fin.sum_univ_two, d, hγ₁_d]
  have hγ₂_a : (γ₂.M : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := by
    have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp γ₂.M.isUnit).ne_zero
    rw [Matrix.det_fin_two, hγ₂_c, hγ₂_d, mul_one, mul_zero, sub_zero] at hdet
    exact hdet
  refine ⟨γ₂, (γ₂.M : Matrix (Fin 2) (Fin 2) K) 0 0, (γ₂.M : Matrix (Fin 2) (Fin 2) K) 0 1,
    hγ₂_a, by ext i j; fin_cases i <;> fin_cases j <;> simp [hγ₂_c, hγ₂_d], ?_, ?_⟩
  · rw [hγ₂_smul, mul_smul]
    exact CoordChange.isIntegral_map_smul R ⟨N, 1, 0, by simp⟩ (hW := hγ)
  · rw [hγ₂_smul, mul_smul, CoordChange.valuation_Δ_map_smul]

/-- Normalize a genus-one coordinate change carrying `ofWeierstrass E` to an integral model so
that `M = [[a, b], [0, 1]]` and `deg t ≤ 1`, without changing integrality or `v(Δ)`. -/
private theorem exists_upperTriangular_of_isIntegral {E : WeierstrassCurve K} (γ : CoordChange K 1)
    (hγ : (γ • ofWeierstrass E).IsIntegral R) :
    ∃ (a b t₀ t₁ : K) (ha : a ≠ 0) (e : Kˣ),
      let γ' : CoordChange K 1 :=
        ⟨Matrix.GeneralLinearGroup.mk'' !![a, b; 0, 1] (by simp [Matrix.det_fin_two, ha]),
          e, C t₁ * X + C t₀, by compute_degree!⟩
      (γ' • ofWeierstrass E).IsIntegral R ∧
      valuation K (maximalIdeal R) (γ' • ofWeierstrass E).Δ =
        valuation K (maximalIdeal R) (γ • ofWeierstrass E).Δ := by
  obtain ⟨γ₂, a, b, ha, hγ₂_M, hγ₂_int, hγ₂_Δ⟩ := exists_upperTriangular_matrix R γ hγ
  obtain ⟨s, hs⟩ := exists_shear_lift_of_isIntegral R γ₂ hγ₂_M hγ₂_int
  let σ : CoordChange R 1 := ⟨1, 1, C s * X ^ 2, by compute_degree!⟩
  let γ₃ : CoordChange K 1 := CoordChange.map (algebraMap R K) σ * γ₂
  have hγ₃_int : (γ₃ • ofWeierstrass E).IsIntegral R := by
    rw [mul_smul]; exact CoordChange.isIntegral_map_smul R σ (hW := hγ₂_int)
  have hγ₃_Δ : valuation K (maximalIdeal R) (γ₃ • ofWeierstrass E).Δ =
      valuation K (maximalIdeal R) (γ • ofWeierstrass E).Δ := by
    rw [mul_smul, CoordChange.valuation_Δ_map_smul, hγ₂_Δ]
  have hγ₃_t : γ₃.t = C (γ₃.t.coeff 1) * X + C (γ₃.t.coeff 0) := by
    have ht2 : γ₃.t.coeff 2 = 0 := by
      have hmul_t : γ₃.t = C (γ₂.e : K) * (C (algebraMap R K s) * X ^ 2) + γ₂.t := by
        simp only [γ₃, σ, CoordChange.mul_t, CoordChange.map_t, CoordChange.map_M,
          Matrix.GeneralLinearGroup.map_one, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X]
        rw [show ((1 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = 1 from rfl,
          homogSubst_one _ γ₂.natDegree_t_le]
      rw [hmul_t, coeff_add, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow,
        ite_eq_left rfl, mul_one, hs]
      field_simp [γ₂.e.ne_zero]; ring
    rw [γ₃.t.as_sum_range' 3 (Nat.lt_succ_of_le γ₃.natDegree_t_le)]
    simp [Finset.sum_range_succ, ht2, ← C_mul_X_pow_eq_monomial]; ring
  have hγ₃_eq : γ₃ =
      ⟨Matrix.GeneralLinearGroup.mk'' !![a, b; 0, 1] (by simp [Matrix.det_fin_two, ha]),
        γ₃.e, C (γ₃.t.coeff 1) * X + C (γ₃.t.coeff 0), by compute_degree!⟩ := by
    ext : 1
    · ext i j; simp [γ₃, σ, hγ₂_M]
    · rfl
    · exact hγ₃_t
  exact ⟨a, b, _, _, ha, γ₃.e, hγ₃_eq ▸ hγ₃_int, hγ₃_eq ▸ hγ₃_Δ⟩

/-- **Genus-one minimality agrees with Mathlib.** A Weierstrass curve over `K` is minimal over a
discrete valuation ring `R` in the sense of `WeierstrassCurve.IsMinimal` if and only if its
genus-one model `ofWeierstrass E` is minimal in the sense of `Model.IsMinimal`. -/
theorem isMinimal_ofWeierstrass_iff (E : WeierstrassCurve K) :
    (ofWeierstrass E).IsMinimal R ↔ WeierstrassCurve.IsMinimal R E := by
  constructor
  · intro hmin
    have hE_int : WeierstrassCurve.IsIntegral R E :=
      (isIntegral_ofWeierstrass_iff R E).mp hmin.toIsIntegral
    refine ⟨⟨by simpa using hE_int, fun vc hvc _ ↦ ?_⟩⟩
    have hint : (CoordChange.ofVariableChange vc • ofWeierstrass E).IsIntegral R := by
      rw [← ofWeierstrass_smul]
      exact (isIntegral_ofWeierstrass_iff R (vc • E)).mpr hvc
    have hle := ((isMinimal_iff_valuation_le R (ofWeierstrass E)).mp hmin).2
      (CoordChange.ofVariableChange vc) hint
    have hle' : valuation K (maximalIdeal R) (vc • E).Δ ≤ valuation K (maximalIdeal R) E.Δ := by
      simpa [← ofWeierstrass_smul, Δ_ofWeierstrass] using hle
    have : WeierstrassCurve.IsIntegral R E := hE_int
    have : WeierstrassCurve.IsIntegral R (vc • E) := hvc
    dsimp only
    rw [one_smul, ← Subtype.coe_le_coe,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (vc • E),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R E]
    exact hle'
  · intro hE
    have : WeierstrassCurve.IsMinimal R E := hE
    rw [isMinimal_iff_valuation_le]
    refine ⟨(isIntegral_ofWeierstrass_iff R E).mpr inferInstance, fun γ hγ ↦ ?_⟩
    obtain ⟨a, b, t₀, t₁, ha, e, hint, hΔ⟩ := exists_upperTriangular_of_isIntegral R γ hγ
    rw [← hΔ, Δ_ofWeierstrass]
    exact valuation_Δ_le_of_upperTriangular R ha e hint

end Model

end DVR

/-! ### Examples -/

section Examples

open Model

/-- At genus `2`, scaling with `e = π⁻¹` turns `y² = x⁵ + π⁻¹` into the integral model
`y² = π² x⁵ + π`. -/
example (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ) :
    ((⟨1, (Units.mk0 (algebraMap R K ϖ)
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)))⁻¹, 0, by simp⟩ : CoordChange K 2) •
      (⟨X ^ 5 + C (algebraMap R K ϖ)⁻¹, 0, by compute_degree!, by simp⟩ :
        Model K 2)).IsIntegral R := by
  have hϖ0 : algebraMap R K ϖ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
  let γ : CoordChange K 2 := ⟨1, (Units.mk0 (algebraMap R K ϖ) hϖ0)⁻¹, 0, by simp⟩
  have hM : (γ.M : Matrix (Fin 2) (Fin 2) K) = 1 := rfl
  rw [isIntegral_iff_exists_baseChange]
  refine ⟨⟨C ϖ ^ 2 * X ^ 5 + C ϖ, 0, by compute_degree!, by simp⟩, ?_⟩
  ext : 1
  · rw [baseChange, map_f, CoordChange.smul_f, hM,
      homogSubst_one _ (by compute_degree! : (X ^ 5 + C (algebraMap R K ϖ)⁻¹ : K[X]).natDegree ≤ 6)]
    simp only [inv_inv, mul_zero, zero_pow two_ne_zero, sub_zero, Units.val_mk0,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, ← C_pow]
    rw [mul_add, ← C_mul]
    have hmul : algebraMap R K ϖ ^ 2 * (algebraMap R K ϖ)⁻¹ = algebraMap R K ϖ := by
      field_simp [hϖ0]
    rw [hmul, ← map_pow]
  · rw [baseChange, map_h, CoordChange.smul_h, hM]
    simp

/-- For `y² = x³ - x` over `ℤ`, the discriminant is `64`, so it is minimal at `5`. -/
example (v : IsDedekindDomain.HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(5 : ℤ)}) :
    ((ofWeierstrass (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℤ)).baseChange ℚ).IsMinimal
      (Localization.AtPrime v.asIdeal) := by
  have hΔ : (ofWeierstrass (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℤ)).Δ = 64 := by
    rw [Δ_ofWeierstrass]
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
  have hu : IsUnit (algebraMap ℤ (Localization.AtPrime v.asIdeal) 64) := by
    refine IsLocalization.map_units _ (⟨64, ?_⟩ : v.asIdeal.primeCompl)
    simp only [Ideal.mem_primeCompl_iff, hv, Ideal.mem_span_singleton]
    norm_num
  have hmap : ((ofWeierstrass (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℤ)).baseChange ℚ) =
      (((ofWeierstrass (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℤ)).baseChange
        (Localization.AtPrime v.asIdeal)).baseChange ℚ) := by
    ext : 1 <;> simp [baseChange, IsScalarTower.algebraMap_eq ℤ (Localization.AtPrime v.asIdeal) ℚ]
  rw [hmap]
  refine isMinimal_of_valuation_Δ_eq_one (Localization.AtPrime v.asIdeal) _ ?_
  rw [baseChange, map_Δ, baseChange, map_Δ, hΔ]
  exact (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr
    (IsLocalRing.notMem_maximalIdeal.mpr hu)

end Examples

end TauCeti.HyperellipticCurve
