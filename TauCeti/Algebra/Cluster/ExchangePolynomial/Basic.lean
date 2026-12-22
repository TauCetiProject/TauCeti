/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.GroupWithZero.Hom
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Exchange polynomials

An exchange polynomial consists of a positive specified degree and a finite coefficient vector
with unit endpoints. The coefficients need only form a commutative monoid with zero: reversal,
unit dilation and unit scaling do not use addition. This allows the same data to describe both
scalar exchange polynomials and coefficients realized by a merely multiplicative map.

When mutating at the direction `k` whose exchange polynomial is `H`, the endpoint dilation factor
`H.dilationFactor` is the unit by which the exchange polynomial of another direction `j`, of
degree `r j`, is dilated. Its integer argument is the divided matrix entry `B (row k) j / r j`,
not the undivided entry `B (row k) j`; this is the unscaled matrix entry of Chekhov–Shapiro and
Nakanishi. Reversal and negation of the divided entry invert this factor.

The coefficient transformations follow Chekhov–Shapiro, *Teichmüller spaces of Riemann surfaces
with orbifold points of arbitrary order and cluster variables*, §2.1, and Nakanishi,
*Structure of seeds in generalized cluster algebras*, Definition 2.2 and (2.5)–(2.6).
-/

public section

namespace TauCeti

/-- A positive-degree coefficient vector with unit constant and leading coefficients.
Coefficients above the specified degree are required to vanish. -/
structure ExchangePolynomial (K : Type*) [CommMonoidWithZero K] where
  /-- The specified positive degree. -/
  degree : ℕ
  degree_pos : 0 < degree
  /-- The coefficient function, extended by zero above the degree. -/
  coeff : ℕ → K
  coeff_eq_zero : ∀ i, degree < i → coeff i = 0
  isUnit_coeff_zero : IsUnit (coeff 0)
  isUnit_coeff_degree : IsUnit (coeff degree)

attribute [simp↓] ExchangePolynomial.degree_pos ExchangePolynomial.isUnit_coeff_zero
  ExchangePolynomial.isUnit_coeff_degree

namespace ExchangePolynomial

variable {K L M : Type*} [CommMonoidWithZero K] [CommMonoidWithZero L]
  [CommMonoidWithZero M]

/-- Construct an exchange polynomial from its finite coefficient vector and unit endpoints. -/
def ofCoefficients {n : ℕ} (hn : 0 < n) (a : Fin (n + 1) → K)
    (hzero : IsUnit (a 0)) (hlast : IsUnit (a (Fin.last n))) : ExchangePolynomial K where
  degree := n
  degree_pos := hn
  coeff i := if h : i ≤ n then a ⟨i, Nat.lt_succ_of_le h⟩ else 0
  coeff_eq_zero i hi := dite_eq_right (Nat.not_le.mpr hi)
  isUnit_coeff_zero := by simpa using hzero
  isUnit_coeff_degree := by simpa [Fin.last] using hlast

/-- The coefficient vector prescribes the degree. -/
@[simp]
theorem degree_ofCoefficients {n : ℕ} (hn : 0 < n) (a : Fin (n + 1) → K)
    (hzero : IsUnit (a 0)) (hlast : IsUnit (a (Fin.last n))) :
    (ofCoefficients hn a hzero hlast).degree = n :=
  (rfl)

/-- A coefficient within the degree is the corresponding entry of the vector. -/
@[simp]
theorem coeff_ofCoefficients {n : ℕ} (hn : 0 < n) (a : Fin (n + 1) → K)
    (hzero : IsUnit (a 0)) (hlast : IsUnit (a (Fin.last n))) (i : Fin (n + 1)) :
    (ofCoefficients hn a hzero hlast).coeff i = a i := by
  simp [ofCoefficients, Nat.le_of_lt_succ i.isLt]

@[simp↓] theorem degree_ne_zero (H : ExchangePolynomial K) : H.degree ≠ 0 :=
  H.degree_pos.ne'

/-- Over a nontrivial coefficient monoid the unit constant coefficient is nonzero. -/
@[simp↓] theorem coeff_zero_ne_zero [Nontrivial K] (H : ExchangePolynomial K) : H.coeff 0 ≠ 0 :=
  H.isUnit_coeff_zero.ne_zero

/-- Over a nontrivial coefficient monoid the unit highest coefficient is nonzero. -/
@[simp↓] theorem coeff_degree_ne_zero [Nontrivial K] (H : ExchangePolynomial K) :
    H.coeff H.degree ≠ 0 :=
  H.isUnit_coeff_degree.ne_zero

/-- Exchange polynomials are determined by their degrees and coefficients through those degrees. -/
@[ext]
theorem ext {H G : ExchangePolynomial K} (hd : H.degree = G.degree)
    (hc : ∀ i ≤ H.degree, H.coeff i = G.coeff i) : H = G := by
  have hc' : ∀ i, H.coeff i = G.coeff i := by
    intro i
    by_cases hi : i ≤ H.degree
    · exact hc i hi
    · rw [H.coeff_eq_zero i (by omega), G.coeff_eq_zero i (hd ▸ by omega)]
  cases H
  cases G
  simp_all [mk.injEq, funext_iff]

/-- Reversal reads the coefficient vector backwards. -/
def reverse (H : ExchangePolynomial K) : ExchangePolynomial K where
  degree := H.degree
  degree_pos := H.degree_pos
  coeff i := if i ≤ H.degree then H.coeff (H.degree - i) else 0
  coeff_eq_zero i hi := by simp [Nat.not_le.mpr hi]
  isUnit_coeff_zero := by simp
  isUnit_coeff_degree := by simp

@[simp] theorem degree_reverse (H : ExchangePolynomial K) : H.reverse.degree = H.degree :=
  (rfl)

@[simp] theorem coeff_reverse (H : ExchangePolynomial K) (i : ℕ) :
    H.reverse.coeff i = if i ≤ H.degree then H.coeff (H.degree - i) else 0 := (rfl)

@[simp] theorem reverse_reverse (H : ExchangePolynomial K) : H.reverse.reverse = H := by
  apply ext (by simp)
  intro i hi
  simp only [degree_reverse] at hi
  simp [hi, Nat.sub_sub_self hi]

@[simp] theorem reverse_inj {H G : ExchangePolynomial K} :
    H.reverse = G.reverse ↔ H = G := by
  constructor
  · intro h
    simpa using congrArg reverse h
  · exact congrArg reverse

/-- Dilating by `κ` replaces the formal variable `T` by `κ T`. -/
def dilate (H : ExchangePolynomial K) (κ : Kˣ) : ExchangePolynomial K where
  degree := H.degree
  degree_pos := H.degree_pos
  coeff i := (κ : K) ^ i * H.coeff i
  coeff_eq_zero i hi := by simp [H.coeff_eq_zero i hi]
  isUnit_coeff_zero := by simp
  isUnit_coeff_degree := (κ.isUnit.pow _).mul H.isUnit_coeff_degree

@[simp] theorem degree_dilate (H : ExchangePolynomial K) (κ : Kˣ) :
    (H.dilate κ).degree = H.degree := (rfl)

@[simp] theorem coeff_dilate (H : ExchangePolynomial K) (κ : Kˣ)
    (i : ℕ) :
    (H.dilate κ).coeff i = (κ : K) ^ i * H.coeff i := (rfl)

@[simp] theorem dilate_one (H : ExchangePolynomial K) : H.dilate 1 = H := by
  apply ext (by simp)
  simp

@[simp] theorem dilate_dilate (H : ExchangePolynomial K) (κ η : Kˣ) :
    (H.dilate κ).dilate η = H.dilate (η * κ) := by
  apply ext (by simp)
  simp [mul_pow, mul_assoc]

@[simp] theorem dilate_left_inj (κ : Kˣ) {H G : ExchangePolynomial K} :
    H.dilate κ = G.dilate κ ↔ H = G := by
  constructor
  · intro h
    apply ext (by simpa using congrArg degree h)
    intro i _hi
    have hi := congrArg (fun F => F.coeff i) h
    simp only [coeff_dilate] at hi
    exact κ.isUnit.pow i |>.mul_left_cancel hi
  · exact congrArg (fun F : ExchangePolynomial K => F.dilate κ)

/-- Scaling multiplies every coefficient by the same unit. -/
def scale (H : ExchangePolynomial K) (e : Kˣ) : ExchangePolynomial K where
  degree := H.degree
  degree_pos := H.degree_pos
  coeff i := (e : K) * H.coeff i
  coeff_eq_zero i hi := by simp [H.coeff_eq_zero i hi]
  isUnit_coeff_zero := e.isUnit.mul H.isUnit_coeff_zero
  isUnit_coeff_degree := e.isUnit.mul H.isUnit_coeff_degree

@[simp] theorem degree_scale (H : ExchangePolynomial K) (e : Kˣ) :
    (H.scale e).degree = H.degree := (rfl)

@[simp] theorem coeff_scale (H : ExchangePolynomial K) (e : Kˣ)
    (i : ℕ) : (H.scale e).coeff i = (e : K) * H.coeff i := (rfl)

@[simp] theorem scale_one (H : ExchangePolynomial K) : H.scale 1 = H := by
  apply ext (by simp)
  simp

@[simp] theorem scale_scale (H : ExchangePolynomial K) (e f : Kˣ) :
    (H.scale e).scale f = H.scale (f * e) := by
  apply ext (by simp)
  simp [mul_assoc]

@[simp] theorem scale_left_inj (e : Kˣ) {H G : ExchangePolynomial K} :
    H.scale e = G.scale e ↔ H = G := by
  constructor
  · intro h
    apply ext (by simpa using congrArg degree h)
    intro i _hi
    have hi := congrArg (fun F => F.coeff i) h
    simp only [coeff_scale] at hi
    exact e.isUnit.mul_left_cancel hi
  · exact congrArg (fun F : ExchangePolynomial K => F.scale e)

@[simp] theorem reverse_scale (H : ExchangePolynomial K) (e : Kˣ) :
    (H.scale e).reverse = H.reverse.scale e := by
  apply ext (by simp)
  intro i _hi
  by_cases hi : i ≤ H.degree <;> simp [hi]

/-- Dilation and scaling commute. -/
@[simp] theorem dilate_scale (H : ExchangePolynomial K) (κ e : Kˣ) :
    (H.scale e).dilate κ = (H.dilate κ).scale e := by
  apply ext (by simp)
  simp [mul_left_comm]

/-- Reversing a dilated polynomial inverts the dilation and introduces its degree power. -/
theorem reverse_dilate (H : ExchangePolynomial K) (κ : Kˣ) :
    (H.dilate κ).reverse = (H.reverse.dilate κ⁻¹).scale (κ ^ H.degree) := by
  apply ext (by simp)
  intro i hi
  simp only [degree_dilate, degree_reverse] at hi
  have hp : κ ^ H.degree * (κ⁻¹) ^ i = κ ^ (H.degree - i) := by
    rw [inv_pow, ← pow_sub κ hi]
  have hv := congrArg (fun u : Kˣ => (u : K)) hp
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hv
  simp only [coeff_reverse, degree_dilate, hi, ite_true, coeff_dilate,
    coeff_scale, Units.val_pow_eq_pow_val, ← mul_assoc, hv]

/-- Apply a zero-preserving multiplicative coefficient map, keeping the specified degree. -/
def map (H : ExchangePolynomial K) (f : K →*₀ L) : ExchangePolynomial L where
  degree := H.degree
  degree_pos := H.degree_pos
  coeff i := f (H.coeff i)
  coeff_eq_zero i hi := by simp [H.coeff_eq_zero i hi]
  isUnit_coeff_zero := H.isUnit_coeff_zero.map f
  isUnit_coeff_degree := H.isUnit_coeff_degree.map f

@[simp] theorem degree_map (H : ExchangePolynomial K) (f : K →*₀ L) :
    (H.map f).degree = H.degree := (rfl)

@[simp] theorem coeff_map (H : ExchangePolynomial K) (f : K →*₀ L)
    (i : ℕ) : (H.map f).coeff i = f (H.coeff i) := (rfl)

@[simp] theorem map_id (H : ExchangePolynomial K) : H.map (.id K) = H := by
  apply ext (by simp)
  simp

@[simp] theorem map_map (H : ExchangePolynomial K) (f : K →*₀ L) (g : L →*₀ M) :
    (H.map f).map g = H.map (g.comp f) := by
  apply ext (by simp)
  simp

@[simp] theorem map_reverse (H : ExchangePolynomial K) (f : K →*₀ L) :
    H.reverse.map f = (H.map f).reverse := by
  apply ext (by simp)
  intro i _hi
  by_cases hi : i ≤ H.degree <;> simp [hi]

@[simp] theorem map_dilate (H : ExchangePolynomial K) (f : K →*₀ L) (κ : Kˣ) :
    (H.dilate κ).map f = (H.map f).dilate (Units.map f.toMonoidHom κ) := by
  apply ext (by simp)
  simp

@[simp] theorem map_scale (H : ExchangePolynomial K) (f : K →*₀ L) (e : Kˣ) :
    (H.scale e).map f = (H.map f).scale (Units.map f.toMonoidHom e) := by
  apply ext (by simp)
  simp

/-- The binary exchange polynomial `1 + T`. -/
def binary : ExchangePolynomial K where
  degree := 1
  degree_pos := by decide
  coeff i := if i ≤ 1 then 1 else 0
  coeff_eq_zero i hi := by simp [Nat.not_le.mpr hi]
  isUnit_coeff_zero := by simp
  isUnit_coeff_degree := by simp

@[simp] theorem degree_binary : (binary : ExchangePolynomial K).degree = 1 := (rfl)

@[simp] theorem coeff_binary (i : ℕ) :
    (binary : ExchangePolynomial K).coeff i = if i ≤ 1 then 1 else 0 :=
  (rfl)

@[simp] theorem reverse_binary : (binary : ExchangePolynomial K).reverse = binary := by
  apply ext (by simp)
  intro i _hi
  by_cases hi : i ≤ 1 <;> simp [hi]

@[simp] theorem map_binary (f : K →*₀ L) : (binary : ExchangePolynomial K).map f = binary := by
  apply ext (by simp)
  intro i _hi
  by_cases hi : i ≤ 1 <;> simp [hi]

/-- The binomial `1 + y T` with unit linear coefficient `y`. -/
def binomial (y : Kˣ) : ExchangePolynomial K where
  degree := 1
  degree_pos := Nat.one_pos
  coeff i := if i = 0 then 1 else if i = 1 then (y : K) else 0
  coeff_eq_zero i hi := by simp [show i ≠ 0 by omega, show i ≠ 1 by omega]
  isUnit_coeff_zero := by simp
  isUnit_coeff_degree := by simp

@[simp] theorem degree_binomial (y : Kˣ) : (binomial y).degree = 1 := (rfl)

@[simp] theorem coeff_binomial (y : Kˣ) (i : ℕ) :
    (binomial y).coeff i = if i = 0 then 1 else if i = 1 then (y : K) else 0 := (rfl)

theorem coeff_binomial_zero (y : Kˣ) : (binomial y).coeff 0 = 1 := (rfl)

theorem coeff_binomial_one (y : Kˣ) : (binomial y).coeff 1 = y := (rfl)

@[simp] theorem binomial_one : binomial (1 : Kˣ) = binary := by
  apply ext (by simp)
  intro i hi
  obtain _ | _ | i := i <;> simp_all

@[simp] theorem binomial_inj {y z : Kˣ} : binomial y = binomial z ↔ y = z := by
  constructor
  · intro h
    exact Units.ext (by simpa using congrArg (fun F : ExchangePolynomial K => F.coeff 1) h)
  · exact congrArg binomial

theorem binomial_injective : Function.Injective (binomial : Kˣ → ExchangePolynomial K) :=
  fun _ _ ↦ binomial_inj.mp

/-- Reversing `1 + y T` gives `y + T = y (1 + y⁻¹ T)`. -/
theorem reverse_binomial (y : Kˣ) : (binomial y).reverse = (binomial y⁻¹).scale y := by
  apply ext (by simp)
  intro i hi
  obtain _ | _ | i := i <;> simp_all

/-- Dilating `1 + y T` by `κ` gives `1 + κ y T`. -/
@[simp] theorem dilate_binomial (y κ : Kˣ) : (binomial y).dilate κ = binomial (κ * y) := by
  apply ext (by simp)
  intro i hi
  obtain _ | _ | i := i <;> simp_all

@[simp] theorem map_binomial (y : Kˣ) (f : K →*₀ L) :
    (binomial y).map f = binomial (Units.map f.toMonoidHom y) := by
  apply ext (by simp)
  intro i hi
  obtain _ | _ | i := i <;> simp_all

/-- The unit represented by the constant coefficient. -/
noncomputable def constantUnit (H : ExchangePolynomial K) : Kˣ := H.isUnit_coeff_zero.unit

/-- The unit represented by the highest coefficient. -/
noncomputable def leadingUnit (H : ExchangePolynomial K) : Kˣ := H.isUnit_coeff_degree.unit

@[simp] theorem coe_constantUnit (H : ExchangePolynomial K) :
    (H.constantUnit : K) = H.coeff 0 := H.isUnit_coeff_zero.unit_spec

@[simp] theorem coe_leadingUnit (H : ExchangePolynomial K) :
    (H.leadingUnit : K) = H.coeff H.degree := H.isUnit_coeff_degree.unit_spec

@[simp] theorem constantUnit_reverse (H : ExchangePolynomial K) :
    H.reverse.constantUnit = H.leadingUnit := by
  ext
  simp

@[simp] theorem leadingUnit_reverse (H : ExchangePolynomial K) :
    H.reverse.leadingUnit = H.constantUnit := by
  ext
  simp

@[simp] theorem constantUnit_dilate (H : ExchangePolynomial K) (κ : Kˣ) :
    (H.dilate κ).constantUnit = H.constantUnit := by
  ext
  simp

@[simp] theorem leadingUnit_dilate (H : ExchangePolynomial K) (κ : Kˣ) :
    (H.dilate κ).leadingUnit = κ ^ H.degree * H.leadingUnit := by
  ext
  simp

@[simp] theorem constantUnit_scale (H : ExchangePolynomial K) (e : Kˣ) :
    (H.scale e).constantUnit = e * H.constantUnit := by
  ext
  simp

@[simp] theorem leadingUnit_scale (H : ExchangePolynomial K) (e : Kˣ) :
    (H.scale e).leadingUnit = e * H.leadingUnit := by
  ext
  simp

@[simp] theorem scale_right_inj (H : ExchangePolynomial K) {e f : Kˣ} :
    H.scale e = H.scale f ↔ e = f := by
  constructor
  · intro h
    have h0 := congrArg (fun F : ExchangePolynomial K => F.coeff 0) h
    simp only [coeff_scale] at h0
    exact Units.ext (H.isUnit_coeff_zero.mul_right_cancel h0)
  · exact congrArg (H.scale ·)

@[simp] theorem scale_eq_self (H : ExchangePolynomial K) {e : Kˣ} :
    H.scale e = H ↔ e = 1 := by
  constructor
  · intro h
    have hs : H.scale e = H.scale 1 := by simpa using h
    exact H.scale_right_inj.mp hs
  · rintro rfl
    exact H.scale_one

/-- The symmetric form of `scale_eq_self`, reached after `scale_one` rewrites `H.scale 1`. -/
@[simp] theorem self_eq_scale (H : ExchangePolynomial K) {e : Kˣ} :
    H = H.scale e ↔ e = 1 :=
  eq_comm.trans H.scale_eq_self

@[simp] theorem constantUnit_map (H : ExchangePolynomial K) (f : K →*₀ L) :
    (H.map f).constantUnit = Units.map f.toMonoidHom H.constantUnit := by
  ext
  simp

@[simp] theorem constantUnit_binary : (binary : ExchangePolynomial K).constantUnit = 1 := by
  ext
  simp

@[simp] theorem leadingUnit_binary : (binary : ExchangePolynomial K).leadingUnit = 1 := by
  ext
  simp

@[simp] theorem constantUnit_binomial (y : Kˣ) : (binomial y).constantUnit = 1 := by
  ext
  simp

@[simp] theorem leadingUnit_binomial (y : Kˣ) : (binomial y).leadingUnit = y := by
  ext
  simp

/-- An exchange polynomial of degree one is the binomial `1 + (h₁ / h₀) T` scaled by its
constant coefficient `h₀`. -/
theorem eq_scale_binomial_of_degree_eq_one {H : ExchangePolynomial K} (hH : H.degree = 1) :
    H = (binomial (H.leadingUnit / H.constantUnit)).scale H.constantUnit := by
  apply ext (by simp [hH])
  intro i hi
  rw [hH] at hi
  obtain _ | _ | i := i
  · simp
  · rw [coeff_scale, coeff_binomial_one, ← Units.val_mul, mul_div_cancel, coe_leadingUnit, hH]
  · omega

@[simp] theorem leadingUnit_map (H : ExchangePolynomial K) (f : K →*₀ L) :
    (H.map f).leadingUnit = Units.map f.toMonoidHom H.leadingUnit := by
  ext
  simp

/-- The propagation factor `h_d^[b]₊ h_0^(-[-b]₊)`, where `H` is the exchange polynomial of the
mutated direction `k`, of degree `d = H.degree` with endpoint coefficients `h_0` and `h_d`.
The argument `b = B (row k) j / r j` is the divided matrix entry for another direction `j`, of
degree `r j`, whose exchange polynomial is dilated by this unit; it is the unscaled matrix entry
of Chekhov–Shapiro and Nakanishi. -/
noncomputable def dilationFactor (H : ExchangePolynomial K) (b : ℤ) : Kˣ :=
  H.leadingUnit ^ (b⁺ : ℤ) * (H.constantUnit ^ (b⁻ : ℤ))⁻¹

/-- Propagation is expressed entirely in terms of the two endpoint units and integer powers. -/
theorem dilationFactor_def (H : ExchangePolynomial K) (b : ℤ) :
    H.dilationFactor b = H.leadingUnit ^ (b⁺ : ℤ) * (H.constantUnit ^ (b⁻ : ℤ))⁻¹ := (rfl)

@[simp] theorem dilationFactor_zero (H : ExchangePolynomial K) : H.dilationFactor 0 = 1 := by
  simp [dilationFactor_def]

/-- Reversal swaps the endpoint factors, inverting the factor at the negated divided matrix entry
`B (row k) j / r j`. -/
@[simp] theorem dilationFactor_reverse (H : ExchangePolynomial K) (b : ℤ) :
    H.reverse.dilationFactor b = (H.dilationFactor (-b))⁻¹ := by
  simp [dilationFactor, mul_comm]

@[simp] theorem dilationFactor_scale (H : ExchangePolynomial K) (e : Kˣ) (b : ℤ) :
    (H.scale e).dilationFactor b = e ^ b * H.dilationFactor b := by
  have he : e ^ b = e ^ (b⁺ : ℤ) * (e ^ (b⁻ : ℤ))⁻¹ := by
    rw [← zpow_sub, posPart_sub_negPart]
  simp only [he, dilationFactor, constantUnit_scale, leadingUnit_scale, mul_zpow, mul_inv_rev]
  ac_rfl

@[simp] theorem dilationFactor_dilate (H : ExchangePolynomial K) (κ : Kˣ) (b : ℤ) :
    (H.dilate κ).dilationFactor b = (κ ^ H.degree) ^ (b⁺ : ℤ) * H.dilationFactor b := by
  simp only [dilationFactor, constantUnit_dilate, leadingUnit_dilate, mul_zpow]
  ac_rfl

/-- For a nonnegative divided matrix entry `B (row k) j / r j`, the leading endpoint supplies the
propagation factor. -/
theorem dilationFactor_of_nonneg (H : ExchangePolynomial K) {b : ℤ} (hb : 0 ≤ b) :
    H.dilationFactor b = H.leadingUnit ^ b := by
  simp [dilationFactor, posPart_eq_self.mpr hb, negPart_eq_zero.mpr hb]

/-- For a nonpositive divided entry `b = B (row k) j / r j`, the factor is
`H.constantUnit ^ b = (H.constantUnit)⁻¹ ^ (-b)`. -/
theorem dilationFactor_of_nonpos (H : ExchangePolynomial K) {b : ℤ} (hb : b ≤ 0) :
    H.dilationFactor b = H.constantUnit ^ b := by
  simp [dilationFactor, posPart_eq_zero.mpr hb, negPart_eq_neg.mpr hb]

/-- Coefficient realization preserves endpoint propagation, without requiring additivity. -/
@[simp] theorem dilationFactor_map (H : ExchangePolynomial K) (f : K →*₀ L) (b : ℤ) :
    (H.map f).dilationFactor b = Units.map f.toMonoidHom (H.dilationFactor b) := by
  simp [dilationFactor]

/-- Unit endpoint coefficients equal to one make propagation trivial. -/
theorem dilationFactor_eq_one (H : ExchangePolynomial K)
    (h0 : H.coeff 0 = 1) (hr : H.coeff H.degree = 1) (b : ℤ) :
    H.dilationFactor b = 1 := by
  have hc : H.constantUnit = 1 := Units.ext (by simp [h0])
  have hl : H.leadingUnit = 1 := Units.ext (by simp [hr])
  simp [dilationFactor, hc, hl]

@[simp] theorem dilationFactor_binary (b : ℤ) :
    (binary : ExchangePolynomial K).dilationFactor b = 1 := by
  apply dilationFactor_eq_one <;> simp

/-- Only the linear coefficient of `1 + y T` contributes to propagation. -/
@[simp] theorem dilationFactor_binomial (y : Kˣ) (b : ℤ) :
    (binomial y).dilationFactor b = y ^ (b⁺ : ℤ) := by
  simp [dilationFactor]

end ExchangePolynomial

end TauCeti
