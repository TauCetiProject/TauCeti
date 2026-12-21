/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.Analysis.AbsoluteValue.Discrete
public import TauCeti.FieldTheory.Place.Basic
public import TauCeti.RingTheory.Valuation.Discrete.AddVal

import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.Valuation.Approximation
import TauCeti.RingTheory.Valuation.Discrete.Basic
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.Surjective

/-!
# Discrete places and prescribed orders

At a nonarchimedean place, the nonzero values of a representative form a discrete
subgroup of the positive reals exactly when the valuation subring is a discrete
valuation ring. The group depends on the representative, but the normalized integer
order on `Kˣ` depends only on the place.

* `TauCeti.Field.Place.valuation` is the unique surjective `ℤᵐ⁰`-valued valuation
  with the given valuation ring. We use `Valuation.discreteNormalization` on the
  valuation of the ring itself.
* `TauCeti.Field.Place.ord` uses the sign convention of `Valuation.ord`: a generator
  of the maximal ideal has order one. Its domain excludes zero.
* `TauCeti.Field.Place.exists_forall_ord_eq` is weak approximation for orders.
  It transports `Valuation.exists_forall_sub_eq_exp` to distinct discrete places.
  No assumption on the residue fields or on the characteristic is needed.

## References

* J. W. S. Cassels, *Global fields*, in Cassels–Fröhlich, Algebraic Number Theory,
  Chapter II, §§1–4 and §6.
-/

public section

noncomputable section

namespace TauCeti.Field.Place

open scoped WithZero

variable {K : Type*} [Field K] {v w : Place K}

/-- A **discrete place** is a nonarchimedean place with a gap below one in the
values of a representative. -/
structure IsDiscrete (v : Place K) : Prop where
  /-- The place is nonarchimedean. -/
  not_isArchimedean : ¬ v.IsArchimedean
  /-- Its representative has a gap below one. -/
  isDiscrete_rep : v.rep.IsDiscrete

/-- Discreteness can be tested on any representative. -/
@[simp]
theorem isDiscrete_mk_iff {a : AbsoluteValue K ℝ} {ha : a.IsNontrivial} :
    (mk a ha).IsDiscrete ↔ IsNonarchimedean a ∧ a.IsDiscrete := by
  rw [← (isEquiv_rep_mk a ha).isDiscrete_iff, ← not_not (a := IsNonarchimedean a),
    ← isArchimedean_mk_iff (hv := ha)]
  exact ⟨fun h ↦ ⟨h.not_isArchimedean, h.isDiscrete_rep⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A nonarchimedean place is discrete precisely when its valuation ring is a DVR. -/
theorem isDiscrete_iff_isDiscreteValuationRing (hv : ¬ v.IsArchimedean) :
    v.IsDiscrete ↔ IsDiscreteValuationRing (v.valuationSubring hv) := by
  induction v using induction with
  | h a ha =>
    have h := not_not.mp (isArchimedean_mk_iff.not.mp hv)
    rw [isDiscrete_mk_iff, and_iff_right h, valuationSubring_mk,
      AbsoluteValue.isDiscrete_iff_isDiscreteValuationRing h ha]

/-- The valuation ring at a discrete place is a discrete valuation ring. -/
theorem IsDiscrete.isDiscreteValuationRing (hv : v.IsDiscrete) :
    IsDiscreteValuationRing (v.valuationSubring hv.not_isArchimedean) :=
  (isDiscrete_iff_isDiscreteValuationRing hv.not_isArchimedean).mp hv

/-! ### The normalized valuation -/

/-- The surjective multiplicative valuation of a discrete place. -/
def valuation (v : Place K) (hv : v.IsDiscrete) : Valuation K ℤᵐ⁰ :=
  haveI := hv.isDiscreteValuationRing
  (v.valuationSubring hv.not_isArchimedean).valuation.discreteNormalization

variable (hv : v.IsDiscrete)

/-- The valuation is the discrete normalization of the valuation of the subring. -/
theorem valuation_def :
    v.valuation hv = (haveI := hv.isDiscreteValuationRing
      (v.valuationSubring hv.not_isArchimedean).valuation.discreteNormalization) := (rfl)

/-- The normalized valuation attains every value, including zero. -/
theorem valuation_surjective : Function.Surjective (v.valuation hv) := by
  have := hv.isDiscreteValuationRing
  rw [valuation_def]
  exact Valuation.discreteNormalization_surjective _

/-- The normalized valuation of a discrete place is rank-one discrete. -/
instance isRankOneDiscrete_valuation : (v.valuation hv).IsRankOneDiscrete :=
  Valuation.IsRankOneDiscrete.of_surjective (valuation_surjective hv)

/-- The normalized valuation recovers the valuation subring of the place. -/
@[simp]
theorem valuationSubring_valuation :
    (v.valuation hv).valuationSubring = v.valuationSubring hv.not_isArchimedean := by
  have := hv.isDiscreteValuationRing
  rw [valuation_def, Valuation.valuationSubring_discreteNormalization,
    ValuationSubring.valuationSubring_valuation]

/-- Among surjective valuations the valuation ring characterizes the normalized valuation.
This compares it directly with any other normalization taking values in `ℤᵐ⁰`. -/
theorem valuation_eq_iff {u : Valuation K ℤᵐ⁰} (hu : Function.Surjective u) :
    v.valuation hv = u ↔ v.valuationSubring hv.not_isArchimedean = u.valuationSubring := by
  rw [← valuationSubring_valuation hv, ← Valuation.isEquiv_iff_valuationSubring]
  exact ⟨fun h ↦ h ▸ Valuation.IsEquiv.refl, Valuation.eq_of_isEquiv_of_surjective
    (valuation_surjective hv) hu⟩

/-- Distinct discrete places induce inequivalent normalized valuations. -/
@[simp]
theorem valuation_isEquiv_iff (hw : w.IsDiscrete) :
    (v.valuation hv).IsEquiv (w.valuation hw) ↔ v = w := by
  rw [Valuation.isEquiv_iff_valuationSubring, valuationSubring_valuation,
    valuationSubring_valuation]
  exact ⟨eq_of_valuationSubring_eq _ _, by rintro rfl; rfl⟩

/-! ### The integer order -/

/-- The normalized additive order at a discrete place, on nonzero elements of the field. -/
def ord (v : Place K) (hv : v.IsDiscrete) (x : Kˣ) : ℤ :=
  (v.valuation hv).ord (x : K)

/-- The order is the additive order of the normalized valuation. -/
theorem ord_def (x : Kˣ) : v.ord hv x = (v.valuation hv).ord (x : K) := (rfl)

/-- The order is `n` exactly at elements of valuation `exp (-n)`. -/
theorem ord_eq_iff_valuation_eq_exp_neg {x : Kˣ} {n : ℤ} :
    v.ord hv x = n ↔ v.valuation hv x = WithZero.exp (-n) := by
  rw [ord_def, Valuation.ord_eq_iff_valuation_eq_exp_neg _ (by simp)]

/-- One has order zero. -/
@[simp]
theorem ord_one : v.ord hv 1 = 0 := by simp [ord_def]

/-- Negation preserves the order. -/
@[simp]
theorem ord_neg (x : Kˣ) : v.ord hv (-x) = v.ord hv x := by simp [ord_def]

/-- Orders add under multiplication. -/
@[simp]
theorem ord_mul (x y : Kˣ) : v.ord hv (x * y) = v.ord hv x + v.ord hv y := by
  simp only [ord_def, Units.val_mul, Valuation.ord_units_mul]

/-- Inversion negates the order. -/
@[simp]
theorem ord_inv (x : Kˣ) : v.ord hv x⁻¹ = -v.ord hv x := by
  simp [ord_def, Units.val_inv_eq_inv_val, Valuation.ord_inv]

/-- Division subtracts orders. -/
@[simp]
theorem ord_div (x y : Kˣ) : v.ord hv (x / y) = v.ord hv x - v.ord hv y := by
  simp only [ord_def, Units.val_div_eq_div_val, Valuation.ord_div _ x.ne_zero y.ne_zero]

/-- Raising to a natural power multiplies the order by the exponent. -/
@[simp]
theorem ord_pow (x : Kˣ) (n : ℕ) : v.ord hv (x ^ n) = n * v.ord hv x := by
  simp [ord_def, Units.val_pow_eq_pow_val]

/-- Raising to an integer power multiplies the order by the exponent. -/
@[simp]
theorem ord_zpow (x : Kˣ) (n : ℤ) : v.ord hv (x ^ n) = n * v.ord hv x := by
  simp [ord_def, Units.val_zpow_eq_zpow_val, Valuation.ord_zpow]

/-- Nonnegative order characterizes integrality. -/
theorem mem_valuationSubring_iff_ord_nonneg {x : Kˣ} :
    (x : K) ∈ v.valuationSubring hv.not_isArchimedean ↔ 0 ≤ v.ord hv x := by
  rw [← valuationSubring_valuation hv, Valuation.mem_valuationSubring_iff_ord_nonneg, ord_def]

/-- The kernel of the order is the unit subgroup of the valuation ring. -/
theorem mem_unitGroup_iff_ord_eq_zero (x : Kˣ) :
    x ∈ (v.valuationSubring hv.not_isArchimedean).unitGroup ↔ v.ord hv x = 0 := by
  rw [← valuationSubring_valuation hv, Valuation.mem_unitGroup_iff_ord_eq_zero, ord_def]

/-- The nonzero elements of the maximal ideal have precisely the positive orders. -/
theorem mem_nonunits_valuationSubring_iff_ord_pos {x : Kˣ} :
    (x : K) ∈ (v.valuationSubring hv.not_isArchimedean).nonunits ↔ 0 < v.ord hv x := by
  rw [ValuationSubring.mem_nonunits_iff_or, or_iff_right x.ne_zero, ← Units.val_inv_eq_inv_val,
    mem_valuationSubring_iff_ord_nonneg hv, ord_inv]
  simp

/-- An integral nonzero element has order one exactly when it generates the maximal ideal. -/
theorem maximalIdeal_eq_span_iff_ord_eq_one (π : v.valuationSubring hv.not_isArchimedean)
    (hπ : (π : K) ≠ 0) :
    IsLocalRing.maximalIdeal (v.valuationSubring hv.not_isArchimedean) = Ideal.span {π} ↔
      v.ord hv (Units.mk0 (π : K) hπ) = 1 := by
  rw [ord_def, Units.val_mk0]
  -- Transport the element along the equality of valuation subrings.
  revert π
  rw [← valuationSubring_valuation hv]
  intro π _
  rw [← IsDiscreteValuationRing.irreducible_iff_uniformizer,
    Valuation.irreducible_iff_isUniformizer,
    Valuation.isUniformizer_iff_ord_eq_one_of_valueGroup_eq_top (v.valuation hv)
      ((v.valuation hv).valueGroup_eq_top_of_surjective (valuation_surjective hv))]

/-- **Weak approximation with prescribed orders.** Given finitely many distinct discrete
places and an integer at each, a single nonzero field element has all the prescribed orders. -/
theorem exists_forall_ord_eq {ι : Type*} [Finite ι] (v : ι → Place K)
    (hinj : Function.Injective v) (hv : ∀ i, (v i).IsDiscrete) (n : ι → ℤ) :
    ∃ x : Kˣ, ∀ i, (v i).ord (hv i) x = n i := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · exact ⟨1, fun j ↦ isEmptyElim j⟩
  obtain ⟨x, hx⟩ := Valuation.exists_forall_sub_eq_exp (fun j ↦ (v j).valuation (hv j))
    (fun j ↦ valuation_surjective (hv j))
    (fun j k hjk he ↦ hjk (hinj ((valuation_isEquiv_iff _ _).mp he))) (fun _ ↦ 0) n
  simp only [sub_zero] at hx
  have hx₀ : x ≠ 0 :=
    ((v i).valuation (hv i)).ne_zero_iff.mp ((hx i).symm ▸ WithZero.exp_ne_zero)
  exact ⟨Units.mk0 x hx₀, fun j ↦ (ord_eq_iff_valuation_eq_exp_neg (hv j)).mpr (hx j)⟩

/-- The order at a discrete place is onto the integers. -/
theorem ord_surjective : Function.Surjective (v.ord hv) := by
  intro n
  obtain ⟨x, hx⟩ := exists_forall_ord_eq (fun _ : Unit ↦ v) (Function.injective_of_subsingleton _)
    (fun _ ↦ hv) (fun _ ↦ n)
  exact ⟨x, hx ()⟩

end TauCeti.Field.Place
