/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.GroupWithZero.Divisibility
import TauCeti.Algebra.Group.Units.Basic

/-!
# Scalars mapping to units of an algebra

Let `A` be an `R`-algebra, not necessarily commutative. The image of `R` in `A` is central, so if
`a * b` maps to a unit of `A` then so do `a` and `b`. Hence the set of scalars mapping to units is
closed under divisors as well as under powers. For `A = Module.End R M` these say that divisors
and powers of a scalar acting invertibly on `M` act invertibly. For instance, the canonical map
`M → M_c` to a localization away from `c` extends to `M_a → M_c` whenever `a ∣ c`.

## Main statements

* `Function.Injective.val_inv_zpow_mul_algebraMap_mem_range_iff`: if a scalar becomes a unit
  in an algebra containing the scalar ring, dividing by a signed power of that unit stays
  in the scalar ring exactly when the corresponding natural power divides the numerator.
* `Function.Injective.inv_zpow_mul_algebraMap_mem_range_iff`: the division ring formulation.
* `Function.Injective.val_zpow_mul_algebraMap_eq_iff_of_le`: comparing two scalars multiplied by
  integer powers of a scalar which becomes a unit in an algebra containing the scalars.
* `Function.Injective.eq_zero_of_algebraMap_eq_val_zpow`: if a nonunit becomes a unit in an algebra
  containing the scalars, then only its zeroth power is the image of a unit scalar.
* `IsUnit.algebraMap_of_dvd`: a divisor of a scalar mapping to a unit maps to a unit.
* `IsUnit.algebraMap_powers`: the powers of a scalar mapping to a unit map to units.
* `IsUnit.exists_algebraMap_div_eq_algebraMap`: in an `R`-algebra that is a division semiring,
  the image of an element of `R` divided by the image of a unit of `R` is the image of an element
  of `R`.
* `IsUnit.val_unit_zpow_eq_mul_algebraMap_pow_of_le`: for a scalar `a` mapping to a unit and
  integers `m ≤ n`, the power `a ^ n` in `A` is `a ^ m` times the image of `a ^ (n - m)`.
* `IsUnit.span_singleton_zpow_le_iff`: if the non-unit `a` of `R` maps to a unit of an algebra
  containing `R`, then `a ^ k R ⊆ a ^ m R` for integers `m` and `k` exactly when `m ≤ k`; so these
  submodules are pairwise different (`IsUnit.span_singleton_zpow_inj`).
* `TauCeti.dvd_algebraMap_iff_eq_zero`: over a field, a non-unit of a commutative algebra divides no
  nonzero scalar.
-/

public section

namespace TauCeti

/-- A non-unit of a commutative algebra over a field divides the image of a scalar only when the
scalar is zero. -/
theorem dvd_algebraMap_iff_eq_zero {K A : Type*} [Semifield K] [CommSemiring A] [Algebra K A]
    {a : A} (ha : ¬ IsUnit a) {c : K} : a ∣ algebraMap K A c ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hc
  exact ha (isUnit_of_dvd_unit h ((IsUnit.mk0 c hc).map (algebraMap K A)))

end TauCeti

namespace IsUnit

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- A divisor of a scalar mapping to a unit of an `R`-algebra maps to a unit. -/
theorem algebraMap_of_dvd {a c : R} (hc : IsUnit (algebraMap R A c)) (hac : a ∣ c) :
    IsUnit (algebraMap R A a) := by
  obtain ⟨b, rfl⟩ := hac
  rw [map_mul, (Algebra.commute_algebraMap_left _ _).isUnit_mul_iff] at hc
  exact hc.1

/-- The powers of a scalar mapping to a unit of an `R`-algebra map to units. -/
theorem algebraMap_powers {a : R} (h : IsUnit (algebraMap R A a)) (x : Submonoid.powers a) :
    IsUnit (algebraMap R A x) := by
  obtain ⟨_, k, rfl⟩ := x
  simpa using h.pow k

/-- For a scalar `a` mapping to a unit of an `R`-algebra and integers `m ≤ n`, the integer power
`a ^ n` of that unit is `a ^ m` times the image of the natural power `a ^ (n - m)`. -/
theorem val_unit_zpow_eq_mul_algebraMap_pow_of_le {a : R} (h : IsUnit (algebraMap R A a))
    {m n : ℤ} (hmn : m ≤ n) :
    ((h.unit ^ n : Aˣ) : A) = (h.unit ^ m : Aˣ) * algebraMap R A (a ^ (n - m).toNat) := by
  have hn : n = m + ((n - m).toNat : ℕ) := by omega
  conv_lhs => rw [hn, zpow_add, zpow_natCast]
  simp

/-- In an `R`-algebra `K` that is a division semiring, the image of `x : R` divided by the image of
a unit `d` of `R` is the image of an element of `R`. For `R` a local ring with fraction field `K`,
this says that a fraction whose denominator lies outside the maximal ideal is integral. -/
theorem exists_algebraMap_div_eq_algebraMap {K : Type*} [DivisionSemiring K] [Algebra R K] {d : R}
    (hd : IsUnit d) (x : R) : ∃ c : R, algebraMap R K x / algebraMap R K d = algebraMap R K c := by
  obtain ⟨u, rfl⟩ := hd
  exact ⟨x * ↑u⁻¹, by rw [map_mul, map_units_inv, div_eq_mul_inv]⟩

end IsUnit

/-- In an algebra containing the scalar ring, dividing by a signed power of a scalar
that becomes a unit preserves integrality exactly on the corresponding principal ideal. -/
theorem Function.Injective.val_inv_zpow_mul_algebraMap_mem_range_iff
    {S K : Type*} [CommRing S] [Ring K]
    [Algebra S K] (hinj : Function.Injective (algebraMap S K)) {ϖ : S} {π : Kˣ}
    (hπ : algebraMap S K ϖ = π) (a : ℤ) (r : S) :
    (↑((π ^ a)⁻¹) : K) * algebraMap S K r ∈ (algebraMap S K).range ↔ ϖ ^ a.toNat ∣ r := by
  rw [RingHom.mem_range]
  rcases le_total 0 a with ha | ha
  · rw [dvd_def]
    refine exists_congr fun x ↦ ?_
    rw [eq_comm, Units.inv_mul_eq_iff_eq_mul, ← hinj.eq_iff, map_mul,
      TauCeti.map_pow_toNat_eq_val_zpow (algebraMap S K) hπ ha]
  · rw [Int.toNat_eq_zero.mpr ha, pow_zero]
    refine iff_of_true ⟨ϖ ^ (-a).toNat * r, ?_⟩ (one_dvd _)
    rw [map_mul, TauCeti.map_pow_toNat_eq_val_zpow (algebraMap S K) hπ (Int.neg_nonneg.mpr ha),
      zpow_neg]

/-- After embedding a ring in a division ring, division by a signed power of a nonzero scalar
stays in the ring precisely when the corresponding natural power divides the numerator. -/
theorem Function.Injective.inv_zpow_mul_algebraMap_mem_range_iff
    {S K : Type*} [CommRing S] [DivisionRing K]
    [Algebra S K] (hinj : Function.Injective (algebraMap S K)) {ϖ : S} {π : Kˣ}
    (hπ : algebraMap S K ϖ = π) (a : ℤ) (r : S) :
    ((π : K) ^ a)⁻¹ * algebraMap S K r ∈ (algebraMap S K).range ↔ ϖ ^ a.toNat ∣ r := by
  simpa only [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val] using
    hinj.val_inv_zpow_mul_algebraMap_mem_range_iff hπ a r

/-- Let a scalar `ϖ` map to a unit `π` of an algebra containing the scalars, and let `c ≤ d` be
integers. Then the equation `π ^ c * r = π ^ d * s` for scalars `r` and `s` means that `r` is `s`
times the natural power `ϖ ^ (d - c)`. -/
theorem Function.Injective.val_zpow_mul_algebraMap_eq_iff_of_le
    {S K : Type*} [CommSemiring S] [Semiring K] [Algebra S K]
    (hinj : Function.Injective (algebraMap S K)) {ϖ : S} {π : Kˣ} (hπ : algebraMap S K ϖ = π)
    {c d : ℤ} (hcd : c ≤ d) {r s : S} :
    (↑(π ^ c) : K) * algebraMap S K r = (↑(π ^ d) : K) * algebraMap S K s ↔
      r = ϖ ^ (d - c).toNat * s := by
  have hu : IsUnit (algebraMap S K ϖ) := hπ ▸ π.isUnit
  obtain rfl : hu.unit = π := Units.ext (hu.unit_spec.trans hπ)
  rw [hu.val_unit_zpow_eq_mul_algebraMap_pow_of_le hcd, mul_assoc, ← map_mul, Units.mul_right_inj,
    hinj.eq_iff]

/-- Let a nonunit scalar `ϖ` map to a unit `π` of an algebra containing the scalars. An integer
power of `π` is the image of a unit scalar only if the exponent is zero. -/
theorem Function.Injective.eq_zero_of_algebraMap_eq_val_zpow
    {S K : Type*} [CommSemiring S] [Semiring K] [Algebra S K]
    (hinj : Function.Injective (algebraMap S K)) {ϖ : S} {π : Kˣ} (hπ : algebraMap S K ϖ = π)
    (hϖ : ¬IsUnit ϖ) {r : S} (hr : IsUnit r) {c : ℤ} (h : algebraMap S K r = ↑(π ^ c)) :
    c = 0 := by
  rcases le_total 0 c with hc | hc
  · have hrc := (hinj.val_zpow_mul_algebraMap_eq_iff_of_le hπ hc (r := r) (s := 1)).1 (by simp [h])
    rw [hrc, mul_one, isUnit_pow_iff_of_not_isUnit hϖ] at hr
    lia
  · have hrc := (hinj.val_zpow_mul_algebraMap_eq_iff_of_le hπ hc (r := 1) (s := r)).1 (by simp [h])
    have := (isUnit_pow_iff_of_not_isUnit hϖ).1 (IsUnit.of_mul_eq_one _ hrc.symm)
    lia

namespace IsUnit

/-- For a scalar `a` mapping to a unit of an `R`-algebra, the submodules `a ^ m R` for integers `m`
decrease. -/
theorem span_singleton_zpow_antitone {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {a : R} (h : IsUnit (algebraMap R A a)) :
    Antitone fun m : ℤ ↦ Submodule.span R {((h.unit ^ m : Aˣ) : A)} := fun m k hmk ↦ by
  refine (Submodule.span_singleton_le_iff_mem _ _).mpr <|
    Submodule.mem_span_singleton.mpr ⟨a ^ (k - m).toNat, ?_⟩
  rw [h.val_unit_zpow_eq_mul_algebraMap_pow_of_le hmk, Algebra.smul_def, Algebra.commutes]

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [FaithfulSMul R A] {a : R}

/-- Let `A` be an algebra containing `R` and `a ∈ R` a non-unit that becomes a unit in `A`. Then
`a ^ k R ⊆ a ^ m R` exactly when `m ≤ k`. -/
theorem span_singleton_zpow_le_iff (h : IsUnit (algebraMap R A a))
    (ha : ¬ IsUnit a) {m k : ℤ} :
    Submodule.span R {((h.unit ^ k : Aˣ) : A)} ≤ Submodule.span R {((h.unit ^ m : Aˣ) : A)} ↔
      m ≤ k := by
  refine ⟨fun hle ↦ ?_, fun hmk ↦ h.span_singleton_zpow_antitone hmk⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.span_singleton_le_iff_mem _ _).mp hle)
  by_contra! hlt
  -- Otherwise `a ^ (m - k)` divides `1`.
  have h1 : 1 = a ^ (m - k).toNat * r :=
    ((FaithfulSMul.algebraMap_injective R A).val_zpow_mul_algebraMap_eq_iff_of_le
      h.unit_spec.symm hlt.le).mp <| by
        rw [map_one, mul_one, ← hr, Algebra.smul_def, Algebra.commutes]
  exact ha ((isUnit_pow_iff (by omega : (m - k).toNat ≠ 0)).mp
    (isUnit_of_dvd_one (Dvd.intro r h1.symm)))

/-- Let `A` be an algebra containing `R` and `a ∈ R` a non-unit that becomes a unit in `A`. Then
the submodules `a ^ m R` for different integers `m` are different. -/
theorem span_singleton_zpow_inj (h : IsUnit (algebraMap R A a)) (ha : ¬ IsUnit a) {m k : ℤ} :
    Submodule.span R {((h.unit ^ m : Aˣ) : A)} = Submodule.span R {((h.unit ^ k : Aˣ) : A)} ↔
      m = k := by
  rw [le_antisymm_iff, h.span_singleton_zpow_le_iff ha, h.span_singleton_zpow_le_iff ha, and_comm,
    ← le_antisymm_iff]

end IsUnit
