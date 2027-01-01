/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.PowerTower
public import TauCeti.RingTheory.LaurentSeries.RatFunc
public import TauCeti.RingTheory.QCalculus.Plethystic.RootExpansion
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Log

/-!
# Examples: admissible power series at roots of unity

For a given admissible power series over `ℚ(q)`, we check the conditions of the expansion on the
action, on the root of unity and on the substitution. Then we compute the potential and the
discriminant of two families with one plethystic coefficient, at an exponent `k ≠ 0`.

* For the family `L = t ^ k`, the potential is `Li₂(t ^ k)` and the discriminant is
  `(1 - t ^ k)⁻¹`.
* For the family `L = q t ^ k`, the potential is again `Li₂(t ^ k)`, but the discriminant is
  `1 - t ^ k`. So the potential does not determine the plethystic coefficients.

These are the plethystic coefficients of the Pochhammer symbols `(t ^ k; q)_∞` and
`(q t ^ k; q)_∞`. This motivates the two families, and it is not proved here.
-/

public section

open LaurentPolynomial MvPowerSeries TauCeti
open scoped LaurentSeries

namespace TauCeti.Examples

/-- Over `ℚ(q)` the expansion applies at every primitive root of unity `ζ` of a field of
characteristic zero, and the substitution `q = ζ + X` is `RatFunc.laurentExpansionAt ℚ ζ`. -/
example {σ K : Type*} [Field K] [Algebra ℚ K] {F : MvPowerSeries σ (RatFunc ℚ)}
    (hF : constantCoeff F = 1) {q : (RatFunc ℚ)ˣ} (hq : (q : RatFunc ℚ) = RatFunc.X)
    {L : MvPowerSeries σ ℤ[T;T⁻¹]}
    (hL : ∀ n, plethysticCoeff (RatFunc.expandMonoidHom ℚ) (q : RatFunc ℚ) F n =
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) q (coeff n L))
    {m : ℕ} (hm : m ≠ 0) {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) m) :
    ∃ G : MvPowerSeries σ (PowerSeries K),
      map (RatFunc.laurentExpansionAt ℚ (ζ : K)) (logOf F) =
        MvPowerSeries.C (HahnSeries.single (-1) (ζ : K)) *
            map HahnSeries.C (((m : ℚ) ^ 2)⁻¹ • expand m hm (plethysticPotential K L)) +
          map (HahnSeries.ofPowerSeries ℤ K) G := by
  obtain ⟨G, hG, -⟩ := exists_map_logOf_eq_plethysticPotential_add hF (fun r ↦ by simp [hq]) hL hm
    (hζ.isRoot_cyclotomic (Nat.pos_of_ne_zero hm)) (φ := RatFunc.laurentExpansionAt ℚ (ζ : K))
    (by rw [hq, RatFunc.laurentExpansionAt_X])
  exact ⟨G, hG⟩

variable {σ K : Type*} [CommRing K] [Algebra ℚ K] {k : σ →₀ ℕ}

/-- For `k ≠ 0`, the potential of the family `L = t ^ k` is `Li₂(t ^ k)`. -/
example (hk : k ≠ 0) : plethysticPotential K (monomial k (1 : ℤ[T;T⁻¹])) =
    (rationalPolylogSeries 2).subst (monomial k (1 : K)) := by
  rw [plethysticPotential_monomial hk, map_one, map_one, one_mul]

/-- For `k ≠ 0`, the potential of the family `L = q t ^ k` is also `Li₂(t ^ k)`. -/
example (hk : k ≠ 0) : plethysticPotential K (monomial k (T 1 : ℤ[T;T⁻¹])) =
    (rationalPolylogSeries 2).subst (monomial k (1 : K)) := by
  rw [plethysticPotential_monomial hk, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, map_one,
    one_mul]

/-- For `k ≠ 0`, the discriminant of the family `L = t ^ k` is the inverse of `1 - t ^ k`. -/
theorem plethysticDiscriminant_monomial_one_mul (hk : k ≠ 0) :
    plethysticDiscriminant K (monomial k (1 : ℤ[T;T⁻¹])) * (1 - monomial k 1) = 1 := by
  have h : constantCoeff (1 - monomial k (1 : K)) = 1 := by
    simp [constantCoeff_monomial_of_ne_zero hk]
  refine (logOf_inj (by simp [h]) (by simp)).1 ?_
  rw [logOf_mul (by simp) h, logOf_plethysticDiscriminant_monomial hk]
  simp

/-- For `k ≠ 0`, the discriminant of the family `L = q t ^ k` is `1 - t ^ k`. -/
theorem plethysticDiscriminant_monomial_T_one (hk : k ≠ 0) :
    plethysticDiscriminant K (monomial k (T 1 : ℤ[T;T⁻¹])) = 1 - monomial k 1 := by
  have h : constantCoeff (1 - monomial k (1 : K)) = 1 := by
    simp [constantCoeff_monomial_of_ne_zero hk]
  refine (logOf_inj (by simp) h).1 ?_
  have h2 : (1 : K) - 2 = -1 := by norm_num
  rw [logOf_plethysticDiscriminant_monomial hk, LaurentPolynomial.derivative_T]
  simp [h2]

end TauCeti.Examples
