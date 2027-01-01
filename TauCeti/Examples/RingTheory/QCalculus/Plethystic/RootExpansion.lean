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
import TauCeti.RingTheory.MvPowerSeries.Log

/-!
# Examples: admissible power series at roots of unity

We check the hypotheses of the expansion at a root of unity for series over `ℚ(q)`, and compute the
potential and the discriminant of two series with one plethystic coefficient.

* For `L = t ^ k`, the plethystic coefficients of the Pochhammer symbol `(t ^ k; q)_∞`, the
  potential is `Li₂(t ^ k)` and the discriminant is `(1 - t ^ k)⁻¹`.
* For `L = q t ^ k`, those of `(q t ^ k; q)_∞`, the potential is again `Li₂(t ^ k)`, but the
  discriminant is `1 - t ^ k`. So the potential does not determine an admissible series.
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
  obtain ⟨G, hG, -⟩ := exists_map_logOf_eq hF (fun r ↦ by simp [hq]) hL hm
    (hζ.isRoot_cyclotomic (Nat.pos_of_ne_zero hm)) (φ := RatFunc.laurentExpansionAt ℚ (ζ : K))
    (by rw [hq, RatFunc.laurentExpansionAt_X])
  exact ⟨G, hG⟩

variable {σ K : Type*} [CommRing K] [Algebra ℚ K] {k : σ →₀ ℕ}

omit [Algebra ℚ K] in
private theorem exponent_monomial (p : ℤ[T;T⁻¹]) :
    plethysticDiscriminantExponent K (monomial k p) =
      monomial k (LaurentPolynomial.eval₂ (Int.castRingHom K) 1 p -
        2 * LaurentPolynomial.eval₂ (Int.castRingHom K) 1 (LaurentPolynomial.derivative p)) := by
  classical
  ext n
  rw [coeff_plethysticDiscriminantExponent, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

/-- The potential of `(t ^ k; q)_∞` is `Li₂(t ^ k)`. -/
example (hk : k ≠ 0) : plethysticPotential K (monomial k (1 : ℤ[T;T⁻¹])) =
    (rationalPolylogSeries 2).subst (monomial k (1 : K)) := by
  rw [plethysticPotential_def, map_monomial, map_one, polylogSum_monomial 2 hk, map_one, one_mul]

/-- The potential of `(q t ^ k; q)_∞` is also `Li₂(t ^ k)`. -/
example (hk : k ≠ 0) : plethysticPotential K (monomial k (T 1 : ℤ[T;T⁻¹])) =
    (rationalPolylogSeries 2).subst (monomial k (1 : K)) := by
  rw [plethysticPotential_def, map_monomial, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one,
    polylogSum_monomial 2 hk, map_one, one_mul]

omit [Algebra ℚ K] in
private theorem constantCoeff_one_sub_monomial (hk : k ≠ 0) :
    constantCoeff (1 - monomial k (1 : K)) = 1 := by
  classical
  rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_monomial_ne hk.symm, sub_zero]

/-- The discriminant of `(t ^ k; q)_∞` is the inverse of `1 - t ^ k`. -/
theorem plethysticDiscriminant_monomial_one_mul (hk : k ≠ 0) :
    plethysticDiscriminant K (monomial k (1 : ℤ[T;T⁻¹])) * (1 - monomial k 1) = 1 := by
  have h := constantCoeff_one_sub_monomial (K := K) hk
  refine (logOf_inj (by simp [h]) (by simp)).1 ?_
  rw [logOf_mul (by simp) h, logOf_plethysticDiscriminant, exponent_monomial,
    LaurentPolynomial.derivative_one, map_one,
    map_zero, mul_zero, sub_zero, polylogSum_one_monomial hk, map_one, one_mul, neg_add_cancel,
    logOf_one]

/-- The discriminant of `(q t ^ k; q)_∞` is `1 - t ^ k`. -/
theorem plethysticDiscriminant_monomial_T_one (hk : k ≠ 0) :
    plethysticDiscriminant K (monomial k (T 1 : ℤ[T;T⁻¹])) = 1 - monomial k 1 := by
  have h := constantCoeff_one_sub_monomial (K := K) hk
  refine (logOf_inj (by simp) h).1 ?_
  rw [logOf_plethysticDiscriminant, exponent_monomial, LaurentPolynomial.derivative_T,
    polylogSum_one_monomial hk]
  have h2 : (1 : K) - 2 = -1 := by norm_num
  simp [h2]

end TauCeti.Examples
