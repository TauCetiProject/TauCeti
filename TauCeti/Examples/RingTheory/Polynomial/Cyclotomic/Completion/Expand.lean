/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Expand.Int
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Taylor
import TauCeti.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Power maps of cyclotomic completions: reference values

On the full integral completion the power maps `q ↦ q ^ a` act on polynomials by substitution:
`q ↦ q` retains `q ^ 2`, `q ↦ q ^ 2` sends `q ^ 2` to `q ^ 4`, and `q ↦ q ^ 3` sends `1 - q` to
`1 - q ^ 3`. Squaring sends a root of `Φ_6` to a root of `Φ_3`, the order `6 / gcd(6, 2)`. By the
evaluation equation, Kontsevich's element `F = ∑ P_n` composed with `q ↦ q ^ 2` takes at `q = -1`
the value `F(1) = 1`, and at `q = i` the value of `F` at `i ^ 2 = -1`.

The order condition cannot be dropped. Every ring map from the integral order-two completion
`ℤ[q]^{2}` to `ℤ` sends `q` to `-1`, since `q` and `q + 2 = 1 + (q + 1)` are units there. So
neither `q ↦ q ^ 2` nor the exponent-zero substitution `q ↦ 1` extends to an endomorphism of
`ℤ[q]^{2}`, continuous or not: after evaluation at `-1` both would send `q` to `1`.

The involution `q ↦ q⁻¹` needs no order condition and exists on `ℤ[q]^{2}` too. The element
`F(q⁻¹)` takes at `q = i` the value `F(-i) = 8 + 3i`, its Taylor expansion at `q = 1` begins
`1 + X + X ^ 2`, against `1 - X + 2 X ^ 2` for `F`, and it is the sum of the series
`∑ (-1) ^ n q ^ (-n (n + 1) / 2) P_n`. At a unit root `ζ` the expansion of `q⁻¹` begins
`ζ⁻¹ - ζ⁻² X`.

Complex conjugation, an automorphism exchanging the primitive fourth roots of unity, carries the
value of an integral completed element at `i` to its value at `-i`. Coefficient change from `ℤ`
to `ℚ` carries the Taylor expansion at the integral root `-1` to the expansion at its image.
-/

public section

open Polynomial
open scoped PowerSeries

namespace TauCeti.Examples

open CycloCompletion

/-- Every order condition holds on the full set of positive orders. -/
private theorem forall_div_gcd_mem_pos (a : ℕ) :
    ∀ m ∈ {n : ℕ | 0 < n}, 0 < m → m / m.gcd a ∈ {n : ℕ | 0 < n} :=
  fun _ _ hm ↦ Nat.div_gcd_pos_of_pos_left a hm

/-- `q ↦ q` retains `q ^ 2`. -/
example : expand ℤ 1 (forall_div_gcd_mem_pos 1) (fromPoly ℤ {n | 0 < n} (X ^ 2)) =
    fromPoly ℤ {n | 0 < n} (X ^ 2) := by
  simp

/-- `q ↦ q ^ 2` sends `q ^ 2` to `q ^ 4`. -/
example : expand ℤ 2 (forall_div_gcd_mem_pos 2) (fromPoly ℤ {n | 0 < n} (X ^ 2)) =
    fromPoly ℤ {n | 0 < n} (X ^ 4) := by
  simp [← pow_mul]

/-- `q ↦ q ^ 3` sends `1 - q` to `1 - q ^ 3`. -/
example : expand ℤ 3 (forall_div_gcd_mem_pos 3) (fromPoly ℤ {n | 0 < n} (1 - X)) =
    fromPoly ℤ {n | 0 < n} (1 - X ^ 3) := by
  simp

/-- The exponent-one power map of a completion to itself is the identity. -/
example (S : Set ℕ) :
    expand ℤ 1 (S := S) (fun m hm _ ↦ by rwa [Nat.gcd_one_right, Nat.div_one]) =
      AlgHom.id ℤ (CycloCompletion ℤ S) := by
  rw [CycloCompletion.expand_one subset_rfl, restrict_rfl]

/-- Squaring sends a root of `Φ_6` to a root of `Φ_3`, in every algebra. -/
example {B : Type*} [Semiring B] [Algebra ℤ B] {ζ : B} (hζ : aeval ζ (cyclotomic 6 ℤ) = 0) :
    aeval (ζ ^ 2) (cyclotomic 3 ℤ) = 0 :=
  aeval_pow_cyclotomic_div_gcd_eq_zero hζ 2

/-- The evaluation equation: `F(q ^ 2)` takes at `q = -1` the value `F(1) = 1`. -/
example : evalRoot (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp)
    (expand ℤ 2 (forall_div_gcd_mem_pos 2) (kontsevich ℤ)) = 1 := by
  rw [evalRoot_expand _ _ _ (n := 1) (by simp) (by simp)]
  simpa using evalRoot_one_kontsevich (R := ℤ) (B := ℤ)

/-- The evaluation equation at `q = i`, a root of order four, uses the root `i ^ 2 = -1` of
order two. -/
example (x : CycloCompletion ℤ {n | 0 < n}) :
    evalRoot (n := 4) (by simp) Complex.I Complex.isPrimitiveRoot_I.aeval_cyclotomic
        (expand ℤ 2 (forall_div_gcd_mem_pos 2) x) =
      evalRoot (n := 2) (by simp) (-1 : ℂ) (by simp) x := by
  rw [evalRoot_expand _ _ _ (n := 2) (by simp) (by simp [Complex.I_sq])]
  simp only [Complex.I_sq]

/-- Complex conjugation exchanges the values at the primitive fourth roots of unity `i`, `-i`. -/
example {S : Set ℕ} (h4 : 4 ∈ S) (x : CycloCompletion ℤ S) :
    starRingEnd ℂ (evalRoot h4 Complex.I Complex.isPrimitiveRoot_I.aeval_cyclotomic x) =
      evalRoot h4 (-Complex.I) Complex.isPrimitiveRoot_neg_I.aeval_cyclotomic x := by
  simpa using (evalRoot_algHom_apply h4 Complex.isPrimitiveRoot_I.aeval_cyclotomic
    (starRingEnd ℂ).toIntAlgHom x).symm

/-- In the order-two completion `q + 2 = 1 + (q + 1)` is a unit: every index divides a power of
`Φ_2 = q + 1`, so modulo every index the class of `q + 1` is nilpotent. -/
private theorem isUnit_fromPoly_X_add_two : IsUnit (fromPoly ℤ {2} (X + 2)) := by
  refine PolyFamilyLimit.isUnit_iff_forall_isUnit_proj.mpr fun f ↦ ?_
  obtain ⟨k, hk⟩ := exists_dvd_prod_cyclotomic_pow (f := (f : ℤ[X])) (s := {2})
    (by rw [Finset.coe_singleton]; exact f.property)
  rw [Finset.prod_singleton, cyclotomic_two] at hk
  have hnil : IsNilpotent (AdjoinRoot.mk (f : ℤ[X]) (X + 1)) :=
    ⟨k, by rw [← map_pow]; exact AdjoinRoot.mk_eq_zero.mpr hk⟩
  have h21 : (X + 2 : ℤ[X]) = 1 + (X + 1) := by ring
  rw [PolyFamilyLimit.proj_fromPoly, h21, map_add, map_one]
  exact hnil.isUnit_one_add

/-- Every ring map from the order-two completion `ℤ[q]^{2}` to `ℤ` sends `q` to `-1`. -/
theorem ringHom_cycloCompletion_two_fromPoly_X_eq_neg_one (φ : CycloCompletion ℤ {2} →+* ℤ) :
    φ (fromPoly ℤ {2} X) = -1 := by
  have h₁ := Int.isUnit_iff.mp (isUnit_fromPoly_X.map φ)
  have h₂ := Int.isUnit_iff.mp (isUnit_fromPoly_X_add_two.map φ)
  rw [map_add, map_add, map_ofNat, map_ofNat] at h₂
  omega

/-- The squaring map does not extend to an endomorphism of the integral order-two completion:
followed by evaluation at `-1` it would send `q` to `1`. -/
example : ¬∃ ψ : CycloCompletion ℤ {2} →ₐ[ℤ] CycloCompletion ℤ {2},
    ψ (fromPoly ℤ {2} X) = fromPoly ℤ {2} (X ^ 2) := by
  rintro ⟨ψ, hX⟩
  have h := ringHom_cycloCompletion_two_fromPoly_X_eq_neg_one
    ((evalRoot (Set.mem_singleton 2) (-1 : ℤ) (by simp)).comp ψ).toRingHom
  simp [hX] at h

/-- Exponent zero needs order one: `q ↦ 1` does not extend to an endomorphism of the integral
order-two completion. -/
example : ¬∃ ψ : CycloCompletion ℤ {2} →ₐ[ℤ] CycloCompletion ℤ {2},
    ψ (fromPoly ℤ {2} X) = fromPoly ℤ {2} (X ^ 0) := by
  rintro ⟨ψ, hX⟩
  have h := ringHom_cycloCompletion_two_fromPoly_X_eq_neg_one
    ((evalRoot (Set.mem_singleton 2) (-1 : ℤ) (by simp)).comp ψ).toRingHom
  simp [hX] at h

/-- The involution `q ↦ q⁻¹` exists on the integral order-two completion, where `q ↦ q ^ 2` does
not, and evaluation at `-1 = (-1)⁻¹` does not see it. -/
example (x : CycloCompletion ℤ {2}) :
    evalRoot (Set.mem_singleton 2) (-1 : ℤ) (by simp) (invert ℤ {2} x) =
      evalRoot (Set.mem_singleton 2) (-1 : ℤ) (by simp) x := by
  simpa using evalRoot_invert (ζ := (-1 : ℤˣ)) (Set.mem_singleton 2) (Set.mem_singleton 2)
    (by simp) (by simp) x

/-- `F(q⁻¹)` takes at `q = i` the value `F(-i) = 8 + 3i`. -/
example : evalRoot (n := 4) (by simp) Complex.I Complex.isPrimitiveRoot_I.aeval_cyclotomic
    (invert ℤ {n | 0 < n} (kontsevich ℤ)) = 8 + 3 * Complex.I := by
  have h := evalRoot_invert (S := {n | 0 < n}) (m := 4) (n := 4)
    (ζ := Units.mk0 _ Complex.I_ne_zero) (by simp) (by simp)
    Complex.isPrimitiveRoot_I.aeval_cyclotomic
    (by simpa using Complex.isPrimitiveRoot_neg_I.aeval_cyclotomic) (kontsevich ℤ)
  rw [evalRoot_kontsevich_of_cyclotomic_four] at h
  simpa using h

/-- `F(q⁻¹)` is the sum of the series `∑ (-1) ^ n q ^ (-n (n + 1) / 2) P_n`. -/
example : HasSum (fun n ↦ (-1) ^ n *
      (↑(unitX ℤ {n | 0 < n})⁻¹ : CycloCompletion ℤ {n | 0 < n}) ^ (n * (n + 1) / 2) *
        fromPoly ℤ {n | 0 < n} (factorialPoly ℤ n))
    (invert ℤ {n | 0 < n} (kontsevich ℤ)) := by
  simpa [Function.comp_def, invert_fromPoly_factorialPoly, kontsevich_def, -invert_fromPoly] using
    (hasSum_factorialSeries fun _ ↦ (1 : ℤ[X])).map (invert ℤ {n | 0 < n}) continuous_invert

/-- At a unit root `ζ`, the Taylor expansion of `q⁻¹` begins `ζ⁻¹ - ζ⁻² X`. -/
example {B : Type*} [CommRing B] {S : Set ℕ} {n : ℕ} (hn : n ∈ S) (ζ : Bˣ)
    (hζ : aeval (ζ : B) (cyclotomic n ℤ) = 0) :
    PowerSeries.coeff 0 (taylorAt hn (ζ : B) hζ (invert ℤ S (fromPoly ℤ S X))) = ↑ζ⁻¹ ∧
      PowerSeries.coeff 1 (taylorAt hn (ζ : B) hζ (invert ℤ S (fromPoly ℤ S X))) =
        -(↑ζ⁻¹ : B) ^ 2 := by
  have h : taylorAt hn (ζ : B) hζ (invert ℤ S (fromPoly ℤ S X)) *
      (PowerSeries.X + PowerSeries.C (ζ : B)) = 1 := by
    simpa using (map_mul (taylorAt hn (ζ : B) hζ) (↑(unitX ℤ S)⁻¹ : CycloCompletion ℤ S)
      ↑(unitX ℤ S)).symm.trans (by simp)
  have h₀ := congrArg (PowerSeries.coeff 0) h
  have h₁ := congrArg (PowerSeries.coeff 1) h
  simp only [mul_add, map_add, PowerSeries.coeff_zero_mul_X, PowerSeries.coeff_mul_C, zero_add,
    PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one, ite_true, one_ne_zero, ite_false] at h₀ h₁
  have h₀' := Units.eq_inv_of_mul_eq_one_right h₀
  refine ⟨h₀', ?_⟩
  rw [h₀'] at h₁
  linear_combination (↑ζ⁻¹ : B) * h₁ - PowerSeries.coeff 1 (taylorAt hn (ζ : B) hζ
    (invert ℤ S (fromPoly ℤ S X))) * ζ.mul_inv

/-- The Taylor expansion of `F(q⁻¹)` at `q = 1` begins `1 + X + X ^ 2`: this is the expansion
`1 - X + 2 X ^ 2 - ⋯` of `F` with `(1 + X)⁻¹ - 1` substituted for its variable. -/
example : ∃ g : ℤ⟦X⟧, taylorAt (n := 1) (by simp) (1 : ℤ) (by simp)
    (invert ℤ {n | 0 < n} (kontsevich ℤ)) =
      1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 * g := by
  have h1 : aeval (1 : ℤ) (cyclotomic 1 ℤ) = 0 := by simp
  -- `V` is the unit `1 + X`, and `u = V⁻¹ - 1` is the substituted series.
  obtain ⟨V, hV⟩ : IsUnit (PowerSeries.X + PowerSeries.C ((1 : ℤˣ) : ℤ)) := by
    have h := (isUnit_fromPoly_X (R := ℤ) (S := {n | 0 < n})).map
      (taylorAt (n := 1) (by simp) (1 : ℤ) h1)
    rw [taylorAt_fromPoly] at h
    simpa using h
  have hVu := V.mul_inv
  rw [hV, Units.val_one, map_one] at hVu
  set u : ℤ⟦X⟧ := (↑V⁻¹ : ℤ⟦X⟧) - PowerSeries.C 1 with hu
  have hu' : (PowerSeries.X + 1) * (1 + u) = 1 := by simpa [hu] using hVu
  have hs : PowerSeries.HasSubst u := by
    refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
    simpa using congrArg PowerSeries.constantCoeff hu'
  have hF : PowerSeries.X ^ 3 ∣ taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) h1
      (kontsevich ℤ) - (1 - PowerSeries.X + 2 * PowerSeries.X ^ 2) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, coeff_taylorAt_one_kontsevich (by omega)]
    interval_cases k <;> simp [two_mul, PowerSeries.coeff_X, PowerSeries.coeff_one,
      PowerSeries.coeff_X_pow]
  obtain ⟨g, hg⟩ := hF
  have h := taylorAt_invert (S := {n | 0 < n}) (m := 1) (n := 1) (ζ := (1 : ℤˣ)) (by simp)
    (by simp) hV (by simp) (by simp) (kontsevich ℤ)
  simp only [inv_one, Units.val_one, ← hu, sub_eq_iff_eq_add.mp hg] at h
  refine ⟨-(1 + u) - 2 * (1 + u) ^ 2 - (1 + u) ^ 3 * PowerSeries.substAlgHom hs g, ?_⟩
  rw [h, ← PowerSeries.coe_substAlgHom hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.substAlgHom_X]
  have hux : u = -(PowerSeries.X * (1 + u)) := by linear_combination hu'
  generalize PowerSeries.substAlgHom hs g = G
  generalize 1 + u = w at hu' hux ⊢
  rw [hux]
  linear_combination (PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 2 * w) * hu'

/-- Order restriction keeps the Taylor expansion of `F` at `q = 1`. -/
example (h : ({1} : Set ℕ) ⊆ {n | 0 < n}) :
    taylorAt (Set.mem_singleton 1) (1 : ℤ) (by simp) (restrict ℤ h (kontsevich ℤ)) =
      taylorAt (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ) := by
  simp

/-- Coefficient change from `ℤ` to `ℚ` carries the Taylor expansion at the integral root `-1` to
the expansion at its image, coefficient by coefficient. -/
example (x : CycloCompletion ℤ {n | 0 < n}) :
    taylorAt (n := 2) (by simp) (-1 : ℚ) (by simp) (map (algebraMap ℤ ℚ) _ x) =
      PowerSeries.map (algebraMap ℤ ℚ) (taylorAt (n := 2) (by simp) (-1 : ℤ) (by simp) x) := by
  rw [taylorAt_map_algebraMap]
  simpa using taylorAt_algHom_apply (S := {n | 0 < n}) (by simp) (ζ := (-1 : ℤ)) (by simp)
    (Algebra.ofId ℤ ℚ) x

end TauCeti.Examples
