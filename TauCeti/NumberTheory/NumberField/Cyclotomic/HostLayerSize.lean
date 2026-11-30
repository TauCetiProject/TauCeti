/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.CompatibleTower
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Embedding
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.LogDiscriminant

/-!
# Degree and discriminant bounds for full dyadic host layers

Let `M` be contained in the cyclotomic field of level `f`. Adjoin `ζ_(2^(n+2))` and the
square roots of `-q` and `-r`, for positive integers `q` and `r`. The resulting
compositum lies in the cyclotomic field of level `2^(n+2) * f * q * r` and has degree at most
`8 * 2^n * [M : ℚ]`. Layer zero is `M(i, √-q, √-r)`. At bounded height the logarithmic
absolute discriminant is bounded linearly in `log q + log r`, as needed for uniform
estimates on twists in cyclotomic towers.
-/

public section

open IntermediateField Module NumberField

namespace TauCeti.CompatibleCyclotomicTower

variable {Ω : Type*} [Field Ω] [CharZero Ω] (T : CompatibleCyclotomicTower Ω)

/-- The full dyadic layer over `M`, with two rational square roots adjoined, has degree at most
`8 * 2^n * [M : ℚ]`. This bound does not require disjointness of any of the factors. -/
theorem finrank_fullDyadicLayer_le (M : IntermediateField ℚ Ω) (n : ℕ)
    {a b : ℚ} {x y : Ω} (hx : x ^ 2 = algebraMap ℚ Ω a) (hy : y ^ 2 = algebraMap ℚ Ω b) :
    finrank ℚ ↥(M ⊔ T.field ℚ (2 ^ (n + 2)) ⊔ ℚ⟮x⟯ ⊔ ℚ⟮y⟯) ≤
      8 * 2 ^ n * finrank ℚ M := by
  let E := M ⊔ T.field ℚ (2 ^ (n + 2))
  have hE : finrank ℚ E ≤ finrank ℚ M * 2 ^ (n + 1) := by
    have h := finrank_sup_le M (T.field ℚ (2 ^ (n + 2)))
    simpa only [IsCyclotomicExtension.Rat.finrank (2 ^ (n + 2)) (T.field ℚ (2 ^ (n + 2))),
      Nat.totient_prime_pow_succ Nat.prime_two, Nat.reduceSub, mul_one] using h
  calc
    _ ≤ finrank ℚ ↥(E ⊔ ℚ⟮x⟯) * 2 :=
      (E ⊔ ℚ⟮x⟯).finrank_sup_adjoin_simple_le_mul_two (hy ▸ (E ⊔ ℚ⟮x⟯).algebraMap_mem b)
    _ ≤ (finrank ℚ E * 2) * 2 := Nat.mul_le_mul_right 2
      (E.finrank_sup_adjoin_simple_le_mul_two (hx ▸ E.algebraMap_mem a))
    _ ≤ (finrank ℚ M * 2 ^ (n + 1) * 2) * 2 :=
      Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 2 hE)
    _ = _ := by rw [pow_succ]; ring

/-- The full dyadic layer with two square roots adjoined lies in a cyclotomic field when the
level is a multiple of the dyadic level and four times each absolute radicand, and the field
already contains the base. -/
theorem fullDyadicLayer_le_field {M : IntermediateField ℚ Ω} {N : ℕ} [NeZero N]
    (hM : M ≤ T.field ℚ N) {n q r : ℕ} (hn : 2 ^ (n + 2) ∣ N) (hq : 4 * q ∣ N)
    (hr : 4 * r ∣ N) {x y : Ω} (hx : x ^ 2 = -(q : Ω)) (hy : y ^ 2 = -(r : Ω)) :
    M ⊔ T.field ℚ (2 ^ (n + 2)) ⊔ ℚ⟮x⟯ ⊔ ℚ⟮y⟯ ≤ T.field ℚ N := by
  have aux {p : ℕ} {z : Ω} (hdvd : 4 * p ∣ N) (hz : z ^ 2 = -(p : Ω)) :
      ℚ⟮z⟯ ≤ T.field ℚ N := by
    refine adjoin_simple_le_iff.mpr (Multiquadratic.mem_of_sq_eq_intCast (NeZero.pos N)
      (T.isPrimitiveRoot_root N) (T.root_mem_field ℚ N) (m := -(p : ℤ)) ?_ ?_)
    · simpa using hdvd
    · simpa using hz
  exact sup_le (sup_le (sup_le hM (T.field_le ℚ hn)) (aux hq hx)) (aux hr hy)

/-- At height `n`, the logarithmic absolute discriminant of the full dyadic layer is at most
its degree times the logarithm of the ambient cyclotomic level. -/
theorem log_abs_discr_fullDyadicLayer_le {M : IntermediateField ℚ Ω} {f : ℕ} [NeZero f]
    (hM : M ≤ T.field ℚ f) (n : ℕ) {q r : ℕ} [NeZero q] [NeZero r] {x y : Ω}
    (hx : x ^ 2 = -(q : Ω)) (hy : y ^ 2 = -(r : Ω))
    [NumberField ↥(M ⊔ T.field ℚ (2 ^ (n + 2)) ⊔ ℚ⟮x⟯ ⊔ ℚ⟮y⟯)] :
    let F := M ⊔ T.field ℚ (2 ^ (n + 2)) ⊔ ℚ⟮x⟯ ⊔ ℚ⟮y⟯
    Real.log |(discr F : ℝ)| ≤ (finrank ℚ F : ℝ) * Real.log (2 ^ (n + 2) * f * q * r) := by
  let N := 2 ^ (n + 2) * f * q * r
  have : NeZero N := ⟨by simp [N, NeZero.ne]⟩
  let F := M ⊔ T.field ℚ (2 ^ (n + 2)) ⊔ ℚ⟮x⟯ ⊔ ℚ⟮y⟯
  let E := T.field ℚ N
  have hN : N = 4 * 2 ^ n * f * q * r := by dsimp [N]; rw [pow_add]; ring
  have hFE : F ≤ E := by
    apply T.fullDyadicLayer_le_field _ _ _ _ hx hy
    · exact hM.trans (T.field_le ℚ ((dvd_mul_left ..).trans
        ((dvd_mul_right ..).trans (dvd_mul_right ..))))
    · exact (dvd_mul_right ..).trans ((dvd_mul_right ..).trans (dvd_mul_right ..))
    · rw [hN]
      convert dvd_mul_right (4 * q) (2 ^ n * f * r) using 1; ac_rfl
    · rw [hN]
      convert dvd_mul_right (4 * r) (2 ^ n * f * q) using 1; ac_rfl
  let : Algebra F E := (inclusion hFE).toAlgebra
  simpa only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    IsCyclotomicExtension.Rat.log_abs_discr_le F E N

/-- At any height `n ≤ j`, the discriminant term `log (2 * |d|)` of a full dyadic layer has
an affine upper bound in `log q + log r` with coefficients depending only on `j`, the base
cyclotomic level `f` and the degree of the base field. -/
theorem log_two_mul_abs_discr_fullDyadicLayer_le {M : IntermediateField ℚ Ω} {f : ℕ} [NeZero f]
    (hM : M ≤ T.field ℚ f) {n j : ℕ} (hn : n ≤ j) {q r : ℕ} [NeZero q] [NeZero r]
    {x y : Ω} (hx : x ^ 2 = -(q : Ω)) (hy : y ^ 2 = -(r : Ω))
    [NumberField ↥(M ⊔ T.field ℚ (2 ^ (n + 2)) ⊔ ℚ⟮x⟯ ⊔ ℚ⟮y⟯)] :
    let F := M ⊔ T.field ℚ (2 ^ (n + 2)) ⊔ ℚ⟮x⟯ ⊔ ℚ⟮y⟯
    Real.log (2 * |(discr F : ℝ)|) ≤
      Real.log 2 + (8 * 2 ^ j * (finrank ℚ M : ℝ)) *
        (((j : ℝ) + 2) * Real.log 2 + Real.log f + Real.log q + Real.log r) := by
  let F := M ⊔ T.field ℚ (2 ^ (n + 2)) ⊔ ℚ⟮x⟯ ⊔ ℚ⟮y⟯
  have hx' : x ^ 2 = algebraMap ℚ Ω (-(q : ℚ)) := by simpa using hx
  have hy' : y ^ 2 = algebraMap ℚ Ω (-(r : ℚ)) := by simpa using hy
  have hdeg : (finrank ℚ F : ℝ) ≤ 8 * 2 ^ j * (finrank ℚ M : ℝ) := by
    exact_mod_cast (T.finrank_fullDyadicLayer_le M n hx' hy').trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn)))
  have hf₀ : (0 : ℝ) < f := Nat.cast_pos.mpr (NeZero.pos f)
  have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have hd : |(discr F : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hlog : 0 ≤ Real.log ((2 : ℝ) ^ (n + 2) * f * q * r) := by
    apply Real.log_nonneg
    have hN : 1 ≤ 2 ^ (n + 2) * f * q * r := Nat.one_le_iff_ne_zero.mpr (by simp [NeZero.ne])
    exact_mod_cast hN
  dsimp only
  rw [Real.log_mul two_ne_zero hd]
  apply add_le_add_right
  refine (T.log_abs_discr_fullDyadicLayer_le hM n hx hy).trans ((mul_le_mul_of_nonneg_right
    hdeg hlog).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [Real.log_mul (by positivity) hr₀.ne', Real.log_mul (by positivity) hq₀.ne',
    Real.log_mul (by positivity) hf₀.ne', Real.log_pow, Nat.cast_add, Nat.cast_ofNat]
  gcongr

end TauCeti.CompatibleCyclotomicTower
