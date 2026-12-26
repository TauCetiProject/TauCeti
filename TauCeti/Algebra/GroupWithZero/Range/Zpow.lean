/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Hom
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Set.Operations
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Data.Set.Image

/-!
# Integer powers in the range of a monoid-with-zero homomorphism

Let `f : A →*₀ K` be an injective homomorphism from a monoid with zero to a group with zero, and
let `a : A` be nonzero and not a unit. The integer powers of `f a` in the range of `f` are those
with nonnegative exponent. So multiplication by `f a ^ n` preserves the range of `f` only for
`n = 0`. An example is a domain in its fraction field.

## Main results

* `MonoidWithZeroHom.zpow_mem_range_iff`: under these hypotheses, `f a ^ n` lies in the range of
  `f` exactly when `0 ≤ n`.
* `MonoidWithZeroHom.image_zpow_mul_range_eq_iff`: under these hypotheses, `x ↦ f a ^ n * x` maps
  the range of `f` onto itself exactly when `n = 0`.
-/

public section

namespace MonoidWithZeroHom

variable {A K : Type*} [MonoidWithZero A] [GroupWithZero K] {f : A →*₀ K} {a : A} {n : ℤ}

/-- Let `f` be an injective homomorphism to a group with zero, and let `a` be nonzero and not a
unit. Then `f a ^ n` lies in the range of `f` exactly when `n` is nonnegative. -/
theorem zpow_mem_range_iff (hf : Function.Injective f) (ha : a ≠ 0) (hu : ¬IsUnit a) :
    f a ^ n ∈ Set.range f ↔ 0 ≤ n := by
  refine ⟨fun ⟨b, hb⟩ => ?_, fun hn => ?_⟩
  · by_contra hn
    obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero (Int.not_le.1 hn)
    have ha' : f a ^ (m + 1) ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff f hf).2 ha)
    rw [zpow_negSucc] at hb
    have h₁ : a ^ (m + 1) * b = 1 := hf <| by
      rw [map_mul, map_pow, hb, mul_inv_cancel₀ ha', map_one]
    have h₂ : b * a ^ (m + 1) = 1 := hf <| by
      rw [map_mul, map_pow, hb, inv_mul_cancel₀ ha', map_one]
    exact hu ((isUnit_pow_iff m.succ_ne_zero).1 ⟨⟨a ^ (m + 1), b, h₁, h₂⟩, rfl⟩)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact ⟨a ^ n, by rw [map_pow, zpow_natCast]⟩

/-- Let `f` be an injective homomorphism to a group with zero, and let `a` be nonzero and not a
unit. Then multiplication by `f a ^ n` maps the range of `f` onto itself exactly when `n = 0`. -/
theorem image_zpow_mul_range_eq_iff (hf : Function.Injective f) (ha : a ≠ 0) (hu : ¬IsUnit a) :
    (fun x => f a ^ n * x) '' Set.range f = Set.range f ↔ n = 0 := by
  refine ⟨fun h => Int.le_antisymm ?_ ?_, by rintro rfl; simp⟩
  · obtain ⟨w, hw, hw'⟩ : (1 : K) ∈ (fun x => f a ^ n * x) '' Set.range f := by
      rw [h]
      exact ⟨1, map_one f⟩
    rw [eq_inv_of_mul_eq_one_right hw', ← zpow_neg, zpow_mem_range_iff hf ha hu] at hw
    exact Int.neg_nonneg.1 hw
  · rw [← zpow_mem_range_iff hf ha hu, ← h]
    exact ⟨1, ⟨1, map_one f⟩, mul_one _⟩

end MonoidWithZeroHom
