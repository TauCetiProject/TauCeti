/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-!
# The order of conductor `f` in the model `ℚ(√d)`

Let `d` be a squarefree integer other than `1`, and let `ω_D` be the generator of the ring of
integers of the model `ℚ(√d) = QuadraticAlgebra ℚ d 0`: `ω_D = ω = √d` when `d ≢ 1 (mod 4)`, and
`ω_D = (1 + ω)/2` when `d ≡ 1 (mod 4)`. For every `f ≥ 1`, this file proves that the order
`O_f = ℤ + f 𝓞 K` of conductor `f` (`TauCeti.GlobalNumberFields.intAddMulOrder`) is

```text
O_f = ℤ + ℤ · f ω_D = ℤ[f ω_D],
```

and gives the corresponding coordinate test for membership in `O_f`, extending the integrality
tests `QuadraticAlgebra.isIntegral_iff_of_mod_four_ne_one` and
`QuadraticAlgebra.isIntegral_iff_of_mod_four_eq_one` (the case `f = 1`):

* if `d ≢ 1 (mod 4)`, then `x ∈ O_f` exactly when `x.re ∈ ℤ` and `x.im ∈ fℤ`;
* if `d ≡ 1 (mod 4)`, then `x ∈ O_f` exactly when `x.re - x.im ∈ ℤ` and `2 x.im ∈ fℤ`.

In particular, for `d ≡ 1 (mod 4)` the ring `ℤ[√d]` is the order of conductor `2`, not the ring of
integers (`QuadraticAlgebra.intAddMulOrder_two_eq_adjoin_omega_of_mod_four_eq_one`).

## Main results

* `QuadraticAlgebra.mem_intAddMulOrder_iff_exists_of_mod_four_ne_one`,
  `QuadraticAlgebra.mem_intAddMulOrder_iff_exists_of_mod_four_eq_one`: the elements of `O_f` are the
  `a + b f ω_D` with `a, b ∈ ℤ`.
* `QuadraticAlgebra.mem_intAddMulOrder_iff_of_mod_four_ne_one`,
  `QuadraticAlgebra.mem_intAddMulOrder_iff_of_mod_four_eq_one`: the coordinate tests.
* `QuadraticAlgebra.toSubmodule_intAddMulOrder_eq_span_of_mod_four_ne_one`,
  `QuadraticAlgebra.toSubmodule_intAddMulOrder_eq_span_of_mod_four_eq_one`:
  `O_f = ℤ + ℤ · f ω_D` as `ℤ`-modules.
* `QuadraticAlgebra.intAddMulOrder_eq_adjoin_of_mod_four_ne_one`,
  `QuadraticAlgebra.intAddMulOrder_eq_adjoin_of_mod_four_eq_one`: `O_f = ℤ[f ω_D]`.
* `QuadraticAlgebra.intAddMulOrder_two_eq_adjoin_omega_of_mod_four_eq_one`: `O_2 = ℤ[√d]` when
  `d ≡ 1 (mod 4)`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §7, Lemma 7.2.
-/

public section

open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder

namespace QuadraticAlgebra

variable {d : ℤ} [Fact (¬ IsSquare d)] {f : ℕ} [NeZero f]

/-! ### The case `d ≢ 1 (mod 4)`: `O_f = ℤ + ℤ · f √d` -/

section ModFourNeOne

variable (hsf : Squarefree d) (hd4 : d % 4 ≠ 1)

include hsf hd4 in
/-- **The order of conductor `f` in `ℚ(√d)`, `d ≢ 1 (mod 4)`.** Its elements are the
`a + b f √d` with `a, b ∈ ℤ`. -/
theorem mem_intAddMulOrder_iff_exists_of_mod_four_ne_one {x : QuadraticAlgebra ℚ (d : ℚ) 0} :
    x ∈ (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra ↔
      ∃ a b : ℤ, x = a + b * (f * (ω : QuadraticAlgebra ℚ (d : ℚ) 0)) := by
  rw [mem_intAddMulOrder]
  constructor
  · rintro ⟨a, y, rfl⟩
    -- Write the algebraic integer `y` as `m + n √d` with `m, n ∈ ℤ`.
    set z := ringOfIntegersEquiv hsf hd4 y
    have hy : (y : QuadraticAlgebra ℚ (d : ℚ) 0) = ⟨z.re, z.im⟩ := by
      rw [← ringOfIntegersEquiv_symm_apply_coe hsf hd4, AlgEquiv.symm_apply_apply]
    refine ⟨a + f * z.re, z.im, ?_⟩
    rw [hy]
    ext <;> simp [mul_comm]
  · rintro ⟨a, b, rfl⟩
    refine ⟨a, (ringOfIntegersEquiv hsf hd4).symm ⟨0, b⟩, ?_⟩
    rw [ringOfIntegersEquiv_symm_apply_coe]
    ext <;> simp [mul_comm]

include hsf hd4 in
/-- **The membership test for the order of conductor `f` in `ℚ(√d)`, `d ≢ 1 (mod 4)`.** An element
`x` of `ℚ(√d)` lies in `ℤ + f 𝓞 K` exactly when `x.re` is an integer and `x.im` is an integer
multiple of `f`. -/
theorem mem_intAddMulOrder_iff_of_mod_four_ne_one (x : QuadraticAlgebra ℚ (d : ℚ) 0) :
    x ∈ (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra ↔
      (∃ m : ℤ, x.re = m) ∧ ∃ n : ℤ, x.im = f * n := by
  rw [mem_intAddMulOrder_iff_exists_of_mod_four_ne_one hsf hd4]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, by simp⟩, ⟨b, by simp [mul_comm]⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨m, n, by ext <;> simp [hm, hn, mul_comm]⟩

include hsf hd4 in
/-- **`O_f = ℤ + ℤ · f √d`** for `d ≢ 1 (mod 4)`, as `ℤ`-modules. -/
theorem toSubmodule_intAddMulOrder_eq_span_of_mod_four_ne_one :
    Subalgebra.toSubmodule (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra =
      Submodule.span ℤ {1, (f : QuadraticAlgebra ℚ (d : ℚ) 0) * ω} := by
  ext x
  rw [Subalgebra.mem_toSubmodule, mem_intAddMulOrder_iff_exists_of_mod_four_ne_one hsf hd4,
    Submodule.mem_span_pair]
  simp only [zsmul_eq_mul, mul_one, eq_comm]

include hsf hd4 in
/-- **`O_f = ℤ[f √d]`** for `d ≢ 1 (mod 4)`. -/
theorem intAddMulOrder_eq_adjoin_of_mod_four_ne_one :
    (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra =
      Algebra.adjoin ℤ {(f : QuadraticAlgebra ℚ (d : ℚ) 0) * ω} := by
  refine le_antisymm (fun x hx ↦ ?_) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    ((mem_intAddMulOrder_iff_exists_of_mod_four_ne_one hsf hd4).mpr ⟨0, 1, by simp⟩)))
  obtain ⟨a, b, rfl⟩ := (mem_intAddMulOrder_iff_exists_of_mod_four_ne_one hsf hd4).mp hx
  exact add_mem (intCast_mem _ a)
    (mul_mem (intCast_mem _ b) (Algebra.self_mem_adjoin_singleton _ _))

end ModFourNeOne

/-! ### The case `d ≡ 1 (mod 4)`: `O_f = ℤ + ℤ · f (1 + √d)/2` -/

section ModFourEqOne

variable (hsf : Squarefree d) (hd4 : d % 4 = 1)

/-- The coordinates of `(1 + √d)/2` in `ℚ(√d)`. -/
private theorem one_add_omega_div_two :
    ((1 + ω) / 2 : QuadraticAlgebra ℚ (d : ℚ) 0) = ⟨1 / 2, 1 / 2⟩ := by
  rw [div_eq_iff two_ne_zero]
  ext <;> simp

include hsf hd4 in
/-- **The order of conductor `f` in `ℚ(√d)`, `d ≡ 1 (mod 4)`.** Its elements are the
`a + b f (1 + √d)/2` with `a, b ∈ ℤ`. -/
theorem mem_intAddMulOrder_iff_exists_of_mod_four_eq_one {x : QuadraticAlgebra ℚ (d : ℚ) 0} :
    x ∈ (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra ↔
      ∃ a b : ℤ, x = a + b * (f * ((1 + ω) / 2 : QuadraticAlgebra ℚ (d : ℚ) 0)) := by
  rw [mem_intAddMulOrder, one_add_omega_div_two]
  constructor
  · rintro ⟨a, y, rfl⟩
    -- Write the algebraic integer `y` as `m + n (1 + √d)/2` with `m, n ∈ ℤ`.
    set z := ringOfIntegersEquivHalf hsf hd4 y
    have hy : (y : QuadraticAlgebra ℚ (d : ℚ) 0) = ⟨z.re + z.im / 2, z.im / 2⟩ := by
      rw [← ringOfIntegersEquivHalf_symm_apply_coe hsf hd4, AlgEquiv.symm_apply_apply]
    refine ⟨a + f * z.re, z.im, ?_⟩
    rw [hy]
    ext <;> simp <;> ring
  · rintro ⟨a, b, rfl⟩
    refine ⟨a, (ringOfIntegersEquivHalf hsf hd4).symm ⟨0, b⟩, ?_⟩
    rw [ringOfIntegersEquivHalf_symm_apply_coe]
    ext <;> simp <;> ring

include hsf hd4 in
/-- **The membership test for the order of conductor `f` in `ℚ(√d)`, `d ≡ 1 (mod 4)`.** An element
`x` of `ℚ(√d)` lies in `ℤ + f 𝓞 K` exactly when `x.re - x.im` is an integer and `2 x.im` is an
integer multiple of `f`. -/
theorem mem_intAddMulOrder_iff_of_mod_four_eq_one (x : QuadraticAlgebra ℚ (d : ℚ) 0) :
    x ∈ (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra ↔
      (∃ m : ℤ, x.re - x.im = m) ∧ ∃ n : ℤ, 2 * x.im = f * n := by
  rw [mem_intAddMulOrder_iff_exists_of_mod_four_eq_one hsf hd4, one_add_omega_div_two]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, by simp⟩, ⟨b, by simp; ring⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨m, n, ?_⟩
    ext
    · simp only [re_add, re_intCast, re_mul, re_natCast, im_intCast, im_mul, im_natCast]
      linear_combination hm + hn / 2
    · simp only [im_add, im_intCast, im_mul, im_natCast, re_intCast, re_natCast]
      linear_combination hn / 2

include hsf hd4 in
/-- **`O_f = ℤ + ℤ · f (1 + √d)/2`** for `d ≡ 1 (mod 4)`, as `ℤ`-modules. -/
theorem toSubmodule_intAddMulOrder_eq_span_of_mod_four_eq_one :
    Subalgebra.toSubmodule (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra =
      Submodule.span ℤ {1, (f : QuadraticAlgebra ℚ (d : ℚ) 0) * ((1 + ω) / 2)} := by
  ext x
  rw [Subalgebra.mem_toSubmodule, mem_intAddMulOrder_iff_exists_of_mod_four_eq_one hsf hd4,
    Submodule.mem_span_pair]
  simp only [zsmul_eq_mul, mul_one, eq_comm]

include hsf hd4 in
/-- **`O_f = ℤ[f (1 + √d)/2]`** for `d ≡ 1 (mod 4)`. -/
theorem intAddMulOrder_eq_adjoin_of_mod_four_eq_one :
    (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) f).toSubalgebra =
      Algebra.adjoin ℤ {(f : QuadraticAlgebra ℚ (d : ℚ) 0) * ((1 + ω) / 2)} := by
  refine le_antisymm (fun x hx ↦ ?_) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    ((mem_intAddMulOrder_iff_exists_of_mod_four_eq_one hsf hd4).mpr ⟨0, 1, by simp⟩)))
  obtain ⟨a, b, rfl⟩ := (mem_intAddMulOrder_iff_exists_of_mod_four_eq_one hsf hd4).mp hx
  exact add_mem (intCast_mem _ a)
    (mul_mem (intCast_mem _ b) (Algebra.self_mem_adjoin_singleton _ _))

include hsf hd4 in
/-- **`ℤ[√d]` is the order of conductor `2`** when `d ≡ 1 (mod 4)`: `ℤ + 2 𝓞 K = ℤ[√d]`. -/
theorem intAddMulOrder_two_eq_adjoin_omega_of_mod_four_eq_one :
    (intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) 2).toSubalgebra = Algebra.adjoin ℤ {ω} := by
  -- `O_2 = ℤ[2 · (1 + √d)/2] = ℤ[1 + √d]`, and `1 + √d` and `√d` generate the same subalgebra.
  rw [intAddMulOrder_eq_adjoin_of_mod_four_eq_one hsf hd4, Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero]
  refine le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    (add_mem (one_mem _) (Algebra.self_mem_adjoin_singleton _ _))))
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_))
  have h := sub_mem (Algebra.self_mem_adjoin_singleton ℤ (1 + ω : QuadraticAlgebra ℚ (d : ℚ) 0))
    (one_mem _)
  rwa [add_sub_cancel_left] at h

end ModFourEqOne

end QuadraticAlgebra
