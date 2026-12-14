/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.NumberField.CMType.GaussianRationals.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Order

/-!
# The reflex order of `ℚ(i)` and the order of conductor three

This file checks the reflex-order API (`TauCeti.CMType.reflexOrder`) on `ℚ(i)` with the CM type
`Φ = {i ↦ I}` of `TauCeti.GaussianRationalsCMType`, over its reflex field `ℚ(I)`.

For every order `O` of `ℚ(i)` the reflex order `R_Φ` is the image of the ring of integers of
`ℚ(I)` (`reflexOrder_Φ_eq_bot`), isomorphic to it by
`TauCeti.CMType.ringOfIntegersEquivReflexOrder`. The order `ℤ[3i]` of conductor three
(`conductorThreeOrder`) does not contain `i` (`ζ_notMem_conductorThreeOrder`), so it is strictly
smaller than the ring of integers `ℤ[i]` (`conductorThreeOrder_lt_integralClosure`); its reflex
order is nevertheless the same as that of `ℤ[i]` (`reflexOrder_conductorThreeOrder`). The
conductor of the input order is not visible in the reflex order of an imaginary quadratic
field.
-/

public section

open NumberField

namespace TauCeti.GaussianRationalsCMType

/-- **The reflex order of `ℚ(i)` is the ring of integers of its reflex field.** For every order
`O` of `ℚ(i)`, the reflex order of `Φ = {i ↦ I}` is the image of `𝓞 ℚ(I)`. -/
theorem reflexOrder_Φ_eq_bot {O : Subalgebra ℤ K} (hO : O ≤ integralClosure ℤ K) :
    Φ.reflexOrder Φ.reflexField O = ⊥ :=
  CMType.reflexOrder_eq_bot_of_coe_eq_singleton coe_Φ le_rfl hO

/-- The order `ℤ[3i]` of `ℚ(i)`, of conductor three. -/
noncomputable def conductorThreeOrder : Subalgebra ℤ K :=
  Algebra.adjoin ℤ {3 * ζ}

/-- The elements `m + 3 n i` with `m, n ∈ ℤ` form a subring of `ℚ(i)`. -/
private noncomputable def conductorThreeSubalgebra : Subalgebra ℤ K where
  carrier := {x | ∃ m n : ℤ, x = m + 3 * n * ζ}
  mul_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    refine ⟨m * m' - 9 * n * n', m * n' + n * m', ?_⟩
    have hζ : ζ ^ 2 = -1 := by
      have h := isPrimitiveRoot_ζ.pow_eq_one
      have h' : ζ ^ 2 ≠ 1 := isPrimitiveRoot_ζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
      have hfac : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 hfac with h₁ | h₁
      · exact absurd (sub_eq_zero.1 h₁) h'
      · linear_combination h₁
    push_cast
    linear_combination (9 * (n : K) * n') * hζ
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m + m', n + n', by push_cast; ring⟩
  algebraMap_mem' r := ⟨r, 0, by simp⟩

/-- **`i` does not lie in `ℤ[3i]`.** -/
theorem ζ_notMem_conductorThreeOrder : ζ ∉ conductorThreeOrder := by
  intro h
  have hle : conductorThreeOrder ≤ conductorThreeSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨0, 1, by simp⟩)
  obtain ⟨m, n, hmn⟩ := hle h
  -- Under `i ↦ I`, comparing imaginary parts gives `1 = 3 n`.
  have him := congrArg (fun x : K ↦ (φ x).im) hmn
  simp only [φ_ζ, Complex.I_im, map_add, map_intCast, map_mul, map_ofNat, Complex.add_im,
    Complex.intCast_im, Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.intCast_re,
    Complex.im_ofNat, mul_zero, sub_zero, mul_one, zero_mul, add_zero, Complex.I_re,
    zero_add] at him
  have h3 : (3 * n : ℤ) = 1 := by
    have h' : ((3 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h'
  omega

/-- The order `ℤ[3i]` consists of algebraic integers. -/
theorem conductorThreeOrder_le_integralClosure : conductorThreeOrder ≤ integralClosure ℤ K :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2
    ((mem_integralClosure_iff ℤ K).2 (by
      -- `CyclotomicField` carries its own `ℤ`-algebra structure, equal to the canonical one.
      convert (isIntegral_natCast 3).mul (isPrimitiveRoot_ζ.isIntegral (by norm_num)) using 2
      exact Subsingleton.elim _ _)))

/-- `ℤ[3i]` is strictly smaller than the ring of integers `ℤ[i]` of `ℚ(i)`. -/
theorem conductorThreeOrder_lt_integralClosure : conductorThreeOrder < integralClosure ℤ K :=
  lt_of_le_of_ne conductorThreeOrder_le_integralClosure fun h ↦
    ζ_notMem_conductorThreeOrder (h ▸ isPrimitiveRoot_ζ.isIntegral (by norm_num))

/-- **The reflex order does not see the conductor.** The order `ℤ[3i]` of conductor three and the
ring of integers `ℤ[i]` of `ℚ(i)` have the same reflex order for `Φ = {i ↦ I}`. -/
theorem reflexOrder_conductorThreeOrder :
    Φ.reflexOrder Φ.reflexField conductorThreeOrder =
      Φ.reflexOrder Φ.reflexField (integralClosure ℤ K) := by
  rw [reflexOrder_Φ_eq_bot conductorThreeOrder_le_integralClosure, reflexOrder_Φ_eq_bot le_rfl]

end TauCeti.GaussianRationalsCMType
