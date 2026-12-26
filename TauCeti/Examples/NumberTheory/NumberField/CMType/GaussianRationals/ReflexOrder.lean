/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.NumberField.CMType.GaussianRationals.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Discriminant
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.FieldTheory.Trace

/-!
# The reflex order of `ℚ(i)`, its relative discriminant and the order of conductor three

This file checks the reflex-order API (`TauCeti.CMType.reflexOrder`) on `ℚ(i)` with the CM type
`Φ = {i ↦ I}` of `TauCeti.GaussianRationalsCMType`, over its reflex field `ℚ(I)`.

For every order `O` of `ℚ(i)` the reflex order `R_Φ` is the image of the ring of integers of
`ℚ(I)` (`reflexOrder_Φ_eq_bot`), isomorphic to it by
`TauCeti.CMType.ringOfIntegersEquivReflexOrder`. The order `ℤ[3i]` of conductor three
(`conductorThreeOrder`), made of the `m + 3 n i` with `m, n ∈ ℤ` (`mem_conductorThreeOrder_iff`),
does not contain `i` (`ζ_notMem_conductorThreeOrder`), so it is strictly
smaller than the ring of integers `ℤ[i]` (`conductorThreeOrder_lt_integralClosure`); its reflex
order is nevertheless the same as that of `ℤ[i]` (`reflexOrder_conductorThreeOrder`). The
conductor of the input order is not visible in the reflex order of an imaginary quadratic
field.

The relative discriminant `d_Φ` of the reflex order of `ℤ[3i]` (`TauCeti.CMType.reflexDiscr`) is
the unit ideal of the ring of integers of `ℚ(I)` (`reflexDiscr_conductorThreeOrder`), whereas the
absolute discriminant of `ℤ[3i]`, that of its `ℤ`-basis `1, 3i`, is `-36`
(`discr_one_three_mul_ζ`): the absolute discriminant of the input order is not the relative
discriminant of its reflex order.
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

/-- **The elements of `ℤ[3i]`** are the `m + 3 n i` with `m, n ∈ ℤ`. -/
theorem mem_conductorThreeOrder_iff {x : K} :
    x ∈ conductorThreeOrder ↔ ∃ m n : ℤ, x = m + 3 * n * ζ := by
  have hζ : ζ ^ 2 = -1 := φ.injective (by simp [φ_ζ])
  -- `(3i) ^ 2 = -9`, so `ℤ[3i]` is the `ℤ`-span of `1` and `3i`.
  have hu : (3 * ζ) ^ 2 ∈ Submodule.span ℤ {1, 3 * ζ} :=
    Submodule.mem_span_pair.2 ⟨-9, 0, by simp [Algebra.smul_def, mul_pow, hζ]; norm_num⟩
  rw [← Subalgebra.mem_toSubmodule, conductorThreeOrder,
    TauCeti.Algebra.toSubmodule_adjoin_singleton_eq_span_one_pair hu, Submodule.mem_span_pair]
  refine exists₂_congr fun m n ↦ ?_
  rw [eq_comm]
  simp only [Algebra.smul_def, eq_intCast, mul_one]
  ring_nf

/-- **`i` does not lie in `ℤ[3i]`.** -/
theorem ζ_notMem_conductorThreeOrder : ζ ∉ conductorThreeOrder := by
  intro h
  obtain ⟨m, n, hmn⟩ := mem_conductorThreeOrder_iff.1 h
  -- Under `i ↦ I`, comparing imaginary parts gives `1 = 3 n`.
  have hI : Complex.I = m + 3 * n * Complex.I := by
    simpa only [map_add, map_mul, map_intCast, map_ofNat, φ_ζ] using congrArg φ hmn
  have him : (1 : ℝ) = 3 * n := by simpa using congrArg Complex.im hI
  have h3 : 1 = 3 * n := by exact_mod_cast him
  omega

/-- The order `ℤ[3i]` consists of algebraic integers. -/
theorem conductorThreeOrder_le_integralClosure : conductorThreeOrder ≤ integralClosure ℤ K :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2
    ((mem_integralClosure_iff ℤ K).2 (by
      -- `convert` matches the `ℤ`-algebra structure of `CyclotomicField` with the canonical one.
      convert (isIntegral_natCast 3).mul (isPrimitiveRoot_ζ.isIntegral (by norm_num)) using 2)))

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

/-- **The relative discriminant of the reflex order of `ℤ[3i]` is the unit ideal.** -/
theorem reflexDiscr_conductorThreeOrder :
    Φ.reflexDiscr Φ.reflexField conductorThreeOrder = ⊤ :=
  CMType.reflexDiscr_eq_top_of_natCard_eq_one (natCard_eq_one Φ) le_rfl _

/-- **The absolute discriminant of `ℤ[3i]` is `-36`**: the trace form of `ℚ(i)` on the
`ℤ`-basis `1, 3i` of `ℤ[3i]` (`mem_conductorThreeOrder_iff`) has Gram matrix `diag(2, -18)`. It is
not the relative discriminant of the reflex order, which is the unit ideal
(`reflexDiscr_conductorThreeOrder`). -/
theorem discr_one_three_mul_ζ : Algebra.discr ℚ ![1, 3 * ζ] = -36 := by
  have hζ : ζ ^ 2 = -1 := φ.injective (by simp [φ_ζ])
  have h9 : (3 * ζ) ^ 2 = algebraMap ℚ K (-9) := by
    rw [mul_pow, hζ]
    norm_num
  -- No rational number squares to `-9`, so `3 i` is not rational.
  have hirr : 3 * ζ ∉ (algebraMap ℚ K).range := by
    rintro ⟨q, hq⟩
    have hq2 : q ^ 2 = -9 := (algebraMap ℚ K).injective (by rw [map_pow, hq, h9])
    nlinarith [sq_nonneg q]
  -- `ℚ(i)` has degree `2 · |Φ| = 2`; the cyclotomic instance behind
  -- `finrank_eq_two_of_isCyclotomicExtension_four` is local to the file defining `K`.
  have h2 : Module.finrank ℚ K = 2 := by
    rw [← Φ.two_mul_card_eq_finrank, natCard_eq_one]
  rw [TauCeti.Algebra.discr_one_elem_eq_of_sq_algebraMap h2 h9 hirr]
  norm_num

end TauCeti.GaussianRationalsCMType
