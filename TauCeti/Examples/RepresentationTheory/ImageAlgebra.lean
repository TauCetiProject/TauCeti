/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RepresentationTheory.ImageAlgebra
import TauCeti.RepresentationTheory.Irreducible

/-!
# Check: the image algebra needs the character field as its base

Let `K` be a field of characteristic zero containing a primitive cube root of unity `ζ`, for
instance `ℚ(ζ₃)` or `ℂ`, and `χ` the faithful character of `ℤ/3` sending `1` to `ζ`, acting on
the line `K`. The `ℚ`-span of the image of `χ` in `End_K(K)` is two-dimensional, and the
`ℚ`-algebra it spans is not central over `ℚ`: the image consists of commuting operators, and
multiplication by `ζ` is not a rational scalar. Over the character field `k(χ)`, by contrast, the
image algebra `B(χ)` of `Representation.imageAlgebra` is one-dimensional. So `B(ρ)` must be formed
over `k(ρ)`, not over the prime field.
-/

public section

open Module

namespace TauCeti.Examples.ImageAlgebra

variable {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

include hζ in
/-- Powers of a cube root of unity only depend on the exponent modulo `3`. -/
theorem pow_mod_three (n : ℕ) : ζ ^ (n % 3) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

/-- The faithful character of `ℤ/3` sending `1` to `ζ`, as a representation on the line `K`:
`a ∈ ℤ/3` acts by multiplication by `ζ ^ a`. -/
def χ : Representation K (Multiplicative (ZMod 3)) K where
  toFun a := ζ ^ a.toAdd.val • (1 : Module.End K K)
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, pow_mod_three hζ, pow_add, smul_mul_smul_comm, one_mul]

/-- `χ(a)` is multiplication by `ζ ^ a`. -/
theorem χ_apply (a : Multiplicative (ZMod 3)) (x : K) : χ hζ a x = ζ ^ a.toAdd.val * x :=
  (rfl)

/-- Two `K`-linear endomorphisms of the line `K` commute. -/
theorem commute_end (f g : Module.End K K) : Commute f g := by
  have key (h : Module.End K K) (x : K) : h x = x * h 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine LinearMap.ext_ring ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, key f (g 1), key g (f 1), mul_comm]

/-- Every power of `ζ` is a value of `χ` at `1`. -/
theorem exists_χ_apply_one_eq_pow (n : ℕ) : ∃ a, χ hζ a 1 = ζ ^ n :=
  ⟨Multiplicative.ofAdd (n : ZMod 3), by
    rw [χ_apply, mul_one, toAdd_ofAdd, ZMod.val_natCast, pow_mod_three hζ]⟩

variable [CharZero K]

include hζ in
/-- A primitive cube root of unity is not rational. -/
theorem ratCast_ne (q : ℚ) : (q : K) ≠ ζ := by
  intro h1
  have hq1 : q = 1 := by
    have h3 : ((q ^ 3 : ℚ) : K) = ((1 ^ 3 : ℚ) : K) := by
      rw [Rat.cast_pow, h1, hζ.pow_eq_one, one_pow, Rat.cast_one]
    exact (Odd.pow_injective (by decide : Odd 3)) (Rat.cast_injective h3)
  exact hζ.ne_one (by norm_num) (by rw [← h1, hq1, Rat.cast_one])

/-- **The `ℚ`-span of the image of `χ` is two-dimensional.** -/
theorem finrank_span_range_χ : finrank ℚ (Submodule.span ℚ (Set.range (χ hζ))) = 2 := by
  -- Evaluation at `1` is a `ℚ`-linear isomorphism `End_K(K) ≃ K`.
  let e : Module.End K K ≃ₗ[ℚ] K := LinearMap.ringLmapEquivSelf K ℚ K
  have he (f : Module.End K K) : e f = f 1 := rfl
  -- The image of the span under `e` is the span of `1, ζ`, since `ζ² = -1 - ζ`.
  have hspan : (Submodule.span ℚ (Set.range (χ hζ))).map (e : Module.End K K →ₗ[ℚ] K) =
      Submodule.span ℚ (Set.range ![1, ζ]) := by
    rw [Submodule.map_span, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨a, rfl⟩
      simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, he, χ_apply, mul_one]
      have hval : a.toAdd.val < 3 := ZMod.val_lt _
      interval_cases a.toAdd.val
      · exact Submodule.subset_span ⟨0, by simp⟩
      · exact Submodule.subset_span ⟨1, by simp⟩
      · -- `ζ² = -1 - ζ`, from `ζ³ = 1` and `ζ ≠ 1`.
        have h2 : ζ ^ 2 = (-1 : ℚ) • (1 : K) + (-1 : ℚ) • ζ := by
          have := hζ.geom_sum_eq_zero (by norm_num)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
            zero_add] at this
          simp only [neg_smul, one_smul]
          linear_combination this
        rw [h2]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩))
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · obtain ⟨a, ha⟩ := exists_χ_apply_one_eq_pow hζ 0
        exact Submodule.subset_span ⟨a, by simpa [he] using ha⟩
      · obtain ⟨a, ha⟩ := exists_χ_apply_one_eq_pow hζ 1
        exact Submodule.subset_span ⟨a, by simpa [he] using ha⟩
  have hli : LinearIndependent ℚ ![(1 : K), ζ] :=
    (LinearIndependent.pair_iff' one_ne_zero).2 fun q h ↦ ratCast_ne hζ q (by
      rw [← h, Rat.smul_def, mul_one])
  rw [← LinearEquiv.finrank_map_eq e, hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- **The `ℚ`-algebra spanned by the image of `χ` is not central over `ℚ`**: its elements commute,
and multiplication by `ζ` is not a rational scalar. -/
theorem not_isCentral_adjoin_range_χ :
    ¬ Algebra.IsCentral ℚ (Algebra.adjoin ℚ (Set.range (χ hζ))) := by
  intro h
  let z : Algebra.adjoin ℚ (Set.range (χ hζ)) :=
    ⟨χ hζ (Multiplicative.ofAdd 1), Algebra.subset_adjoin (Set.mem_range_self _)⟩
  have hz : z ∈ Subalgebra.center ℚ (Algebra.adjoin ℚ (Set.range (χ hζ))) :=
    Subalgebra.mem_center_iff.2 fun b ↦ Subtype.ext (commute_end _ _).eq
  obtain ⟨q, hq⟩ := h.out hz
  have h1 : (algebraMap ℚ (Module.End K K) q) 1 = ζ := by
    have hq' : algebraMap ℚ (Algebra.adjoin ℚ (Set.range (χ hζ))) q = z := hq
    rw [← Subalgebra.coe_algebraMap (Algebra.adjoin ℚ (Set.range (χ hζ))) q, hq']
    simp only [z, χ_apply, toAdd_ofAdd, mul_one]
    exact pow_one ζ
  rw [Module.algebraMap_end_apply, Rat.smul_def, mul_one] at h1
  exact ratCast_ne hζ q h1

/-- Over its character field the image algebra of `χ` is one-dimensional. -/
example : finrank ((χ hζ).characterField ℚ) ((χ hζ).imageAlgebra ℚ) = 1 := by
  rw [Representation.finrank_imageAlgebra
    (Representation.span_range_eq_top_of_finrank_eq_one (χ hζ) (finrank_self K)), finrank_self,
    one_pow]

end TauCeti.Examples.ImageAlgebra
