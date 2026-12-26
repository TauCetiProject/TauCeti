/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassNumberOne.ConjugateProduct
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.GeneralLinear
import TauCeti.NumberTheory.ModularForms.SiegelFunction.ClassNumberOne
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Integral
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.QuadraticOrder.LevelMatrix.Two.Basic

/-!
# Level-two Siegel values at `τ_D`, and class number one with `2` not inert

Let `K` be an imaginary quadratic field of discriminant `D`, and let
`τ_D = TauCeti.BinaryQuadraticForm.cmPoint D` be its CM point, a root of `X² + B X + C`. For
`g₀ = g_(0,1/2)`, the conjugates of `g₀¹²` by the multiplication matrices
`M ∈ periodMatrixGroup (-C) (-B)` modulo `2` are the twelfth powers of the Siegel functions of the
bottom rows of `M`. By `finprod_mem_of_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`,
the product of their values at `τ_D` lies in every subfield of `ℂ` containing `τ_D` and `j(τ_D)`,
such as `H_K = K(j(τ_D))`. Since `-1 = 1` modulo `2`, for `D < -4` this product is the relative
norm from the ray class field `K_(2)` to `H_K` of `g₀(τ_D)¹²`; that identification is not proved
here, and the argument needs neither the ray class field nor the identification of the
multiplication matrices with Artin symbols. (Modulo `N ≥ 3` the units `±1` give distinct
multiplication matrices acting identically, and the product over all of them is the square of the
norm.)

The multiplication-matrix group modulo `2` is trivial when `2` splits in `K` and has order two when
`2` ramifies, its nontrivial element sending the row `(0, 1)` to `(1, 1)` if `D ≡ 0 (mod 8)` and to
`(1, 0)` if `D ≡ 4 (mod 8)`. So the products are, with `g₁ = g_(1/2,0)` and `g₂ = g_(1/2,1/2)`,

* `g₀(τ_D)¹²` if `D ≡ 1 (mod 8)`
  (`siegelFunction_zero_half_pow_twelve_mem_of_discr_emod_eight_eq_one`);
* `(g₀(τ_D) g₂(τ_D))¹²` if `D ≡ 0 (mod 8)`
  (`siegelFunction_zero_half_mul_half_half_pow_twelve_mem_of_discr_emod_eight_eq_zero`);
* `(g₀(τ_D) g₁(τ_D))¹²` if `D ≡ 4 (mod 8)`
  (`siegelFunction_zero_half_mul_half_zero_pow_twelve_mem_of_discr_emod_eight_eq_four`).

When the class number is one, `j(τ_D)` is a rational integer, so by
`TauCeti.NumberField.exists_map_eq_of_classNumber_eq_one` each of these algebraic integers is the
image of an algebraic integer of `K`
(`exists_map_eq_siegelFunction_zero_half_pow_twelve_of_classNumber_eq_one` and its two ramified
companions). Each is nonzero, so of absolute value at least one. For `D ≤ -31`, that is
`Im τ_D ≥ √31 / 2`, the product estimates `TauCeti.ModularForm.norm_siegelFunction_zero_half_lt_one`
and `TauCeti.ModularForm.norm_siegelFunction_zero_half_mul_lt_one` make it smaller than one in
absolute value. So an imaginary quadratic field of class number one in which `2` is not inert has
`D > -31`
(`TauCeti.NumberField.neg_thirty_one_lt_discr_of_classNumber_eq_one_of_discr_emod_eight_ne_five`).

## References

* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, Theorem 4.6, (19), and
  Theorem 5.2(i).
* H. M. Stark, *On the "gap" in a theorem of Heegner*, J. Number Theory 1 (1969), 16–27.
-/

public section

open CongruenceSubgroup Module MulOpposite NumberField OnePoint QuadraticAlgebra
open Subgroup.CompactifiedQuotient TauCeti.BinaryQuadraticForm TauCeti.ModularForm
open TauCeti.RiemannSurface
open scoped Matrix MatrixGroups

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K] (hK : finrank ℚ K = 2)
include hK

/-! ### The level-two products -/

/-- **The level-two product.** The product over the multiplication matrices `M` modulo `2` of the
twelfth powers `g_{(M₁₀, M₁₁)/2}(τ_D)¹²` of the Siegel functions of their bottom rows, the
conjugates of `g₀(τ_D)¹²`, lies in every subfield of `ℂ` containing `τ_D` and `j(τ_D)`. -/
private theorem finprod_siegelFunction_pow_twelve_mem {k : Subfield ℂ}
    (hτk : (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK) : ℂ) ∈ k)
    (hjk : ModularForm.j (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ∈ k) :
    ∏ᶠ M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod 2)
        ((-cmTraceCoeff (discr K) : ℤ) : ZMod 2),
      siegelFunction (fun j ↦
          ((((M : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 j).val : ℝ) / 2)
        (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ^ 12 ∈ k := by
  -- `g₀¹²` is the Siegel modular unit of level `2` with numerator `(0, 1)` and exponent `12`.
  have hsd : IsSiegelUnitData 2 Finset.univ (fun _ : Unit ↦ ![0, 1]) fun _ ↦ 12 := by
    refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> simp
  have hm : ∀ i ∈ (Finset.univ : Finset Unit),
      ((12 * 2 / Nat.gcd 6 2 : ℕ) : ℤ) ∣ (fun _ ↦ (12 : ℤ)) i := fun _ _ ↦ by norm_num
  -- Its conjugate by `M` is the unit with numerator the bottom row of `M`.
  have hb (M : GL (Fin 2) (ZMod 2)) : ∀ i ∈ (Finset.univ : Finset Unit),
      (fun j ↦ ((((M : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 j).val : ℤ) : ZMod 2)) =
        (fun j ↦ (((fun _ : Unit ↦ ![(0 : ℤ), 1]) i j : ℤ) : ZMod 2)) ᵥ*
          (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) := fun _ _ ↦ by
    funext j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hval (M : GL (Fin 2) (ZMod 2)) (τ : UpperHalfPlane) :=
    unop_modularFunctionFieldGLAction_siegelMeromorphicFunction_apply_ofQuotient hsd hm M (hb M) τ
  exact finprod_mem_of_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
    (cmPoint_quadratic _ (discr_emod_four_eq_zero_or_one K)) hτk hjk
    (F := ⟨_, siegelMeromorphicFunction_mem_modularFunctionField hm⟩)
    (fun M _ τ ↦ by rw [hval]; exact coe_ne_infty _) (fun M ↦ by rw [hval]; simp)

/-- The level-two product of `finprod_siegelFunction_pow_twelve_mem` is an algebraic integer. -/
private theorem isIntegral_finprod_siegelFunction_pow_twelve :
    IsIntegral ℤ (∏ᶠ M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod 2)
        ((-cmTraceCoeff (discr K) : ℤ) : ZMod 2),
      siegelFunction (fun j ↦
          ((((M : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 j).val : ℝ) / 2)
        (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ^ 12) :=
  finprod_induction _ isIntegral_one (fun _ _ ↦ IsIntegral.mul) fun M ↦ by
    have hτ := cmPoint_quadratic (IsTotallyComplex.discr_lt_zero hK)
      (discr_emod_four_eq_zero_or_one K)
    simpa using (isIntegral_siegelFunction_div_of_quadratic (N := 2) one_ne_zero
      (by simpa using hτ) fun j ↦
        ((((M : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 j).val : ℤ)).pow 12

/-- If `D ≡ 1 (mod 8)`, so that `2` splits, the level-two product is `g₀(τ_D)¹²`. -/
private theorem finprod_siegelFunction_pow_twelve_of_discr_emod_eight_eq_one
    (hD : discr K % 8 = 1) :
    ∏ᶠ M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod 2)
        ((-cmTraceCoeff (discr K) : ℤ) : ZMod 2),
      siegelFunction (fun j ↦
          ((((M : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 j).val : ℝ) / 2)
        (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ^ 12 =
      siegelFunction ![0, 1 / 2] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ^ 12 := by
  have h4 : discr K % 4 = 1 := by omega
  rw [finprod_periodMatrixGroup_zmod_two_of_eq_zero_of_ne_zero (by
      rw [cmNormCoeff_of_emod_four_eq_one h4, ZMod.intCast_zmod_eq_zero_iff_dvd]; omega)
    (by rw [cmTraceCoeff_of_emod_four_eq_one h4]; decide)]
  congr 2
  funext j
  fin_cases j <;> simp [-ZMod.natCast_val, ZMod.val_one]

/-- If `D ≡ 0 (mod 8)`, the level-two product is `(g₀(τ_D) g₂(τ_D))¹²`. -/
private theorem finprod_siegelFunction_pow_twelve_of_discr_emod_eight_eq_zero
    (hD : discr K % 8 = 0) :
    ∏ᶠ M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod 2)
        ((-cmTraceCoeff (discr K) : ℤ) : ZMod 2),
      siegelFunction (fun j ↦
          ((((M : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 j).val : ℝ) / 2)
        (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ^ 12 =
      (siegelFunction ![0, 1 / 2] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
        siegelFunction ![1 / 2, 1 / 2] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK))) ^
          12 := by
  have h4 : discr K % 4 = 0 := by omega
  rw [finprod_periodMatrixGroup_zmod_two_of_eq_zero
      (by rw [cmTraceCoeff_of_emod_four_eq_zero h4]; rfl)
      (fun r ↦ siegelFunction (fun j ↦ ((r j).val : ℝ) / 2) _ ^ 12),
    show ((-cmNormCoeff (discr K) : ℤ) : ZMod 2) = 0 by
      rw [cmNormCoeff_of_emod_four_eq_zero h4, ZMod.intCast_zmod_eq_zero_iff_dvd]; omega,
    mul_pow]
  congr 2 <;> congr 1 <;> funext j <;> fin_cases j <;> simp [-ZMod.natCast_val, ZMod.val_one]

/-- If `D ≡ 4 (mod 8)`, the level-two product is `(g₀(τ_D) g₁(τ_D))¹²`. -/
private theorem finprod_siegelFunction_pow_twelve_of_discr_emod_eight_eq_four
    (hD : discr K % 8 = 4) :
    ∏ᶠ M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod 2)
        ((-cmTraceCoeff (discr K) : ℤ) : ZMod 2),
      siegelFunction (fun j ↦
          ((((M : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 j).val : ℝ) / 2)
        (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ^ 12 =
      (siegelFunction ![0, 1 / 2] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
        siegelFunction ![1 / 2, 0] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK))) ^
          12 := by
  have h4 : discr K % 4 = 0 := by omega
  rw [finprod_periodMatrixGroup_zmod_two_of_eq_zero
      (by rw [cmTraceCoeff_of_emod_four_eq_zero h4]; rfl)
      (fun r ↦ siegelFunction (fun j ↦ ((r j).val : ℝ) / 2) _ ^ 12),
    show ((-cmNormCoeff (discr K) : ℤ) : ZMod 2) = 1 by
      rw [cmNormCoeff_of_emod_four_eq_zero h4, ← ZMod.intCast_mod, Nat.cast_ofNat,
        show -(-discr K / 4) % 2 = 1 by omega]
      rfl,
    mul_pow]
  -- In `ZMod 2`, `1 + 1 = 0`, so the second row is `(1, 0)`.
  rw [show (1 + 1 : ZMod 2) = 0 from rfl]
  congr 2 <;> congr 1 <;> funext j <;> fin_cases j <;> simp [-ZMod.natCast_val, ZMod.val_one]

/-! ### The three branch values -/

/-- **`D ≡ 1 (mod 8)`: `2` splits.** `g₀(τ_D)¹²` lies in every subfield of `ℂ` containing `τ_D`
and `j(τ_D)`. -/
theorem siegelFunction_zero_half_pow_twelve_mem_of_discr_emod_eight_eq_one {k : Subfield ℂ}
    (hτk : (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK) : ℂ) ∈ k)
    (hjk : ModularForm.j (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ∈ k)
    (hD : discr K % 8 = 1) :
    siegelFunction ![0, 1 / 2] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ^ 12 ∈ k :=
  finprod_siegelFunction_pow_twelve_of_discr_emod_eight_eq_one hK hD ▸
    finprod_siegelFunction_pow_twelve_mem hK hτk hjk

/-- **`D ≡ 0 (mod 8)`: `2` ramifies with `ω² ≡ 0 (mod 2)`.** `(g₀(τ_D) g₂(τ_D))¹²`, with
`g₂ = g_(1/2,1/2)`, lies in every subfield of `ℂ` containing `τ_D` and `j(τ_D)`. -/
theorem siegelFunction_zero_half_mul_half_half_pow_twelve_mem_of_discr_emod_eight_eq_zero
    {k : Subfield ℂ} (hτk : (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK) : ℂ) ∈ k)
    (hjk : ModularForm.j (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ∈ k)
    (hD : discr K % 8 = 0) :
    (siegelFunction ![0, 1 / 2] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
      siegelFunction ![1 / 2, 1 / 2] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK))) ^
        12 ∈ k :=
  finprod_siegelFunction_pow_twelve_of_discr_emod_eight_eq_zero hK hD ▸
    finprod_siegelFunction_pow_twelve_mem hK hτk hjk

/-- **`D ≡ 4 (mod 8)`: `2` ramifies with `ω² ≡ 1 (mod 2)`.** `(g₀(τ_D) g₁(τ_D))¹²`, with
`g₁ = g_(1/2,0)`, lies in every subfield of `ℂ` containing `τ_D` and `j(τ_D)`. -/
theorem siegelFunction_zero_half_mul_half_zero_pow_twelve_mem_of_discr_emod_eight_eq_four
    {k : Subfield ℂ} (hτk : (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK) : ℂ) ∈ k)
    (hjk : ModularForm.j (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ∈ k)
    (hD : discr K % 8 = 4) :
    (siegelFunction ![0, 1 / 2] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
      siegelFunction ![1 / 2, 0] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK))) ^
        12 ∈ k :=
  finprod_siegelFunction_pow_twelve_of_discr_emod_eight_eq_four hK hD ▸
    finprod_siegelFunction_pow_twelve_mem hK hτk hjk

/-! ### The branch values when the class number is one -/

/-- **`D ≡ 1 (mod 8)`: `2` splits.** When the class number is one, `g₀(τ_D)¹²` is the image of an
algebraic integer of `K`. -/
theorem exists_map_eq_siegelFunction_zero_half_pow_twelve_of_classNumber_eq_one
    (h : classNumber K = 1) (hD : discr K % 8 = 1) (φ : K →+* ℂ) :
    ∃ x : 𝓞 K, φ x =
      siegelFunction ![0, 1 / 2] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ^ 12 :=
  exists_map_eq_of_classNumber_eq_one hK h φ
    (fun _ hτk hjk ↦
      siegelFunction_zero_half_pow_twelve_mem_of_discr_emod_eight_eq_one hK hτk hjk hD)
    (finprod_siegelFunction_pow_twelve_of_discr_emod_eight_eq_one hK hD ▸
      isIntegral_finprod_siegelFunction_pow_twelve hK)

/-- **`D ≡ 0 (mod 8)`: `2` ramifies with `ω² ≡ 0 (mod 2)`.** When the class number is one,
`(g₀(τ_D) g₂(τ_D))¹²`, with `g₂ = g_(1/2,1/2)`, is the image of an algebraic integer of `K`. -/
theorem exists_map_eq_siegelFunction_zero_half_mul_half_half_pow_twelve_of_classNumber_eq_one
    (h : classNumber K = 1) (hD : discr K % 8 = 0) (φ : K →+* ℂ) :
    ∃ x : 𝓞 K, φ x =
      (siegelFunction ![0, 1 / 2] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
        siegelFunction ![1 / 2, 1 / 2] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK))) ^
          12 :=
  exists_map_eq_of_classNumber_eq_one hK h φ
    (fun _ hτk hjk ↦
      siegelFunction_zero_half_mul_half_half_pow_twelve_mem_of_discr_emod_eight_eq_zero hK hτk hjk
        hD)
    (finprod_siegelFunction_pow_twelve_of_discr_emod_eight_eq_zero hK hD ▸
      isIntegral_finprod_siegelFunction_pow_twelve hK)

/-- **`D ≡ 4 (mod 8)`: `2` ramifies with `ω² ≡ 1 (mod 2)`.** When the class number is one,
`(g₀(τ_D) g₁(τ_D))¹²`, with `g₁ = g_(1/2,0)`, is the image of an algebraic integer of `K`. -/
theorem exists_map_eq_siegelFunction_zero_half_mul_half_zero_pow_twelve_of_classNumber_eq_one
    (h : classNumber K = 1) (hD : discr K % 8 = 4) (φ : K →+* ℂ) :
    ∃ x : 𝓞 K, φ x =
      (siegelFunction ![0, 1 / 2] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
        siegelFunction ![1 / 2, 0] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK))) ^ 12 :=
  exists_map_eq_of_classNumber_eq_one hK h φ
    (fun _ hτk hjk ↦
      siegelFunction_zero_half_mul_half_zero_pow_twelve_mem_of_discr_emod_eight_eq_four hK hτk hjk
        hD)
    (finprod_siegelFunction_pow_twelve_of_discr_emod_eight_eq_four hK hD ▸
      isIntegral_finprod_siegelFunction_pow_twelve hK)

/-! ### The branch where `2` is not inert -/

/-- A nonzero algebraic integer of `K` is not the twelfth power of a complex number of absolute
value less than one. -/
private theorem false_of_map_eq_pow_twelve {φ : K →+* ℂ} {x : 𝓞 K} {z : ℂ}
    (hx : φ x = z ^ 12) (hz : z ≠ 0) (hz1 : ‖z‖ < 1) : False := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 12 hz (by simp [← hx])
  have h1 := one_le_norm_of_card_infinitePlace_eq_one (by
    have := IsTotallyComplex.finrank_eq_two_mul_card_infinitePlace K
    omega) φ hx0
  rw [hx, norm_pow] at h1
  exact h1.not_gt (pow_lt_one₀ (norm_nonneg _) hz1 (by norm_num))

omit [IsTotallyComplex K] in
/-- **Class number one with `2` not inert forces `D > -31`** (Shin, Theorem 5.2(i)). Let `K` be a
quadratic field of discriminant `D` and class number one in which `2` is not inert, that is
`D ≢ 5 (mod 8)`. Then `D > -31`. This is clear for real quadratic `K`, where `D > 0`. If `K` is
imaginary quadratic and `D ≤ -31`, the level-two product of
`TauCeti.NumberField.exists_map_eq_siegelFunction_zero_half_pow_twelve_of_classNumber_eq_one` and
its two ramified companions would be a nonzero algebraic integer of `K` of absolute value less than
one. -/
theorem neg_thirty_one_lt_discr_of_classNumber_eq_one_of_discr_emod_eight_ne_five
    (h : classNumber K = 1) (h2 : discr K % 8 ≠ 5) : -31 < discr K := by
  by_contra! hD
  have : IsTotallyComplex K := .of_discr_lt_zero (by omega) hK
  obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  have hτ : √31 / 2 ≤ (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK) : ℂ).im := by
    rw [UpperHalfPlane.coe_im, im_cmPoint]
    gcongr
    exact_mod_cast (by omega : (31 : ℤ) ≤ -discr K)
  have h4 := discr_emod_four_eq_zero_or_one K
  rcases (by omega : discr K % 8 = 1 ∨ discr K % 8 = 0 ∨ discr K % 8 = 4) with h8 | h8 | h8
  · obtain ⟨x, hx⟩ :=
      exists_map_eq_siegelFunction_zero_half_pow_twelve_of_classNumber_eq_one hK h h8 φ
    exact false_of_map_eq_pow_twelve hK hx
      (siegelFunction_ne_zero_of_apply_eq_half (i := 1) (by simp) (UpperHalfPlane.im_pos _))
      (norm_siegelFunction_zero_half_lt_one hτ)
  · obtain ⟨x, hx⟩ :=
      exists_map_eq_siegelFunction_zero_half_mul_half_half_pow_twelve_of_classNumber_eq_one
        hK h h8 φ
    exact false_of_map_eq_pow_twelve hK hx (mul_ne_zero
      (siegelFunction_ne_zero_of_apply_eq_half (i := 1) (by simp) (UpperHalfPlane.im_pos _))
      (siegelFunction_ne_zero_of_apply_eq_half (i := 0) (by simp) (UpperHalfPlane.im_pos _)))
      (norm_siegelFunction_zero_half_mul_lt_one hτ (by simp))
  · obtain ⟨x, hx⟩ :=
      exists_map_eq_siegelFunction_zero_half_mul_half_zero_pow_twelve_of_classNumber_eq_one
        hK h h8 φ
    exact false_of_map_eq_pow_twelve hK hx (mul_ne_zero
      (siegelFunction_ne_zero_of_apply_eq_half (i := 1) (by simp) (UpperHalfPlane.im_pos _))
      (siegelFunction_ne_zero_of_apply_eq_half (i := 0) (by simp) (UpperHalfPlane.im_pos _)))
      (norm_siegelFunction_zero_half_mul_lt_one hτ (by simp))

end TauCeti.NumberField
