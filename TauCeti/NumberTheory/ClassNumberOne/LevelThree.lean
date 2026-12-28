/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassNumberOne.ConjugateProduct
import TauCeti.NumberTheory.ClassNumberOne.SmallDiscriminant
import TauCeti.NumberTheory.ModularForms.SiegelFunction.ClassNumberOne
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.QuadraticOrder.LevelMatrix.Three

/-!
# Level-three Siegel values at `τ_D`, and class number one with `3` ramified

Let `K` be an imaginary quadratic field of discriminant `D` in which `3` ramifies, that is
`3 ∣ D`, and let `τ_D = TauCeti.BinaryQuadraticForm.cmPoint D` be its CM point, a root of
`X² + B X + C`. Then `3` divides `B` and `C`, so modulo `3` the multiplication matrices
`M ∈ periodMatrixGroup (-C) (-B)` are the six matrices `!![x, 0; s, x]` of `x + s ω` with
`x = ±1` and `s ∈ 𝔽₃`, of bottom rows `(s, ±1)`
(`QuadraticAlgebra.finprod_periodMatrixGroup_zmod_three_of_eq_zero`). The conjugates of
`g_(0,1/3)¹²` by these matrices are the twelfth powers of the Siegel functions of their bottom rows,
so by `TauCeti.NumberField.finprod_siegelFunction_pow_mem` the product

`(g_(0,1/3) g_(1/3,1/3) g_(2/3,1/3) g_(0,2/3) g_(1/3,2/3) g_(2/3,2/3))(τ_D)¹²`

lies in every subfield of `ℂ` containing `τ_D` and `j(τ_D)`, such as `H_K = K(j(τ_D))`
(`TauCeti.NumberField.prod_siegelFunction_third_pow_twelve_mem_of_three_dvd_discr`). For `D < -4`
the units of `𝓞_K` modulo `3` are `±1`, the matrices `M` and `-M` act identically, and this product
is the square of the relative norm from the ray class field `K_(3)` to `H_K` of `g_(0,1/3)(τ_D)¹²`;
that identification is not proved here, and the argument needs neither the ray class field nor the
identification of the multiplication matrices with Artin symbols.

When the class number is one, `j(τ_D)` is a rational integer, so the product is the image of an
algebraic integer of `K`
(`TauCeti.NumberField.exists_map_eq_prod_siegelFunction_third_pow_twelve_of_classNumber_eq_one`).
It is nonzero, so of absolute value at least one. For `D ≤ -51`, that is `Im τ_D ≥ √51 / 2`, the
level-three estimate `TauCeti.ModularForm.norm_siegelFunction_zero_third_mul_mul_lt_one` makes each
of the two triple products `g_(0,c) g_(1/3,c) g_(2/3,c)`, for `c = 1/3, 2/3`, smaller than one in
absolute value. So an imaginary quadratic field of class number one in which `3` ramifies has
`D > -51`
(`TauCeti.NumberField.neg_fifty_one_lt_discr_of_classNumber_eq_one_of_three_dvd_discr`), and then
the count of reduced forms leaves only `D = -3`
(`TauCeti.NumberField.discr_eq_neg_three_of_classNumber_eq_one_of_three_dvd_discr`). This settles
in particular the branch of the class number one problem in which `2` is inert and `3` ramifies,
that is `D ≡ 21 (mod 24)`.

## References

* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, Theorem 5.2.
* H. M. Stark, *On the “gap” in a theorem of Heegner*, J. Number Theory 1 (1969), 16–27.
-/

public section

open Module NumberField QuadraticAlgebra TauCeti.BinaryQuadraticForm TauCeti.ModularForm

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K] (hK : finrank ℚ K = 2)
include hK

/-- If `3 ∣ D`, the level-three product of conjugate Siegel values at `τ_D` is
`(g_(0,1/3) g_(1/3,1/3) g_(2/3,1/3) g_(0,2/3) g_(1/3,2/3) g_(2/3,2/3))(τ_D)¹²`. -/
private theorem finprod_siegelFunction_pow_twelve_of_three_dvd_discr (hD : 3 ∣ discr K) :
    ∏ᶠ M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod 3)
        ((-cmTraceCoeff (discr K) : ℤ) : ZMod 3),
      siegelFunction (fun j ↦
          ((((M : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 j).val : ℝ) / 3)
        (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ^ 12 =
      (siegelFunction ![0, 1 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
        siegelFunction ![1 / 3, 1 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
        siegelFunction ![2 / 3, 1 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
        (siegelFunction ![0, 2 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
          siegelFunction ![1 / 3, 2 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
          siegelFunction ![2 / 3, 2 / 3]
            (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) ^ 12 := by
  -- Since `3 ∣ D`, both coefficients of `X² + B X + C` vanish modulo `3`.
  have ha : ((-cmNormCoeff (discr K) : ℤ) : ZMod 3) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases discr_emod_four_eq_zero_or_one K with h4 | h4
    · rw [cmNormCoeff_of_emod_four_eq_zero h4]
      omega
    · rw [cmNormCoeff_of_emod_four_eq_one h4]
      omega
  have hb : ((-cmTraceCoeff (discr K) : ℤ) : ZMod 3) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases cmTraceCoeff_eq_zero_or_neg_three (discr K) with h | h <;> simp [h]
  have hrow (x y : ZMod 3) :
      (fun j ↦ ((![x, y] j).val : ℝ) / 3) = ![(x.val : ℝ) / 3, (y.val : ℝ) / 3] := by
    funext j
    fin_cases j <;> rfl
  rw [finprod_periodMatrixGroup_zmod_three_of_eq_zero ha hb
      (fun r ↦ siegelFunction (fun j ↦ ((r j).val : ℝ) / 3) _ ^ 12),
    show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
  simp (config := { decide := true }) only [Finset.prod_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.prod_singleton, hrow]
  rw [show (0 : ZMod 3).val = 0 by decide, show (1 : ZMod 3).val = 1 by decide,
    show (2 : ZMod 3).val = 2 by decide, show (-1 : ZMod 3).val = 2 by decide]
  norm_num
  ring

/-- **The level-three product when `3` ramifies.** If `3 ∣ D`, the product
`(g_(0,1/3) g_(1/3,1/3) g_(2/3,1/3) g_(0,2/3) g_(1/3,2/3) g_(2/3,2/3))(τ_D)¹²` of the conjugates of
`g_(0,1/3)(τ_D)¹²` by the multiplication matrices modulo `3` lies in every subfield of `ℂ`
containing `τ_D` and `j(τ_D)`. -/
theorem prod_siegelFunction_third_pow_twelve_mem_of_three_dvd_discr {k : Subfield ℂ}
    (hτk : (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK) : ℂ) ∈ k)
    (hjk : ModularForm.j (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ∈ k)
    (hD : 3 ∣ discr K) :
    (siegelFunction ![0, 1 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
      siegelFunction ![1 / 3, 1 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
      siegelFunction ![2 / 3, 1 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
      (siegelFunction ![0, 2 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
        siegelFunction ![1 / 3, 2 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
        siegelFunction ![2 / 3, 2 / 3]
          (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) ^ 12 ∈ k :=
  finprod_siegelFunction_pow_twelve_of_three_dvd_discr hK hD ▸
    finprod_siegelFunction_pow_mem hK (N := 3) (m := 12) (by norm_num) hτk hjk

/-- **The level-three product when `3` ramifies and the class number is one.** If `3 ∣ D` and the
class number is one, the product
`(g_(0,1/3) g_(1/3,1/3) g_(2/3,1/3) g_(0,2/3) g_(1/3,2/3) g_(2/3,2/3))(τ_D)¹²` is the image of an
algebraic integer of `K`. -/
theorem exists_map_eq_prod_siegelFunction_third_pow_twelve_of_classNumber_eq_one
    (h : classNumber K = 1) (hD : 3 ∣ discr K) (φ : K →+* ℂ) :
    ∃ x : 𝓞 K, φ x =
      (siegelFunction ![0, 1 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
        siegelFunction ![1 / 3, 1 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
        siegelFunction ![2 / 3, 1 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
        (siegelFunction ![0, 2 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
          siegelFunction ![1 / 3, 2 / 3] (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) *
          siegelFunction ![2 / 3, 2 / 3]
            (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) ^ 12 :=
  finprod_siegelFunction_pow_twelve_of_three_dvd_discr hK hD ▸
    exists_map_eq_finprod_siegelFunction_pow_of_classNumber_eq_one hK (N := 3) (m := 12)
      (by norm_num) h φ

omit [IsTotallyComplex K] in
/-- **Class number one with `3` ramified forces `D > -51`** (compare Shin, Theorem 5.2). Let `K`
be a quadratic field of discriminant `D` and class number one in which `3` ramifies, that is
`3 ∣ D`. Then `D > -51`. This is clear for real quadratic `K`, where `D > 0`. If `K` is
imaginary quadratic and `D ≤ -51`, the level-three product of
`TauCeti.NumberField.exists_map_eq_prod_siegelFunction_third_pow_twelve_of_classNumber_eq_one`
would be a nonzero algebraic integer of `K` of absolute value less than one. -/
theorem neg_fifty_one_lt_discr_of_classNumber_eq_one_of_three_dvd_discr
    (h : classNumber K = 1) (h3 : 3 ∣ discr K) : -51 < discr K := by
  by_contra! hD
  have : IsTotallyComplex K := .of_discr_lt_zero (by omega) hK
  obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    have := IsTotallyComplex.finrank_eq_two_mul_card_infinitePlace K
    omega
  set τ := cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)
  have hτ : √51 / 2 ≤ (τ : ℂ).im := by
    rw [UpperHalfPlane.coe_im, im_cmPoint]
    gcongr
    exact_mod_cast (by omega : (51 : ℤ) ≤ -discr K)
  -- Every row `r` here has `r ∉ ℤ²`, so `g_r(τ) ≠ 0`.
  have hne {r : Fin 2 → ℝ} (hr : r 1 = 1 / 3 ∨ r 1 = 2 / 3) : siegelFunction r τ ≠ 0 :=
    siegelFunction_ne_zero (fun s hs ↦ by
      have h1 : r 1 = s 1 := congrFun hs 1
      have h3 : ((3 * s 1 : ℤ) : ℝ) = 1 ∨ ((3 * s 1 : ℤ) : ℝ) = 2 := by
        push_cast
        rcases hr with hr | hr
        exacts [.inl (by linarith), .inr (by linarith)]
      norm_cast at h3
      omega) (UpperHalfPlane.im_pos τ)
  obtain ⟨x, hx⟩ :=
    exists_map_eq_prod_siegelFunction_third_pow_twelve_of_classNumber_eq_one hK h h3 φ
  refine (one_le_norm_of_map_eq_pow hcard hx ?_ (by norm_num)).not_gt ?_
  · exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (hne (by simp)) (hne (by simp))) (hne (by simp)))
      (mul_ne_zero (mul_ne_zero (hne (by norm_num)) (hne (by norm_num))) (hne (by norm_num)))
  · -- Both triple products, `c = 1/3` and `c = 2/3`, have absolute value less than one.
    have h₁ := norm_siegelFunction_zero_third_mul_mul_lt_one hτ (c := 1 / 3) (by norm_num)
      (r := ![1 / 3, 1 / 3]) (r' := ![2 / 3, 1 / 3]) (by simp) (by simp)
    have h₂ := norm_siegelFunction_zero_third_mul_mul_lt_one hτ (c := 2 / 3) (by norm_num)
      (r := ![1 / 3, 2 / 3]) (r' := ![2 / 3, 2 / 3]) (by simp) (by simp)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) h₂.le).trans_lt h₁

/-- **Class number one with `3` ramified.** An imaginary quadratic field of class number one in
which `3` ramifies, that is `3 ∣ D`, has discriminant `-3`. -/
theorem discr_eq_neg_three_of_classNumber_eq_one_of_three_dvd_discr (h : classNumber K = 1)
    (h3 : 3 ∣ discr K) : discr K = -3 := by
  have h51 := neg_fifty_one_lt_discr_of_classNumber_eq_one_of_three_dvd_discr hK h h3
  have hD := IsTotallyComplex.discr_lt_zero hK
  have hn : discr K = -((discr K).natAbs : ℕ) := by omega
  have hmem := (classNumber_eq_one_iff_of_neg_fifty_one_lt_discr hK hn h51).mp h
  simp only [mem_heegnerDiscriminants] at hmem
  omega

end TauCeti.NumberField
