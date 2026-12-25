/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Affine
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic

import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Ideal

/-!
# Common denominators of a tuple over a number field

Let `K` be a number field and `A : ι → K` a finite tuple. The integral ideal

`𝔟_A = {c ∈ 𝓞 K : c * A i ∈ 𝓞 K for every i}`

of common denominators of `A` is Mathlib's colon ideal
`(1 : Submodule (𝓞 K) K).colon (Set.range A)`. As a fractional ideal it is the inverse of the
fractional ideal spanned by `1` and the `A i`
(`FractionalIdeal.coeIdeal_colon_range_eq_inv_spanFinset`), so its norm is the finite part of the
affine height of `A`:

`N(𝔟_A) = ∏_{v finite} max (max_i |A i|_v) 1`,

with Mathlib's absolute values `NumberField.FinitePlace` at the finite places
(`NumberField.absNorm_colon_range_eq_finprod`, beside its one-element case
`NumberField.absNorm_denIdeal_eq_finprod_max`). In the
degree-normalized absolute values `TauCeti.GlobalNumberFields.normAbs`, whose `[K : ℚ]`-th powers
are these, the right side is `(∏_{v finite} max (max_i |A i|_v) 1) ^ [K : ℚ]`, so
`log N(𝔟_A)` is `[K : ℚ]` times the finite part of the absolute logarithmic height of `(1 : A)`.

The integer `N(𝔟_A)` lies in `𝔟_A` (`Ideal.absNorm_mem`), so it clears the denominators of `A`,
and the infinite places contribute at least `1` to the affine height. Hence some positive integer
at most the affine height `Height.mulHeightAff A` (the relative height `H_K(1 : A)`) clears the
denominators of `A`. This generalizes Mathlib's `NumberField.exists_nat_le_mulHeight₁` from one
element to a tuple.

## Main results

* `TauCeti.NumberField.mem_colon_range_iff_isIntegral`: `c ∈ 𝔟_A` exactly when every `c * A i`
  is an algebraic integer.
* `TauCeti.NumberField.absNorm_colon_range_eq_finprod_normAbs_pow`: `N(𝔟_A)` in the
  degree-normalized absolute values, `(∏_{v finite} max (max_i |A i|_v) 1) ^ [K : ℚ]`, and
  `TauCeti.NumberField.log_absNorm_colon_range_eq_finrank_mul_finsum`, its logarithm.
* `TauCeti.NumberField.isIntegral_absNorm_colon_range_mul`: `N(𝔟_A)` clears the denominators
  of `A`.
* `TauCeti.NumberField.absNorm_colon_range_le_mulHeightAff`: `N(𝔟_A) ≤ H_K(1 : A)`.
* `TauCeti.NumberField.exists_nat_le_mulHeightAff`: some positive integer at most
  `H_K(1 : A)` clears the denominators of `A`.
-/

public section

open NumberField Height IsDedekindDomain

namespace TauCeti.NumberField

variable {K : Type*} [Field K] {ι : Type*}

/-- An algebraic integer `c ∈ 𝓞 K` lies in the ideal of common denominators of `A` exactly when
every `c * A i` is an algebraic integer. -/
theorem mem_colon_range_iff_isIntegral {A : ι → K} {c : 𝓞 K} :
    c ∈ (1 : Submodule (𝓞 K) K).colon (Set.range A) ↔ ∀ i, IsIntegral ℤ ((c : K) * A i) := by
  simp only [Submodule.mem_colon, Set.forall_mem_range, Submodule.mem_one, Algebra.smul_def,
    IsIntegralClosure.isIntegral_iff (A := 𝓞 K)]

variable [NumberField K]

/-- **`N(𝔟_A)` clears the denominators of `A`.** The absolute norm of the ideal of common
denominators of `A` lies in it, so it multiplies every `A i` into the algebraic integers. -/
theorem isIntegral_absNorm_colon_range_mul (A : ι → K) (i : ι) :
    IsIntegral ℤ ((Ideal.absNorm ((1 : Submodule (𝓞 K) K).colon (Set.range A)) : K) * A i) := by
  simpa using mem_colon_range_iff_isIntegral.1 (Ideal.absNorm_mem _) i

variable [Finite ι]

/-- **The norm of the ideal of common denominators, degree-normalized.** With the
degree-normalized absolute values `|·|_v = TauCeti.GlobalNumberFields.normAbs v` at the finite
places, `N(𝔟_A) = (∏_{v finite} max (max_i |A i|_v) 1) ^ [K : ℚ]`. -/
theorem absNorm_colon_range_eq_finprod_normAbs_pow (A : ι → K) :
    (Ideal.absNorm ((1 : Submodule (𝓞 K) K).colon (Set.range A)) : ℝ) =
      (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        max (⨆ i, GlobalNumberFields.normAbs (Sum.inl v) (A i)) 1) ^ Module.finrank ℚ K := by
  have hpow (v : HeightOneSpectrum (𝓞 K)) :
      max (⨆ i, GlobalNumberFields.normAbs (Sum.inl v) (A i)) 1 ^ Module.finrank ℚ K =
        max (⨆ i, FinitePlace.mk v (A i)) 1 := by
    rw [pow_left_monotoneOn.map_max
      (Real.iSup_nonneg fun i ↦ GlobalNumberFields.normAbs_nonneg _ _) zero_le_one, one_pow,
      GlobalNumberFields.iSup_normAbs_pow_finrank]
    simp only [GlobalNumberFields.normalizedAbsValue_inl, FinitePlace.mk_apply,
      FinitePlace.norm_embedding]
  -- the local factors have finite multiplicative support, as those of the tuple `(1 : A)` do
  have hsupp : (fun v : HeightOneSpectrum (𝓞 K) ↦
      max (⨆ i, GlobalNumberFields.normAbs (Sum.inl v) (A i)) 1).HasFiniteMulSupport := by
    have hx : (fun o : Option ι ↦ o.elim 1 A) ≠ 0 := fun h ↦ one_ne_zero (congrFun h none)
    refine ((FinitePlace.hasFiniteMulSupport_iSup hx).comp_of_injective
      FinitePlace.mk_injective).of_eq_one_iff fun v ↦ ?_
    rw [Function.comp_apply, iSup_option_elim_eq_max, ← hpow,
      pow_eq_one_iff_of_nonneg (le_max_of_le_right zero_le_one) Module.finrank_pos.ne']
  rw [absNorm_colon_range_eq_finprod, ← FinitePlace.finprod_comp_mk, finprod_pow hsupp]
  exact finprod_congr fun v ↦ (hpow v).symm

/-- **The logarithmic norm of the ideal of common denominators.** In the degree-normalized
absolute values, `log N(𝔟_A) = [K : ℚ] · ∑_{v finite} log (max (max_i |A i|_v) 1)`. -/
theorem log_absNorm_colon_range_eq_finrank_mul_finsum (A : ι → K) :
    Real.log (Ideal.absNorm ((1 : Submodule (𝓞 K) K).colon (Set.range A))) =
      Module.finrank ℚ K * ∑ᶠ v : HeightOneSpectrum (𝓞 K),
        Real.log (max (⨆ i, GlobalNumberFields.normAbs (Sum.inl v) (A i)) 1) := by
  rw [absNorm_colon_range_eq_finprod_normAbs_pow, Real.log_pow,
    Real.log_finprod fun _ ↦ zero_lt_one.trans_le (le_max_right ..)]

/-- The ideal of common denominators of a finite tuple has positive norm. -/
theorem absNorm_colon_range_ne_zero (A : ι → K) :
    Ideal.absNorm ((1 : Submodule (𝓞 K) K).colon (Set.range A)) ≠ 0 := by
  have h : (1 : ℝ) ≤ Ideal.absNorm ((1 : Submodule (𝓞 K) K).colon (Set.range A)) :=
    (absNorm_colon_range_eq_finprod A).symm ▸ one_le_finprod fun _ ↦ le_max_right ..
  exact_mod_cast (zero_lt_one.trans_le h).ne'

/-- **`N(𝔟_A)` is at most the affine height.** The norm of the ideal of common denominators of
`A` is at most the relative affine height `H_K(1 : A) = Height.mulHeightAff A`: it is the finite
part of that height, and the infinite places contribute at least `1`. -/
theorem absNorm_colon_range_le_mulHeightAff (A : ι → K) :
    (Ideal.absNorm ((1 : Submodule (𝓞 K) K).colon (Set.range A)) : ℝ) ≤ mulHeightAff A := by
  rw [absNorm_colon_range_eq_finprod, mulHeightAff_eq,
    prod_nonarchAbsVal_eq fun v ↦ max (⨆ i, v (A i)) 1]
  -- the finite part of `mulHeightAff A` is `N(𝔟_A)`, and its infinite part is at least `1`
  exact le_mul_of_one_le_left (finprod_nonneg fun _ ↦ le_max_of_le_right zero_le_one)
    (Multiset.one_le_prod_map fun _ _ ↦ le_max_right ..)

/-- **Clearing the denominators of a tuple.** Some positive integer at most the relative affine
height `H_K(1 : A) = Height.mulHeightAff A` multiplies every coordinate of `A` into the algebraic
integers. This is `NumberField.exists_nat_le_mulHeight₁` for tuples. -/
theorem exists_nat_le_mulHeightAff (A : ι → K) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : ℝ) ≤ mulHeightAff A ∧ ∀ i, IsIntegral ℤ (n * A i) :=
  ⟨_, absNorm_colon_range_ne_zero A, absNorm_colon_range_le_mulHeightAff A,
    isIntegral_absNorm_colon_range_mul A⟩

end TauCeti.NumberField
