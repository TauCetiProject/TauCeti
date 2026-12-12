/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.Transcendental.Lindemann.ExpSum

import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
import TauCeti.NumberTheory.Transcendental.Lindemann.AuxValue

/-!
# The Lindemann–Weierstrass theorem for formal exponential sums

Let `K` be a field with an embedding into `ℂ` (an `Algebra K ℂ` structure). A formal exponential
sum `x = ∑ δ_γ [γ] ∈ K[K]` evaluates to the complex number `expEval K x = ∑ δ_γ exp γ`.

* `expEval_ne_zero_of_forall_galConj_eq`: the weak Lindemann–Weierstrass theorem for a number
  field `K`, Galois over `ℚ`. A nonzero formal sum fixed by the conjugations `galConj τ`,
  `τ ∈ Gal(K/ℚ)`, does not evaluate to `0`.
* `linearIndependent_exp_algebraMap`: when `K` is algebraic over `ℚ`, the exponentials of the
  elements of `K` are linearly independent over `K`. This is the special case of Mathlib's
  `Complex.linearIndependent_exp` with exponents and coefficients in `K`.
* `expEval_injective`: the same statement as injectivity of `expEval K : K[K] →ₐ[K] ℂ`.

The weak theorem follows Hermite's argument. After clearing denominators, the coefficients `δ_γ`
are algebraic integers and `l γ` is an algebraic integer for a positive integer `l` and every
`γ` in the support `S` of `x`. Fix `γ₀ ∈ S`. For large primes `p` the auxiliary value
`a = auxValue x l p γ₀` is a nonzero algebraic integer (`auxValue_ne_zero`,
`isIntegral_auxValue`), so some complex conjugate of `a` has absolute value at least `1`
(`NumberField.exists_conjugate_one_le_norm`). Since `K / ℚ` is normal and `x` is
Galois-invariant, the conjugates of `a` are the auxiliary values at the conjugates of `γ₀`
(`auxValue_galConj`), and if `expEval K x = 0` these all have absolute value less than `1` for
large `p` (`eventually_norm_auxValue_lt_one`).

## References

* J.-H. Evertse, *Diophantine Approximation* (2019), ch. 4, §4.2, Theorem 4.11 and its proof.
-/

public section

open AddMonoidAlgebra Filter Finset NumberField

namespace TauCeti.LindemannWeierstrass

section Galois

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] [Algebra K ℂ]

/-- The weak Lindemann–Weierstrass theorem for formal sums with integral coefficients. -/
private theorem expEval_ne_zero_of_forall_galConj_eq_of_isIntegral {x : K[K]} (hx : x ≠ 0)
    (hfix : ∀ τ : K ≃ₐ[ℚ] K, galConj τ x = x) (hint : ∀ γ, IsIntegral ℤ (x.coeff γ)) :
    expEval K x ≠ 0 := by
  classical
  intro h0
  set S := x.coeff.support
  obtain ⟨γ₀, hγ₀⟩ : S.Nonempty := Finsupp.support_nonempty_iff.2 (coeff_eq_zero.not.2 hx)
  -- A positive integer `l` such that `l γ` is an algebraic integer for every `γ ∈ S`.
  obtain ⟨m, hm, hmS⟩ := exists_integral_multiples ℤ ℚ S
  have hl : ∀ γ ∈ S, IsIntegral ℤ ((m.natAbs : K) * γ) := fun γ hγ ↦ by
    rw [← Int.cast_natCast, Int.natCast_natAbs, ← zsmul_eq_mul]
    rcases abs_choice m with h | h <;> rw [h]
    · exact hmS γ hγ
    · simpa only [neg_smul] using (hmS γ hγ).neg
  -- The conjugates of `γ₀` lie in `S`, since `x` is Galois-invariant.
  have hτS (τ : K ≃ₐ[ℚ] K) : τ γ₀ ∈ S := by
    have h : τ γ₀ ∈ (galConj τ x).coeff.support := by
      rw [support_galConj]
      exact mem_map_of_mem _ hγ₀
    rwa [hfix] at h
  -- Choose a large prime `p`, beyond the bound of `auxValue_ne_zero` and the threshold after
  -- which all the auxiliary values have absolute value less than `1`.
  set N := |Algebra.norm ℚ (x.coeff γ₀ *
    ((m.natAbs : K) ^ #S * ∏ γ' ∈ S.erase γ₀, (γ₀ - γ')))|
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (eventually_norm_auxValue_lt_one h0 m.natAbs)
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max p₀ (⌈N⌉₊ + 1))
  have hpN : N < p := by
    have := Nat.le_ceil N
    have : ((⌈N⌉₊ + 1 : ℕ) : ℚ) ≤ p := by exact_mod_cast le_of_max_le_right hp_ge
    push_cast at this
    linarith
  set a := auxValue x m.natAbs p γ₀
  have ha0 : a ≠ 0 := auxValue_ne_zero hγ₀ hint (Int.natAbs_ne_zero.2 hm) hl hp hpN
  -- Some complex embedding `σ` of the nonzero algebraic integer `a` has absolute value at least
  -- `1`. Since `K / ℚ` is normal, `σ` is the fixed embedding precomposed with an automorphism `τ`,
  -- and `τ a` is the auxiliary value at `τ γ₀`, of absolute value less than `1`.
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm (K := K)
    (α := ⟨a, isIntegral_auxValue hγ₀ hint hl⟩) fun h ↦ ha0 congr(Subtype.val $h)
  set τ := σ.toRatAlgHom.restrictNormal' K
  have hτ : σ a = algebraMap K ℂ (auxValue x m.natAbs p (τ γ₀)) := by
    rw [← hfix τ, auxValue_galConj]
    simpa only [τ, AlgHom.restrictNormal', AlgEquiv.ofBijective_apply, Algebra.algebraMap_self,
      RingHom.id_apply, RingHom.toRatAlgHom_apply] using
      (σ.toRatAlgHom.restrictNormal_commutes K a).symm
  exact (hp₀ p (le_of_max_le_left hp_ge) _ (hτS τ)).not_ge (hτ ▸ hσ)

/-- **The weak Lindemann–Weierstrass theorem.** Let `K` be a number field, Galois over `ℚ` and
embedded in `ℂ`. If a nonzero formal exponential sum `x = ∑ δ_γ [γ] ∈ K[K]` is fixed by the
conjugation `galConj τ` for every `τ ∈ Gal(K/ℚ)`, then `∑ δ_γ exp γ ≠ 0`. -/
theorem expEval_ne_zero_of_forall_galConj_eq {x : K[K]} (hx : x ≠ 0)
    (hfix : ∀ τ : K ≃ₐ[ℚ] K, galConj τ x = x) : expEval K x ≠ 0 := by
  classical
  -- Multiply `x` by a nonzero integer `m` clearing the denominators of its coefficients.
  obtain ⟨m, hm, hm'⟩ := exists_integral_multiples ℤ ℚ (x.coeff.support.image x.coeff)
  have hint (γ : K) : IsIntegral ℤ (m • x.coeff γ) := by
    by_cases hγ : γ ∈ x.coeff.support
    · exact hm' _ (mem_image_of_mem _ hγ)
    · rw [Finsupp.notMem_support_iff.1 hγ, smul_zero]
      exact isIntegral_zero
  have hmx : m • x ≠ 0 := smul_ne_zero hm hx
  have h := expEval_ne_zero_of_forall_galConj_eq_of_isIntegral hmx
    (fun τ ↦ by rw [map_zsmul, hfix]) (fun γ ↦ by simpa only [coeff_smul_apply] using hint γ)
  rw [map_zsmul] at h
  exact right_ne_zero_of_smul h

end Galois

section Algebraic

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Algebra K ℂ]

/-- **The Lindemann–Weierstrass theorem over a field of algebraic numbers**, linear independence
form. Let `K` be an algebraic extension of `ℚ` embedded in `ℂ`. Then the exponentials of the
elements of `K` are linearly independent over `K`. This is the special case of Mathlib's
`Complex.linearIndependent_exp` with exponents and coefficients in `K`. -/
theorem linearIndependent_exp_algebraMap :
    LinearIndependent K fun γ : K ↦ Complex.exp (algebraMap K ℂ γ) := by
  have hint (c : K) : IsIntegral ℚ (algebraMap K ℂ c) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap.isIntegral
  have h := Complex.linearIndependent_exp (fun γ : K ↦ algebraMap K ℂ γ)
    (fun γ ↦ (hint γ).isAlgebraic) (algebraMap K ℂ).injective
  -- A `K`-linear relation is a relation over the algebraic numbers `integralClosure ℚ ℂ`.
  refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
  have := linearIndependent_iff'.1 h s (fun γ ↦ ⟨algebraMap K ℂ (g γ), hint (g γ)⟩)
    (by simpa [Algebra.smul_def] using hg) i hi
  simpa [Subtype.ext_iff] using this

/-- **The Lindemann–Weierstrass theorem over a field of algebraic numbers.** Let `K` be an
algebraic extension of `ℚ` embedded in `ℂ`. Then the exponential evaluation
`∑ δ_γ [γ] ↦ ∑ δ_γ exp γ` of formal sums in `K[K]` is injective. -/
theorem expEval_injective : Function.Injective (expEval K) := by
  intro x y hxy
  refine coeff_injective (linearIndependent_exp_algebraMap (K := K) ?_)
  simpa [expEval_apply, Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def] using hxy

end Algebraic

end TauCeti.LindemannWeierstrass
