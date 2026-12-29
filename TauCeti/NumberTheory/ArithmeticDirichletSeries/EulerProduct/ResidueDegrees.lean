/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# Local Euler factors and Dedekind zeta coefficients from residue degrees

For a number field `K`, the local Euler product formula expresses the prime-power ideal counts
`normCoeff K 1 (p ^ k)` at a rational prime `p` in terms of the canonical local factors at the
primes of `𝓞 K` above `p`. Each such prime `P` has absolute norm `p ^ f_P`, where `f_P` is its
residue degree over `𝓞 ℚ`, so the multiset of residue degrees above `p` completely determines the
ideal counts at powers of `p` (`TauCeti.normCoeff_one_apply_prime_pow_eq_prod_ofPowerSeries`).

By multiplicativity of `normCoeff K 1`, two number fields with the same multiset of residue
degrees above every height-one prime of `𝓞 ℚ` have the same number of integral ideals of every
absolute norm (`TauCeti.dedekindZetaCoeff_eq_of_forall_map_inertiaDeg_eq`).

## Main results

* `TauCeti.normCoeff_one_apply_prime_pow_eq_prod_ofPowerSeries`: the ideal count at a rational
  prime power `p ^ k` is the coefficient of the product of `ofPowerSeries (p ^ d) (1 + X + ⋯)`
  over the multiset of residue degrees `d` above `p`.
* `TauCeti.dedekindZetaCoeff_eq_count_one_map_inertiaDeg`: the coefficient at a rational prime
  counts the primes of residue degree one above it.
* `TauCeti.dedekindZetaCoeff_eq_prod_primeFactors`: each coefficient factors into the product
  of its prime-power coefficients, including the empty product at zero.
* `TauCeti.dedekindZetaCoeff_eq_of_forall_map_inertiaDeg_eq`: equal residue-degree multisets above
  every rational prime imply equal Dedekind zeta coefficients.
-/

public section

open Ideal IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti

open scoped Classical in
/-- **The prime-power ideal count from residue degrees.** At a rational prime `v` of `𝓞 ℚ` with
absolute norm `p`, the value of `normCoeff K 1` at `p ^ k` equals the `p ^ k`-th coefficient of the
Dirichlet product of `ArithmeticFunction.ofPowerSeries (p ^ d) (PowerSeries.mk fun _ ↦ 1)` over
the multiset of residue degrees `d` of the primes of `𝓞 K` above `v`. -/
theorem normCoeff_one_apply_prime_pow_eq_prod_ofPowerSeries (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    normCoeff K (1 : IdealArithmeticFunction K) (Ideal.absNorm v.asIdeal ^ k) =
      (((Finset.univ : Finset (v.asIdeal.primesOver (𝓞 K))).val.map
          (fun P ↦ P.val.inertiaDeg (𝓞 ℚ))).map
        (fun d ↦ ArithmeticFunction.ofPowerSeries (Ideal.absNorm v.asIdeal ^ d)
          (PowerSeries.mk fun _ ↦ (1 : ℂ)))).prod (Ideal.absNorm v.asIdeal ^ k) := by
  have hp : (Ideal.absNorm v.asIdeal).Prime := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact Rat.HeightOneSpectrum.prime_natGenerator v
  -- Identify `v.asIdeal.primesOver (𝓞 K)` with the height-one primes above `v`.
  let e := HeightOneSpectrum.equivPrimesOver (𝓞 K) (p := v.asIdeal) v.ne_bot
  let toSpec : v.asIdeal.primesOver (𝓞 K) → HeightOneSpectrum (𝓞 K) := fun P ↦ (e.symm P).val
  have htoSpec_inj : Function.Injective toSpec := Subtype.val_injective.comp e.symm.injective
  have htoSpec_asIdeal : ∀ P, (toSpec P).asIdeal = P.val := fun P ↦ by
    rw [← HeightOneSpectrum.equivPrimesOver_apply (𝓞 K) (p := v.asIdeal) v.ne_bot (e.symm P)]
    exact congrArg Subtype.val (e.apply_symm_apply P)
  -- Every height-one prime of `𝓞 K` containing `N(v)` divides the lift of `v.asIdeal`.
  have hmem : ∀ Q : HeightOneSpectrum (𝓞 K),
      (Ideal.absNorm v.asIdeal : 𝓞 K) ∈ Q.asIdeal → Q ∈ Finset.univ.image toSpec := by
    intro Q hQ
    have hdvd : Q.asIdeal ∣ Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) v.asIdeal := by
      rw [Ideal.dvd_iff_le, ← Rat.IsIntegralClosure.ideal_span_absNorm_eq_self v.asIdeal,
        Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem]
      exact hQ
    exact Finset.mem_image.mpr ⟨e ⟨Q, hdvd⟩, Finset.mem_univ _, by simp [toSpec]⟩
  -- Apply the local Euler product formula over `Finset.univ.image toSpec`.
  rw [IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
      IdealArithmeticFunction.isMultiplicative_one hp _ hmem k,
    Finset.prod_image (fun _ _ _ _ h ↦ htoSpec_inj h)]
  congr 1
  rw [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun P _ ↦ ?_)
  have := P.property.1
  have := P.property.2
  rw [IdealArithmeticFunction.localArithmeticFactor_def, htoSpec_asIdeal,
    ← Ideal.absNorm_pow_inertiaDeg v.asIdeal P.val]
  congr 1
  ext n
  simp

open scoped Classical in
/-- The coefficient of the Dedekind zeta function at a rational prime counts the primes of
residue degree one above it, including when the rational prime ramifies. -/
theorem dedekindZetaCoeff_eq_count_one_map_inertiaDeg (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    dedekindZetaCoeff F (absNorm v.asIdeal) =
      ((Finset.univ : Finset (v.asIdeal.primesOver (𝓞 F))).val.map
        (fun P ↦ P.val.inertiaDeg (𝓞 ℚ))).count 1 := by
  have hp := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
  have hmem {I : Ideal (𝓞 F)} (hI : absNorm I = absNorm v.asIdeal) :
      I ∈ v.asIdeal.primesOver (𝓞 F) := by
    have hprime : (absNorm I).Prime := hI.symm ▸ hp
    have : I.LiesOver (Ideal.span {(absNorm v.asIdeal : ℤ)}) := by
      rw [← hI]
      exact Ideal.liesOver_span_absNorm_of_prime hprime
    exact ⟨Ideal.isPrime_of_irreducible_absNorm hprime,
      Rat.HeightOneSpectrum.liesOver_of_liesOver_span_absNorm v I⟩
  rw [dedekindZetaCoeff_eq_ncard, ← Nat.card_coe_set_eq,
    ← Function.occCount_eq_count_map_univ, Function.occCount_def]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtype hmem).symm.trans
    (Equiv.subtypeEquivRight fun P ↦ ?_))
  have hprime : P.val.IsPrime := P.property.1
  have hover : P.val.LiesOver v.asIdeal := P.property.2
  rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal P.val, Nat.pow_eq_self_iff hp.one_lt]

/-- **Prime-power factorization of Dedekind zeta coefficients.** For every `m : ℕ` (including
`m = 0`, where both sides are `1`), `dedekindZetaCoeff K m` equals the product over the prime
factors `p` of `m` of `dedekindZetaCoeff K (p ^ m.factorization p)`. -/
theorem dedekindZetaCoeff_eq_prod_primeFactors {K : Type*} [Field K] [NumberField K]
    (m : ℕ) :
    dedekindZetaCoeff K m =
      ∏ p ∈ m.primeFactors, dedekindZetaCoeff K (p ^ m.factorization p) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  apply Nat.cast_injective (R := ℂ)
  have h := (IdealArithmeticFunction.isMultiplicative_one (K := K)).normCoeff
    |>.multiplicative_factorization _ hm
  rw [normCoeff_one_apply, ite_eq_right hm, Nat.prod_factorization_eq_prod_primeFactors] at h
  rw [h, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [normCoeff_one_apply, ite_eq_right (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]

open scoped Classical in
/-- **Equal residue-degree multisets imply equal Dedekind zeta coefficients.** If two number fields
`K` and `L` have the same multiset of residue degrees above every height-one prime of `𝓞 ℚ`, then
they have the same number of integral ideals of every absolute norm. -/
theorem dedekindZetaCoeff_eq_of_forall_map_inertiaDeg_eq
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    (h : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 K))).val.map
          (fun P ↦ P.val.inertiaDeg (𝓞 ℚ)) =
        (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 L))).val.map
          (fun P ↦ P.val.inertiaDeg (𝓞 ℚ))) (n : ℕ) :
    dedekindZetaCoeff K n = dedekindZetaCoeff L n := by
  by_cases hn : n = 0
  · subst hn
    simp
  have hfun : normCoeff K (1 : IdealArithmeticFunction K) =
      normCoeff L (1 : IdealArithmeticFunction L) := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      IdealArithmeticFunction.isMultiplicative_one.normCoeff _
      IdealArithmeticFunction.isMultiplicative_one.normCoeff]
    intro p k hp
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (𝓞 ℚ) hp
    rw [← hv, normCoeff_one_apply_prime_pow_eq_prod_ofPowerSeries,
      normCoeff_one_apply_prime_pow_eq_prod_ofPowerSeries, h v]
  have hn_eq := congrArg (fun f : ArithmeticFunction ℂ ↦ f n) hfun
  simp only [normCoeff_one_apply, hn, ite_false] at hn_eq
  exact Nat.cast_injective hn_eq

end TauCeti
