/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Frobenius
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Primes with a prescribed Frobenius class modulo which an element is not an `n`-th power

Let `L/K` be a finite Galois extension of number fields, let `n` be such that `K` contains the
`n`-th roots of unity, and let `e ∈ 𝓞 K` be an element that is not an `n`-th power in `L`. Then for
every `σ ∈ Gal(L/K)` infinitely many primes of `K` have Frobenius class `[σ]` in `L` and are such
that `e` is not an `n`-th power modulo them.

Let `M` be the splitting field of `X ^ n - e` over `L`, and `α ∈ M` a root. Since `α ∉ L`, some
extension `ρ` of `σ` to `M` moves `α`. Take a prime `v` prime to `n e` with Frobenius class `[ρ]` in
`M`. The Frobenius automorphism multiplies `α` by the power residue symbol `(e/v)ₙ`, which is
therefore not `1`.

If `K` does not contain the `n`-th roots of unity, the statement can fail: for `K = ℚ`, `L = ℚ(ζ₃)`,
`n = 3` and `σ ≠ 1`, the primes with Frobenius class `[σ]` are the primes `p ≡ 2 (mod 3)`, and every
integer is a cube modulo such a prime.

Without the condition on the Frobenius class, that is for `L = K`, this is a form of the
local-global principle for `n`-th powers, which needs fewer roots of unity; see
`TauCeti.NumberTheory.Chebotarev.Density.LocalPowers`.

## Main results

* `NumberField.Chebotarev.infinite_frobeniusPrimeSet_inter_setOf_forall_pow_sub_notMem`: for
  `n ≠ 0`, infinitely many primes have Frobenius class `[σ]` and do not have `e` as an `n`-th power
  residue.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §3, the proof of
  Theorem 3.5.
-/

public section

open IsDedekindDomain

open scoped NumberField

namespace NumberField.Chebotarev

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- If the Frobenius class of `v` in `M` moves an `n`-th root of `e`, and `v` is prime to `n e`,
then `e` is not an `n`-th power modulo `v`. -/
private theorem pow_sub_notMem_of_mem_frobeniusPrimeSet [IsGalois K M] {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity (𝓞 K) n] {e : 𝓞 K} {α : 𝓞 M}
    (hα : α ^ n = algebraMap (𝓞 K) (𝓞 M) e) {ρ : Gal(M/K)} (hρ : ρ (α : M) ≠ α)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ frobeniusPrimeSet K M (ConjClasses.mk ρ))
    (hve : e ∉ v.asIdeal) (hvn : (n : 𝓞 K) ∉ v.asIdeal) (x : 𝓞 K) : x ^ n - e ∉ v.asIdeal := by
  intro hx
  obtain ⟨⟨Q, hQ, hQv⟩, hQρ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
  have := v.isMaximal
  have hcop : (Ideal.absNorm v.asIdeal).Coprime n :=
    Ideal.absNorm_coprime_of_isCoprime_span_natCast <| by
      rwa [Ideal.isCoprime_iff_codisjoint, ← v.isMaximal.out.not_le_iff_codisjoint,
        Ideal.span_singleton_le_iff_mem]
  have h := hQρ.apply_eq_powerResidueSymbol_mul hcop hve hα
  have hx0 : Ideal.Quotient.mk v.asIdeal x ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact fun hxv ↦ hve <| by
      simpa using sub_mem (Ideal.pow_mem_of_mem _ hxv n (NeZero.pos n)) hx
  rw [← Ideal.Quotient.eq.mpr hx, map_pow, map_pow, Ideal.powerResidueSymbol_pow_eq_one hx0,
    map_one, one_mul] at h
  exact hρ h

/-- The theorem of this file for an extension `M` of `L`, Galois over `K`, that contains an `n`-th
root of `e`. -/
private theorem infinite_frobeniusPrimeSet_inter_of_pow_eq [IsGalois K L] [IsGalois K M] {n : ℕ}
    (hn : n ≠ 0) [HasEnoughRootsOfUnity (𝓞 K) n] {e : 𝓞 K}
    (he : ∀ x : 𝓞 L, x ^ n ≠ algebraMap (𝓞 K) (𝓞 L) e) {α : 𝓞 M}
    (hα : α ^ n = algebraMap (𝓞 K) (𝓞 M) e) (σ : Gal(L/K)) :
    (frobeniusPrimeSet K L (ConjClasses.mk σ) ∩
      {v | ∀ x : 𝓞 K, x ^ n - e ∉ v.asIdeal}).Infinite := by
  have := NeZero.mk hn
  have he0 : e ≠ 0 := by
    rintro rfl
    exact he 0 (by simp [hn])
  have : IsGalois L M := .tower_top_of_isGalois K L M
  have hαL : (α : M) ∉ Set.range (algebraMap L M) := by
    rintro ⟨y, hy⟩
    have hy' : y ^ n = algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) e) :=
      (algebraMap L M).injective <| by
        have h := congrArg (algebraMap (𝓞 M) M) hα
        rw [map_pow, ← RingOfIntegers.coe_eq_algebraMap, ← hy, ← map_pow] at h
        rw [h]
        simp only [← IsScalarTower.algebraMap_apply]
        rw [IsScalarTower.algebraMap_apply (𝓞 K) K M, IsScalarTower.algebraMap_apply (𝓞 K) K L,
          ← IsScalarTower.algebraMap_apply K L M]
    exact he ⟨y, IsIntegral.of_pow (NeZero.pos n) (hy' ▸ RingOfIntegers.isIntegral_coe _)⟩
      (RingOfIntegers.ext hy')
  -- Some extension `ρ` of `σ` to `M` moves `α`: correct any extension by an element of `Gal(M/L)`.
  obtain ⟨ρ, hρ, hρα⟩ : ∃ ρ : Gal(M/K), ρ.restrictNormal L = σ ∧ ρ (α : M) ≠ α := by
    obtain ⟨ρ, hρ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M σ
    rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal] at hρ
    obtain ⟨τ, hτ⟩ : ∃ τ : Gal(M/L), τ (α : M) ≠ α := by
      by_contra! h
      exact hαL (IntermediateField.mem_bot.mp
        ((IsGalois.mem_bot_iff_fixed (F := L) (α : M)).mpr h))
    by_cases h : ρ (α : M) = α
    · exact ⟨ρ * τ.restrictScalars K, by rwa [AlgEquiv.restrictNormal_mul_restrictScalars],
        fun h' ↦ hτ (ρ.injective (h'.trans h.symm))⟩
    · exact ⟨ρ, hρ, h⟩
  refine (((infinite_frobeniusPrimeSet K M (ConjClasses.mk ρ)).sdiff
    (TauCeti.finite_setOf_mem_asIdeal he0)).sdiff (TauCeti.finite_setOf_mem_asIdeal
      (x := (n : 𝓞 K)) (by exact_mod_cast hn))).mono ?_
  rintro v ⟨⟨hv, hve⟩, hvn⟩
  refine ⟨?_, pow_sub_notMem_of_mem_frobeniusPrimeSet hα hρα hv hve hvn⟩
  have h := frobeniusPrimeSet_subset_map_restrictNormalHom (M := L) _ hv
  rwa [ConjClasses.map_mk, AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, hρ] at h

/-- **Primes with prescribed Frobenius class modulo which `e` is not an `n`-th power.** Let `L/K` be
a finite Galois extension of number fields such that `K` contains the `n`-th roots of unity, and let
`e ∈ 𝓞 K` be an element that is not an `n`-th power in `𝓞 L`. For every `σ ∈ Gal(L/K)`, infinitely
many primes `v` of `K` have Frobenius class `[σ]` in `L` and are such that `e` is not an `n`-th
power modulo `v`. -/
theorem infinite_frobeniusPrimeSet_inter_setOf_forall_pow_sub_notMem [IsGalois K L] {n : ℕ}
    [HasEnoughRootsOfUnity (𝓞 K) n] {e : 𝓞 K}
    (he : ∀ x : 𝓞 L, x ^ n ≠ algebraMap (𝓞 K) (𝓞 L) e) (σ : Gal(L/K)) :
    (frobeniusPrimeSet K L (ConjClasses.mk σ) ∩
      {v | ∀ x : 𝓞 K, x ^ n - e ∉ v.asIdeal}).Infinite := by
  obtain rfl | hn := eq_or_ne n 0
  · -- Here `e ≠ 1`, and the condition on `v` is that `1 - e ∉ v`.
    have he1 : 1 - e ≠ 0 := sub_ne_zero.mpr fun h ↦ he 0 (by simp [← h])
    refine ((infinite_frobeniusPrimeSet K L (ConjClasses.mk σ)).sdiff
      (TauCeti.finite_setOf_mem_asIdeal he1)).mono ?_
    rintro v ⟨hv, hv1⟩
    exact ⟨hv, fun x ↦ by simpa using hv1⟩
  have hn' := Nat.pos_of_ne_zero hn
  -- `M` is the splitting field of `f = X ^ n - e` over `L`, a Galois extension of `K`.
  let f : Polynomial K := .X ^ n - .C (algebraMap (𝓞 K) K e)
  let M := (f.map (algebraMap K L)).SplittingField
  have : NumberField M := NumberField.of_module_finite L M
  have : IsGalois K M := by
    obtain ⟨g, hg, _⟩ := IsGalois.is_separable_splitting_field K L
    have := Polynomial.IsSplittingField.mul (K := L) M g f hg.ne_zero
      (Polynomial.X_pow_sub_C_ne_zero hn' _)
    have : Normal K M := .of_isSplittingField (g * f)
    exact {}
  obtain ⟨α, hα⟩ := (Polynomial.SplittingField.splits (f.map (algebraMap K L))).exists_eval_eq_zero
    (by
      rw [Polynomial.degree_map, Polynomial.degree_map, Polynomial.degree_X_pow_sub_C hn']
      exact_mod_cast hn)
  have hα' : α ^ n = algebraMap (𝓞 M) M (algebraMap (𝓞 K) (𝓞 M) e) := by
    rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_map_algebraMap] at hα
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 K) K M]
    simpa [f, sub_eq_zero] using hα
  exact infinite_frobeniusPrimeSet_inter_of_pow_eq (M := M) hn he (α := ⟨α, IsIntegral.of_pow hn'
    (hα' ▸ RingOfIntegers.isIntegral_coe _)⟩) (RingOfIntegers.ext hα') σ

end NumberField.Chebotarev
