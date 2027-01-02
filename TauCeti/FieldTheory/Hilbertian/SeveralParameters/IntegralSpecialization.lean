/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Hilbertian.SeveralParameters.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import TauCeti.FieldTheory.Hilbertian.NumberField
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.MvPolynomial.FractionRing
import TauCeti.RingTheory.Polynomial.Specialization
import TauCeti.NumberTheory.Chebotarev.Primes.WithoutRoots

/-!
# Specialization at integral points over a number field

Let `K` be a number field and `σ` a set of parameters, finite or infinite. The points `t` of
Hilbert's irreducibility theorem for polynomials in `K[T_σ][Y]` can be taken in `ℤ^σ`
(`TauCeti.hilbert_irreducibility_intCast`), because every Hilbert set of `K` contains natural
numbers. In particular a polynomial `H ∈ K[T_σ][Y]` that is irreducible and of positive degree in
`Y` has an irreducible specialization `H(t₀, Y)` at some `t₀ ∈ ℤ^σ`
(`Polynomial.exists_irreducible_map_eval`).

If the leading coefficient of `H` does not vanish at `t₀` and `H(t₀, Y)` is irreducible of degree
at least two, then `H(t, Y)` has no root in `K` for all `t`
in the residue class of `t₀` modulo suitable primes: infinitely many primes `𝔭` of `𝓞 K`, with
`t ∈ (𝓞 K)^σ` (`TauCeti.infinite_setOf_forall_not_isRoot_map_eval`), and infinitely many rational
primes, with `t ∈ ℤ^σ` (`TauCeti.infinite_setOf_prime_forall_not_isRoot_map_eval`). Choosing `t₀`
with nonvanishing leading coefficient gives Schinzel's lemma
(`Polynomial.exists_prime_forall_not_isRoot_map_eval`): an
irreducible `H` of degree at least two in `Y` has a residue class in `ℤ^σ`, modulo a prime not
dividing a given `N ≠ 0`, on which `H(t, Y)` never has a root in `K`.

## Proof

After clearing denominators `H` has coefficients in `𝓞 K`. By the Chebotarev density theorem
`H(t₀, Y)` has no root modulo `𝔭` for infinitely many `𝔭`
(`TauCeti.infinite_setOf_forall_eval_notMem`). Discard the finitely many `𝔭` that contain the
leading coefficient of `H(t₀, Y)`. By hypothesis this specialization has the same degree as `H`,
so its leading coefficient is that of `H` evaluated at `t₀`. Thus for `t ≡ t₀ (mod 𝔭)` the leading
coefficient of `H(t, Y)` remains nonzero modulo `𝔭` and `H(t, Y) ≡ H(t₀, Y) (mod 𝔭)`. Any
root of `H(t, Y)` in `K` is integral at `𝔭`, so that it reduces to a root of `H(t₀, Y)` modulo `𝔭`.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press, 2000,
  Section 4.4, Theorem 46, p. 298, and Lemma 2, p. 299. There the residue class is found by counting
  points modulo primes of degree one.
* B. Braams, `lean-POLY`, `POLY/Irreducibility/Hilbert.lean`,
  <https://github.com/bjbraams/lean-POLY>: Schinzel's lemma for monic polynomials, by the same
  reduction to primes modulo which an irreducible specialization has no root.
-/

public section

open Polynomial IsDedekindDomain
open scoped NumberField

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K] {σ : Type*}

/-- **Hilbert's irreducibility theorem with integral points.** Let `K` be a number field and `σ` a
set of parameters. For every finite family `s` of polynomials in `K[T_σ][Y]` irreducible over the
field `K(T_σ)` and every nonzero `g ∈ K[T_σ]` there is a point `t ∈ ℤ^σ` with `g(t) ≠ 0` at which
every `f(t, Y)`, for `f ∈ s`, is irreducible of the same degree as `f`. -/
theorem hilbert_irreducibility_intCast {s : Finset (MvPolynomial σ K)[X]}
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial σ K)))))
    {g : MvPolynomial σ K} (hg : g ≠ 0) :
    ∃ t : σ → ℤ, MvPolynomial.eval (fun i ↦ (t i : K)) g ≠ 0 ∧
      ∀ f ∈ s, (f.map (MvPolynomial.eval fun i ↦ (t i : K))).natDegree = f.natDegree ∧
        Irreducible (f.map (MvPolynomial.eval fun i ↦ (t i : K))) := by
  obtain ⟨t, htD, ht⟩ := exists_forall_mem_eval_ne_zero_forall_irreducible_map_eval
    (D := fun _ ↦ Set.range ((↑) : ℤ → K)) (fun _ s' hs' ↦ by
      obtain ⟨n, hn⟩ := (infinite_setOf_natCast_mem_hilbertSet K hs').nonempty
      exact ⟨n, hn, n, by simp⟩) hs hg
  choose a ha using htD
  obtain rfl : (fun i ↦ (a i : K)) = t := funext ha
  exact ⟨a, ht⟩

/-- **Residue classes without a root, for primes of `𝓞 K`.** Let `K` be a number field,
`H ∈ K[T_σ][Y]` and `t₀ ∈ (𝓞 K)^σ` a point at which the leading coefficient of `H` does not vanish
and `H(t₀, Y)` is irreducible of degree at least two. For infinitely many primes `𝔭` of `𝓞 K`, the
polynomial `H(t, Y)` has no root in `K` for all `t ∈ (𝓞 K)^σ` with `t ≡ t₀ (mod 𝔭)`. -/
theorem infinite_setOf_forall_not_isRoot_map_eval {H : (MvPolynomial σ K)[X]}
    (hdeg : 1 < H.natDegree) {t₀ : σ → 𝓞 K}
    (hlc : MvPolynomial.eval (fun i ↦ (t₀ i : K)) H.leadingCoeff ≠ 0)
    (hirr : Irreducible (H.map (MvPolynomial.eval fun i ↦ (t₀ i : K)))) :
    {𝔭 : HeightOneSpectrum (𝓞 K) | ∀ t : σ → 𝓞 K, (∀ i, t i - t₀ i ∈ 𝔭.asIdeal) →
      ∀ z : K, ¬ (H.map (MvPolynomial.eval fun i ↦ (t i : K))).IsRoot z}.Infinite := by
  obtain ⟨c, hc, G, hmap⟩ := exists_mem_nonZeroDivisors_map_eval_eq_C_mul (𝓞 K) H
  have hc0 : (c : K) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  set f := G.map (MvPolynomial.eval t₀)
  have hfirr : Irreducible (f.map (algebraMap (𝓞 K) K)) := by
    rw [hmap, irreducible_isUnit_mul (isUnit_C.2 hc0.isUnit)]
    exact hirr
  have hfdeg : f.natDegree = H.natDegree := by
    rw [← natDegree_map_eq_of_injective NumberField.RingOfIntegers.coe_injective, hmap,
      natDegree_C_mul hc0, natDegree_map_of_leadingCoeff_ne_zero _ hlc]
  have hf0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h ↦ by simp [h] at hfdeg; lia
  refine ((infinite_setOf_forall_eval_notMem hfirr (hfdeg ▸ hdeg)).sdiff
    (finite_setOf_mem_asIdeal hf0)).mono ?_
  rintro 𝔭 ⟨h𝔭, hlc𝔭⟩ t ht z hz
  have := 𝔭.isMaximal
  let := Ideal.Quotient.field 𝔭.asIdeal
  let φ := Ideal.Quotient.mk 𝔭.asIdeal
  have hred : (G.map (MvPolynomial.eval t)).map φ = f.map φ := by
    simp only [f, Polynomial.map_map]
    congr 1
    ext i
    · simp
    · simpa [φ] using Ideal.Quotient.eq.2 (ht i)
  have hφ : φ f.leadingCoeff ≠ 0 := fun h ↦ hlc𝔭 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  -- Modulo `𝔭`, hence also over `𝓞 K`, the degree at `t` is at least the one at `t₀`.
  have hle : f.natDegree ≤ (G.map (MvPolynomial.eval t)).natDegree := by
    rw [← natDegree_map_of_leadingCoeff_ne_zero φ hφ, ← hred]
    exact natDegree_map_le
  have hGt : (G.map (MvPolynomial.eval t)).natDegree = f.natDegree := by
    refine hle.antisymm' ?_
    rw [hfdeg, ← natDegree_map_eq_of_injective NumberField.RingOfIntegers.coe_injective, hmap]
    exact natDegree_C_mul_le _ _ |>.trans natDegree_map_le
  have hg : φ (G.map (MvPolynomial.eval t)).leadingCoeff ≠ 0 := by
    rwa [leadingCoeff, hGt, ← coeff_map, hred, coeff_map]
  have hx : aeval z (G.map (MvPolynomial.eval t)) = 0 := by
    rw [← eval_map_algebraMap, hmap, eval_mul, hz.eq_zero, mul_zero]
  obtain ⟨w, hw⟩ := (Algebra.ofId (𝓞 K) (𝓞 K ⧸ 𝔭.asIdeal)).exists_aeval_eq_zero_of_isIntegralClosure
    hx hg.isUnit
  rw [← eval_map_algebraMap, Ideal.Quotient.algebraMap_eq] at hw
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [hred, eval_map, eval₂_at_apply] at hw
  exact h𝔭 w (Ideal.Quotient.eq_zero_iff_mem.1 hw)

/-- **Residue classes without a root, for rational primes.** Let `K` be a number field,
`H ∈ K[T_σ][Y]` and `t₀ ∈ ℤ^σ` a point at which the leading coefficient of `H` does not vanish and
`H(t₀, Y)` is irreducible of degree at least two. For infinitely many primes `p`, the polynomial
`H(t, Y)` has no root in `K` for all `t ∈ ℤ^σ` with `t ≡ t₀ (mod p)`. -/
theorem infinite_setOf_prime_forall_not_isRoot_map_eval {H : (MvPolynomial σ K)[X]}
    (hdeg : 1 < H.natDegree) {t₀ : σ → ℤ}
    (hlc : MvPolynomial.eval (fun i ↦ (t₀ i : K)) H.leadingCoeff ≠ 0)
    (hirr : Irreducible (H.map (MvPolynomial.eval fun i ↦ (t₀ i : K)))) :
    {p : ℕ | p.Prime ∧ ∀ t : σ → ℤ, (∀ i, t i ≡ t₀ i [ZMOD p]) →
      ∀ z : K, ¬ (H.map (MvPolynomial.eval fun i ↦ (t i : K))).IsRoot z}.Infinite := by
  have hinf := infinite_setOf_forall_not_isRoot_map_eval (H := H) hdeg (t₀ := fun i ↦ (t₀ i : 𝓞 K))
    (by simpa using hlc) (by simpa using hirr)
  -- If the set were finite, only finitely many `𝔭` would contain one of its elements.
  intro hfin
  have hne : ((∏ p ∈ hfin.toFinset, p : ℕ) : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 <|
    Finset.prod_ne_zero_iff.2 fun p hp ↦ (hfin.mem_toFinset.1 hp).1.ne_zero
  obtain ⟨𝔭, h𝔭, hmem⟩ := (hinf.sdiff (finite_setOf_mem_asIdeal hne)).nonempty
  have : NeZero 𝔭.asIdeal := ⟨𝔭.ne_bot⟩
  have hp𝔭 := Int.absNorm_under_mem 𝔭.asIdeal
  refine hmem (𝔭.asIdeal.mem_of_dvd (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem _
    (hfin.mem_toFinset.2 ⟨Nat.absNorm_under_prime 𝔭.asIdeal, fun t ht ↦ ?_⟩))) hp𝔭)
  have h := h𝔭 (fun i ↦ (t i : 𝓞 K)) fun i ↦ by
    obtain ⟨m, hm⟩ := (ht i).symm.dvd
    rw [← Int.cast_sub, hm, Int.cast_mul, Int.cast_natCast]
    exact Ideal.mul_mem_right _ _ hp𝔭
  simpa using h

end TauCeti

namespace Polynomial

variable {K : Type*} [Field K] [NumberField K] {σ : Type*}

/-- `Polynomial.exists_irreducible_map_eval` with a nonzero polynomial `g ∈ K[T_σ]` that does not
vanish at the point `t₀`. -/
private theorem exists_eval_ne_zero_irreducible_map_eval {H : (MvPolynomial σ K)[X]}
    (hdeg : H.natDegree ≠ 0) (hirr : Irreducible H) {g : MvPolynomial σ K} (hg : g ≠ 0) :
    ∃ t₀ : σ → ℤ, MvPolynomial.eval (fun i ↦ (t₀ i : K)) g ≠ 0 ∧
      Irreducible (H.map (MvPolynomial.eval fun i ↦ (t₀ i : K))) := by
  obtain ⟨t₀, hgt, ht₀⟩ := TauCeti.hilbert_irreducibility_intCast (s := {H}) (by
    simpa using (hirr.isPrimitive hdeg).irreducible_iff_irreducible_map_fraction_map.1 hirr) hg
  exact ⟨t₀, hgt, (ht₀ H (Finset.mem_singleton_self H)).2⟩

/-- **Integral irreducible specialization.** Over a number field `K`, an irreducible polynomial
`H ∈ K[T_σ][Y]` of positive degree in `Y`, for instance one that is monic in `Y`, has an irreducible
specialization `H(t₀, Y) ∈ K[Y]` at some point `t₀ ∈ ℤ^σ`. -/
theorem exists_irreducible_map_eval {H : (MvPolynomial σ K)[X]} (hdeg : H.natDegree ≠ 0)
    (hirr : Irreducible H) :
    ∃ t₀ : σ → ℤ, Irreducible (H.map (MvPolynomial.eval fun i ↦ (t₀ i : K))) :=
  (exists_eval_ne_zero_irreducible_map_eval hdeg hirr one_ne_zero).imp fun _ ↦ And.right

/-- **Schinzel's lemma on residue classes without a root.** Let `K` be a number field and
`H ∈ K[T_σ][Y]` irreducible of degree at least two in `Y`. For every `N ≠ 0` there are a prime
`p ∤ N` and a point `b ∈ ℤ^σ` such that `H(t, Y)` has no root in `K` for all `t ∈ ℤ^σ` with
`t ≡ b (mod p)`. -/
theorem exists_prime_forall_not_isRoot_map_eval {H : (MvPolynomial σ K)[X]}
    (hirr : Irreducible H) (hdeg : 1 < H.natDegree) {N : ℕ} (hN : N ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ N ∧ ∃ b : σ → ℤ, ∀ t : σ → ℤ, (∀ i, t i ≡ b i [ZMOD p]) →
      ∀ z : K, ¬ (H.map (MvPolynomial.eval fun i ↦ (t i : K))).IsRoot z := by
  obtain ⟨b, hlc, hb⟩ := exists_eval_ne_zero_irreducible_map_eval (by lia) hirr
    (leadingCoeff_ne_zero.2 hirr.ne_zero)
  obtain ⟨p, ⟨hp, h⟩, hpN⟩ := ((TauCeti.infinite_setOf_prime_forall_not_isRoot_map_eval hdeg hlc
    hb).sdiff N.divisors.finite_toSet).nonempty
  exact ⟨p, hp, fun hdvd ↦ hpN (Nat.mem_divisors.2 ⟨hdvd, hN⟩), b, h⟩

end Polynomial
