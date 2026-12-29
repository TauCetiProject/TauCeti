/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Hilbertian.SeveralParameters.LocalConditions
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Localization
import TauCeti.NumberTheory.Chebotarev.Primes.WithoutRoots

/-!
# Specialization at integral points over a number field

Let `K` be a number field and `σ` a set of parameters, finite or infinite. The points `t` of
Hilbert's irreducibility theorem for polynomials in `K[T_σ][Y]` can be taken in `ℤ^σ`
(`TauCeti.hilbert_irreducibility_intCast`), because every Hilbert set of `K` contains natural
numbers. In particular a polynomial `H ∈ K[T_σ][Y]` that is irreducible and of positive degree in
`Y` has an irreducible specialization `H(t₀, Y)` at some `t₀ ∈ ℤ^σ`
(`Polynomial.exists_irreducible_map_eval`).

If `H(t₀, Y)` is irreducible of degree at least two, then `H(t, Y)` has no root in `K` for all `t`
in the residue class of `t₀` modulo suitable primes: infinitely many primes `𝔭` of `𝓞 K`, with
`t ∈ (𝓞 K)^σ` (`TauCeti.infinite_setOf_forall_not_isRoot_map_eval`), and infinitely many rational
primes, with `t ∈ ℤ^σ` (`TauCeti.infinite_setOf_prime_forall_not_isRoot_map_eval`). Together the
two steps give Schinzel's lemma (`Polynomial.exists_prime_forall_not_isRoot_map_eval`): an
irreducible `H` of degree at least two in `Y` has a residue class in `ℤ^σ`, modulo a prime not
dividing a given `N ≠ 0`, on which `H(t, Y)` never has a root in `K`.

## Proof

After clearing denominators `H` has coefficients in `𝓞 K`. By the Chebotarev density theorem
`H(t₀, Y)` has no root modulo `𝔭` for infinitely many `𝔭`
(`TauCeti.infinite_setOf_forall_eval_notMem`). Discard the finitely many `𝔭` that contain the
leading coefficient of `H(t₀, Y)`. If `t ≡ t₀ (mod 𝔭)`, then `H(t, Y) ≡ H(t₀, Y) (mod 𝔭)`, and a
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
open scoped NumberField nonZeroDivisors

/-- Let `O` be integrally closed in its total ring of fractions `K` and `φ` a ring homomorphism from
`O` to a field that does not kill the leading coefficient of `g ∈ O[X]`. If `g` has a root in `K`,
then the image of `g` under `φ` has a root. -/
private theorem Polynomial.exists_isRoot_map_of_isRoot_map_algebraMap {O K k : Type*} [CommRing O]
    [IsIntegrallyClosed O] [CommRing K] [Algebra O K] [IsFractionRing O K] [Field k] (φ : O →+* k)
    {g : O[X]} (hg : φ g.leadingCoeff ≠ 0) {z : K} (hz : (g.map (algebraMap O K)).IsRoot z) :
    ∃ w, (g.map φ).IsRoot w := by
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  rw [IsRoot.def, eval_map] at hz
  have hdeg : 1 ≤ g.natDegree := by
    by_contra! h
    rw [eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.1 h), eval₂_C, map_eq_zero_iff _ hinj] at hz
    rw [leadingCoeff, Nat.lt_one_iff.1 h, hz, map_zero] at hg
    exact hg rfl
  -- The product `u` of the root and the leading coefficient is a root in `O` of a monic polynomial.
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul g z hz)
  have hu0 : g.integralNormalization.eval u = 0 := hinj <| by
    rw [map_zero, ← eval₂_at_apply, hu, Algebra.smul_def,
      integralNormalization_eval₂_leadingCoeff_mul hdeg, hz, mul_zero]
  refine ⟨(φ g.leadingCoeff)⁻¹ * φ u, ?_⟩
  have h := integralNormalization_eval₂_leadingCoeff_mul hdeg φ ((φ g.leadingCoeff)⁻¹ * φ u)
  rw [mul_inv_cancel_left₀ hg, eval₂_at_apply, hu0, map_zero, eq_comm, mul_eq_zero] at h
  rw [IsRoot.def, eval_map]
  exact h.resolve_left (pow_ne_zero _ hg)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Clearing denominators in a polynomial `H` over `K[T_σ]`, where `K` is the fraction field of
`O`: for some nonzero `c ∈ O` the specializations of `c H` at points of `O^σ` are those of a
polynomial over `O[T_σ]`. -/
private theorem Polynomial.exists_ne_zero_map_eval_eq_C_mul (O : Type*) {K σ : Type*} [CommRing O]
    [Nontrivial O] [CommRing K] [Algebra O K] [IsFractionRing O K] (H : (MvPolynomial σ K)[X]) :
    ∃ c : O, c ≠ 0 ∧ ∃ G : (MvPolynomial σ O)[X], ∀ t : σ → O,
      (G.map (MvPolynomial.eval t)).map (algebraMap O K) =
        C (algebraMap O K c) * H.map (MvPolynomial.eval fun i ↦ algebraMap O K (t i)) := by
  obtain ⟨_, ⟨c, hc, rfl⟩, hG⟩ := IsLocalization.integerNormalization_spec
    (O⁰.map (MvPolynomial.C (σ := σ))) H
  refine ⟨c, nonZeroDivisors.ne_zero hc,
    IsLocalization.integerNormalization (O⁰.map (MvPolynomial.C (σ := σ))) H, fun t ↦ ?_⟩
  have h := congrArg (map (MvPolynomial.eval fun i ↦ algebraMap O K (t i))) hG
  rw [Polynomial.map_map] at h
  rw [Polynomial.map_map]
  convert h using 1
  · congr 1
    ext <;> simp
  · rw [Algebra.smul_def, Polynomial.map_mul]
    simp

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K] {σ : Type*}

/-- The case of finitely many parameters of `hilbert_irreducibility_intCast`. -/
private theorem hilbert_irreducibility_intCast_of_finite [Finite σ]
    {s : Finset (MvPolynomial σ K)[X]}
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
  classical
  -- Only the finite set `τ` of parameters occurs in `g` and in the members of `s`.
  let τ : Finset σ := g.vars ∪ s.biUnion fun f ↦ f.support.biUnion fun n ↦ (f.coeff n).vars
  let ρ : MvPolynomial τ K →+* MvPolynomial σ K :=
    (MvPolynomial.rename ((↑) : τ → σ)).toRingHom
  have hρ : Function.Injective ρ := MvPolynomial.rename_injective _ Subtype.val_injective
  have hrange {p : MvPolynomial σ K} (hp : p.vars ⊆ τ) : ∃ q, ρ q = p :=
    MvPolynomial.exists_rename_eq_of_vars_subset_range p _ Subtype.val_injective (by simpa using hp)
  obtain ⟨g', hg'⟩ := hrange (p := g) Finset.subset_union_left
  have hlift (f : s) : ∃ q : (MvPolynomial τ K)[X], q.map ρ = f := by
    refine (mem_map_range ρ).2 fun n ↦ ?_
    by_cases hn : (f : (MvPolynomial σ K)[X]).coeff n = 0
    · exact hn ▸ zero_mem _
    · exact hrange <| (Finset.subset_biUnion_of_mem (fun n ↦ (f.val.coeff n).vars)
        (mem_support_iff.2 hn)).trans <| (Finset.subset_biUnion_of_mem (fun f ↦
          f.support.biUnion fun n ↦ (f.coeff n).vars) f.property).trans Finset.subset_union_right
  choose q hq using hlift
  obtain ⟨t, hgt, ht⟩ := hilbert_irreducibility_intCast_of_finite (s := Finset.univ.image q) (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro f
    let ψ := IsFractionRing.map (K := FractionRing (MvPolynomial τ K))
      (L := FractionRing (MvPolynomial σ K)) hρ
    have hψ : Irreducible (((q f).map (algebraMap _ (FractionRing (MvPolynomial τ K)))).map ψ) := by
      convert hs f f.property using 1
      rw [← hq f, Polynomial.map_map, Polynomial.map_map]
      exact congrArg (map · (q f)) (IsLocalization.map_comp _)
    have h0 := (Polynomial.map_ne_zero_iff ψ.injective).1 hψ.ne_zero
    exact ((isPrimitive_iff_ne_zero _).2 h0).irreducible_of_irreducible_map_of_leadingCoeff_ne_zero
      ((map_ne_zero ψ).2 (leadingCoeff_ne_zero.2 h0)) hψ) ((map_ne_zero_iff ρ hρ).1 (hg' ▸ hg))
  have heval : (MvPolynomial.eval fun i ↦ ((if h : i ∈ τ then t ⟨i, h⟩ else 0 : ℤ) : K)).comp ρ =
      MvPolynomial.eval fun i ↦ (t i : K) := by
    ext <;> simp [ρ]
  refine ⟨fun i ↦ if h : i ∈ τ then t ⟨i, h⟩ else 0, ?_, fun f hf ↦ ?_⟩
  · rwa [← hg', ← RingHom.comp_apply, heval]
  · have h := ht _ (Finset.mem_image_of_mem q (Finset.mem_univ ⟨f, hf⟩))
    rwa [← natDegree_map_eq_of_injective hρ, hq, ← heval, ← Polynomial.map_map, hq] at h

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
  obtain ⟨c, hc, G, hmap⟩ := exists_ne_zero_map_eval_eq_C_mul (𝓞 K) H
  have hc0 : (c : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.2 hc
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
  obtain ⟨w, hw⟩ := exists_isRoot_map_of_isRoot_map_algebraMap (K := K) φ
    (g := G.map (MvPolynomial.eval t)) (z := z) (by
      rwa [leadingCoeff, hGt, ← coeff_map, hred, coeff_map]) (by
      rw [hmap, IsRoot.def, eval_mul, hz.eq_zero, mul_zero])
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [hred, IsRoot.def, eval_map, eval₂_at_apply] at hw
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
