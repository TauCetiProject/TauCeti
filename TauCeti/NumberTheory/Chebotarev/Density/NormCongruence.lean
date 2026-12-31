/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.Algebra.Group.Conj
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IntermediateField.Adjoin.AddInv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Crossing.CompositumFrobenius
import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# Frobenius fibres with a prescribed norm residue

Let `L / K` be a finite Galois extension of number fields, let `σ ∈ Gal(L/K)`, let `m` be a
positive integer and `τ` a unit modulo `m`. This file computes the Dirichlet density of the primes
`𝔭` of `𝓞 K` whose Artin class in `L` is that of `σ` and whose absolute norm is congruent to `τ`
modulo `m`.

The proof crosses with `M = L(μ_m)`. Away from the primes dividing `m` and those ramified in `M`,
the Artin class of `𝔭` in `M` is read off from two coordinates, its restriction to `L` and the
cyclotomic character `𝔑𝔭 mod m`
(`NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_iff_restrictNormal_autToPow`). So the set above
is, up to finitely many primes, the set of primes whose Frobenius in `M` lies in the
conjugation-stable set of automorphisms `ρ` of `M` with `ρ|_L` conjugate to `σ` and cyclotomic
character `τ`, and the Chebotarev density theorem over `M` gives its density: the proportion of
such `ρ` in `Gal(M/K)`.

No disjointness of `L` from `K(μ_m)` is assumed. The density is then positive exactly when some
such `ρ` exists, and that can fail: for `L = ℚ(i)`, `m = 4` and `σ = 1`, every prime splitting in
`ℚ(i)` is `≡ 1 (mod 4)`, so no prime `≡ 3 (mod 4)` has trivial Frobenius in `L`. When `Φ_m` is
irreducible over `K`, a sufficient condition is that `σ` lie in the commutator subgroup and `τ` be
an `n`-th power, for an `n` whose powers in `Gal(L/K)` lie in the commutator subgroup: then `σ` and
the restriction to `L` of an automorphism with cyclotomic character `τ` agree modulo commutators,
so they agree on the part of `L` abelian over `K`, which contains `L ∩ K(μ_m)`
(`IsCyclotomicExtension.exists_restrictNormal_eq_and_autToPow_eq`). This is how the
Chebotarev choice of auxiliary primes for a mod `p` representation with non-solvable projective
image goes, where the projective field may meet the cyclotomic field in a quadratic field and
`n = 2`.

When `m` is coprime to the discriminant of `L`, restriction and the cyclotomic character identify
`Gal(M/K)` with `Gal(L/K) × (ZMod m)ˣ` (`IsCyclotomicExtension.galEquivProd`), and the density is
`#[σ] / (#Gal(L/K) · φ(m))`; in particular there are infinitely many such primes. So the Frobenius
class in `L` and the norm residue modulo `m` are independent.

Over `ℚ` the norm of a prime is the rational prime below it, and the statement becomes one about
rational primes `r ≡ a (mod m)`: infinitely many of them have every arithmetic Frobenius, at every
prime of `𝓞 L` above `r`, conjugate to `σ`. With `m = p` a prime unramified in `L` and `σ = 1`,
this is how one chooses an auxiliary prime `r` for a mod `p` Galois representation `ρ` cutting
out `L` and unramified at `p`: `ρ(Frob_r) = 1`, while `r` lies in a prescribed class `a` modulo
`p`. Taking `a ≠ 1` makes the eigenvalue ratio `1` of `ρ(Frob_r)` differ from `r` and `r⁻¹`
modulo `p`, as in the choice of auxiliary level in Calegari–Geraghty, §3.

## Main results

* `hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq`: for any `M = L(μ_m)`,
  the primes with Artin class `[σ]` in `L` and norm `≡ τ (mod m)` have Dirichlet density the
  proportion of `ρ ∈ Gal(M/K)` with `ρ|_L` conjugate to `σ` and cyclotomic character `τ`.
* `infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_one`: if `ζ + ζ⁻¹ ∈ K` and `ζ ∉ L`
  for a primitive `m`-th root of unity `ζ ∈ M`, infinitely many primes have Artin class `[σ]` in
  `L` and norm `≡ 1 (mod m)`, for every `σ`.
* `infinite_setOf_natCast_absNorm_ne_one`: if `K` has no primitive `m`-th root of unity,
  infinitely many primes have norm `≢ 1 (mod m)`.
* `exists_pos_hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_pow`: when
  `Φ_m` is irreducible over `K`, `σ` lies in the commutator subgroup and the residue is an `n`-th
  power as above, that density is positive.
* `infinite_setOf_prime_natCast_eq_pow_and_ncard_primesOver_eq_finrank`: over `ℚ`, each such
  power residue class contains infinitely many primes splitting completely in `L`.
* `hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime`: when `m` is
  coprime to the discriminant of `L`, the density is `#[σ] / (#Gal(L/K) · φ(m))`.
* `infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime`: there are then
  infinitely many such primes.
* `infinite_setOf_prime_natCast_eq_forall_isArithFrobAt_isConj`: over `ℚ`, infinitely many
  rational primes `r ≡ a (mod m)` have all their arithmetic Frobenius elements in `L` conjugate
  to `σ`.

All of these are in the namespace `NumberField.Chebotarev`.

## References

* R. Sharifi, *Algebraic Number Theory*, Proposition 7.2.1 and the proof of Theorem 7.2.2, for
  Frobenius elements in a cyclotomic compositum.
* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), 297–433, §3, for the choice of the auxiliary prime.
* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. 178 (2009),
  485–504, proof of Lemma 8.2, for the commutator criterion in a non-disjoint compositum.
-/

public section

open scoped NumberField symmDiff

open IsCyclotomicExtension (galEquivProd)

namespace NumberField.Chebotarev

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] {m : ℕ} [NeZero m]

section Compositum

variable {M : Type*} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [IsCyclotomicExtension {m} L M]

/-- Away from the primes dividing `m` and those ramified in `M = L(μ_m)`, a prime has Artin class
`[σ]` in `L` and norm `≡ τ (mod m)` exactly when its Frobenius in `M` lies in the set `X` of
automorphisms restricting into `[σ]` with cyclotomic character `τ`. So the two sets differ in
finitely many primes. -/
private theorem finite_symmDiff_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_biUnion
    [IsGalois K M] {ζ : M} (hζ : IsPrimitiveRoot ζ m) (σ : Gal(L/K)) (τ : (ZMod m)ˣ)
    {X : Set Gal(M/K)}
    (hX : ∀ ρ, ρ ∈ X ↔ IsConj (ρ.restrictNormal L) σ ∧ hζ.autToPow K ρ = τ)
    (hXc : ∀ ρ ∈ X, ∀ ρ', IsConj ρ ρ' → ρ' ∈ X) :
    ((frobeniusPrimeSet K L (ConjClasses.mk σ) ∩ {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = τ}) ∆
      ⋃ ρ ∈ X, frobeniusPrimeSet K M (ConjClasses.mk ρ)).Finite := by
  refine ((TauCeti.finite_setOf_mem_asIdeal (NeZero.ne (m : 𝓞 K))).union
    (ramifiedPrimes K M).finite_toSet).subset fun 𝔭 h𝔭 ↦ ?_
  rw [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
  by_contra! h
  have hur := not_not.mp ((mem_ramifiedPrimes_iff 𝔭).not.mp h.2)
  -- `𝔭` has a Frobenius class `[ρ]` in `M`; both sets contain `𝔭` exactly when `ρ ∈ X`.
  obtain ⟨C, hC, hCu⟩ := existsUnique_mem_frobeniusPrimeSet h.2
  obtain ⟨ρ, rfl⟩ := ConjClasses.mk_surjective C
  obtain ⟨hL, hτ⟩ :=
    (mem_frobeniusPrimeSet_mk_iff_restrictNormal_autToPow (L := L) h.1 hur hζ ρ).mp hC
  have hS : 𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk σ) ∩
      {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = τ} ↔ ρ ∈ X := by
    rw [hX, Set.mem_inter_iff, ← ConjClasses.mk_eq_mk_iff_isConj]
    refine and_congr ⟨fun hσ ↦ ?_, fun h ↦ h ▸ hL⟩
      ⟨fun h ↦ Units.ext (hτ.trans h), fun h ↦ hτ.symm.trans (congrArg Units.val h)⟩
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_frobeniusPrimeSet hne) hL hσ
  have hT : 𝔭 ∈ ⋃ ρ ∈ X, frobeniusPrimeSet K M (ConjClasses.mk ρ) ↔ ρ ∈ X := by
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨ρ', hρ', h'⟩ ↦ ?_, fun h ↦ ⟨ρ, h, hC⟩⟩
    exact hXc ρ' hρ' ρ (ConjClasses.mk_eq_mk_iff_isConj.mp ((hCu _ h').trans (hCu _ hC).symm))
  rw [Set.mem_symmDiff, hS, hT] at h𝔭
  tauto

/-- **Chebotarev density with a norm congruence, in any cyclotomic compositum.** Let `L / K` be a
finite Galois extension of number fields, `M = L(μ_m)`, and `ζ ∈ M` a primitive `m`-th root of
unity. For `σ ∈ Gal(L/K)` and a unit `τ` modulo `m`, the primes of `𝓞 K` with Artin class `[σ]` in
`L` and absolute norm congruent to `τ` modulo `m` have Dirichlet density the proportion of
automorphisms `ρ` of `M` over `K` whose restriction to `L` is conjugate to `σ` and whose cyclotomic
character is `τ`.

No disjointness of `L` and `K(μ_m)` is assumed; the density is then zero exactly when no such `ρ`
exists. -/
theorem hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq
    {ζ : M} (hζ : IsPrimitiveRoot ζ m) (σ : Gal(L/K)) (τ : (ZMod m)ˣ) :
    NumberField.Set.HasDirichletDensity
      (frobeniusPrimeSet K L (ConjClasses.mk σ) ∩ {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = τ})
      ((Nat.card {ρ : Gal(M/K) | IsConj (ρ.restrictNormal L) σ ∧ hζ.autToPow K ρ = τ} : ℝ) /
        (Nat.card Gal(M/K) : ℝ)) := by
  have := IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension K L M {m}
  -- The set of such `ρ` is closed under conjugation: restriction is a homomorphism, and the
  -- cyclotomic character lands in a commutative group.
  have hXc : ∀ ρ ∈ {ρ : Gal(M/K) | IsConj (ρ.restrictNormal L) σ ∧ hζ.autToPow K ρ = τ},
      ∀ ρ', IsConj ρ ρ' → IsConj (ρ'.restrictNormal L) σ ∧ hζ.autToPow K ρ' = τ := by
    intro ρ hρ ρ' hc
    refine ⟨((AlgEquiv.restrictNormalHom L).map_isConj hc).symm.trans ?_, ?_⟩
    · rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K L M]
      exact hρ.1
    · rw [← isConj_iff_eq.mp ((hζ.autToPow K).map_isConj hc), hρ.2]
  exact (hasDirichletDensity_biUnion_frobeniusPrimeSet_mk hXc).of_finite_symmDiff
    (finite_symmDiff_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_biUnion hζ σ τ
      (fun _ ↦ .rfl) hXc)

/-- **Norm one modulo `m` is compatible with every Frobenius class over a real cyclotomic base.**
Let `M = L(μ_m)` and let `ζ ∈ M` be a primitive `m`-th root of unity with `ζ + ζ⁻¹` in `K` and
`ζ ∉ L`. Then for every `σ ∈ Gal(L/K)` there are infinitely many primes of `𝓞 K` with Artin class
`[σ]` in `L` and absolute norm `≡ 1 (mod m)`. -/
theorem infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_one {ζ : M}
    (hζ : IsPrimitiveRoot ζ m) {a : K} (ha : algebraMap K M a = ζ + ζ⁻¹)
    (hζL : ζ ∉ Set.range (algebraMap L M)) (σ : Gal(L/K)) :
    (frobeniusPrimeSet K L (ConjClasses.mk σ) ∩
      {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = 1}).Infinite := by
  have : IsGalois L M := IsCyclotomicExtension.isGalois {m} L M
  have := IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension K L M {m}
  -- Every automorphism of `M / K` fixes `ζ + ζ⁻¹`, so it sends `ζ` to `ζ` or `ζ⁻¹`.
  have hfix (ρ : Gal(M/K)) : ρ ζ = ζ ∨ ρ ζ = ζ⁻¹ :=
    TauCeti.IntermediateField.apply_eq_self_or_eq_inv_of_add_inv_mem ⟨a, ha⟩ ρ
  -- As `ζ ∉ L`, some automorphism of `M / L` moves `ζ`, hence inverts it.
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(M/L), τ ζ ≠ ζ := by
    by_contra! h
    exact hζL (IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed (F := L) ζ).mpr h))
  -- Correcting a lift of `σ` by `τ` gives an automorphism restricting to `σ` and fixing `ζ`.
  obtain ⟨ρ, hρL, hρζ⟩ : ∃ ρ : Gal(M/K), ρ.restrictNormal L = σ ∧ ρ ζ = ζ := by
    obtain ⟨ρ₀, hρ₀⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M σ
    rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal] at hρ₀
    rcases hfix ρ₀ with h | h
    · exact ⟨ρ₀, hρ₀, h⟩
    · refine ⟨ρ₀ * τ.restrictScalars K, ?_, ?_⟩
      · simpa only [AlgEquiv.restrictNormal_mul_restrictScalars] using hρ₀
      · rw [AlgEquiv.mul_apply, (hfix _).resolve_left hτ, map_inv₀, h, inv_inv]
  -- `ρ` fixes `ζ`, so its cyclotomic character is trivial.
  have : Nonempty {ρ : Gal(M/K) | IsConj (ρ.restrictNormal L) σ ∧ hζ.autToPow K ρ = 1} :=
    ⟨⟨ρ, hρL ▸ IsConj.refl _, (hζ.autToPow_eq_one_iff ρ).mpr hρζ⟩⟩
  simpa using (hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq hζ σ 1).infinite
    (div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

omit [NeZero m] in
variable (K) in
/-- **Infinitely many primes of norm `≢ 1 (mod m)`.** If the number field `K` has no primitive
`m`-th root of unity, then infinitely many primes of `𝓞 K` have absolute norm not congruent to `1`
modulo `m`. Conversely, if `K` has a primitive `m`-th root of unity, then every prime not
dividing `m` has norm `≡ 1 (mod m)`. -/
theorem infinite_setOf_natCast_absNorm_ne_one (hK : ¬ ∃ ζ : K, IsPrimitiveRoot ζ m) :
    {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      (Ideal.absNorm 𝔭.asIdeal : ZMod m) ≠ 1}.Infinite := by
  have : NeZero m := ⟨by rintro rfl; exact hK ⟨0, .zero⟩⟩
  let M := CyclotomicField m K
  have hζ := IsCyclotomicExtension.zeta_spec m K M
  have : IsGalois K M := IsCyclotomicExtension.isGalois {m} K M
  -- Some `ρ ∈ Gal(M/K)` moves `ζ`, so its cyclotomic character `τ` is not `1`.
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Gal(M/K), ρ (IsCyclotomicExtension.zeta m K M) ≠
      IsCyclotomicExtension.zeta m K M := by
    by_contra! h
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed (F := K) _).mpr h)
    exact hK ⟨x, IsPrimitiveRoot.of_map_of_injective (hx ▸ hζ) (algebraMap K M).injective⟩
  have hτ : hζ.autToPow K ρ ≠ 1 := mt (hζ.autToPow_eq_one_iff ρ).mp hρ
  have : Nonempty {ρ' : Gal(M/K) |
      IsConj (ρ'.restrictNormal K) 1 ∧ hζ.autToPow K ρ' = hζ.autToPow K ρ} :=
    ⟨⟨ρ, by rw [Subsingleton.elim (ρ.restrictNormal K) 1], rfl⟩⟩
  refine ((hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq hζ (1 : Gal(K/K))
    (hζ.autToPow K ρ)).infinite (div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))).mono fun 𝔭 h𝔭 h1 ↦ hτ (Units.ext ?_)
  simpa using h𝔭.2.symm.trans h1

end Compositum

variable (K L) in
/-- **Positive density for a commutator Frobenius and an `n`-th power residue.** Let `L / K` be a
finite Galois extension of number fields and let `m` be a positive integer with `Φ_m` irreducible
over `K`, for instance any `m` when `K = ℚ`. Let `σ` lie in the commutator subgroup of
`Gal(L/K)`, and let `n` be such that every `n`-th power in `Gal(L/K)` lies in the commutator
subgroup. Then for every unit `b` modulo `m` the primes of `𝓞 K` with Artin class `[σ]` in `L` and
absolute norm congruent to `b ^ n` modulo `m` have positive Dirichlet density.

`L` need not be disjoint from `K(μ_m)`: `σ` and every `n`-th power in `Gal(L/K)` act trivially
on the part of `L` abelian over `K`, which contains `L ∩ K(μ_m)`, so the two conditions are
compatible there. -/
theorem exists_pos_hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_pow
    (hirr : Irreducible (Polynomial.cyclotomic m K)) {σ : Gal(L/K)}
    (hσ : σ ∈ commutator Gal(L/K)) {n : ℕ} (hn : ∀ g : Gal(L/K), g ^ n ∈ commutator Gal(L/K))
    (b : (ZMod m)ˣ) :
    ∃ δ : ℝ, 0 < δ ∧ NumberField.Set.HasDirichletDensity
      (frobeniusPrimeSet K L (ConjClasses.mk σ) ∩
        {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = b ^ n}) δ := by
  let M := CyclotomicField m L
  have hζ := IsCyclotomicExtension.zeta_spec m L M
  have := IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension K L M {m}
  -- Realise `b` as a cyclotomic character of some `ρ₀`; the restriction of `ρ₀ ^ n` to `L` lies
  -- in the commutator subgroup, as `σ` does, so `(σ, b ^ n)` are the coordinates of some `ρ`.
  obtain ⟨ρ₀, rfl⟩ := hζ.autToPow_surjective hirr b
  have hσ' : σ * ((ρ₀ ^ n).restrictNormal L)⁻¹ ∈ commutator Gal(L/K) := by
    have hpow : (ρ₀ ^ n).restrictNormal L = ρ₀.restrictNormal L ^ n := by
      rw [← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K L M, map_pow,
        AlgEquiv.restrictNormalHom_apply_eq_restrictNormal]
    rw [hpow]
    exact mul_mem hσ (inv_mem (hn _))
  obtain ⟨ρ, hρL, hρ⟩ :=
    IsCyclotomicExtension.exists_restrictNormal_eq_and_autToPow_eq K L M m hζ (ρ₀ ^ n) hσ'
  refine ⟨_, ?_, hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq hζ σ
    (hζ.autToPow K ρ₀ ^ n)⟩
  have : Nonempty
      {ρ : Gal(M/K) | IsConj (ρ.restrictNormal L) σ ∧ hζ.autToPow K ρ = hζ.autToPow K ρ₀ ^ n} :=
    ⟨⟨ρ, hρL ▸ IsConj.refl _, hρ.trans (map_pow _ _ _)⟩⟩
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

variable (K L) in
/-- **Chebotarev density with a norm congruence.** Let `L / K` be a finite Galois extension of
number fields and `m` a positive integer coprime to the discriminant of `L`. For `σ ∈ Gal(L/K)`
and a unit `τ` modulo `m`, the primes of `𝓞 K` with Artin class `[σ]` in `L` and absolute norm
congruent to `τ` modulo `m` have Dirichlet density `#[σ] / (#Gal(L/K) · φ(m))`. -/
theorem hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime
    (hcop : (discr L).natAbs.Coprime m) (σ : Gal(L/K)) (τ : (ZMod m)ˣ) :
    NumberField.Set.HasDirichletDensity
      (frobeniusPrimeSet K L (ConjClasses.mk σ) ∩ {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = τ})
      ((Nat.card (ConjClasses.mk σ).carrier : ℝ) /
        ((Nat.card Gal(L/K) : ℝ) * (Nat.totient m : ℝ))) := by
  let M := CyclotomicField m L
  have hζ := IsCyclotomicExtension.zeta_spec m L M
  set e := galEquivProd K L M m hcop hζ
  -- Through `e`, the automorphisms counted by the general density are the pairs `(x, τ)` with `x`
  -- in the class of `σ`.
  have hX : {ρ : Gal(M/K) | IsConj (ρ.restrictNormal L) σ ∧ hζ.autToPow K ρ = τ} ≃
      (ConjClasses.mk σ).carrier :=
    { toFun ρ := ⟨ρ.val.restrictNormal L,
        ConjClasses.mem_carrier_iff_mk_eq.mpr (ConjClasses.mk_eq_mk_iff_isConj.mpr ρ.property.1)⟩
      invFun x := ⟨e.symm (x.val, τ), by
        rw [Set.mem_ofPred_eq, IsCyclotomicExtension.restrictNormal_galEquivProd_symm,
          IsCyclotomicExtension.autToPow_galEquivProd_symm]
        exact ⟨ConjClasses.mk_eq_mk_iff_isConj.mp
          (ConjClasses.mem_carrier_iff_mk_eq.mp x.property), rfl⟩⟩
      left_inv ρ := Subtype.ext <| e.symm_apply_eq.mpr <| by
        rw [IsCyclotomicExtension.galEquivProd_apply, ρ.property.2]
      right_inv x := Subtype.ext <| IsCyclotomicExtension.restrictNormal_galEquivProd_symm .. }
  have hcard : Nat.card Gal(M/K) = Nat.card Gal(L/K) * Nat.totient m := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card (α := (ZMod m)ˣ),
      ZMod.card_units_eq_totient]
  have h := hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq hζ σ τ
  rwa [Nat.card_congr hX, hcard, Nat.cast_mul] at h

variable (K L) in
/-- **Infinitely many primes with a prescribed Frobenius class and norm residue.** Under the
hypotheses of `hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime`,
infinitely many primes of `𝓞 K` have Artin class `[σ]` in `L` and absolute norm congruent to `τ`
modulo `m`. -/
theorem infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime
    (hcop : (discr L).natAbs.Coprime m) (σ : Gal(L/K)) (τ : (ZMod m)ˣ) :
    (frobeniusPrimeSet K L (ConjClasses.mk σ) ∩
      {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = τ}).Infinite := by
  have hG : (Nat.card Gal(L/K) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hφ : (Nat.totient m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  exact (hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime K L hcop
    σ τ).infinite
      (div_ne_zero ((ConjClasses.mk σ).card_carrier_cast_ne_zero hG) (mul_ne_zero hG hφ))

variable (L) in
/-- **Rational primes in a residue class with prescribed Frobenius.** Let `L / ℚ` be a finite
Galois extension, `m` a positive integer coprime to the discriminant of `L`, `σ ∈ Gal(L/ℚ)` and
`a` a unit modulo `m`. Infinitely many rational primes `r ≡ a (mod m)` have every arithmetic
Frobenius at every prime of `𝓞 L` above `r` conjugate to `σ`.

For `σ = 1` the conclusion says that every such Frobenius is trivial (`isConj_one_left`), so `r`
splits completely in `L`. Coprimality to the discriminant for a prime `m = p` is unramifiedness
of `p` in `L`, by `NumberField.coprime_natAbs_discr_iff_isUnramifiedIn`. -/
theorem infinite_setOf_prime_natCast_eq_forall_isArithFrobAt_isConj [IsGalois ℚ L]
    (hcop : (discr L).natAbs.Coprime m) (σ : Gal(L/ℚ)) (a : (ZMod m)ˣ) :
    {r : ℕ | r.Prime ∧ (r : ZMod m) = a ∧
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(r : ℤ)})] (g : Gal(L/ℚ)),
        IsArithFrobAt ℤ g Q → IsConj g σ}.Infinite := by
  refine ((infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime ℚ L hcop σ
    a).image Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn).mono ?_
  rintro _ ⟨𝔭, ⟨h𝔭, hnorm⟩, rfl⟩
  refine ⟨Rat.HeightOneSpectrum.prime_absNorm_asIdeal 𝔭, hnorm, fun Q _ _ g hg ↦ ?_⟩
  have := Rat.HeightOneSpectrum.liesOver_of_liesOver_span_absNorm 𝔭 Q
  -- `g` is a Frobenius at an unramified prime above `𝔭`, so `𝔭` lies in the fibre of `[g]`; the
  -- fibres of distinct classes are disjoint.
  have hg𝔭 : 𝔭 ∈ frobeniusPrimeSet ℚ L (ConjClasses.mk g) :=
    mem_frobeniusPrimeSet_mk_of_isArithFrobAt
      (fun Q' _ _ ↦ isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭 Q') Q
      ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff g Q).mpr hg)
  by_contra hne
  exact Set.disjoint_left.mp
    (disjoint_frobeniusPrimeSet (mt ConjClasses.mk_eq_mk_iff_isConj.mp hne)) hg𝔭 h𝔭

variable (L) in
/-- If every `n`-th power in `Gal(L/ℚ)` lies in the commutator subgroup, then every `n`-th
power of a unit modulo `m` occurs as the residue of infinitely many rational primes splitting
completely in `L`. No coprimality between `m` and the discriminant of `L` is required. -/
theorem infinite_setOf_prime_natCast_eq_pow_and_ncard_primesOver_eq_finrank [IsGalois ℚ L]
    {n : ℕ} (hn : ∀ g : Gal(L/ℚ), g ^ n ∈ commutator Gal(L/ℚ)) (b : (ZMod m)ˣ) :
    {ℓ : ℕ | ℓ.Prime ∧ (ℓ : ZMod m) = (b : ZMod m) ^ n ∧
      ((Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 L)).ncard = Module.finrank ℚ L}.Infinite := by
  obtain ⟨δ, hδ, hd⟩ :=
    exists_pos_hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_pow
      ℚ L (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)) (σ := 1) (one_mem _) hn b
  refine ((hd.infinite hδ.ne').image Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn).mono ?_
  rintro _ ⟨v, ⟨hv, hb⟩, rfl⟩
  refine ⟨Rat.HeightOneSpectrum.prime_absNorm_asIdeal v, hb, ?_⟩
  rw [← Rat.HeightOneSpectrum.primesOver_eq_primesOver_span_absNorm]
  exact mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank.mp hv

end NumberField.Chebotarev
