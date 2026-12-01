/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.Algebra.Group.Conj
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Crossing.CompositumFrobenius

/-!
# Frobenius fibres with a prescribed norm residue

Let `L / K` be a finite Galois extension of number fields, let `σ ∈ Gal(L/K)`, and let `m` be a
positive integer coprime to the discriminant of `L`. For every unit `τ` modulo `m`, the primes `𝔭`
of `𝓞 K` whose Artin class in `L` is that of `σ` and whose absolute norm is congruent to `τ`
modulo `m` have Dirichlet density `#[σ] / (#Gal(L/K) · φ(m))`; in particular there are infinitely
many of them. So the Frobenius class in `L` and the norm residue modulo `m` are independent.

The proof crosses with `M = L(μ_m)`. Since `m` is coprime to the discriminant of `L`, restriction
and the cyclotomic character identify `Gal(M/K)` with `Gal(L/K) × (ZMod m)ˣ`
(`IsCyclotomicExtension.galEquivProd`), and away from the primes dividing `m` the set above is the
Frobenius fibre of the class of `(σ, τ)` over `M`
(`NumberField.Chebotarev.mem_frobeniusPrimeSet_galEquivProd_symm_iff`). That class has the size of
the class of `σ`, because the second factor is commutative, so the Chebotarev density theorem over
`M` gives the density.

Over `ℚ` the norm of a prime is the rational prime below it, and the statement becomes one about
rational primes `r ≡ a (mod m)`: infinitely many of them have every arithmetic Frobenius, at every
prime of `𝓞 L` above `r`, conjugate to `σ`. With `m = p` a prime unramified in `L` and `σ = 1`,
this is how one chooses an auxiliary prime `r` for a mod `p` Galois representation `ρ` cutting
out `L` and unramified at `p`: `ρ(Frob_r) = 1`, while `r` lies in a prescribed class `a` modulo
`p`. Taking `a ≠ 1` makes the eigenvalue ratio `1` of `ρ(Frob_r)` differ from `r` and `r⁻¹`
modulo `p`, as in the choice of auxiliary level in Calegari–Geraghty, §3.

## Main results

* `NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq`:
  the primes with Artin class `[σ]` in `L` and norm `≡ τ (mod m)` have Dirichlet density
  `#[σ] / (#Gal(L/K) · φ(m))`.
* `NumberField.Chebotarev.infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq`: there are
  infinitely many such primes.
* `NumberField.Chebotarev.infinite_setOf_prime_natCast_eq_forall_isArithFrobAt_isConj`: over `ℚ`,
  infinitely many rational primes `r ≡ a (mod m)` have all their arithmetic Frobenius elements in
  `L` conjugate to `σ`.

## References

* R. Sharifi, *Algebraic Number Theory*, Proposition 7.2.1 and the proof of Theorem 7.2.2, for
  Frobenius elements in a cyclotomic compositum.
* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), 297–433, §3, for the choice of the auxiliary prime.
-/

public section

open scoped NumberField symmDiff

open IsCyclotomicExtension (galEquivProd)

namespace NumberField.Chebotarev

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] {m : ℕ} [NeZero m]

/-- Away from the primes dividing `m` and those ramified in `M = L(μ_m)`, a prime has Artin class
`[σ]` in `L` and norm `≡ τ (mod m)` exactly when it lies in the Frobenius fibre of `(σ, τ)` over
`M`. So the two sets differ in finitely many primes. -/
private theorem finite_symmDiff_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq {M : Type*}
    [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K M]
    [IsCyclotomicExtension {m} L M] (hcop : (discr L).natAbs.Coprime m) {ζ : M}
    (hζ : IsPrimitiveRoot ζ m) (σ : Gal(L/K)) (τ : (ZMod m)ˣ) :
    ((frobeniusPrimeSet K L (ConjClasses.mk σ) ∩ {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = τ}) ∆
      frobeniusPrimeSet K M
        (ConjClasses.mk ((galEquivProd K L M m hcop hζ).symm (σ, τ)))).Finite := by
  have hm : Ideal.span {(m : 𝓞 K)} ≠ ⊥ := by simpa using NeZero.ne (m : 𝓞 K)
  refine ((Ideal.finite_factors hm).union (ramifiedPrimes K M).finite_toSet).subset
    fun 𝔭 h𝔭 ↦ ?_
  rw [Set.mem_union, Set.mem_ofPred_eq, Ideal.dvd_span_singleton, Finset.mem_coe]
  by_contra! h
  have hur := not_not.mp ((mem_ramifiedPrimes_iff 𝔭).not.mp h.2)
  rw [Set.mem_symmDiff, mem_frobeniusPrimeSet_galEquivProd_symm_iff hcop h.1 hur hζ,
    Set.mem_inter_iff, Set.mem_ofPred_eq, eq_comm (a := (τ : ZMod m))] at h𝔭
  tauto

variable (K L) in
/-- **Chebotarev density with a norm congruence.** Let `L / K` be a finite Galois extension of
number fields and `m` a positive integer coprime to the discriminant of `L`. For `σ ∈ Gal(L/K)`
and a unit `τ` modulo `m`, the primes of `𝓞 K` with Artin class `[σ]` in `L` and absolute norm
congruent to `τ` modulo `m` have Dirichlet density `#[σ] / (#Gal(L/K) · φ(m))`. -/
theorem hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq
    (hcop : (discr L).natAbs.Coprime m) (σ : Gal(L/K)) (τ : (ZMod m)ˣ) :
    NumberField.Set.HasDirichletDensity
      (frobeniusPrimeSet K L (ConjClasses.mk σ) ∩ {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = τ})
      ((Nat.card (ConjClasses.mk σ).carrier : ℝ) /
        ((Nat.card Gal(L/K) : ℝ) * (Nat.totient m : ℝ))) := by
  let M := CyclotomicField m L
  have hζ := IsCyclotomicExtension.zeta_spec m L M
  have : IsGalois K M :=
    IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension K L M {m}
  set e := galEquivProd K L M m hcop hζ
  refine (hasDirichletDensity_iff_of_finite_symmDiff_frobeniusPrimeSet
    (finite_symmDiff_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq hcop hζ σ τ)).mpr ?_
  -- In `Gal(L/K) × (ZMod m)ˣ` the class of `(σ, τ)` has the size of the class of `σ`, since `τ`
  -- is central; `e.symm` carries it onto the class of `e.symm (σ, τ)`.
  have hprod : Nat.card (ConjClasses.mk (σ, τ)).carrier = Nat.card (ConjClasses.mk σ).carrier := by
    rw [ConjClasses.card_carrier_mk_prod, Nat.card_coe_set_eq (ConjClasses.mk τ).carrier,
      ConjClasses.ncard_carrier_mk_of_mem_center
        (Submonoid.mem_center_iff.mpr fun _ ↦ mul_comm _ _), mul_one]
  have hclass : Nat.card (ConjClasses.mk (e.symm (σ, τ))).carrier =
      Nat.card (ConjClasses.mk σ).carrier := by
    rw [← hprod, Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← MulEquiv.conjClassesEquiv_mk,
      MulEquiv.ncard_carrier_conjClassesEquiv]
  have hcard : Nat.card Gal(M/K) = Nat.card Gal(L/K) * Nat.totient m := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card (α := (ZMod m)ˣ),
      ZMod.card_units_eq_totient]
  rw [hclass, hcard, Nat.cast_mul]

variable (K L) in
/-- **Infinitely many primes with a prescribed Frobenius class and norm residue.** Under the
hypotheses of `hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq`, infinitely
many primes of `𝓞 K` have Artin class `[σ]` in `L` and absolute norm congruent to `τ` modulo
`m`. -/
theorem infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq
    (hcop : (discr L).natAbs.Coprime m) (σ : Gal(L/K)) (τ : (ZMod m)ˣ) :
    (frobeniusPrimeSet K L (ConjClasses.mk σ) ∩
      {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = τ}).Infinite := by
  have hG : (Nat.card Gal(L/K) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hφ : (Nat.totient m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  exact (hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq K L hcop σ τ).infinite
    (div_ne_zero ((ConjClasses.mk σ).card_carrier_cast_ne_zero hG) (mul_ne_zero hG hφ))

variable (L) in
/-- **Rational primes in a residue class with prescribed Frobenius.** Let `L / ℚ` be a finite
Galois extension, `m` a positive integer coprime to the discriminant of `L`, `σ ∈ Gal(L/ℚ)` and
`a` a unit modulo `m`. Infinitely many rational primes `r ≡ a (mod m)` have every arithmetic
Frobenius at every prime of `𝓞 L` above `r` conjugate to `σ`.

For `σ = 1` the conclusion says that every such Frobenius is trivial (`isConj_one_right`), so `r`
splits completely in `L`. Coprimality to the discriminant for a prime `m = p` is unramifiedness
of `p` in `L`, by `NumberField.coprime_natAbs_discr_iff_isUnramifiedIn`. -/
theorem infinite_setOf_prime_natCast_eq_forall_isArithFrobAt_isConj [IsGalois ℚ L]
    (hcop : (discr L).natAbs.Coprime m) (σ : Gal(L/ℚ)) (a : (ZMod m)ˣ) :
    {r : ℕ | r.Prime ∧ (r : ZMod m) = a ∧
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(r : ℤ)})] (g : Gal(L/ℚ)),
        IsArithFrobAt ℤ g Q → IsConj g σ}.Infinite := by
  refine ((infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq ℚ L hcop σ a).image
    Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn).mono ?_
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

end NumberField.Chebotarev
