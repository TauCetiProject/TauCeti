/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.ProjectiveImage
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
import Mathlib.NumberTheory.LegendreSymbol.Basic
import TauCeti.FieldTheory.Galois.OpenSubgroup
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Density.NormCongruence
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.NumberTheory.Primorial
import TauCeti.RingTheory.Ideal.GoingUp

/-!
# Khare and Wintenberger's auxiliary primes

Let `ρ : G_ℚ →* GL_n(k)` be a representation, `c ∈ G_ℚ` and `p` a natural number. A finite place
`v` of `ℚ`, with norm the rational prime `q`, is an *auxiliary prime* for `ρ`, `p` and `c`
(`MonoidHom.auxiliaryPrimes`) if

* `ρ` is unramified at `q`;
* every arithmetic Frobenius at every prime above `q` has image in `PGL_n(k)` conjugate, inside the
  projective image of `ρ`, to the image of `c`;
* `q ≡ 1` modulo `8` and modulo every prime `ℓ ≤ p - 1`, and `q ≡ -1` modulo `p`.

For a prime `p ≡ 1 (mod 4)`, a continuous odd representation `ρ : G_ℚ → GL₂(𝔽_p)` with
non-solvable image and a complex conjugation `c`, these are the primes of Khare and Wintenberger's
Lemma 8.2. At such a prime `ρ(Frob_q)` is projectively an involution, because `ρ(c)` has order two
and determinant `-1 ≠ 1` and so is not scalar, and `p ∣ q + 1`; the congruences also make `q` split
in every quadratic field unramified outside the primes `ℓ ≤ p` and infinity. Khare and
Wintenberger use these primes to introduce a good-dihedral prime (`MonoidHom.IsGoodDihedralAt`)
into their argument.

The main result is that the auxiliary primes have positive Dirichlet density as soon as `p` is a
prime with `p ≡ 1 (mod 4)`, `ρ` has open kernel, and the projective image `P` of `ρ` satisfies two
conditions on its commutator subgroup `[P, P]`: the image of `c` lies in `[P, P]`, and so does the
square of every element of `P`. The proof follows Khare and Wintenberger. Let `L` be the field cut
out by the projective representation, so that `Gal(L/ℚ) ≅ P`, and `C` the cyclotomic field of
`m`-th roots of unity, for `m` the least common multiple of `8`, `p` and the primes `ℓ < p`. The
congruences say that `q` is congruent modulo `m` to a fixed unit `a = b ²`, a square because `-1`
is a square modulo `p`. Both `c` and every square act trivially on the maximal abelian
subextension of `L`, which contains `L ∩ C`, so the two conditions are compatible, and the
Chebotarev density theorem for the compositum `LC` gives positive density, by
`exists_pos_hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_pow` in the
namespace `NumberField.Chebotarev`.

When `ρ` is valued in `GL₂(𝔽_p)` with non-solvable image, Dickson's classification of the finite
subgroups of `PGL₂` over an algebraic closure of `𝔽_p` shows that `P` is `A₅` or contains
`PSL₂(𝔽_p)`. Then `[P, P]` is `P` or `PSL₂(𝔽_p)`, of index at most two in `P`, and when `ρ` is odd
the image of a complex conjugation `c` lies in `PSL₂(𝔽_p)` because `det ρ(c) = -1` is a square
modulo `p`. These are the two conditions above.

## Main definitions

* `MonoidHom.auxiliaryPrimes ρ p c`: the auxiliary primes for `ρ`, `p` and `c`.

## Main results

* `MonoidHom.exists_isArithFrobAtIntegralPrime_of_mem_auxiliaryPrimes`: an auxiliary prime has a
  Frobenius whose image in `PGL_n(k)` is that of a conjugate of `c`.
* `MonoidHom.mem_auxiliaryPrimes_iff_of_isArithFrobAtIntegralPrime`: at an unramified place, the
  Frobenius condition can be tested on a single Frobenius.
* `MonoidHom.auxiliaryPrimes_conj`, `MonoidHom.auxiliaryPrimes_eq_of_ker_eq`: the auxiliary primes
  depend only on the conjugacy class of `c` and on the kernels of `ρ` and of its projectivisation.
* `MonoidHom.auxiliaryPrimes_conj_comp`: conjugating `ρ` by a matrix does not change the auxiliary
  primes.
* `MonoidHom.dvd_absNorm_add_one_of_mem_auxiliaryPrimes`,
  `MonoidHom.absNorm_not_dvd_of_mem_auxiliaryPrimes`: the norm `q` of an auxiliary prime satisfies
  `p ∣ q + 1` and `q ∤ p`.
* `MonoidHom.exists_pos_hasDirichletDensity_auxiliaryPrimes_of_mem_commutator`: the auxiliary
  primes have positive Dirichlet density under the commutator conditions on the projective image.
  This is the Chebotarev step of Khare and Wintenberger's Lemma 8.2; deriving the commutator
  conditions from oddness and non-solvable image, through Dickson's classification, is not done
  here.

## References

* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. 178
  (2009), 485–504, Lemma 8.2, the remark after it, and its proof.
* L. V. Dieulefait and A. M. Pacetti, *A simplified proof of Serre's conjecture*,
  arXiv:2108.07577v2, Lemma 1.15.
-/

public section

open NumberField IsDedekindDomain Matrix
open scoped MatrixGroups symmDiff

open TauCeti.GaloisRep (inertiaGroup IsArithFrobAtIntegralPrime)

namespace MonoidHom

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [CommRing k]
  (ρ : Field.absoluteGaloisGroup ℚ →* GL n k)

/-- The **auxiliary primes** of Khare and Wintenberger for `ρ : G_ℚ →* GL_n(k)`, a natural number
`p` and `c ∈ G_ℚ`: the finite places `v` of `ℚ`, of norm `q`, such that `ρ` is unramified at `v`,
every arithmetic Frobenius `σ` at every maximal ideal above `v` of the integral closure of `𝓞 ℚ`
in `ℚ^alg` has the image of a conjugate `τ c τ⁻¹` in `PGL_n(k)`, `q ≡ 1` modulo every prime
`ℓ ≤ p - 1` and modulo `8`, and `q ≡ -1` modulo `p`. -/
def auxiliaryPrimes (p : ℕ) (c : Field.absoluteGaloisGroup ℚ) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | (∀ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal →
      Q.under (𝓞 ℚ) = v.asIdeal → inertiaGroup ℚ Q ≤ ρ.ker) ∧
    (∀ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal →
      Q.under (𝓞 ℚ) = v.asIdeal → ∀ σ, IsArithFrobAtIntegralPrime σ Q →
        ∃ τ, ProjGenLinGroup.mk (ρ σ) = ProjGenLinGroup.mk (ρ (τ * c * τ⁻¹))) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ p - 1 → Ideal.absNorm v.asIdeal % ℓ = 1) ∧
    Ideal.absNorm v.asIdeal % 8 = 1 ∧ Ideal.absNorm v.asIdeal % p = p - 1}

variable {ρ} {p : ℕ} {c : Field.absoluteGaloisGroup ℚ} {v : HeightOneSpectrum (𝓞 ℚ)}

/-- Unfolding lemma for `MonoidHom.auxiliaryPrimes`. -/
theorem mem_auxiliaryPrimes_iff : v ∈ ρ.auxiliaryPrimes p c ↔
    (∀ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal →
      Q.under (𝓞 ℚ) = v.asIdeal → inertiaGroup ℚ Q ≤ ρ.ker) ∧
    (∀ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal →
      Q.under (𝓞 ℚ) = v.asIdeal → ∀ σ, IsArithFrobAtIntegralPrime σ Q →
        ∃ τ, ProjGenLinGroup.mk (ρ σ) = ProjGenLinGroup.mk (ρ (τ * c * τ⁻¹))) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ p - 1 → Ideal.absNorm v.asIdeal % ℓ = 1) ∧
    Ideal.absNorm v.asIdeal % 8 = 1 ∧ Ideal.absNorm v.asIdeal % p = p - 1 :=
  Iff.rfl

/-- `ρ` is unramified at an auxiliary prime: the inertia group at every ideal above it of the
integral closure of `𝓞 ℚ` in `ℚ^alg` lies in the kernel. -/
theorem inertiaGroup_le_ker_of_mem_auxiliaryPrimes (hv : v ∈ ρ.auxiliaryPrimes p c)
    {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))} (hQv : Q.under (𝓞 ℚ) = v.asIdeal) :
    inertiaGroup ℚ Q ≤ ρ.ker := by
  obtain ⟨M, hM, hQM, hMv⟩ := Ideal.exists_isMaximal_le_and_under_eq (hP := v.isMaximal) hQv
  exact (AddSubgroup.inertia_mono _ (Submodule.toAddSubgroup_mono hQM)).trans (hv.1 M hM hMv)

/-- The norm `q` of an auxiliary prime satisfies `q ≡ 1 (mod ℓ)` for every prime `ℓ ≤ p - 1`. -/
theorem absNorm_mod_eq_one_of_mem_auxiliaryPrimes (hv : v ∈ ρ.auxiliaryPrimes p c) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓp : ℓ ≤ p - 1) : Ideal.absNorm v.asIdeal % ℓ = 1 :=
  hv.2.2.1 ℓ hℓ hℓp

/-- The norm `q` of an auxiliary prime satisfies `q ≡ 1 (mod 8)`. -/
theorem absNorm_mod_eight_eq_one_of_mem_auxiliaryPrimes (hv : v ∈ ρ.auxiliaryPrimes p c) :
    Ideal.absNorm v.asIdeal % 8 = 1 :=
  hv.2.2.2.1

/-- The norm `q` of an auxiliary prime satisfies `q ≡ -1 (mod p)`, as `q % p = p - 1`. -/
theorem absNorm_mod_eq_sub_one_of_mem_auxiliaryPrimes (hv : v ∈ ρ.auxiliaryPrimes p c) :
    Ideal.absNorm v.asIdeal % p = p - 1 :=
  hv.2.2.2.2

/-- **One Frobenius suffices.** Let `σ` be an arithmetic Frobenius at an ideal `Q` above `v` of the
integral closure of `𝓞 ℚ` in `ℚ^alg`. Then `v` is an auxiliary prime exactly when `ρ` is
unramified at `v`, the image of `σ` in `PGL_n(k)` is that of a conjugate of `c`, and the norm of
`v` satisfies the congruences. -/
theorem mem_auxiliaryPrimes_iff_of_isArithFrobAtIntegralPrime
    {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))}
    (hQv : Q.under (𝓞 ℚ) = v.asIdeal) {σ : Field.absoluteGaloisGroup ℚ}
    (hσ : IsArithFrobAtIntegralPrime σ Q) : v ∈ ρ.auxiliaryPrimes p c ↔
    (∀ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal →
      Q.under (𝓞 ℚ) = v.asIdeal → inertiaGroup ℚ Q ≤ ρ.ker) ∧
    (∃ τ, ProjGenLinGroup.mk (ρ σ) = ProjGenLinGroup.mk (ρ (τ * c * τ⁻¹))) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ p - 1 → Ideal.absNorm v.asIdeal % ℓ = 1) ∧
    Ideal.absNorm v.asIdeal % 8 = 1 ∧ Ideal.absNorm v.asIdeal % p = p - 1 := by
  -- `σ` is also a Frobenius at a maximal ideal `M ⊇ Q`, which still lies over `v`.
  obtain ⟨M, hM, hQM, hMv⟩ := Ideal.exists_isMaximal_le_and_under_eq (hP := v.isMaximal) hQv
  have hσM : IsArithFrobAtIntegralPrime σ M := hσ.of_le hQM (hMv.trans hQv.symm)
  refine ⟨fun ⟨hur, hfr, hcong⟩ ↦ ⟨hur, hfr M hM hMv σ hσM, hcong⟩,
    fun ⟨hur, ⟨τ, hτ⟩, hcong⟩ ↦ ⟨hur, fun Q' hQ' hQ'v σ' hσ' ↦ ?_, hcong⟩⟩
  -- The images of `σ'` and of a conjugate `γ σ γ⁻¹` agree; take the conjugate `(γ τ) c (γ τ)⁻¹`.
  have := hM.isPrime
  have := hQ'.isPrime
  obtain ⟨γ, hγ⟩ := TauCeti.GaloisRep.exists_apply_eq_conj_of_inertiaGroup_le_ker hMv hQ'v
    (hur Q' hQ' hQ'v) hσM hσ'
  refine ⟨γ * τ, ?_⟩
  rw [hγ, show γ * τ * c * (γ * τ)⁻¹ = γ * (τ * c * τ⁻¹) * γ⁻¹ by group]
  simp only [map_mul, map_inv] at hτ ⊢
  rw [hτ]

/-- At an auxiliary prime, every arithmetic Frobenius `σ` at an ideal above it of the integral
closure of `𝓞 ℚ` in `ℚ^alg` has the image in `PGL_n(k)` of a conjugate of `c`. -/
theorem exists_conj_of_mem_auxiliaryPrimes (hv : v ∈ ρ.auxiliaryPrimes p c)
    {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))} (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    {σ : Field.absoluteGaloisGroup ℚ} (hσ : IsArithFrobAtIntegralPrime σ Q) :
    ∃ τ, ProjGenLinGroup.mk (ρ σ) = ProjGenLinGroup.mk (ρ (τ * c * τ⁻¹)) :=
  ((mem_auxiliaryPrimes_iff_of_isArithFrobAtIntegralPrime hQv hσ).1 hv).2.1

/-- **A Frobenius witness.** An auxiliary prime has a maximal ideal `Q` above it of the integral
closure of `𝓞 ℚ` in `ℚ^alg` and an arithmetic Frobenius `σ` at `Q` whose image in `PGL_n(k)` is
that of a conjugate of `c`. -/
theorem exists_isArithFrobAtIntegralPrime_of_mem_auxiliaryPrimes
    (hv : v ∈ ρ.auxiliaryPrimes p c) :
    ∃ (Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))) (σ : Field.absoluteGaloisGroup ℚ),
      Q.IsMaximal ∧ Q.under (𝓞 ℚ) = v.asIdeal ∧ IsArithFrobAtIntegralPrime σ Q ∧
        ∃ τ, ProjGenLinGroup.mk (ρ σ) = ProjGenLinGroup.mk (ρ (τ * c * τ⁻¹)) := by
  obtain ⟨σ, hσv⟩ := TauCeti.GaloisRep.exists_mem_frobeniusSet_singleton v
  obtain ⟨_, rfl, Q, hQ, hQv, hσ⟩ := TauCeti.GaloisRep.mem_frobeniusSet.1 hσv
  exact ⟨Q, σ, hQ, hQv, hσ, exists_conj_of_mem_auxiliaryPrimes hv hQv hσ⟩

/-- **The norm `q` of an auxiliary prime satisfies `p ∣ q + 1`.** -/
theorem dvd_absNorm_add_one_of_mem_auxiliaryPrimes (hv : v ∈ ρ.auxiliaryPrimes p c) :
    p ∣ Ideal.absNorm v.asIdeal + 1 := by
  have hmod := absNorm_mod_eq_sub_one_of_mem_auxiliaryPrimes hv
  -- For `p = 0` the congruence would force the prime `q` to be `0`.
  have hp : 0 < p := Nat.pos_of_ne_zero fun h ↦ by
    have := (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v).pos
    simp only [h, Nat.mod_zero] at hmod
    omega
  refine ⟨Ideal.absNorm v.asIdeal / p + 1, ?_⟩
  have h := Nat.div_add_mod (Ideal.absNorm v.asIdeal) p
  rw [hmod] at h
  rw [mul_add, mul_one]
  omega

/-- The norm `q` of an auxiliary prime does not divide `p`: the congruence `q ≡ -1 (mod p)` rules
out `q = p`, and `q = p - 1` does not divide `p`. -/
theorem absNorm_not_dvd_of_mem_auxiliaryPrimes (hv : v ∈ ρ.auxiliaryPrimes p c) :
    ¬Ideal.absNorm v.asIdeal ∣ p := by
  intro h
  have hq := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
  have hmod := absNorm_mod_eq_sub_one_of_mem_auxiliaryPrimes hv
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact hq.ne_zero (by simpa using hmod)
  rcases (Nat.le_of_dvd hp h).lt_or_eq with hlt | heq
  · -- `q = p - 1` divides `p - q = 1`
    rw [Nat.mod_eq_of_lt hlt] at hmod
    have h1 := Nat.dvd_sub h (dvd_refl _)
    rw [show p - Ideal.absNorm v.asIdeal = 1 by omega] at h1
    exact hq.ne_one (Nat.dvd_one.1 h1)
  · rw [heq, Nat.mod_self] at hmod
    have := hq.two_le
    omega

/-- The norm `q` of an auxiliary prime satisfies `q = -1` in `ZMod p`. -/
theorem natCast_absNorm_eq_neg_one_of_mem_auxiliaryPrimes (hv : v ∈ ρ.auxiliaryPrimes p c) :
    (Ideal.absNorm v.asIdeal : ZMod p) = -1 := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  exact dvd_absNorm_add_one_of_mem_auxiliaryPrimes hv

/-- **The auxiliary primes depend only on the conjugacy class of `c`.** -/
@[simp]
theorem auxiliaryPrimes_conj (γ : Field.absoluteGaloisGroup ℚ) :
    ρ.auxiliaryPrimes p (γ * c * γ⁻¹) = ρ.auxiliaryPrimes p c := by
  -- reindex the conjugating element `τ` by `τ γ`
  have key (x : ProjGenLinGroup n k) :
      (∃ τ, x = ProjGenLinGroup.mk (ρ (τ * (γ * c * γ⁻¹) * τ⁻¹))) ↔
        ∃ τ, x = ProjGenLinGroup.mk (ρ (τ * c * τ⁻¹)) :=
    ⟨fun ⟨τ, h⟩ ↦ ⟨τ * γ, by rw [h, show τ * (γ * c * γ⁻¹) * τ⁻¹ = τ * γ * c * (τ * γ)⁻¹ by group]⟩,
      fun ⟨τ, h⟩ ↦ ⟨τ * γ⁻¹, by
        rw [h, show τ * γ⁻¹ * (γ * c * γ⁻¹) * (τ * γ⁻¹)⁻¹ = τ * c * τ⁻¹ by group]⟩⟩
  ext v
  simp only [mem_auxiliaryPrimes_iff, key]

/-- **The auxiliary primes depend only on kernels.** If two representations of `G_ℚ`, possibly of
different dimensions and over different coefficients, have the same kernel and their
projectivisations have the same kernel, they have the same auxiliary primes. -/
theorem auxiliaryPrimes_eq_of_ker_eq {n' : Type*} [Fintype n'] [DecidableEq n'] {k' : Type*}
    [CommRing k'] {ρ' : Field.absoluteGaloisGroup ℚ →* GL n' k'} (hker : ρ.ker = ρ'.ker)
    (hproj : (ProjGenLinGroup.mk.comp ρ).ker = (ProjGenLinGroup.mk.comp ρ').ker) :
    ρ.auxiliaryPrimes p c = ρ'.auxiliaryPrimes p c := by
  have key (σ τ : Field.absoluteGaloisGroup ℚ) : ProjGenLinGroup.mk (ρ σ) =
      ProjGenLinGroup.mk (ρ τ) ↔ ProjGenLinGroup.mk (ρ' σ) = ProjGenLinGroup.mk (ρ' τ) := by
    rw [← comp_apply ProjGenLinGroup.mk ρ σ, ← comp_apply ProjGenLinGroup.mk ρ τ, eq_iff, hproj,
      ← eq_iff, comp_apply, comp_apply]
  ext v
  simp only [mem_auxiliaryPrimes_iff, hker, key]

/-- **The auxiliary primes depend only on the isomorphism class of `ρ`**: conjugating `ρ` by a
matrix `B` does not change them. -/
@[simp]
theorem auxiliaryPrimes_conj_comp (B : GL n k) :
    ((MulAut.conj B : GL n k →* GL n k).comp ρ).auxiliaryPrimes p c = ρ.auxiliaryPrimes p c := by
  apply auxiliaryPrimes_eq_of_ker_eq <;> ext σ <;> simp [mem_ker]

/-- The congruences defining the auxiliary primes, as a single congruence: for a prime `p`
and `m₀ = lcm(8, primorial (p - 1))`, a positive integer `q` satisfies `q ≡ 1` modulo `8` and every
prime `ℓ ≤ p - 1` and `q ≡ -1` modulo `p` exactly when `q ≡ 1 (mod m₀)` and `q ≡ -1 (mod p)`. -/
private theorem congruences_iff [hp : Fact p.Prime] {q : ℕ} (hq : 1 ≤ q) :
    ((∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ p - 1 → q % ℓ = 1) ∧ q % 8 = 1 ∧ q % p = p - 1) ↔
      (q : ZMod (Nat.lcm 8 (primorial (p - 1)))) = 1 ∧ (q : ZMod p) = -1 := by
  -- `q % d = 1` is `d ∣ q - 1` for `d > 1`.
  have hmod (d : ℕ) (hd : 1 < d) : q % d = 1 ↔ d ∣ q - 1 := by
    rw [← Nat.modEq_iff_dvd' hq, Nat.ModEq, Nat.mod_eq_of_lt hd, eq_comm]
  have hcast (d : ℕ) : (q : ZMod d) = 1 ↔ d ∣ q - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq, Nat.cast_one, sub_eq_zero]
  have hneg : (q : ZMod p) = -1 ↔ q % p = p - 1 := by
    have : Fact (1 < p) := ⟨hp.out.one_lt⟩
    rw [← ZMod.val_injective p |>.eq_iff, ZMod.val_natCast, ZMod.val_neg_of_ne_zero, ZMod.val_one]
  have hℓ : (∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ p - 1 → q % ℓ = 1) ↔
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ p - 1 → ℓ ∣ q - 1 :=
    forall_congr' fun ℓ ↦ imp_congr_right fun hℓ ↦ imp_congr_right fun _ ↦ hmod ℓ hℓ.one_lt
  rw [hℓ, hmod 8 (by norm_num), hcast, Nat.lcm_dvd_iff, Nat.primorial_dvd_iff, hneg]
  tauto

/-- For an odd prime `p ≡ 1 (mod 4)`, the congruence conditions defining the auxiliary primes are
`q ≡ b ² (mod lcm(8, primorial (p - 1)) * p)` for a suitable unit `b`. -/
private theorem exists_units_forall_congruences_iff [hp : Fact p.Prime]
    (hp4 : p % 4 = 1) : ∃ b : (ZMod (Nat.lcm 8 (primorial (p - 1)) * p))ˣ, ∀ q : ℕ, 1 ≤ q →
      (((∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ p - 1 → q % ℓ = 1) ∧ q % 8 = 1 ∧ q % p = p - 1) ↔
        (q : ZMod (Nat.lcm 8 (primorial (p - 1)) * p)) = ((b ^ 2 : (ZMod _)ˣ) : ZMod _)) := by
  -- `lcm(8, primorial (p - 1))` is coprime to `p`: its prime factors are `2` and primes `< p`.
  have hp5 : 5 ≤ p := by
    have := hp.out.two_le
    omega
  have hcop : (Nat.lcm 8 (primorial (p - 1))).Coprime p := by
    refine Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_left ?_ ?_)
    · exact Nat.Coprime.pow_left 3 ((Nat.coprime_primes Nat.prime_two hp.out).2 (by omega))
    · refine (Nat.coprime_primorial_iff.2 fun ℓ hℓ hℓp hdvd ↦ ?_).symm
      have := (Nat.prime_dvd_prime_iff_eq hℓ hp.out).1 hdvd
      omega
  -- `b ≡ 1` modulo `lcm(8, primorial (p - 1))` and `b ≡ i (mod p)` with `i ² = -1`.
  obtain ⟨i, hi⟩ := ZMod.exists_sq_eq_neg_one_iff.2 (by omega : p % 4 ≠ 3)
  have hiu : IsUnit i := by
    refine isUnit_iff_ne_zero.2 fun h ↦ ?_
    rw [h, mul_zero, neg_eq_zero] at hi
    exact one_ne_zero hi
  set e := ZMod.chineseRemainder hcop
  have hb : IsUnit (e.symm (1, i)) := (Prod.isUnit_iff.2 ⟨isUnit_one, hiu⟩).map e.symm
  -- the CRT components of `b ²` are `(1, i ²) = (1, -1)`
  have hb2 : e ((hb.unit ^ 2 : (ZMod _)ˣ) : ZMod _) = (1, -1) := by
    simp [hi, sq]
  refine ⟨hb.unit, fun q hq ↦ ?_⟩
  rw [congruences_iff hq, ← e.injective.eq_iff, hb2]
  simp [Prod.ext_iff]

section ProjectiveField

/-! ### The field cut out by the projective representation

Let `L` be a normal subextension of `ℚ^alg / ℚ` whose fixing subgroup is the kernel of
`G_ℚ → PGL_n(k)`, so that `Gal(L/ℚ)` is the projective image of `ρ`. -/

variable (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [Normal ℚ L]

/-- Restriction to `L`, as a homomorphism out of `G_ℚ`. The type `Field.absoluteGaloisGroup ℚ` is
`Gal(ℚ^alg/ℚ)` only up to unfolding a definition, which `rw` and `simp` do not do. This definition
and the two lemmas after it translate between the two types, so that the `map_*` lemmas apply
directly to `galRestrictHom L`. -/
private noncomputable def galRestrictHom : Field.absoluteGaloisGroup ℚ →* (L ≃ₐ[ℚ] L) :=
  AlgEquiv.restrictNormalHom L

/-- `galRestrictHom L` is Mathlib's restriction homomorphism, by definition. -/
private theorem galRestrictHom_apply (σ : Field.absoluteGaloisGroup ℚ) :
    galRestrictHom L σ = AlgEquiv.restrictNormalHom L σ :=
  rfl

/-- Every automorphism of `L` extends to an element of `G_ℚ`. -/
private theorem galRestrictHom_surjective : Function.Surjective (galRestrictHom L) :=
  AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ)

/-- Restriction to `L` detects equality in `PGL_n(k)`. -/
private theorem galRestrictHom_eq_iff
    (hL : (galRestrictHom L).ker = (ProjGenLinGroup.mk.comp ρ).ker)
    (σ τ : Field.absoluteGaloisGroup ℚ) :
    galRestrictHom L σ = galRestrictHom L τ ↔
      ProjGenLinGroup.mk (ρ σ) = ProjGenLinGroup.mk (ρ τ) := by
  rw [← comp_apply ProjGenLinGroup.mk ρ σ, ← comp_apply ProjGenLinGroup.mk ρ τ, eq_iff, eq_iff, hL]

/-- The restriction to `L` of `σ` is conjugate to that of `c` exactly when the images of `σ` and of
a conjugate of `c` in `PGL_n(k)` agree. -/
private theorem isConj_galRestrictHom_iff
    (hL : (galRestrictHom L).ker = (ProjGenLinGroup.mk.comp ρ).ker)
    (σ : Field.absoluteGaloisGroup ℚ) :
    IsConj (galRestrictHom L σ) (galRestrictHom L c) ↔
      ∃ τ, ProjGenLinGroup.mk (ρ σ) = ProjGenLinGroup.mk (ρ (τ * c * τ⁻¹)) := by
  refine ⟨fun h ↦ ?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := isConj_iff.1 h.symm
    obtain ⟨τ, rfl⟩ := galRestrictHom_surjective L γ
    exact ⟨τ, (galRestrictHom_eq_iff L hL _ _).1 (by rw [map_mul, map_mul, map_inv, hγ])⟩
  · rw [(galRestrictHom_eq_iff L hL σ _).2 hτ, map_mul, map_mul, map_inv]
    exact (isConj_iff.2 ⟨_, rfl⟩).symm

/-- An element whose image in `PGL_n(k)` lies in the commutator subgroup of the projective image
restricts into the commutator subgroup of `Gal(L/ℚ)`. -/
private theorem galRestrictHom_mem_commutator
    (hL : (galRestrictHom L).ker = (ProjGenLinGroup.mk.comp ρ).ker)
    {σ : Field.absoluteGaloisGroup ℚ}
    (hσ : ProjGenLinGroup.mk (ρ σ) ∈ ⁅ρ.projectiveImage, ρ.projectiveImage⁆) :
    galRestrictHom L σ ∈ commutator (L ≃ₐ[ℚ] L) := by
  rw [projectiveImage_def, ← map_commutator_eq] at hσ
  obtain ⟨x, hx, hxσ⟩ := hσ
  rw [← (galRestrictHom_eq_iff L hL x σ).2 hxσ,
    ← map_commutator_of_surjective (galRestrictHom_surjective L)]
  exact Subgroup.mem_map_of_mem _ hx

/-- **The auxiliary primes up to finitely many places.** If the congruences defining the auxiliary
primes are `q ≡ b ² (mod m)`, then away from finitely many places the auxiliary primes are the
places whose Frobenius class in `L` is that of `c|_L` and whose norm is `b ²` modulo `m`. -/
private theorem finite_symmDiff_auxiliaryPrimes [NumberField L] [IsGalois ℚ L]
    (hρ : IsOpen (ρ.ker : Set (Field.absoluteGaloisGroup ℚ)))
    (hL : (galRestrictHom L).ker = (ProjGenLinGroup.mk.comp ρ).ker) {m : ℕ}
    {b : (ZMod m)ˣ} (hb : ∀ q : ℕ, 1 ≤ q →
      (((∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ p - 1 → q % ℓ = 1) ∧ q % 8 = 1 ∧ q % p = p - 1) ↔
        (q : ZMod m) = ((b ^ 2 : (ZMod m)ˣ) : ZMod m))) :
    (ρ.auxiliaryPrimes p c ∆ (Chebotarev.frobeniusPrimeSet ℚ L
      (ConjClasses.mk (galRestrictHom L c)) ∩
        {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = ((b ^ 2 : (ZMod m)ˣ) : ZMod m)})).Finite := by
  -- Away from the places where `ρ` or `L` ramifies, the two sets agree.
  have hfin :=
    Filter.eventually_cofinite.1 (TauCeti.GaloisRep.eventually_inertiaGroup_le_of_isOpen hρ)
  refine (hfin.union (Chebotarev.ramifiedPrimes ℚ L).finite_toSet).subset fun v hv ↦ ?_
  by_contra hS
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe] at hS
  obtain ⟨hur, hram⟩ := hS
  have hq : 1 ≤ Ideal.absNorm v.asIdeal := (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v).one_le
  have hmem : v ∈ ρ.auxiliaryPrimes p c ↔
      v ∈ Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk (galRestrictHom L c)) ∧
        (Ideal.absNorm v.asIdeal : ZMod m) = ((b ^ 2 : (ZMod m)ˣ) : ZMod m) := by
    simp only [mem_auxiliaryPrimes_iff, ← hb _ hq, galRestrictHom_apply,
      TauCeti.GaloisRep.mem_frobeniusPrimeSet_restrictNormalHom_iff_forall_isConj L c hram]
    simp only [← galRestrictHom_apply, isConj_galRestrictHom_iff L hL]
    exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨fun Q hQ hQv ↦ hur Q hQ.isPrime hQv, h⟩⟩
  rw [Set.mem_symmDiff, hmem] at hv
  exact hv.elim (fun h ↦ h.2 h.1) fun h ↦ h.2 h.1

end ProjectiveField

/-- **Positive density of the auxiliary primes** (the Chebotarev step of Khare and Wintenberger,
Lemma 8.2). Let `p` be a prime with `p ≡ 1 (mod 4)` and `ρ : G_ℚ →* GL_n(k)` a representation
with open kernel, and let `c ∈ G_ℚ`. Suppose that the image of `c` in `PGL_n(k)` lies in the
commutator subgroup `[P, P]` of the projective image `P` of `ρ`, and that `[P, P]` contains the
square of every element of `P`. Then the auxiliary primes for `ρ`, `p` and `c` have positive
Dirichlet density.

For a continuous odd `ρ : G_ℚ → GL₂(𝔽_p)` with non-solvable image and a complex conjugation `c`,
Dickson's classification of the finite subgroups of `PGL₂` over an algebraic closure of `𝔽_p`
gives both conditions, and the theorem is then Khare and Wintenberger's Lemma 8.2. That
derivation of `hc` and `hsq` is not done here. -/
theorem exists_pos_hasDirichletDensity_auxiliaryPrimes_of_mem_commutator [hp : Fact p.Prime]
    (hp4 : p % 4 = 1) (hρ : IsOpen (ρ.ker : Set (Field.absoluteGaloisGroup ℚ)))
    (hc : ProjGenLinGroup.mk (ρ c) ∈ ⁅ρ.projectiveImage, ρ.projectiveImage⁆)
    (hsq : ∀ g, ProjGenLinGroup.mk (ρ g) ^ 2 ∈ ⁅ρ.projectiveImage, ρ.projectiveImage⁆) :
    ∃ δ : ℝ, 0 < δ ∧ NumberField.Set.HasDirichletDensity (ρ.auxiliaryPrimes p c) δ := by
  -- The finite Galois extension `L` cut out by the projective representation.
  have hopen : IsOpen ((ProjGenLinGroup.mk.comp ρ).ker : Set (Field.absoluteGaloisGroup ℚ)) :=
    Subgroup.isOpen_mono (fun g hg ↦ by rw [mem_ker, comp_apply, mem_ker.1 hg, map_one]) hρ
  set L := IntermediateField.fixedField (ProjGenLinGroup.mk.comp ρ).ker
  have : IsGalois ℚ (AlgebraicClosure ℚ) := {}
  obtain ⟨_, _, hker⟩ := IntermediateField.exists_isGalois_fixedField_of_isOpen
    (ProjGenLinGroup.mk.comp ρ).normal_ker hopen
  have : NumberField L := NumberField.of_module_finite ℚ L
  -- `galRestrictHom L` is `AlgEquiv.restrictNormalHom L` by definition
  have hL : (galRestrictHom L).ker = (ProjGenLinGroup.mk.comp ρ).ker := hker
  -- In `Gal(L/ℚ) ≅ P`, `c|_L` and every square lie in the commutator subgroup.
  have hsqL (g : L ≃ₐ[ℚ] L) : g ^ 2 ∈ commutator (L ≃ₐ[ℚ] L) := by
    obtain ⟨σ, rfl⟩ := galRestrictHom_surjective L g
    rw [← map_pow]
    exact galRestrictHom_mem_commutator L hL (by rw [map_pow, map_pow]; exact hsq σ)
  -- The congruences are `q ≡ b ² (mod m)`, and Chebotarev for `L(μ_m)` gives positive density.
  obtain ⟨b, hb⟩ := exists_units_forall_congruences_iff hp4
  have hm : 0 < Nat.lcm 8 (primorial (p - 1)) * p :=
    Nat.mul_pos (Nat.lcm_pos (by norm_num) (primorial_pos _)) hp.out.pos
  have : NeZero (Nat.lcm 8 (primorial (p - 1)) * p) := ⟨hm.ne'⟩
  obtain ⟨δ, hδ, hT⟩ :=
    Chebotarev.exists_pos_hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_pow
      ℚ L (Polynomial.cyclotomic.irreducible_rat hm) (galRestrictHom_mem_commutator L hL hc)
      hsqL b
  exact ⟨δ, hδ, hT.of_finite_symmDiff (finite_symmDiff_auxiliaryPrimes L hρ hL hb)⟩

end MonoidHom
