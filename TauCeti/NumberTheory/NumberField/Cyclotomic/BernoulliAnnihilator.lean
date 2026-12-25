/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Stickelberger.Teichmuller
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Stickelberger
public import TauCeti.NumberTheory.NumberField.Cyclotomic.TameEigenspace

/-!
# Bernoulli annihilators of the tame components at prime level

Let `p` be a prime, `K` the `p`-th cyclotomic field, and `A^(i)` the tame `ω^i`-eigenspace of the
`p`-adic class tensor `ℤ_p ⊗ Cl(K)` for a character `ω : (ZMod p)ˣ →* ℤ_pˣ`
(`TauCeti.cyclotomicClassEigenspace`). At this level the whole Galois group `(ZMod p)ˣ` acts on
`A^(i)` through `ω^i`, so an element `x = ∑_a n_a [a]` of the integral Stickelberger ideal acts on
`A^(i)` as the scalar `ω^i(x) = ∑_a n_a ω(a)^i`, and Stickelberger's theorem says that this scalar
kills `A^(i)`.

For the positive smoothing `s_{p,b}` the scalar is `(b - ω(b)^i) B_{1, ω^(-i)}`. When `ω` lifts
reduction modulo `p`, as the Teichmüller character does, and `i ≢ 1` modulo `p - 1`, the factor
`b - ω(b)^i` is a `p`-adic unit for a suitable `b`. So the `p`-adic integer `B_{1, ω^(-i)}` itself
annihilates `A^(i)`. For odd `i = 1 - k` this is one half of Herbrand's theorem: a nonzero `A^(1-k)`
forces `B_{1, ω^(k-1)}` to be a nonunit of `ℤ_p`, and the other half is the congruence
`B_{1, ω^(k-1)} ≡ B_k / k` modulo `p`. For even `i` the Bernoulli number vanishes and the
statement is trivial. The exceptional index `i ≡ 1` is not covered: there `B_{1, ω⁻¹}` is not
`p`-integral.

## Main results

* `TauCeti.lift_smul_eq_zero_of_mem_cyclotomicClassEigenspace`: every element `x` of the integral
  Stickelberger ideal acts on `A^(i)` by the scalar `ω^i(x)`, which kills `A^(i)`.
* `TauCeti.generalizedBernoulli_annihilates_cyclotomicClassEigenspace`: for `ω` lifting reduction
  modulo `p` and `i ≢ 1` modulo `p - 1`, the first generalized Bernoulli number of `ω^(-i)` is a
  `p`-adic integer annihilating `A^(i)`.

## References

* R. Sharifi, *Iwasawa theory* (lecture notes), Theorem 4.5.7 and its proof.
* B. Mazur, *How can we construct abelian Galois extensions of basic number fields?*, Bull. Amer.
  Math. Soc. 48 (2011), §2, Proposition 2.8.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.3, Proposition 6.16.
-/

public section

open NumberField MonoidAlgebra
open scoped TensorProduct

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p ^ 1} ℚ K]

/-- Characterwise Stickelberger annihilation for an action at a level `n` equal to `p`, read
through the identification of `(ZMod n)ˣ` with `(ZMod p)ˣ`. -/
private theorem lift_smul_eq_zero_of_eq {L : Type*} [Field L] [NumberField L] {n : ℕ} [NeZero n]
    [IsCyclotomicExtension {n} ℚ L] (h : p = n) {y : MonoidAlgebra ℤ (ZMod p)ˣ}
    (hy : y ∈ stickelbergerIdeal p) {χ : (ZMod p)ˣ →* ℤ_[p]ˣ}
    {x : ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 L))}
    (hx : x ∈ Representation.charEigenspace (cyclotomicClassAction ℤ_[p] n L)
      (χ.comp (ZMod.unitsMap (dvd_of_eq h)))) :
    lift ℤ ℤ_[p] (ZMod p)ˣ ((Units.coeHom ℤ_[p]).comp χ) y • x = 0 := by
  subst h
  rw [ZMod.unitsMap_self, MonoidHom.comp_id] at hx
  exact lift_smul_eq_zero_of_mem_charEigenspace (Fact.out : p.Prime).two_le hy hx

/-- **Stickelberger annihilation on a tame component at prime level.** Let `K` be the `p`-th
cyclotomic field. Every element `y = ∑_a n_a [a]` of the integral Stickelberger ideal `I_p` acts on
the tame `ω^i`-eigenspace of `ℤ_p ⊗ Cl(K)` as the scalar `∑_a n_a ω(a)^i`, which therefore kills
it. -/
theorem lift_smul_eq_zero_of_mem_cyclotomicClassEigenspace {y : MonoidAlgebra ℤ (ZMod p)ˣ}
    (hy : y ∈ stickelbergerIdeal p) {ω : (ZMod p)ˣ →* ℤ_[p]ˣ} {i : ℤ}
    {x : ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))} (hx : x ∈ cyclotomicClassEigenspace p 1 K ω i) :
    lift ℤ ℤ_[p] (ZMod p)ˣ ((Units.coeHom ℤ_[p]).comp (ω ^ i)) y • x = 0 :=
  lift_smul_eq_zero_of_eq (pow_one p).symm hy
    (cyclotomicClassEigenspace_one_eq_charEigenspace (K := K) ω i ▸ hx)

/-- **Bernoulli annihilators of the tame components.** Let `K` be the `p`-th cyclotomic field,
`ω : (ZMod p)ˣ →* ℤ_pˣ` a character lifting reduction modulo `p` (such as the Teichmüller
character), and `i ≢ 1` modulo `p - 1`. The first generalized Bernoulli number of the Dirichlet
character `χ = ω^(-i)` modulo `p` with values in `ℚ_p` is a `p`-adic integer `B`, and `B` kills the
tame `ω^i`-eigenspace of `ℤ_p ⊗ Cl(K)`. -/
theorem generalizedBernoulli_annihilates_cyclotomicClassEigenspace {ω : (ZMod p)ˣ →* ℤ_[p]ˣ}
    (hω : ∀ a, PadicInt.toZMod (ω a : ℤ_[p]) = a) {i : ℤ} (hi : ¬i ≡ 1 [ZMOD (p - 1 : ℕ)])
    {χ : DirichletCharacter ℚ_[p] p}
    (hχ : ∀ a : (ZMod p)ˣ, χ a = (((ω a ^ (-i) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) :
    ∃ B : ℤ_[p], (B : ℚ_[p]) = χ.generalizedBernoulli 1 ∧
      ∀ x ∈ cyclotomicClassEigenspace p 1 K ω i, B • x = 0 := by
  obtain ⟨B, hB⟩ := exists_coe_eq_generalizedBernoulli_one hω hi hχ
  refine ⟨B, hB, fun x hx ↦ ?_⟩
  by_cases hi₀ : ω ^ i = 1
  · -- The character `ω^(-i)` is trivial, so `B = B_{1, χ} = 0`.
    rw [show B = 0 from PadicInt.ext (by
      rw [hB, generalizedBernoulli_one_eq_zero_of_zpow_eq_one hi₀ hχ, PadicInt.coe_zero]),
      zero_smul]
  -- The smoothing `s_{p,b}` acts on `A^(i)` as `(b - ω(b)^i) B` with `b - ω(b)^i` a unit.
  obtain ⟨b, hb, hd⟩ := exists_isUnit_natCast_sub_zpow hω hi
  have h := lift_smul_eq_zero_of_mem_cyclotomicClassEigenspace
    (smoothedStickelberger_mem_stickelbergerIdeal hb) hx
  have hs : lift ℤ ℤ_[p] (ZMod p)ˣ ((Units.coeHom ℤ_[p]).comp (ω ^ i)) (smoothedStickelberger p b) =
      ((b : ℤ_[p]) - ((ω (ZMod.unitOfCoprime b hb) ^ i : ℤ_[p]ˣ) : ℤ_[p])) * B := by
    refine PadicInt.ext ?_
    rw [coe_lift_smoothedStickelberger_eq_generalizedBernoulli hi₀ hχ hb, PadicInt.coe_mul, hB,
      PadicInt.coe_sub, PadicInt.coe_natCast]
  rwa [hs, mul_smul, hd.smul_eq_zero] at h

end TauCeti
