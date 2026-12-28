/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Stickelberger.Teichmuller
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Stickelberger
public import TauCeti.NumberTheory.NumberField.Cyclotomic.TameEigenspace
import TauCeti.NumberTheory.Padics.PadicNorm

/-!
# Bernoulli annihilators of the tame components at prime level

Let `p` be a prime, `K` the `p`-th cyclotomic field, and `A^(i)` the tame `ω^i`-eigenspace of the
`p`-adic class tensor `ℤ_p ⊗ Cl(K)` for a character `ω : (ZMod p)ˣ →* ℤ_pˣ`
(`TauCeti.cyclotomicClassEigenspace`). At this level the whole Galois group `(ZMod p)ˣ` acts on
`A^(i)` through `ω^i`, so an element `x = ∑_a n_a [a]` of the integral Stickelberger ideal acts on
`A^(i)` as the scalar `ω^i(x) = ∑_a n_a ω(a)^i`, and Stickelberger's theorem says that this scalar
kills `A^(i)`.

For the positive smoothing `s_{p,b}` and nontrivial `ω^i`, the scalar is
`(b - ω(b)^i) B_{1, ω^(-i)}`. When `ω` lifts reduction modulo `p`, as the Teichmüller character
does, and `i ≢ 1` modulo `p - 1`, the factor `b - ω(b)^i` is a `p`-adic unit for a suitable `b`.
So the `p`-adic integer `B_{1, ω^(-i)}` itself annihilates `A^(i)`. For even `i` the
Bernoulli number vanishes and the statement is trivial. For `i = 1 - k` with `2 ≤ k ≤ p - 2`, a
nonzero `A^(1-k)` therefore forces `B_{1, ω^(k-1)}` to be a nonunit of `ℤ_p`, and the
Teichmüller–Bernoulli congruence `B_{1, ω^(k-1)} ≡ B_k / k` modulo `p` turns this into
Herbrand's theorem: `p` divides the numerator of `B_k`. For even `k` the converse is Ribet's
theorem; for odd `k ≥ 3`, `B_k = 0`. The exceptional index `i ≡ 1` is not covered: there, for
odd `p`, `B_{1, ω⁻¹}` is not `p`-integral.

## Main results

* `TauCeti.lift_smul_eq_zero_of_mem_cyclotomicClassEigenspace`: for every element `x` of the
  integral Stickelberger ideal, the scalar `ω^i(x)` kills `A^(i)`.
* `TauCeti.generalizedBernoulli_annihilates_cyclotomicClassEigenspace`: for `ω` lifting reduction
  modulo `p` and `i ≢ 1` modulo `p - 1`, the first generalized Bernoulli number of `ω^(-i)` is a
  `p`-adic integer annihilating `A^(i)`.
* `TauCeti.cyclotomicClassEigenspace_eq_bot_of_not_dvd_num_bernoulli`,
  `TauCeti.dvd_num_bernoulli_of_cyclotomicClassEigenspace_ne_bot`: Herbrand's theorem, for
  `2 ≤ k ≤ p - 2`: if `A^(1-k) ≠ 0`, then `p` divides the numerator of `B_k`.

## References

* R. Sharifi, *Iwasawa theory* (lecture notes), Theorem 4.5.7 and its proof.
* B. Mazur, *How can we construct abelian Galois extensions of basic number fields?*, Bull. Amer.
  Math. Soc. 48 (2011), §2, Proposition 2.8.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.3, Proposition 6.16 and
  Theorem 6.17 (Herbrand's theorem).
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
cyclotomic field. For every element `y = ∑_a n_a [a]` of the integral Stickelberger ideal `I_p`, the
scalar `ω^i(y) = ∑_a n_a ω(a)^i` kills every vector of the tame `ω^i`-eigenspace of
`ℤ_p ⊗ Cl(K)`. This is the scalar by which `y` acts on an eigenvector of the whole Galois group
(`Representation.lift_apply_of_mem_charEigenspace`). -/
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
    have hB₀ : B = 0 := by simpa [generalizedBernoulli_one_eq_zero_of_zpow_eq_one hi₀ hχ] using hB
    rw [hB₀, zero_smul]
  -- The smoothing `s_{p,b}` acts on `A^(i)` as `(b - ω(b)^i) B` with `b - ω(b)^i` a unit.
  obtain ⟨b, hb, hd⟩ := exists_isUnit_natCast_sub_zpow hω hi
  have h := lift_smul_eq_zero_of_mem_cyclotomicClassEigenspace
    (smoothedStickelberger_mem_stickelbergerIdeal hb) hx
  rwa [lift_smoothedStickelberger_eq_natCast_sub_mul hi₀ hχ hB hb, mul_smul,
    hd.smul_eq_zero] at h

/-- If `p` does not divide the numerator of `q : ℚ` and `n ≠ 0`, then `‖q / n‖ ≥ 1` in `ℚ_p`:
`‖q‖ ≥ 1` as the numerator of `q` has norm `min 1 ‖q‖ = 1`, and `‖n‖ ≤ 1`. -/
private theorem one_le_norm_div_natCast {q : ℚ} (hq : ¬(p : ℤ) ∣ q.num) {n : ℕ} (hn : n ≠ 0) :
    1 ≤ ‖((q / n : ℚ) : ℚ_[p])‖ := by
  have hq1 : 1 ≤ padicNorm p q :=
    min_eq_left_iff.1 ((padicNorm.num_eq_min_one q).symm.trans ((padicNorm.int_eq_one_iff _).2 hq))
  have hn0 : 0 < padicNorm p n :=
    (padicNorm.nonneg _).lt_of_ne' (padicNorm.ne_zero (Nat.cast_ne_zero.2 hn))
  rw [Padic.eq_padicNorm, padicNorm.div]
  exact_mod_cast (le_div_iff₀ hn0).2 ((one_mul _).trans_le ((padicNorm.of_nat n).trans hq1))

/-- **Herbrand's theorem**, in contrapositive form. Let `K` be the `p`-th cyclotomic field,
`ω : (ZMod p)ˣ →* ℤ_pˣ` a character lifting reduction modulo `p` (such as the Teichmüller
character), and `2 ≤ k ≤ p - 2`. If `p` does not divide the numerator of the Bernoulli number
`B_k`, then the tame `ω^(1-k)`-eigenspace of `ℤ_p ⊗ Cl(K)` is zero. -/
theorem cyclotomicClassEigenspace_eq_bot_of_not_dvd_num_bernoulli {ω : (ZMod p)ˣ →* ℤ_[p]ˣ}
    (hω : ∀ a, PadicInt.toZMod (ω a : ℤ_[p]) = a) {k : ℕ} (hk : 2 ≤ k) (hkp : k + 2 ≤ p)
    (h : ¬(p : ℤ) ∣ (bernoulli k).num) :
    cyclotomicClassEigenspace p 1 K ω (1 - k) = ⊥ := by
  -- The Dirichlet character `χ = ω^(k-1)` modulo `p` with values in `ℚ_p`.
  set χ : DirichletCharacter ℚ_[p] p := MulChar.ofUnitHom
    ((Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom).comp (ω ^ (k - 1)))
  have hχ (a : (ZMod p)ˣ) : χ a = (((ω a ^ (k - 1) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
    simp [χ]
  have hχ' (a : (ZMod p)ˣ) : χ a = (((ω a ^ (-(1 - k : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
    rw [hχ, neg_sub, ← zpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
  have hi : ¬(1 - k : ℤ) ≡ 1 [ZMOD (p - 1 : ℕ)] := fun hi ↦ by
    have hdvd : ((p - 1 : ℕ) : ℤ) ∣ k := by simpa using Int.modEq_iff_dvd.1 hi
    have := Int.le_of_dvd (by omega) hdvd
    omega
  obtain ⟨B, hB, hann⟩ :=
    generalizedBernoulli_annihilates_cyclotomicClassEigenspace (K := K) hω hi hχ'
  -- `B_k / k` has norm at least `1`, as `p` does not divide the numerator of `B_k`; since
  -- `B ≡ B_k / k` modulo `p`, the annihilator `B` is a unit.
  have h1 : 1 ≤ ‖((bernoulli k / k : ℚ) : ℚ_[p])‖ := one_le_norm_div_natCast h (by omega)
  have hBu : IsUnit B := by
    have hle : ‖(B : ℚ_[p])‖ ≤ 1 := B.norm_le_one
    rw [hB] at hle
    rw [PadicInt.isUnit_iff, PadicInt.norm_def, hB]
    exact le_antisymm hle ((Padic.norm_eq_of_norm_sub_lt_right
      ((norm_generalizedBernoulli_one_sub_bernoulli_div_lt_one hω hk hkp hχ).trans_le h1)) ▸ h1)
  exact (Submodule.eq_bot_iff _).2 fun x hx ↦ hBu.smul_eq_zero.1 (hann x hx)

/-- **Herbrand's theorem.** Let `K` be the `p`-th cyclotomic field, `ω : (ZMod p)ˣ →* ℤ_pˣ` a
character lifting reduction modulo `p` (such as the Teichmüller character), and `2 ≤ k ≤ p - 2`.
If the tame `ω^(1-k)`-eigenspace of `ℤ_p ⊗ Cl(K)` is nonzero, then `p` divides the numerator of
the Bernoulli number `B_k`. -/
theorem dvd_num_bernoulli_of_cyclotomicClassEigenspace_ne_bot {ω : (ZMod p)ˣ →* ℤ_[p]ˣ}
    (hω : ∀ a, PadicInt.toZMod (ω a : ℤ_[p]) = a) {k : ℕ} (hk : 2 ≤ k) (hkp : k + 2 ≤ p)
    (h : cyclotomicClassEigenspace p 1 K ω (1 - k) ≠ ⊥) : (p : ℤ) ∣ (bernoulli k).num :=
  not_not.1 fun h' ↦ h (cyclotomicClassEigenspace_eq_bot_of_not_dvd_num_bernoulli hω hk hkp h')

end TauCeti
