/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.Cyclotomic.Stickelberger.Smoothing
import TauCeti.Data.ZMod.OrderOf
import TauCeti.GroupTheory.Exponent
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Teichmüller components of the smoothed Stickelberger element

Let `p` be a prime and `ω : (ZMod p)ˣ →* ℤ_pˣ` a character lifting reduction modulo `p`, such as
the Teichmüller character. For an integer `i`, evaluating the positive smoothing
`s_{p,b} = ∑_a ⌊b a₀ / p⌋ [a⁻¹]` at `ω^i` gives the `p`-adic integer
`∑_a ⌊b a₀ / p⌋ ω(a)^(-i)`: this is the scalar by which `s_{p,b}` acts on the `ω^i`-component of a
`ℤ_p[(ZMod p)ˣ]`-module. In `ℚ_p` it equals `(b - ω(b)^i) B_{1, ω^(-i)}`, the first generalized
Bernoulli number of the character `ω^(-i)` with values in `ℚ_p` times the factor `b - ω(b)^i`,
whenever `ω^i` is nontrivial.

When `i ≢ 1` modulo `p - 1`, the reductions `b` and `b^i` of the two terms of `b - ω(b)^i` differ
for a suitable unit `b` modulo `p`, so the factor is a `p`-adic unit for that `b`. For nontrivial
`ω^i`, dividing by it shows that `B_{1, ω^(-i)}` is a `p`-adic integer, a multiple of the smoothing
scalar by a unit; for trivial `ω^i`, `B_{1, ω^(-i)} = 0`. For `i ≡ 1` the factor is never a unit,
and indeed, for odd `p`, `B_{1, ω⁻¹}` is not `p`-integral. These scalars are the characterwise
Stickelberger annihilators of the tame components of cyclotomic class groups.

## Main results

* `TauCeti.coe_lift_smoothedStickelberger_eq_generalizedBernoulli`: for `ω^i ≠ 1`, the value of
  `s_{p,b}` at `ω^i` is `(b - ω(b)^i) B_{1, ω^(-i)}` in `ℚ_p`.
* `TauCeti.lift_smoothedStickelberger_eq_natCast_sub_mul`: the same identity in `ℤ_p`, for a
  `p`-adic integer `B` equal to `B_{1, ω^(-i)}`.
* `TauCeti.exists_isUnit_natCast_sub_zpow`: for `i ≢ 1` modulo `p - 1`, some `b` prime to `p`
  makes `b - ω(b)^i` a unit of `ℤ_p`.
* `TauCeti.generalizedBernoulli_one_eq_zero_of_zpow_eq_one`: for `ω^i = 1`, `B_{1, ω^(-i)} = 0`.
* `TauCeti.exists_coe_eq_generalizedBernoulli_one`: for `i ≢ 1` modulo `p - 1`, `B_{1, ω^(-i)}`
  lies in `ℤ_p`.

## References

* R. Sharifi, *Iwasawa theory* (lecture notes), Theorem 4.5.7 and its proof.
* B. Mazur, *How can we construct abelian Galois extensions of basic number fields?*, Bull. Amer.
  Math. Soc. 48 (2011), §2, Proposition 2.8.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.3.
-/

public section

open MonoidAlgebra

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {ω : (ZMod p)ˣ →* ℤ_[p]ˣ}

/-- **The `ω^i`-component of the positive smoothing.** Let `ω : (ZMod p)ˣ →* ℤ_pˣ` be a character
with `ω^i ≠ 1`, and let `χ` be the Dirichlet character `ω^(-i)` modulo `p` with values in `ℚ_p`.
For `b` prime to `p`, the value `∑_a ⌊b a₀ / p⌋ ω(a)^(-i)` of the smoothing `s_{p,b}` at `ω^i` is
`(b - ω(b)^i) B_{1, χ}` in `ℚ_p`. -/
theorem coe_lift_smoothedStickelberger_eq_generalizedBernoulli {i : ℤ} (hi : ω ^ i ≠ 1)
    {χ : DirichletCharacter ℚ_[p] p}
    (hχ : ∀ a : (ZMod p)ˣ, χ a = (((ω a ^ (-i) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) {b : ℕ}
    (hb : b.Coprime p) :
    ((lift ℤ ℤ_[p] (ZMod p)ˣ ((Units.coeHom ℤ_[p]).comp (ω ^ i)) (smoothedStickelberger p b) :
        ℤ_[p]) : ℚ_[p]) =
      (b - (((ω (ZMod.unitOfCoprime b hb) ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) *
        χ.generalizedBernoulli 1 := by
  -- `ψ` is the Dirichlet character `ω^i` with values in `ℚ_p`, whose inverse is `χ`.
  set ψ : DirichletCharacter ℚ_[p] p :=
    MulChar.ofUnitHom ((Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom).comp (ω ^ i))
  have hψ : ψ⁻¹ = χ := by
    ext a
    rw [MulChar.inv_apply_eq_inv', hχ, PadicInt.coe_units_zpow, zpow_neg]
    simp [ψ]
  have hne : ψ ≠ 1 := by
    refine fun h ↦ hi (MonoidHom.ext fun u ↦ Units.ext (PadicInt.ext ?_))
    have h1 : ψ u = 1 := by rw [h, MulChar.one_apply_coe]
    simpa [ψ, PadicInt.coe_units_zpow] using h1
  have hψb : ψ b = (((ω (ZMod.unitOfCoprime b hb) ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
    rw [← ZMod.coe_unitOfCoprime b hb]
    simp only [ψ, MulChar.ofUnitHom_coe]
    simp [PadicInt.coe_units_zpow]
  rw [← hψb, ← hψ, ← lift_smoothedStickelberger_eq_generalizedBernoulli hne hb]
  -- Both sides are evaluations of the same element of `ℤ[(ZMod p)ˣ]`.
  induction smoothedStickelberger p b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single a n => simp [ψ, PadicInt.coe_units_zpow]

/-- **The `ω^i`-component of the positive smoothing in `ℤ_p`.** Let `ω^i ≠ 1`, let `χ` be the
Dirichlet character `ω^(-i)` modulo `p` with values in `ℚ_p`, and let `B` be a `p`-adic integer
equal to `B_{1, χ}` in `ℚ_p`. For `b` prime to `p`, the value of the smoothing `s_{p,b}` at `ω^i` is
`(b - ω(b)^i) B` in `ℤ_p`. -/
theorem lift_smoothedStickelberger_eq_natCast_sub_mul {i : ℤ} (hi : ω ^ i ≠ 1)
    {χ : DirichletCharacter ℚ_[p] p}
    (hχ : ∀ a : (ZMod p)ˣ, χ a = (((ω a ^ (-i) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) {B : ℤ_[p]}
    (hB : (B : ℚ_[p]) = χ.generalizedBernoulli 1) {b : ℕ} (hb : b.Coprime p) :
    lift ℤ ℤ_[p] (ZMod p)ˣ ((Units.coeHom ℤ_[p]).comp (ω ^ i)) (smoothedStickelberger p b) =
      ((b : ℤ_[p]) - ((ω (ZMod.unitOfCoprime b hb) ^ i : ℤ_[p]ˣ) : ℤ_[p])) * B :=
  PadicInt.ext <| by
    rw [coe_lift_smoothedStickelberger_eq_generalizedBernoulli hi hχ hb, PadicInt.coe_mul, hB,
      PadicInt.coe_sub, PadicInt.coe_natCast]

/-- **A unit smoothing factor.** For `ω` lifting reduction modulo `p` and `i ≢ 1` modulo `p - 1`,
there is a `b` prime to `p` for which `b - ω(b)^i` is a unit of `ℤ_p`: its reduction modulo `p` is
`b - b^i`, which is nonzero for a unit `b` modulo `p` with `b^(i - 1) ≠ 1`. -/
theorem exists_isUnit_natCast_sub_zpow (hω : ∀ a, PadicInt.toZMod (ω a : ℤ_[p]) = a) {i : ℤ}
    (hi : ¬i ≡ 1 [ZMOD (p - 1 : ℕ)]) :
    ∃ (b : ℕ) (hb : b.Coprime p),
      IsUnit ((b : ℤ_[p]) - ((ω (ZMod.unitOfCoprime b hb) ^ i : ℤ_[p]ˣ) : ℤ_[p])) := by
  -- `(ZMod p)ˣ` has exponent `p - 1`, so `u ↦ u ^ i` is not the identity.
  obtain ⟨u, hu⟩ : ∃ u : (ZMod p)ˣ, u ^ i ≠ u := by
    have h : MonoidHom.id (ZMod p)ˣ ^ i ≠ MonoidHom.id (ZMod p)ˣ ^ (1 : ℤ) := by
      rwa [Ne, MonoidHom.zpow_eq_zpow_iff_of_injective Function.injective_id, ZMod.exponent_units]
    simpa [DFunLike.ne_iff] using h
  have hu' : ZMod.unitOfCoprime _ (ZMod.val_coe_unit_coprime u) = u := Units.ext (by simp)
  refine ⟨(u : ZMod p).val, ZMod.val_coe_unit_coprime u, ?_⟩
  rw [hu']
  by_contra hd
  -- Modulo `p`, the element `u - ω(u)^i = u - ω(u^i)` reduces to `u - u^i`, which is nonzero.
  have h := (PadicInt.toZMod_eq_zero_iff_dvd _).mpr (PadicInt.not_isUnit_iff_dvd.mp hd)
  rw [map_sub, map_natCast, ZMod.natCast_zmod_val, ← map_zpow, hω, sub_eq_zero] at h
  exact hu (Units.ext h).symm

/-- For `ω^i = 1`, the Dirichlet character `χ = ω^(-i)` modulo `p` is trivial, hence even, so its
first generalized Bernoulli number vanishes. -/
theorem generalizedBernoulli_one_eq_zero_of_zpow_eq_one {i : ℤ} (hi : ω ^ i = 1)
    {χ : DirichletCharacter ℚ_[p] p}
    (hχ : ∀ a : (ZMod p)ˣ, χ a = (((ω a ^ (-i) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) :
    χ.generalizedBernoulli 1 = 0 := by
  refine DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg
    (Or.inr (Fact.out : p.Prime).ne_one) ?_
  have h1 : ω (-1) ^ i = 1 := by simpa using DFunLike.congr_fun hi (-1)
  simpa [zpow_neg, h1] using hχ (-1)

/-- **Integrality of the first Bernoulli number of `ω^(-i)`.** For `ω` lifting reduction modulo
`p` and `i ≢ 1` modulo `p - 1`, the first generalized Bernoulli number of the Dirichlet character
`χ = ω^(-i)` modulo `p` with values in `ℚ_p` is a `p`-adic integer. For `ω^i ≠ 1` it is the
smoothing scalar `∑_a ⌊b a₀ / p⌋ ω(a)^(-i)` divided by the unit `b - ω(b)^i` of
`TauCeti.exists_isUnit_natCast_sub_zpow`. -/
theorem exists_coe_eq_generalizedBernoulli_one (hω : ∀ a, PadicInt.toZMod (ω a : ℤ_[p]) = a)
    {i : ℤ} (hi : ¬i ≡ 1 [ZMOD (p - 1 : ℕ)]) {χ : DirichletCharacter ℚ_[p] p}
    (hχ : ∀ a : (ZMod p)ˣ, χ a = (((ω a ^ (-i) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) :
    ∃ B : ℤ_[p], (B : ℚ_[p]) = χ.generalizedBernoulli 1 := by
  by_cases hi₀ : ω ^ i = 1
  · exact ⟨0, by rw [generalizedBernoulli_one_eq_zero_of_zpow_eq_one hi₀ hχ, PadicInt.coe_zero]⟩
  obtain ⟨b, hb, hd⟩ := exists_isUnit_natCast_sub_zpow hω hi
  refine ⟨↑hd.unit⁻¹ *
    lift ℤ ℤ_[p] (ZMod p)ˣ ((Units.coeHom ℤ_[p]).comp (ω ^ i)) (smoothedStickelberger p b), ?_⟩
  -- Dividing the smoothing scalar `(b - ω(b)^i) B_{1, χ}` by the unit `b - ω(b)^i`.
  rw [PadicInt.coe_mul, coe_lift_smoothedStickelberger_eq_generalizedBernoulli hi₀ hχ hb,
    ← mul_assoc]
  norm_cast
  rw [hd.val_inv_mul, PadicInt.coe_one, one_mul]

end TauCeti
