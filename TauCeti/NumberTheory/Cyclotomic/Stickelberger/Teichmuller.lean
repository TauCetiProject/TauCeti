/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.Cyclotomic.Stickelberger.Smoothing
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Chebyshev
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.OrderOf
import TauCeti.NumberTheory.DirichletCharacter.Voronoi.Bernoulli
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

Modulo `p`, the smoothing scalar is the floor sum `∑_a ⌊b a₀ / p⌋ a^(-i)`. For `i = 1 - k` with
`2 ≤ k ≤ p - 2`, Voronoi's congruence identifies this floor sum with `b^(1-k) (b^k - 1) B_k / k`,
while the smoothing identity gives `(b - b^(1-k)) B_{1, ω^(k-1)}`. Choosing `b` with `b^k ≢ 1`
modulo `p` yields the Teichmüller–Bernoulli congruence `B_{1, ω^(k-1)} ≡ B_k / k` modulo `p`,
which turns the annihilation of the `ω^(1-k)`-component by `B_{1, ω^(k-1)}` into Herbrand's
theorem.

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
* `TauCeti.toZMod_lift_smoothedStickelberger`: the value of `s_{p,b}` at `ω^i` reduces modulo `p`
  to `∑_a ⌊b a₀ / p⌋ a^(-i)`.
* `TauCeti.norm_generalizedBernoulli_one_sub_bernoulli_div_lt_one`: the Teichmüller–Bernoulli
  congruence `B_{1, ω^(k-1)} ≡ B_k / k` modulo `p`, for `2 ≤ k ≤ p - 2`.

## References

* R. Sharifi, *Iwasawa theory* (lecture notes), Theorem 4.5.7 and its proof.
* B. Mazur, *How can we construct abelian Galois extensions of basic number fields?*, Bull. Amer.
  Math. Soc. 48 (2011), §2, Proposition 2.8.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.3, and Corollary 5.15 for
  the Teichmüller–Bernoulli congruence.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  Chapter 15, §2 (Voronoi's congruence and Herbrand's theorem).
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

/-- **The smoothing scalar modulo `p`.** For `ω` lifting reduction modulo `p`, the value
`∑_a ⌊b a₀ / p⌋ ω(a)^(-i)` of the smoothing `s_{p,b}` at `ω^i` reduces modulo `p` to
`∑_a ⌊b a₀ / p⌋ a^(-i)`. -/
theorem toZMod_lift_smoothedStickelberger (hω : ∀ a, PadicInt.toZMod (ω a : ℤ_[p]) = a) (i : ℤ)
    (b : ℕ) :
    PadicInt.toZMod (lift ℤ ℤ_[p] (ZMod p)ˣ ((Units.coeHom ℤ_[p]).comp (ω ^ i))
        (smoothedStickelberger p b)) =
      ∑ a : (ZMod p)ˣ,
        ((b * (a : ZMod p).val / p : ℕ) : ZMod p) * ((a ^ (-i) : (ZMod p)ˣ) : ZMod p) := by
  simp only [smoothedStickelberger_def, map_sum, lift_single]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [zsmul_eq_mul, map_mul, map_intCast, Int.cast_natCast, MonoidHom.comp_apply,
    pow_apply, ← map_zpow, Units.coeHom_apply, hω, inv_zpow', zpow_neg]

/-- Voronoi's congruence for the Bernoulli number `B_{e+1}` modulo a prime `p > e + 2`, in
`ZMod p`: with the integer `β = P_{e+2} B_{e+1}`, where `P_{e+2} = primorial (e + 2)`, and `b`
prime to `p`, `(b^(e+1) - 1) β = P_{e+2} (e + 1) b^e ∑_a ⌊b a₀ / p⌋ a^e`. -/
private theorem pow_succ_sub_one_mul_primorialBernoulli_eq {e : ℕ} (hep : e + 3 ≤ p) {b : ℕ}
    (hb : b.Coprime p) :
    ((b : ZMod p) ^ (e + 1) - 1) * (primorialBernoulli 1 (e + 1) 0 : ZMod p) =
      ((primorial (e + 2) * (e + 1) : ℕ) : ZMod p) * (b : ZMod p) ^ e *
        ∑ a : (ZMod p)ˣ, ((b * (a : ZMod p).val / p : ℕ) : ZMod p) * (a : ZMod p) ^ e := by
  have hp : p.Prime := Fact.out
  -- Voronoi's congruence at level `N = 1` modulo `m = p`, for the trivial character.
  have h := DirichletCharacter.dvd_mul_sum_primorialBernoulli_sub_floor_sum
    (1 : DirichletCharacter (ZMod p) 1) (m := p) (c := b) (by simpa using hb) e
  have hχ (x : ZMod 1) : (1 : DirichletCharacter (ZMod p) 1) x = 1 := by
    rw [Subsingleton.elim x 1, map_one]
  simp only [hχ, one_mul, mul_one, Nat.cast_one, ZMod.natCast_self, zero_dvd_iff,
    Finset.univ_unique, Finset.sum_singleton, Subsingleton.elim ((default : (ZMod 1)ˣ) : ZMod 1) 0]
    at h
  -- The floor sum over `range p` is the sum over the units modulo `p`.
  have hF : ∑ t ∈ Finset.range p, (t : ZMod p) ^ e * ((b * t / p : ℕ) : ZMod p) =
      ∑ a : (ZMod p)ˣ, ((b * (a : ZMod p).val / p : ℕ) : ZMod p) * (a : ZMod p) ^ e := by
    rw [← ZMod.sum_val_eq_sum_range fun t ↦ (t : ZMod p) ^ e * ((b * t / p : ℕ) : ZMod p)]
    refine (Fintype.sum_of_injective Units.val Units.val_injective _ _ (fun x hx ↦ ?_)
      fun a ↦ by rw [ZMod.natCast_zmod_val, mul_comm]).symm
    have hx0 : x = 0 := by
      by_contra hx0
      exact hx ⟨(Ne.isUnit hx0).unit, rfl⟩
    simp [hx0]
  rw [hF] at h
  -- Cancel `d = (e + 2)! / P_{e+2}`, which is prime to `p`, from `(e + 2)! = d P_{e+2}`.
  set d := (e + 2).factorial / primorial (e + 2)
  have hPd : primorial (e + 2) ∣ (e + 2).factorial :=
    (Nat.primorial_dvd_lcmUpto _).trans (Nat.lcmUpto_dvd_factorial _)
  have hfac : (((e + 2).factorial : ℕ) : ZMod p) = d * primorial (e + 2) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hPd]
  have hd : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ ((Nat.Prime.dvd_factorial hp).not.2 (by omega)) (h.trans (Nat.div_dvd_of_dvd hPd))
  refine mul_left_cancel₀ hd ?_
  push_cast at h hfac ⊢
  linear_combination h + (e + 1) * (b : ZMod p) ^ e * (∑ a : (ZMod p)ˣ,
    ((b * (a : ZMod p).val / p : ℕ) : ZMod p) * (a : ZMod p) ^ e) * hfac

/-- For `ω` lifting reduction modulo `p` and `0 < e < p - 1`, the character `ω^(-e)` is
nontrivial: otherwise every unit modulo `p` has `a^e = 1`, but `(ZMod p)ˣ` has exponent `p - 1`. -/
private theorem zpow_neg_natCast_ne_one (hω : ∀ a, PadicInt.toZMod (ω a : ℤ_[p]) = a) {e : ℕ}
    (he : 0 < e) (hep : e + 1 < p) : ω ^ (-e : ℤ) ≠ 1 := fun h ↦ by
  have hexp : Monoid.exponent (ZMod p)ˣ ∣ e := Monoid.exponent_dvd_of_forall_pow_eq_one fun a ↦ by
    have ha : ω a ^ (-e : ℤ) = 1 := by simpa using DFunLike.congr_fun h a
    rw [zpow_neg, inv_eq_one, zpow_natCast, ← map_pow] at ha
    exact Units.ext (by rw [← hω, ha, Units.val_one, map_one, Units.val_one])
  rw [ZMod.exponent_units] at hexp
  have := Nat.le_of_dvd he hexp
  omega

/-- For `e + 3 ≤ p`, the integer `D = P_{e+2} (e + 1)`, where `P_{e+2} = primorial (e + 2)`, is
prime to `p`. -/
private theorem natCast_primorial_mul_ne_zero {e : ℕ} (hep : e + 3 ≤ p) :
    ((primorial (e + 2) * (e + 1) : ℕ) : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_mul, hp.dvd_primorial_iff, not_or]
  exact ⟨by omega, fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega⟩

/-- For `e + 3 ≤ p`, the Bernoulli quotient `B_{e+1} / (e + 1)` is a `p`-adic integer `B'`, the
integer `β = P_{e+2} B_{e+1}` divided by the `p`-adic unit `D = P_{e+2} (e + 1)`: thus
`D B' = β` modulo `p`. -/
private theorem exists_coe_eq_bernoulli_div {e : ℕ} (hep : e + 3 ≤ p) :
    ∃ B' : ℤ_[p], ((bernoulli (e + 1) / (e + 1 : ℕ) : ℚ) : ℚ_[p]) = B' ∧
      ((primorial (e + 2) * (e + 1) : ℕ) : ZMod p) * PadicInt.toZMod B' =
        primorialBernoulli 1 (e + 1) 0 := by
  set β := primorialBernoulli 1 (e + 1) 0
  set D := primorial (e + 2) * (e + 1)
  have hDu : IsUnit (D : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def, PadicInt.coe_natCast,
      Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd Fact.out,
      ← ZMod.natCast_eq_zero_iff]
    exact natCast_primorial_mul_ne_zero hep
  set B' : ℤ_[p] := β * ↑hDu.unit⁻¹
  have hB'D : B' * D = β := by
    rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  refine ⟨B', ?_, ?_⟩
  · have hP : (primorial (e + 2) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (primorial_pos _).ne'
    have he : (e : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast e.succ_ne_zero
    have hD : (D : ℚ_[p]) ≠ 0 := by push_cast [D]; exact mul_ne_zero hP he
    have h := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hB'D
    have hβ : ((β : ℚ) : ℚ_[p]) = primorial (e + 2) * bernoulli (e + 1) := by
      simp [β, intCast_primorialBernoulli]
    push_cast at h hβ
    rw [eq_comm, ← mul_left_inj' hD, h, hβ]
    push_cast [D]
    field_simp
  · have h := congrArg PadicInt.toZMod hB'D
    rwa [map_mul, map_natCast, map_intCast, mul_comm] at h

/-- The heart of the Teichmüller–Bernoulli congruence: for `0 < e` and `e + 3 ≤ p`, a `p`-adic
integer `B` equal to the first generalized Bernoulli number of `χ = ω^e` satisfies `D B = β`
modulo `p`, with `β = P_{e+2} B_{e+1}` and `D = P_{e+2} (e + 1)`. For a suitable `b` prime to `p`,
the smoothing scalar `(b - ω(b)^(-e)) B` reduces to the floor sum `∑_a ⌊b a₀ / p⌋ a^e`, which
Voronoi's congruence compares with `β`. -/
private theorem natCast_primorial_mul_toZMod_eq (hω : ∀ a, PadicInt.toZMod (ω a : ℤ_[p]) = a)
    {e : ℕ} (he : 0 < e) (hep : e + 3 ≤ p) (hi : ¬(-e : ℤ) ≡ 1 [ZMOD (p - 1 : ℕ)])
    {χ : DirichletCharacter ℚ_[p] p}
    (hχ : ∀ a : (ZMod p)ˣ, χ a = (((ω a ^ (-(-e : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) {B : ℤ_[p]}
    (hB : (B : ℚ_[p]) = χ.generalizedBernoulli 1) :
    ((primorial (e + 2) * (e + 1) : ℕ) : ZMod p) * PadicInt.toZMod B =
      primorialBernoulli 1 (e + 1) 0 := by
  obtain ⟨b, hb, hd⟩ := exists_isUnit_natCast_sub_zpow hω hi
  have hx : (b : ZMod p) ≠ 0 := by
    simpa only [ZMod.coe_unitOfCoprime] using (ZMod.unitOfCoprime b hb).ne_zero
  have hred (u : (ZMod p)ˣ) :
      PadicInt.toZMod ((ω u ^ (-e : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) = ((u : ZMod p) ^ e)⁻¹ := by
    rw [← map_zpow, hω, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val]
  -- the smoothing scalar modulo `p`, in two ways
  have hS := congrArg PadicInt.toZMod (lift_smoothedStickelberger_eq_natCast_sub_mul
    (zpow_neg_natCast_ne_one hω he (by omega)) hχ hB hb)
  rw [toZMod_lift_smoothedStickelberger hω, map_mul, map_sub, map_natCast, hred,
    ZMod.coe_unitOfCoprime] at hS
  simp only [neg_neg, zpow_natCast, Units.val_pow_eq_pow_val] at hS
  have hd' : (b : ZMod p) - ((b : ZMod p) ^ e)⁻¹ ≠ 0 := by
    have := (hd.map PadicInt.toZMod).ne_zero
    rwa [map_sub, map_natCast, hred, ZMod.coe_unitOfCoprime] at this
  have h1 : (b : ZMod p) ^ (e + 1) - 1 =
      (b : ZMod p) ^ e * ((b : ZMod p) - ((b : ZMod p) ^ e)⁻¹) := by
    field_simp
    ring
  refine mul_left_cancel₀ (h1 ▸ mul_ne_zero (pow_ne_zero _ hx) hd') ?_
  rw [pow_succ_sub_one_mul_primorialBernoulli_eq hep hb, hS, h1]
  ring

/-- **The Teichmüller–Bernoulli congruence.** Let `ω : (ZMod p)ˣ →* ℤ_pˣ` lift reduction modulo
`p`, such as the Teichmüller character, and let `2 ≤ k ≤ p - 2`. The first generalized Bernoulli
number of the Dirichlet character `χ = ω^(k-1)` modulo `p` with values in `ℚ_p` is congruent to
`B_k / k` modulo `p`: `‖B_{1, χ} - B_k / k‖ < 1`. Here `B_{1, χ}` is a `p`-adic integer
(`TauCeti.exists_coe_eq_generalizedBernoulli_one`), hence so is `B_k / k`. -/
theorem norm_generalizedBernoulli_one_sub_bernoulli_div_lt_one
    (hω : ∀ a, PadicInt.toZMod (ω a : ℤ_[p]) = a) {k : ℕ} (hk : 2 ≤ k) (hkp : k + 2 ≤ p)
    {χ : DirichletCharacter ℚ_[p] p}
    (hχ : ∀ a : (ZMod p)ˣ, χ a = (((ω a ^ (k - 1) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) :
    ‖χ.generalizedBernoulli 1 - ((bernoulli k / k : ℚ) : ℚ_[p])‖ < 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 1 := ⟨k - 1, by omega⟩
  -- `χ = ω^(-i)` for the index `i = -e = 1 - k`, which is not `1` modulo `p - 1`.
  have hχ' (a : (ZMod p)ˣ) : χ a = (((ω a ^ (-(-e : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
    rw [hχ, neg_neg, zpow_natCast, Nat.add_sub_cancel]
  have hi : ¬(-e : ℤ) ≡ 1 [ZMOD (p - 1 : ℕ)] := fun hi ↦ by
    have hdvd : ((p - 1 : ℕ) : ℤ) ∣ e + 1 := by simpa [add_comm] using Int.modEq_iff_dvd.1 hi
    have := Int.le_of_dvd (by omega) hdvd
    push_cast [Nat.cast_sub hp.one_le] at this
    omega
  obtain ⟨B, hB⟩ := exists_coe_eq_generalizedBernoulli_one hω hi hχ'
  obtain ⟨B', hB', hB'D⟩ := exists_coe_eq_bernoulli_div (p := p) (e := e) (by omega)
  -- `D B = β = D B'` modulo `p`, with `D` prime to `p`.
  have heq := mul_left_cancel₀ (natCast_primorial_mul_ne_zero (by omega))
    ((natCast_primorial_mul_toZMod_eq hω (by omega) (by omega) hi hχ' hB).trans hB'D.symm)
  rw [← hB, hB', ← PadicInt.coe_sub, ← PadicInt.norm_def, PadicInt.norm_lt_one_iff_dvd,
    ← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, heq, sub_self]

end TauCeti
