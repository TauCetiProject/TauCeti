/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Reduced
public import TauCeti.NumberTheory.ModularForms.Newforms.Twist
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.NumberTheory.DirichletCharacter.CoprimeLevel
import TauCeti.NumberTheory.DirichletCharacter.PrimePowerModulus

/-!
# Twists of newforms by characters of `ℓ`-power order

Let `f` be a newform of level `N` and nebentypus `χ`, and let `ψ` be a Dirichlet character
modulo `M` with `ψ^(ℓ^a) = 1`. The primitive twist `g` of `f` by `ψ`
(`HeckeRing.GL2.Newform.primitiveTwist`) has, at every prime `p ∤ N M`,

`a_p(g) = ψ(p) a_p(f)` and `χ_g(p) = χ(p) ψ(p)²`

(`HeckeRing.GL2.Newform.qExpansion_coeff_primitiveTwist`,
`HeckeRing.GL2.Newform.ofUnitHom_primitiveTwist_χ_natCast`).

The values of `ψ` are algebraic integers whose `ℓ^a`-th powers are `1`, so they reduce to `1`
under every ring homomorphism from the algebraic integers `integralClosure ℤ ℂ` to a reduced
ring of exponential characteristic `ℓ`. Hence `f` and `g` have the same reductions of both
Frobenius coordinates `a_p` and `χ(p) p^(k-1)` at every prime `p ∤ N M`: twisting by a
character of `ℓ`-power order does not change the residual eigensystem, although it changes the
characteristic-zero nebentypus by `ψ²`.

This is the first step of Ribet's removal of coefficient-prime level. Let `ℓ` be an odd prime,
`ℓ ∤ N` and `r ≥ 1`. The `ℓ`-component of the nebentypus of a newform `f` of level `N ℓ^r` is
`η ω` with `η` of order dividing `ℓ^(r-1)` and `ω` a character modulo `ℓ`
(`DirichletCharacter.exists_pow_eq_one_and_eq_mul_changeLevel`). Twisting by the square root
`ψ = η^((ℓ^(r-1) - 1) / 2)` of `η⁻¹`, again of order dividing `ℓ^(r-1)`, gives a newform of
level dividing `N ℓ^(2r)` whose nebentypus, read at `N ℓ^(2r)`, is pulled back from modulus
`N ℓ`; that is, it is a form on `Γ₀(N ℓ^(2r)) ∩ Γ₁(N ℓ)`. Its residual eigensystem is that
of `f`.

## Main results

* `HeckeRing.GL2.Newform.exists_qExpansion_coeff_primitiveTwist_eq_and_map_eq`: the residual
  Hecke eigenvalues of the twist by a character of `ℓ`-power order.
* `HeckeRing.GL2.Newform.exists_ofUnitHom_primitiveTwist_χ_eq_and_map_eq`: the residual
  nebentypus of the twist by a character of `ℓ`-power order.
* `HeckeRing.GL2.Newform.exists_pow_eq_one_and_factorsThrough_primitiveTwist`: the twist of a
  newform of level `N ℓ^r` by a character of `ℓ`-power order modulo `ℓ^r` that moves its
  nebentypus to modulus `N ℓ`.

## References

* K. A. Ribet, *Report on mod ℓ representations of Gal(Qbar/Q)*, in *Motives*, Proc. Sympos.
  Pure Math. 55 (1994), proof of Theorem 2.1, Step 1.
-/

public section

namespace HeckeRing.GL2.Newform

open UpperHalfPlane

variable {M N : ℕ} [NeZero N] {k : ℤ}

variable {F : Type*} [CommRing F] [IsReduced F] {ℓ : ℕ} [ExpChar F ℓ]

/-- A value of a character of `ℓ`-power order at a unit is an algebraic integer reducing to `1`
in a reduced ring of exponential characteristic `ℓ`. -/
private theorem exists_coe_eq_apply_and_map_eq_one {ψ : DirichletCharacter ℂ M} {a : ℕ}
    (hψ : ψ ^ ℓ ^ a = 1) (red : integralClosure ℤ ℂ →+* F) {n : ℕ} (hnM : n.Coprime M) :
    ∃ z : integralClosure ℤ ℂ, (z : ℂ) = ψ n ∧ red z = 1 := by
  have hℓ : 0 < ℓ ^ a := pow_pos (expChar_pos F ℓ) a
  have hpow : ψ n ^ ℓ ^ a = 1 := by
    rw [← ZMod.coe_unitOfCoprime n hnM, ← MulChar.pow_apply_coe, hψ, MulChar.one_apply_coe]
  set z : integralClosure ℤ ℂ :=
    ⟨ψ n, (mem_integralClosure_iff ℤ ℂ).mpr (IsIntegral.of_pow hℓ (hpow ▸ isIntegral_one))⟩
  have hz : z ^ ℓ ^ a = 1 := Subtype.ext hpow
  refine ⟨z, rfl, iterateFrobenius_inj F ℓ a ?_⟩
  rw [map_one, iterateFrobenius_def, ← map_pow, hz, map_one]

/-- **Twisting by a character of `ℓ`-power order keeps the residual Hecke eigenvalues.** Let
`ψ^(ℓ^a) = 1` and let `red` be a ring homomorphism from the algebraic integers to a reduced ring
of exponential characteristic `ℓ`. At a prime `p ∤ N M`, an algebraic integer `x` with value
`a_p(f)` gives an algebraic integer with value `a_p` of the primitive twist of `f` by `ψ` and
with the same reduction. -/
theorem exists_qExpansion_coeff_primitiveTwist_eq_and_map_eq [NeZero M] (f : Newform N k)
    {ψ : DirichletCharacter ℂ M} {a : ℕ} (hψ : ψ ^ ℓ ^ a = 1) (red : integralClosure ℤ ℂ →+* F)
    {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) (hpM : p.Coprime M) {x : integralClosure ℤ ℂ}
    (hx : (x : ℂ) = (qExpansion 1 f.toCuspForm).coeff p) :
    ∃ y : integralClosure ℤ ℂ,
      (y : ℂ) = (qExpansion 1 (f.primitiveTwist ψ).toCuspForm).coeff p ∧ red y = red x := by
  obtain ⟨z, hz, hz1⟩ := exists_coe_eq_apply_and_map_eq_one hψ red hpM
  refine ⟨z * x, ?_, by rw [map_mul, hz1, one_mul]⟩
  rw [f.qExpansion_coeff_primitiveTwist ψ hp hpN hpM, MulMemClass.coe_mul, hz, hx]

/-- **Twisting by a character of `ℓ`-power order keeps the residual nebentypus.** Let
`ψ^(ℓ^a) = 1` and let `red` be a ring homomorphism from the algebraic integers to a reduced ring
of exponential characteristic `ℓ`. At `n` coprime to `N M`, an algebraic integer `x` with value
`χ(n)`, for `χ` the nebentypus of `f`, gives an algebraic integer with value the nebentypus at
`n` of the primitive twist of `f` by `ψ` and with the same reduction. -/
theorem exists_ofUnitHom_primitiveTwist_χ_eq_and_map_eq [NeZero M] (f : Newform N k)
    {ψ : DirichletCharacter ℂ M} {a : ℕ} (hψ : ψ ^ ℓ ^ a = 1) (red : integralClosure ℤ ℂ →+* F)
    {n : ℕ} (hnN : n.Coprime N) (hnM : n.Coprime M) {x : integralClosure ℤ ℂ}
    (hx : (x : ℂ) = MulChar.ofUnitHom f.χ (n : ZMod N)) :
    ∃ y : integralClosure ℤ ℂ,
      (y : ℂ) = MulChar.ofUnitHom (f.primitiveTwist ψ).χ (n : ZMod (f.primitiveTwistLevel ψ)) ∧
        red y = red x := by
  obtain ⟨z, hz, hz1⟩ := exists_coe_eq_apply_and_map_eq_one hψ red hnM
  refine ⟨x * z ^ 2, ?_, by rw [map_mul, map_pow, hz1, one_pow, mul_one]⟩
  rw [f.ofUnitHom_primitiveTwist_χ_natCast ψ hnN hnM, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    hz, hx]

/-- **Ribet's first character normalization.** Let `ℓ` be an odd prime, `r ≠ 0` and `N` prime
to `ℓ`. For a newform `f` of level `N ℓ^r` there is a character `ψ` modulo `ℓ^r` with
`ψ^(ℓ^(r-1)) = 1` such that the primitive twist of `f` by `ψ` has level dividing `N ℓ^(2r)`,
and its nebentypus, read at level `N ℓ^(2r)`, factors through modulus `N ℓ`. Since `ψ` has
`ℓ`-power order, the twist has the residual eigensystem of `f`
(`HeckeRing.GL2.Newform.exists_qExpansion_coeff_primitiveTwist_eq_and_map_eq`,
`HeckeRing.GL2.Newform.exists_ofUnitHom_primitiveTwist_χ_eq_and_map_eq`). -/
theorem exists_pow_eq_one_and_factorsThrough_primitiveTwist {ℓ r : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓodd : Odd ℓ) (hr : r ≠ 0) (hN : N.Coprime ℓ) (f : Newform (N * ℓ ^ r) k) :
    ∃ ψ : DirichletCharacter ℂ (ℓ ^ r), ψ ^ ℓ ^ (r - 1) = 1 ∧
      ∃ hL : f.primitiveTwistLevel ψ ∣ N * ℓ ^ (2 * r),
        DirichletCharacter.FactorsThrough
          (MulChar.ofUnitHom ((f.primitiveTwist ψ).χ.comp (ZMod.unitsMap hL))) (N * ℓ) := by
  have hcop : N.Coprime (ℓ ^ r) := hN.pow_right r
  -- split the nebentypus into its tame part `ε` and its `ℓ`-part `η ω`
  obtain ⟨⟨ε, χℓ⟩, hχ⟩ :
      ∃ e, DirichletCharacter.coprimeLevelEquiv hcop e = MulChar.ofUnitHom f.χ :=
    ⟨_, MulEquiv.apply_symm_apply _ _⟩
  rw [DirichletCharacter.coprimeLevelEquiv_apply] at hχ
  obtain ⟨η, ω, hη, rfl⟩ :=
    DirichletCharacter.exists_pow_eq_one_and_eq_mul_changeLevel hℓ.out hr χℓ
  -- twist by the square root `ψ = η^((ℓ^(r-1) - 1) / 2)` of `η⁻¹`, using that `ℓ^(r-1)` is odd
  set ψ := η ^ (ℓ ^ (r - 1) / 2)
  have hψ : ψ ^ ℓ ^ (r - 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hη, one_pow]
  have hψ2 : ψ ^ 2 = η⁻¹ := by
    rw [← pow_mul, eq_inv_iff_mul_eq_one, ← pow_succ,
      Nat.div_two_mul_two_add_one_of_odd (hℓodd.pow), hη]
  have hNL : N * ℓ ^ r ∣ N * ℓ ^ (2 * r) := mul_dvd_mul_left N (pow_dvd_pow ℓ (by omega))
  have hML : ℓ ^ r ∣ N * ℓ ^ (2 * r) := (dvd_mul_left _ N).trans hNL
  have hL : f.primitiveTwistLevel ψ ∣ N * ℓ ^ (2 * r) := by
    refine f.primitiveTwistLevel_dvd ψ hNL ?_ ?_
    · rw [two_mul, pow_add]
      exact dvd_mul_left _ N
    · refine (mul_dvd_mul_left (ℓ ^ r) ((DirichletCharacter.conductor_dvd_level _).trans
        (Nat.lcm_dvd dvd_rfl (dvd_mul_left _ N)))).trans (dvd_of_eq ?_)
      rw [two_mul, pow_add]
      ring
  -- read at `N ℓ^(2r)`, the nebentypus of the twist is `χ ψ² = ε ω`
  have key : MulChar.ofUnitHom ((f.primitiveTwist ψ).χ.comp (ZMod.unitsMap hL)) =
      DirichletCharacter.changeLevel hNL (MulChar.ofUnitHom f.χ) *
        DirichletCharacter.changeLevel hML ψ ^ 2 := by
    rw [f.primitiveTwist_χ_comp_unitsMap ψ hL hNL hML]
    ext u
    simp [DirichletCharacter.changeLevel_def, MulChar.pow_apply_coe]
  refine ⟨ψ, hψ, hL, mul_dvd_mul_left N (dvd_pow_self ℓ (by omega)),
    DirichletCharacter.changeLevel (dvd_mul_right N ℓ) ε *
      DirichletCharacter.changeLevel (dvd_mul_left ℓ N) ω, ?_⟩
  rw [key, ← hχ, ← map_pow, hψ2]
  simp only [map_mul, map_inv, ← DirichletCharacter.changeLevel_trans]
  -- the two copies of `η` are read at `N ℓ^(2r)` through different divisibility proofs
  rw [mul_assoc, mul_inv_cancel_comm]

end HeckeRing.GL2.Newform
