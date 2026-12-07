/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Twist
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Quadratic self-twists of newforms

A nonprincipal quadratic Dirichlet character is a self-twist when the good prime Fourier
coefficients are unchanged by twisting. The condition survives enlarging its modulus and
is equivalent to equality with the primitive twist as a function on the upper half-plane.

## References

* J. Newton, J. A. Thorne, [*Symmetric power functoriality for holomorphic modular forms,
  II*](https://pmihes.centre-mersenne.org/item/10.1007/s10240-021-00126-4.pdf), p. 2, footnote 1.
-/

public section

open UpperHalfPlane ZMod

namespace HeckeRing.GL2.Newform

variable {N M L : ℕ} [NeZero N] {k : ℤ}

/-- A nonprincipal Dirichlet character of square one that fixes every prime coefficient
away from the product of the level and the character's modulus. -/
structure IsQuadraticSelfTwist (f : Newform N k) (ψ : DirichletCharacter ℂ M) : Prop where
  /-- The character is not principal. -/
  ne_one : ψ ≠ 1
  /-- The character has square one. -/
  sq_eq_one : ψ ^ 2 = 1
  /-- The prime Fourier coefficients at the common good primes are fixed. -/
  coeff_mul_eq (p : ℕ) (hp : p.Prime) (hpNM : p.Coprime (N * M)) :
    (qExpansion 1 f.toCuspForm).coeff p * ψ p = (qExpansion 1 f.toCuspForm).coeff p

/-- A newform has a quadratic self-twist if a character at some positive modulus witnesses
the coefficient condition. -/
def HasQuadraticSelfTwist (f : Newform N k) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∃ ψ : DirichletCharacter ℂ M, f.IsQuadraticSelfTwist ψ

/-- A quadratic self-twist is witnessed by a Dirichlet character at a positive modulus. -/
theorem hasQuadraticSelfTwist_iff (f : Newform N k) :
    f.HasQuadraticSelfTwist ↔ ∃ M : ℕ, 0 < M ∧
      ∃ ψ : DirichletCharacter ℂ M, f.IsQuadraticSelfTwist ψ :=
  Iff.rfl

variable {f : Newform N k} {ψ : DirichletCharacter ℂ M}

namespace IsQuadraticSelfTwist

/-- Inflating a quadratic self-twist to a nonzero multiple of its modulus preserves the
coefficient condition at the primes still coprime to the new modulus. -/
theorem changeLevel [NeZero L] (hML : M ∣ L) (hψ : f.IsQuadraticSelfTwist ψ) :
    f.IsQuadraticSelfTwist (DirichletCharacter.changeLevel hML ψ) where
  ne_one := fun h ↦ hψ.ne_one ((DirichletCharacter.changeLevel_eq_one_iff hML).1 h)
  sq_eq_one := by rw [← map_pow, hψ.sq_eq_one, map_one]
  coeff_mul_eq p hp hpNL := by
    have hpL : p.Coprime L := hpNL.of_dvd_right (dvd_mul_left L N)
    have hpNM : p.Coprime (N * M) := hpNL.of_dvd_right (Nat.mul_dvd_mul_left N hML)
    rw [DirichletCharacter.changeLevel_natCast_of_coprime hML ψ hpL]
    exact hψ.coeff_mul_eq p hp hpNM

/-- The coefficient condition yields a quadratic self-twist at any positive witness modulus. -/
theorem hasQuadraticSelfTwist (hψ : f.IsQuadraticSelfTwist ψ) (hM : 0 < M) :
    f.HasQuadraticSelfTwist :=
  (hasQuadraticSelfTwist_iff f).2 ⟨M, hM, ψ, hψ⟩

private theorem primitiveTwistLevel_eq_and_coe_primitiveTwist
    [NeZero M] (hψ : f.IsQuadraticSelfTwist ψ) :
    f.primitiveTwistLevel ψ = N ∧ ⇑(f.primitiveTwist ψ).toCuspForm = ⇑f.toCuspForm := by
  let : NeZero (N * M) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne M)⟩
  have hu : ψ.toUnitHom ^ 2 = 1 := by
    rw [MulChar.toUnitHom_eq, ← MulChar.mulEquivToUnitHom_apply, ← map_pow,
      hψ.sq_eq_one, map_one]
  have h := f.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist ψ f
    (dvd_mul_right N M) (dvd_mul_right N M) (dvd_mul_left M N)
    (S := ∅) ?_ (fun p hp hcop _ ↦ by
      rw [mul_comm]
      exact (hψ.coeff_mul_eq p hp hcop).symm)
  · exact ⟨h.1.symm, h.2.symm⟩
  · ext u
    have he := DFunLike.congr_fun hu (unitsMap (dvd_mul_left M N) u)
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.comp_apply,
      MonoidHom.one_apply] at he ⊢
    rw [he, mul_one]

/-- The primitive twist by a quadratic self-twist has the original level. -/
theorem primitiveTwistLevel_eq [NeZero M] (hψ : f.IsQuadraticSelfTwist ψ) :
    f.primitiveTwistLevel ψ = N :=
  (primitiveTwistLevel_eq_and_coe_primitiveTwist hψ).1

/-- The primitive twist by a quadratic self-twist has the original holomorphic function. -/
theorem coe_primitiveTwist [NeZero M] (hψ : f.IsQuadraticSelfTwist ψ) :
    ⇑(f.primitiveTwist ψ).toCuspForm = ⇑f.toCuspForm :=
  (primitiveTwistLevel_eq_and_coe_primitiveTwist hψ).2

end IsQuadraticSelfTwist

/-- A nonprincipal quadratic character witnesses self-twisting exactly when its primitive twist
has the same underlying function. -/
theorem isQuadraticSelfTwist_iff_coe_primitiveTwist_eq [NeZero M]
    (hψ : ψ ≠ 1) (hψ₂ : ψ ^ 2 = 1) :
    f.IsQuadraticSelfTwist ψ ↔ ⇑(f.primitiveTwist ψ).toCuspForm = ⇑f.toCuspForm := by
  refine ⟨fun h ↦ h.coe_primitiveTwist, fun h ↦ ⟨hψ, hψ₂, ?_⟩⟩
  intro p hp hcop
  have hq := f.qExpansion_coeff_primitiveTwist ψ hp
    (hcop.of_dvd_right (dvd_mul_right N M)) (hcop.of_dvd_right (dvd_mul_left M N))
  have he := congrArg (fun F : ℍ → ℂ ↦ (qExpansion 1 F).coeff p) h
  rw [he, mul_comm] at hq
  exact hq.symm

/-- Existence of a quadratic self-twist is equivalent to having a nonprincipal quadratic
primitive twist fixing the underlying holomorphic function. -/
theorem hasQuadraticSelfTwist_iff_exists_coe_primitiveTwist_eq (f : Newform N k) :
    f.HasQuadraticSelfTwist ↔
      ∃ (M : ℕ) (hM : 0 < M) (ψ : DirichletCharacter ℂ M), ψ ≠ 1 ∧ ψ ^ 2 = 1 ∧
        let : NeZero M := ⟨hM.ne'⟩
        ⇑(f.primitiveTwist ψ).toCuspForm = ⇑f.toCuspForm := by
  constructor
  · intro h
    obtain ⟨M, hM, ψ, hψ⟩ := (hasQuadraticSelfTwist_iff f).1 h
    let : NeZero M := ⟨hM.ne'⟩
    exact ⟨M, hM, ψ, hψ.ne_one, hψ.sq_eq_one,
      hψ.coe_primitiveTwist⟩
  · rintro ⟨M, hM, ψ, hψ, hψ₂, h⟩
    let : NeZero M := ⟨hM.ne'⟩
    exact ((isQuadraticSelfTwist_iff_coe_primitiveTwist_eq hψ hψ₂).2 h).hasQuadraticSelfTwist hM

end HeckeRing.GL2.Newform
