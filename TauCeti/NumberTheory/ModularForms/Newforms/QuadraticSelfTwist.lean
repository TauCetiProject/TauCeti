/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Twist
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Nebentypus
import TauCeti.NumberTheory.ModularForms.Twist.LevelOne

/-!
# Quadratic self-twists of newforms

A nonprincipal quadratic Dirichlet character is a self-twist when the good prime Fourier
coefficients are unchanged by twisting. The condition survives enlarging its modulus and
is equivalent to equality with the primitive twist as a function on the upper half-plane.
A character whose primitive twist fixes the newform has square one, since twisting multiplies the
nebentypus by its square (`HeckeRing.GL2.Newform.sq_eq_one_of_coe_primitiveTwist_eq`).
By multiplicativity and the prime-power recurrence, the coefficient condition at the primes
extends to every index coprime to the level and the modulus.

No newform of level one has a quadratic self-twist. The self-twist descends to the primitive
character `ψ` of the witness, a primitive twist being unchanged by raising the modulus. The twist
of `f` by `1 - ψ` then vanishes, and at the cusp `0` this forces `a₁(f) = 0`
(`CuspForm.qExpansion_coeff_one_eq_zero_of_isPrimitive_of_mul_coeff_eq`), which a newform does
not satisfy.

## References

* J. Newton, J. A. Thorne, [*Symmetric power functoriality for holomorphic modular forms,
  II*](https://pmihes.centre-mersenne.org/item/10.1007/s10240-021-00126-4.pdf), p. 2, footnote 1.
* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*,
  Invent. Math. 48 (1978), 221–243, §3.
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

/-- **The self-twist condition at every good index.** If `ψ` is a quadratic self-twist of `f`,
then `aₙ(f) ψ(n) = aₙ(f)` for every `n` coprime to `N M`, not only for the primes. -/
theorem coeff_mul_eq_of_coprime (hψ : f.IsQuadraticSelfTwist ψ) {n : ℕ}
    (hn : n.Coprime (N * M)) :
    (qExpansion 1 f.toCuspForm).coeff n * ψ n = (qExpansion 1 f.toCuspForm).coeff n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [f.qExpansion_coeff_zero]
  | one => simp
  | prime_pow p e hp he =>
    have hpNM : p.Coprime (N * M) := (Nat.coprime_pow_left_iff he _ _).1 hn
    have hψp : ψ p ^ 2 = 1 := by
      have hu : IsUnit (p : ZMod M) :=
        (ZMod.isUnit_iff_coprime p M).2 (hpNM.coprime_dvd_right (dvd_mul_left M N))
      rw [← MulChar.pow_apply' ψ two_ne_zero, hψ.sq_eq_one, MulChar.one_apply hu]
    suffices ∀ r, (qExpansion 1 f.toCuspForm).coeff (p ^ r) * ψ p ^ r =
        (qExpansion 1 f.toCuspForm).coeff (p ^ r) by
      simpa [Nat.cast_pow, map_pow] using this e
    -- the recurrence `a_{p^{r+2}} = a_p a_{p^{r+1}} - χ(p) p^{k-1} a_{p^r}` preserves the
    -- condition, since `ψ(p)² = 1`
    intro r
    induction r using Nat.twoStepInduction with
    | zero => simp
    | one => simpa using hψ.coeff_mul_eq p hp hpNM
    | more r ih0 ih1 =>
      have hrec := f.toEigenformAwayFromLevel.qExpansion_coeff_prime_pow_add_two f.isNorm
        (p := ⟨p, hp.pos⟩) hp (hpNM.coprime_dvd_right (dvd_mul_right N M)) r
      simp only [PNat.mk_coe] at hrec
      obtain ⟨c, hc⟩ : ∃ c, (qExpansion 1 f.toCuspForm).coeff (p ^ (r + 2)) =
          (qExpansion 1 f.toCuspForm).coeff p * (qExpansion 1 f.toCuspForm).coeff (p ^ (r + 1)) -
            c * (qExpansion 1 f.toCuspForm).coeff (p ^ r) := ⟨_, hrec⟩
      rw [hc]
      linear_combination ((qExpansion 1 f.toCuspForm).coeff (p ^ (r + 1)) * ψ p ^ (r + 1)) *
          hψ.coeff_mul_eq p hp hpNM +
        (qExpansion 1 f.toCuspForm).coeff p * ih1 - c * ψ p ^ 2 * ih0 -
        c * (qExpansion 1 f.toCuspForm).coeff (p ^ r) * hψp
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨haNM, hbNM⟩ := Nat.coprime_mul_iff_left.1 hn
    have hmul := f.toEigenformAwayFromLevel.qExpansion_coeff_mul f.isNorm
      (m := ⟨a, by omega⟩) (n := ⟨b, by omega⟩) hab
      (haNM.coprime_dvd_right (dvd_mul_right N M)) (hbNM.coprime_dvd_right (dvd_mul_right N M))
    simp only [PNat.mk_coe] at hmul
    rw [hmul, Nat.cast_mul, map_mul]
    linear_combination ((qExpansion 1 f.toCuspForm).coeff b * ψ b) * iha haNM +
      (qExpansion 1 f.toCuspForm).coeff a * ihb hbNM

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

/-- **Self-twists are quadratic.** If the primitive twist of `f` by `ψ` is `f`, then `ψ² = 1`:
twisting by `ψ` multiplies the nebentypus by `ψ²`. -/
theorem sq_eq_one_of_coe_primitiveTwist_eq [NeZero M]
    (h : ⇑(f.primitiveTwist ψ).toCuspForm = ⇑f.toCuspForm) : ψ ^ 2 = 1 := by
  set P := f.primitiveTwistLevel ψ
  have hPL : P ∣ P * N * M := Dvd.intro (N * M) (by ring)
  have hNL : N ∣ P * N * M := Dvd.intro (P * M) (by ring)
  have hML : M ∣ P * N * M := Dvd.intro_left _ rfl
  have hχ := χ_comp_unitsMap_eq_of_forall_notMem_qExpansion_coeff_eq (f.primitiveTwist ψ) f hPL
    hNL (S := ∅) fun n _ _ ↦ by rw [h]
  rw [primitiveTwist_χ_comp_unitsMap f ψ hPL hNL hML] at hχ
  ext u
  obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective hML u
  have hv := DFunLike.congr_fun hχ v
  rw [MonoidHom.mul_apply, mul_eq_left] at hv
  simpa [pow_two] using congrArg Units.val hv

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

/-- **A newform of level one has no quadratic self-twist.** -/
theorem not_hasQuadraticSelfTwist {k : ℤ} (f : Newform 1 k) : ¬f.HasQuadraticSelfTwist := by
  -- a witness `ψ` descends to its primitive character, which is again a quadratic self-twist
  -- since raising the modulus does not change the primitive twist; then `a₁(f) = 0`
  rintro ⟨M, hM, ψ, hψ⟩
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have hch := ψ.changeLevel_primitiveCharacter
  have h1 : ψ.primitiveCharacter ≠ 1 := fun h ↦ hψ.ne_one (by rw [← hch, h, map_one])
  have h2 : ψ.primitiveCharacter ^ 2 = 1 :=
    DirichletCharacter.changeLevel_injective ψ.conductor_dvd_level
      (by rw [map_pow, hch, hψ.sq_eq_one, map_one])
  have hψ₀ : f.IsQuadraticSelfTwist ψ.primitiveCharacter :=
    (isQuadraticSelfTwist_iff_coe_primitiveTwist_eq h1 h2).2 (by
      rw [← coe_primitiveTwist_changeLevel f _ ψ.conductor_dvd_level, hch]
      exact hψ.coe_primitiveTwist)
  have ha₁ := CuspForm.qExpansion_coeff_one_eq_zero_of_isPrimitive_of_mul_coeff_eq
    f.toCuspForm ψ.primitiveCharacter_isPrimitive h1 fun n hn ↦ by
      rw [mul_comm]
      exact hψ₀.coeff_mul_eq_of_coprime (by rwa [one_mul])
  exact one_ne_zero (f.isNorm.symm.trans ha₁)

end HeckeRing.GL2.Newform
