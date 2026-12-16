/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cyclotomic
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Cyclotomic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Dirichlet characters as Galois characters

A Dirichlet character `ε` of level `N` with values in a commutative monoid with zero `R` is a
character of `(ℤ/N)ˣ`. Composing it with the cyclotomic character mod `N`, the action of the
absolute Galois group `G_K` on the `N`-th roots of unity, gives a character
`ε.toGalois K : G_K →* Rˣ` for every field `K` in which `N` is nonzero. Over `ℚ` this is the
Galois character attached to `ε` through `Gal(ℚ(ζ_N)/ℚ) ≅ (ℤ/N)ˣ`
(`DirichletCharacter.toGalois_apply_eq_galEquivZMod`).

The character is normalised by **arithmetic** Frobenius: for a number field `F`, at an arithmetic
Frobenius lift `σ` at a prime `Q` of `F^alg` not dividing `N`, `ε_Gal(σ) = ε(q)` where `q` is the
norm of `Q ∩ 𝓞 F`; over `ℚ` this reads `ε_Gal(Frob_p) = ε(p)`. Every complex conjugation `c` has
`ε_Gal(c) = ε(-1)`, so `ε_Gal(c) = -1` exactly when `ε` is odd.

The Galois character is unchanged by raising the level (`DirichletCharacter.toGalois_changeLevel`)
and its kernel is open. Over `ℚ` the cyclotomic character mod `N` is surjective, so a character of
level `N` is determined by its Galois character, and two characters of arbitrary levels have the
same Galois character exactly when they agree at the least common multiple of the levels; in
particular they then have the same conductor.

## Main definitions

* `DirichletCharacter.toGalois`: the Galois character `G_K →* Rˣ` of a Dirichlet character.

## Main results

* `DirichletCharacter.coe_toGalois_eq_apply_absNorm`: `ε_Gal(Frob_Q) = ε(N(Q ∩ 𝓞 F))`; over `ℚ`,
  `DirichletCharacter.coe_toGalois_eq_apply_absNorm_rat` gives `ε_Gal(Frob_p) = ε(p)` for `p ∤ N`.
* `DirichletCharacter.coe_toGalois_eq_apply_neg_one_of_isConj`: `ε_Gal(c) = ε(-1)`.
* `DirichletCharacter.toGalois_changeLevel`: invariance under change of level.
* `DirichletCharacter.isOpen_ker_toGalois`, `DirichletCharacter.continuous_toGalois`: the
  Galois character has open kernel, so it is continuous for every topology on `R`.
* `DirichletCharacter.toGalois_apply_eq_galEquivZMod`: over `ℚ`, the Galois character is `ε`
  composed with restriction to `ℚ(ζ_N)` and `IsCyclotomicExtension.Rat.galEquivZMod`.
* `DirichletCharacter.toGalois_injective`, `DirichletCharacter.toGalois_eq_toGalois_iff`,
  `DirichletCharacter.conductor_eq_of_toGalois_eq`: over `ℚ`, a Dirichlet character is
  determined by its Galois character up to change of level, and primitive characters with the
  same Galois character have the same level.

## References

* P. Deligne, *Formes modulaires et représentations de GL(2)*, in *Modular functions of one
  variable II*, Lecture Notes in Math. 349 (1973), §2.3.
* L. C. Washington, *Introduction to Cyclotomic Fields*, Chapter 3.
-/

public section

open NumberField TauCeti

namespace DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R] {N : ℕ}

section Field

variable (ε : DirichletCharacter R N) (K : Type*) [Field K] [NeZero (N : K)]

/-- The **Galois character** of a Dirichlet character `ε` of level `N`: the composite of the
cyclotomic character mod `N` of `G_K`, its action on the `N`-th roots of unity, with `ε` on
`(ℤ/N)ˣ`. Over `ℚ` it sends an arithmetic Frobenius at `p ∤ N` to `ε(p)`. -/
noncomputable def toGalois : Field.absoluteGaloisGroup K →* Rˣ :=
  ε.toUnitHom.comp (localModularCyclotomicCharacter K N)

theorem toGalois_apply (σ : Field.absoluteGaloisGroup K) :
    ε.toGalois K σ = ε.toUnitHom (localModularCyclotomicCharacter K N σ) :=
  (rfl)

/-- The value of the Galois character at `σ` is `ε` at the cyclotomic character of `σ`. -/
@[simp]
theorem coe_toGalois_apply (σ : Field.absoluteGaloisGroup K) :
    (ε.toGalois K σ : R) = ε (localModularCyclotomicCharacter K N σ) :=
  MulChar.coe_toUnitHom ε _

/-- The trivial Dirichlet character gives the trivial Galois character. -/
@[simp]
theorem toGalois_one : (1 : DirichletCharacter R N).toGalois K = 1 :=
  MonoidHom.ext fun σ ↦ Units.ext <| by simp

/-- The Galois character of a product is the product of the Galois characters. -/
@[simp]
theorem toGalois_mul (ε' : DirichletCharacter R N) :
    (ε * ε').toGalois K = ε.toGalois K * ε'.toGalois K :=
  MonoidHom.ext fun σ ↦ Units.ext <| by simp

/-- The Galois character of the inverse character is the inverse of the Galois character. -/
@[simp]
theorem toGalois_inv : ε⁻¹.toGalois K = (ε.toGalois K)⁻¹ :=
  MonoidHom.ext fun σ ↦ Units.ext <| by
    rw [coe_toGalois_apply, MulChar.inv_apply_eq_inv, ← coe_toGalois_apply, Ring.inverse_unit,
      MonoidHom.inv_apply]

/-- The Galois character is trivial on the kernel of the cyclotomic character mod `N`. -/
theorem ker_localModularCyclotomicCharacter_le_ker_toGalois :
    (localModularCyclotomicCharacter K N).ker ≤ (ε.toGalois K).ker := fun σ hσ ↦ by
  rw [MonoidHom.mem_ker, toGalois_apply, MonoidHom.mem_ker.mp hσ, map_one]

/-- The Galois character has open kernel in the Krull topology. -/
theorem isOpen_ker_toGalois :
    IsOpen ((ε.toGalois K).ker : Set (Field.absoluteGaloisGroup K)) :=
  Subgroup.isOpen_mono (ε.ker_localModularCyclotomicCharacter_le_ker_toGalois K)
    (isOpen_ker_localModularCyclotomicCharacter K N)

/-- The Galois character is continuous for the Krull topology and every topology on `R`. -/
theorem continuous_toGalois [TopologicalSpace R] : Continuous (ε.toGalois K) :=
  (ε.toGalois K).continuous_of_isOpen_ker (ε.isOpen_ker_toGalois K)

/-- **Change of level.** Raising the level of a Dirichlet character does not change its Galois
character. -/
@[simp]
theorem toGalois_changeLevel {M : ℕ} [NeZero (M : K)] (h : N ∣ M) :
    (changeLevel h ε).toGalois K = ε.toGalois K := by
  ext σ
  rw [toGalois_apply, toGalois_apply, changeLevel_toUnitHom, MonoidHom.comp_apply,
    unitsMap_localModularCyclotomicCharacter]

/-- **Complex conjugation.** Every complex conjugation `σ ∈ G_K`, for an embedding
`ι : K^alg →+* ℂ`, has `ε_Gal(σ) = ε(-1)`. -/
theorem coe_toGalois_eq_apply_neg_one_of_isConj {ι : AlgebraicClosure K →+* ℂ}
    {σ : Field.absoluteGaloisGroup K} (hσ : ComplexEmbedding.IsConj ι σ) :
    (ε.toGalois K σ : R) = ε (-1) := by
  rw [coe_toGalois_apply, localModularCyclotomicCharacter_eq_neg_one_of_isConj N hσ,
    Units.val_neg, Units.val_one]

end Field

/-- **Arithmetic Frobenius.** For a number field `F` and an arithmetic Frobenius lift `σ ∈ G_F` at
a prime `Q` of the integral closure of `𝓞 F` in `F^alg` with `N ∉ Q`, the Galois character takes
the value `ε(q)` at `σ`, where `q` is the norm of `Q ∩ 𝓞 F`. -/
theorem coe_toGalois_eq_apply_absNorm [NeZero N] (ε : DirichletCharacter R N) {F : Type*}
    [Field F] [NumberField F] {σ : Field.absoluteGaloisGroup F}
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}
    (hσ : GaloisRep.IsArithFrobAtIntegralPrime σ Q)
    (hN : (N : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q) :
    (ε.toGalois F σ : R) = ε (Ideal.absNorm (Q.under (𝓞 F))) := by
  rw [coe_toGalois_apply, GaloisRep.localModularCyclotomicCharacter_eq_absNorm N hσ hN]

section Rat

variable [NeZero N]

/-- **Arithmetic Frobenius over `ℚ`.** Let `σ ∈ G_ℚ` be an arithmetic Frobenius lift at a prime `Q`
of the integral closure of `𝓞 ℚ` in `ℚ^alg` lying over a place `v` of `ℚ` whose rational prime
`p = N(v)` does not divide `N`. Then `ε_Gal(σ) = ε(p)`. -/
theorem coe_toGalois_eq_apply_absNorm_rat (ε : DirichletCharacter R N)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)}
    {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))} (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hv : ¬Ideal.absNorm v.asIdeal ∣ N) {σ : Field.absoluteGaloisGroup ℚ}
    (hσ : GaloisRep.IsArithFrobAtIntegralPrime σ Q) :
    (ε.toGalois ℚ σ : R) = ε (Ideal.absNorm v.asIdeal) := by
  rw [ε.coe_toGalois_eq_apply_absNorm hσ (Rat.HeightOneSpectrum.natCast_notMem_of_under_eq hQv hv),
    hQv]

/-- Over `ℚ`, the Galois character of `ε` is `ε` composed with the restriction to an `N`-th
cyclotomic field `L ⊆ ℚ^alg` and the isomorphism `IsCyclotomicExtension.Rat.galEquivZMod` of
`Gal(L/ℚ)` with `(ℤ/N)ˣ`. -/
theorem toGalois_apply_eq_galEquivZMod (ε : DirichletCharacter R N) (L : Type*) [Field L]
    [NumberField L] [IsCyclotomicExtension {N} ℚ L] [Algebra L (AlgebraicClosure ℚ)] [Normal ℚ L]
    (σ : Field.absoluteGaloisGroup ℚ) :
    ε.toGalois ℚ σ =
      ε.toUnitHom (IsCyclotomicExtension.Rat.galEquivZMod N L (σ.restrictNormal L)) := by
  rw [toGalois_apply, galEquivZMod_restrictNormal]

variable (R N) in
/-- Over `ℚ`, a Dirichlet character of level `N` is determined by its Galois character, since the
cyclotomic character mod `N` of `G_ℚ` is surjective. -/
theorem toGalois_injective :
    Function.Injective fun ε : DirichletCharacter R N ↦ ε.toGalois ℚ := fun ε ε' h ↦ by
  refine (toUnitHom_inj ε ε').mp (MonoidHom.ext fun u ↦ ?_)
  obtain ⟨σ, rfl⟩ := surjective_localModularCyclotomicCharacter_rat N u
  exact DFunLike.congr_fun h σ

/-- Over `ℚ`, Dirichlet characters of levels `N` and `M` have the same Galois character exactly
when they agree after raising both levels to `lcm N M`. -/
theorem toGalois_eq_toGalois_iff {M : ℕ} [NeZero M] (ε : DirichletCharacter R N)
    (ε' : DirichletCharacter R M) :
    ε.toGalois ℚ = ε'.toGalois ℚ ↔
      changeLevel (Nat.dvd_lcm_left N M) ε = changeLevel (Nat.dvd_lcm_right N M) ε' := by
  have : NeZero (Nat.lcm N M) := ⟨Nat.lcm_ne_zero (NeZero.ne N) (NeZero.ne M)⟩
  rw [← (toGalois_injective R (Nat.lcm N M)).eq_iff, toGalois_changeLevel, toGalois_changeLevel]

/-- Over `ℚ`, Dirichlet characters with the same Galois character have the same conductor. -/
theorem conductor_eq_of_toGalois_eq {M : ℕ} [NeZero M] {ε : DirichletCharacter R N}
    {ε' : DirichletCharacter R M} (h : ε.toGalois ℚ = ε'.toGalois ℚ) :
    ε.conductor = ε'.conductor := by
  have : NeZero (Nat.lcm N M) := ⟨Nat.lcm_ne_zero (NeZero.ne N) (NeZero.ne M)⟩
  have h' := congrArg conductor ((toGalois_eq_toGalois_iff ε ε').mp h)
  rwa [conductor_changeLevel, conductor_changeLevel] at h'

/-- Over `ℚ`, primitive Dirichlet characters with the same Galois character have the same level;
by `DirichletCharacter.toGalois_injective` they are then equal. -/
theorem IsPrimitive.level_eq_of_toGalois_eq {M : ℕ} [NeZero M] {ε : DirichletCharacter R N}
    {ε' : DirichletCharacter R M} (hε : ε.IsPrimitive) (hε' : ε'.IsPrimitive)
    (h : ε.toGalois ℚ = ε'.toGalois ℚ) : N = M :=
  hε.symm.trans ((conductor_eq_of_toGalois_eq h).trans hε')

end Rat

end DirichletCharacter
