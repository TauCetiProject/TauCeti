/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Bundle
public import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate
public import TauCeti.NumberTheory.ModularForms.Twist.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient
import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import TauCeti.NumberTheory.ModularForms.Newforms.PeterssonAdjoint
import TauCeti.NumberTheory.ModularForms.Newforms.RingEigenvalue
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Basic
import TauCeti.NumberTheory.ModularForms.Twist.Hecke

/-!
# The primitive associate of a twisted newform

Let `f` be a newform of level `N` and nebentypus `χ`, and let `ψ` be a Dirichlet character
modulo `M`. For a level `L` divisible by `N`, `M · cond(χψ)` and `M²`, where `cond(χψ)` is the
conductor of the product of `χ` and `ψ` at the common modulus (a level of Atkin–Li; every common
multiple of `N M` and `M²` is one), the twist `f ⊗ ψ` is a cusp form in `S_k(Γ₁(L), χψ²)` with
`q`-expansion `∑ ψ(n) aₙ(f) qⁿ` (`CuspForm.twistCharSpace`). At a prime `p ∤ L` it is a
`T_p`-eigenvector with eigenvalue `ψ(p) a_p(f)` (`CuspForm.heckeTCuspNat_twistCharSpace_eq_smul`),
and its first coefficient is `ψ(1) a₁(f) = 1`. So the twist is a nonzero good Hecke eigenform at
level `L`, and the existence of the newform associated with an eigenform gives a newform `g`
of some level dividing `L`, with nebentypus inducing `χψ²`, such that

`a_p(g) = ψ(p) a_p(f)` at every prime `p ∤ L`.

This `g` is the *primitive associate* of `f ⊗ ψ`. By strong multiplicity one across levels
(`HeckeRing.GL2.Newform.level_eq_and_coe_eq_of_comp_unitsMap_eq`) it is unique, together with its
level, and it does not depend on `L`. This file names it `primitiveTwist f ψ`, the **primitive
twist** of `f` by `ψ`, of level `primitiveTwistLevel f ψ`, and characterizes it: its level
divides every admissible `L`, in particular the level of Atkin–Li `lcm(N, M · cond(χψ), M²)`,
its nebentypus read at `L` is `χψ²`, its coefficients at the primes `p ∤ N M` are
`ψ(p) a_p(f)`, and every newform with these properties is it. Since
different levels are different types, newforms of possibly different levels are compared as
functions on the upper half-plane; at a fixed level this is equality of newforms
(`HeckeRing.GL2.Newform.ext`).

The uniqueness gives the basic algebra of twisting: twisting by a trivial character returns
`f`, raising the modulus of `ψ` does not change the twist, and twisting by `ψ` and then by `ψ'`
is twisting by `ψψ'`, read at any common multiple of their moduli, so twisting by `ψ⁻¹` undoes
twisting by `ψ`. For characters identified with the primitive characters inducing them
(`TauCeti.PrimitiveDirichletCharacter`), twisting twice is twisting by the product in their group.
The exact level of the primitive twist is not determined here.

Twisting interacts with the conjugate newform `f_ρ`, whose coefficients are the complex conjugates
of those of `f` and whose nebentypus is `χ⁻¹`. At a prime `p ∤ N`, `a_p = χ(p) conj a_p`, so the
primitive twist of `f` by `χ⁻¹` is `f_ρ`: every newform equals its conjugate up to a primitive
twist. Likewise the twist of `f_ρ` by `ψ` is the conjugate of the twist of `f` by `ψ⁻¹`.

## Main definitions

* `HeckeRing.GL2.Newform.primitiveTwist`: the primitive twist of a newform by a Dirichlet
  character, of level `HeckeRing.GL2.Newform.primitiveTwistLevel`.

## Main results

* `HeckeRing.GL2.Newform.exists_newform_qExpansion_coeff_prime_eq_twist`: the existence of the
  primitive associate of `f ⊗ ψ`, with its nebentypus and its coefficients at the primes
  `p ∤ L`.
* `HeckeRing.GL2.Newform.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist`: its uniqueness,
  with its level, against agreement at all but finitely many primes `p ∤ L`.
* `HeckeRing.GL2.Newform.primitiveTwistLevel_dvd`,
  `HeckeRing.GL2.Newform.primitiveTwist_χ_comp_unitsMap`,
  `HeckeRing.GL2.Newform.qExpansion_coeff_primitiveTwist`: the level, the nebentypus and the
  good-prime coefficients of the primitive twist.
* `HeckeRing.GL2.Newform.ofUnitHom_primitiveTwist_χ_natCast`: the nebentypus of the primitive
  twist at an integer `n` coprime to `N` and `M` is `χ(n) ψ(n)²`.
* `HeckeRing.GL2.Newform.qExpansion_coeff_primitiveTwist_of_coprime`: at every index coprime
  to `N M`, the primitive twist has the same coefficient as the direct twist.
* `HeckeRing.GL2.Newform.primitiveTwistLevel_dvd_lcm`: the level of the primitive twist divides
  the level of Atkin–Li `lcm(N, M · cond(χψ), M²)`.
* `HeckeRing.GL2.Newform.coe_primitiveTwist_one`,
  `HeckeRing.GL2.Newform.coe_primitiveTwist_changeLevel`,
  `HeckeRing.GL2.Newform.coe_primitiveTwist_primitiveTwist_of_dvd`,
  `HeckeRing.GL2.Newform.coe_primitiveTwist_primitiveTwist`,
  `HeckeRing.GL2.Newform.coe_primitiveTwist_primitiveTwist_inv`: twisting by a trivial character,
  by a character of raised modulus, by a product of characters of possibly different moduli, and
  back by the inverse character, with the corresponding level identities.
* `HeckeRing.GL2.Newform.coe_primitiveTwist_character_of`,
  `HeckeRing.GL2.Newform.coe_primitiveTwist_primitiveTwist_character`: twisting by a character is
  twisting by its primitive character, and twisting twice is twisting by the product in the group
  of primitive characters.
* `HeckeRing.GL2.Newform.qExpansion_coeff_eq_zero_of_coe_primitiveTwist_eq`: a newform that is its
  own primitive twist by `ψ` has `a_p = 0` at every good prime `p` with `ψ(p) ≠ 1`.
* `HeckeRing.GL2.Newform.coe_primitiveTwist_dirichletLift_inv`: the primitive twist of `f` by the
  inverse of its nebentypus is the conjugate newform `f_ρ`.
* `HeckeRing.GL2.Newform.coe_primitiveTwist_conj`: the primitive twist of `f_ρ` by `ψ` is the
  conjugate of the primitive twist of `f` by `ψ⁻¹`.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*,
  Invent. Math. 48 (1978).
* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Proposition 5.8.4.
* [T. Miyake, *Modular forms*][miyake1989], Theorem 4.6.19, for the uniqueness across levels.
* K. A. Ribet, *Twists of modular forms and endomorphisms of abelian varieties*, Math. Ann. 253
  (1980), for complex conjugation as the inner twist by the inverse nebentypus.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup ZMod

open scoped MatrixGroups

namespace HeckeRing.GL2.Newform

variable {M N L : ℕ} [NeZero N] {k : ℤ}

-- Bundle the direct twist at an Atkin–Li level, before passing to the primitive associate.
private theorem exists_eigenformAwayFromLevel_twist [NeZero L] (f : Newform N k)
    (ψ : DirichletCharacter ℂ M) (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom f.χ) ψ).conductor ∣ L) :
    ∃ F : EigenformAwayFromLevel L k,
      F.χ = f.χ.comp (unitsMap hNL) * (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2 ∧
      ∀ (n : ℕ+) (hn : Nat.Coprime (n : ℕ) L),
        F.eigenvalue n hn = ψ n * (qExpansion 1 f.toCuspForm).coeff n := by
  have : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd hML)
  have h₁ := CuspForm.qExpansion_twistCharSpace_coeff ψ hNL hML hcL
    ⟨f.toCuspForm, f.mem_charSpace⟩ 1
  simp only [Nat.cast_one, map_one, f.qExpansion_coeff_one, mul_one] at h₁
  have hF0 : (CuspForm.twistCharSpace ψ hNL hML hcL ⟨f.toCuspForm, f.mem_charSpace⟩ :
      CuspForm ((Gamma1 L).map (mapGL ℝ)) k) ≠ 0 := fun h ↦ by
    rw [h] at h₁
    simp [UpperHalfPlane.qExpansion_zero] at h₁
  refine ⟨EigenformAwayFromLevel.ofForallPrime
    (CuspForm.twistCharSpace ψ hNL hML hcL ⟨f.toCuspForm, f.mem_charSpace⟩).property hF0
    (fun p hp hpL ↦ ?_), EigenformAwayFromLevel.ofForallPrime_χ _ _ _, ?_⟩
  · have : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨ψ p * f.eigenvalue ⟨p, hp.pos⟩ (hpL.coprime_dvd_right hNL), ?_⟩
    rw [← heckeTCompositeGamma0_prime L hp]
    exact heckeRingHomCuspCharSpace_heckeTCompositeGamma0_eq_smul_of_heckeTCuspNat_eq_smul hp
      (CuspForm.heckeTCuspNat_twistCharSpace_eq_smul ψ hNL hML hcL _ hp hpL
        (f.heckeTCuspNat_eq_eigenvalue_smul hp (hpL.coprime_dvd_right hNL)))
  · intro n hn
    rw [← EigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue _ _ n hn,
      EigenformAwayFromLevel.ofForallPrime_toCuspForm, CuspForm.qExpansion_twistCharSpace_coeff]
    rw [EigenformAwayFromLevel.ofForallPrime_toCuspForm]
    exact h₁

-- Keep the direct twist alongside its primitive associate to compare good eigenvalues.
private theorem exists_newform_and_eigenform_twist [NeZero L] (f : Newform N k)
    (ψ : DirichletCharacter ℂ M) (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom f.χ) ψ).conductor ∣ L) :
    ∃ (R : ℕ) (_ : NeZero R) (hR : R ∣ L) (g : Newform R k),
      g.χ.comp (unitsMap hR) = f.χ.comp (unitsMap hNL) *
        (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2 ∧
      (∀ p : ℕ, p.Prime → p.Coprime L →
        (qExpansion 1 g.toCuspForm).coeff p = ψ p * (qExpansion 1 f.toCuspForm).coeff p) ∧
      ∃ F : EigenformAwayFromLevel L k, F.χ = g.χ.comp (unitsMap hR) ∧
        ∀ (n : ℕ+) (hn : Nat.Coprime (n : ℕ) L),
          F.eigenvalue n hn = ψ n * (qExpansion 1 f.toCuspForm).coeff n := by
  obtain ⟨F, hχ, hF⟩ := f.exists_eigenformAwayFromLevel_twist ψ hNL hML hcL
  obtain ⟨R, _, hR, g, hgχ, hg⟩ :=
    Newform.exists_newform_comp_unitsMap_eq_and_eigenvalue_eq_of_forall_heckeTCuspNat_eq_smul
      F.mem_charSpace F.ne_zero (fun _ hp hpL ↦ F.heckeTCuspNat_eq_eigenvalue_smul hp hpL)
  refine ⟨R, inferInstance, hR, g, hgχ.trans hχ, ?_, F, hgχ.symm, hF⟩
  intro p hp hpL
  exact (g.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ (hpL.coprime_dvd_right hR)).trans
    ((hg p hp hpL).trans (hF ⟨p, hp.pos⟩ hpL))

/-- **The primitive associate of a twisted newform.** Let `f` be a newform of level `N` and
nebentypus `χ`, `ψ` a Dirichlet character modulo `M`, and `L` a level divisible by `N`,
`M · cond(χψ)` and `M²`, with `cond(χψ)` the conductor of the product of `χ` and `ψ` at the
common modulus (a level of Atkin–Li; any common multiple of `N M` and `M²` is one). Then there is
a newform `g` of some level `R ∣ L`, whose nebentypus read at level `L` is `χψ²`, with
`a_p(g) = ψ(p) a_p(f)` at every prime `p ∤ L`. At `L = 0` no prime is coprime to `L`, and `f`
itself is such a `g`. -/
theorem exists_newform_qExpansion_coeff_prime_eq_twist (f : Newform N k)
    (ψ : DirichletCharacter ℂ M) (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom f.χ) ψ).conductor ∣ L) :
    ∃ (R : ℕ) (_ : NeZero R) (hR : R ∣ L) (g : Newform R k),
      g.χ.comp (unitsMap hR) = f.χ.comp (unitsMap hNL) *
        (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2 ∧
      ∀ p : ℕ, p.Prime → p.Coprime L →
        (qExpansion 1 g.toCuspForm).coeff p = ψ p * (qExpansion 1 f.toCuspForm).coeff p := by
  obtain rfl | _ := eq_zero_or_neZero L
  · -- `ψ² = 1` on `(ZMod 0)ˣ`, which is `ℤˣ` by definition, and no prime is coprime to `0`
    have hsq (u : (ZMod 0)ˣ) : u ^ 2 = 1 := Int.units_sq u
    refine ⟨N, inferInstance, hNL, f, ?_, fun p hp hpL ↦ absurd
      ((Nat.coprime_zero_right p).mp hpL) hp.ne_one⟩
    ext u
    simp [← map_pow, hsq]
  obtain ⟨R, _, hR, g, hgχ, hg, _⟩ := f.exists_newform_and_eigenform_twist ψ hNL hML hcL
  exact ⟨R, inferInstance, hR, g, hgχ, hg⟩

/-! ### The primitive twist -/

omit [NeZero N] in
private theorem dvd_mul_mul_self (N M : ℕ) : N ∣ N * M * M :=
  Dvd.intro (M * M) (mul_assoc N M M).symm

omit [NeZero N] in
private theorem dvd_mul_mul_self' (N M : ℕ) : M ∣ N * M * M :=
  Dvd.intro_left (N * M) rfl

/-- The level `N * M * M` is a level of Atkin–Li for every newform of level `N` and every `ψ`
modulo `M`; the primitive associate of `f ⊗ ψ` is chosen there. -/
private theorem exists_primitiveTwist [NeZero M] (f : Newform N k) (ψ : DirichletCharacter ℂ M) :
    ∃ (R : ℕ) (_ : NeZero R) (hR : R ∣ N * M * M) (g : Newform R k),
      g.χ.comp (unitsMap hR) = f.χ.comp (unitsMap (dvd_mul_mul_self N M)) *
        (ψ.toUnitHom.comp (unitsMap (dvd_mul_mul_self' N M))) ^ 2 ∧
      (∀ p : ℕ, p.Prime → p.Coprime (N * M * M) →
        (qExpansion 1 g.toCuspForm).coeff p = ψ p * (qExpansion 1 f.toCuspForm).coeff p) ∧
      ∃ F : EigenformAwayFromLevel (N * M * M) k, F.χ = g.χ.comp (unitsMap hR) ∧
        ∀ (n : ℕ+) (hn : Nat.Coprime (n : ℕ) (N * M * M)),
          F.eigenvalue n hn = ψ n * (qExpansion 1 f.toCuspForm).coeff n :=
  f.exists_newform_and_eigenform_twist ψ (dvd_mul_mul_self N M)
    (Dvd.intro_left N (mul_assoc N M M).symm) (DirichletCharacter.mul_conductor_mul_dvd _ ψ)

/-- **The level of the primitive twist** `f ⊗ ψ` of a newform `f` by a Dirichlet character `ψ`:
the level of the newform `primitiveTwist f ψ`. It divides the level of Atkin–Li
`lcm(N, M · cond(χψ), M²)` (`primitiveTwistLevel_dvd_lcm`) and is determined by `f` and `ψ`
(`level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist`). -/
noncomputable def primitiveTwistLevel [NeZero M] (f : Newform N k) (ψ : DirichletCharacter ℂ M) :
    ℕ :=
  (f.exists_primitiveTwist ψ).choose

instance [NeZero M] (f : Newform N k) (ψ : DirichletCharacter ℂ M) :
    NeZero (f.primitiveTwistLevel ψ) :=
  (f.exists_primitiveTwist ψ).choose_spec.choose

private theorem primitiveTwistLevel_dvd_mul_mul [NeZero M] (f : Newform N k)
    (ψ : DirichletCharacter ℂ M) : f.primitiveTwistLevel ψ ∣ N * M * M :=
  (f.exists_primitiveTwist ψ).choose_spec.choose_spec.choose

/-- **The primitive twist** of a newform `f` of level `N` by a Dirichlet character `ψ` modulo `M`:
the primitive associate of the twisted cusp form `f ⊗ ψ = ∑ ψ(n) aₙ(f) qⁿ`, that is, the newform
whose eigenvalues at the primes `p ∤ N M` are `ψ(p) a_p(f)` and whose nebentypus induces `χψ²`.
Its level is `primitiveTwistLevel f ψ`. Such a newform exists
(`exists_newform_qExpansion_coeff_prime_eq_twist`), and by strong multiplicity one across levels
it is unique, together with its level
(`level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist`). -/
noncomputable def primitiveTwist [NeZero M] (f : Newform N k) (ψ : DirichletCharacter ℂ M) :
    Newform (f.primitiveTwistLevel ψ) k :=
  (f.exists_primitiveTwist ψ).choose_spec.choose_spec.choose_spec.choose

private theorem primitiveTwist_χ_comp_unitsMap_mul_mul [NeZero M] (f : Newform N k)
    (ψ : DirichletCharacter ℂ M) :
    (f.primitiveTwist ψ).χ.comp (unitsMap (f.primitiveTwistLevel_dvd_mul_mul ψ)) =
      f.χ.comp (unitsMap (dvd_mul_mul_self N M)) *
        (ψ.toUnitHom.comp (unitsMap (dvd_mul_mul_self' N M))) ^ 2 :=
  (f.exists_primitiveTwist ψ).choose_spec.choose_spec.choose_spec.choose_spec.1

/-- **The coefficients of the primitive twist at the good primes**: `a_p(f ⊗ ψ) = ψ(p) a_p(f)` at
every prime `p` coprime to `N` and to `M`. -/
theorem qExpansion_coeff_primitiveTwist [NeZero M] (f : Newform N k) (ψ : DirichletCharacter ℂ M)
    {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) (hpM : p.Coprime M) :
    (qExpansion 1 (f.primitiveTwist ψ).toCuspForm).coeff p =
      ψ p * (qExpansion 1 f.toCuspForm).coeff p :=
  (f.exists_primitiveTwist ψ).choose_spec.choose_spec.choose_spec.choose_spec.2.1 p hp
    ((hpN.mul_right hpM).mul_right hpM)

omit [NeZero N] in
/-- Raising the level of the nebentypus `χψ²` of a twist from `L` to a multiple `L'`. -/
private theorem twist_χ_comp_unitsMap {L L' : ℕ} (χ : (ZMod N)ˣ →* ℂˣ)
    (ψ : DirichletCharacter ℂ M) (hNL : N ∣ L) (hML : M ∣ L) (hLL' : L ∣ L') :
    (χ.comp (unitsMap hNL) * (ψ.toUnitHom.comp (unitsMap hML)) ^ 2).comp (unitsMap hLL') =
      χ.comp (unitsMap (hNL.trans hLL')) * (ψ.toUnitHom.comp (unitsMap (hML.trans hLL'))) ^ 2 := by
  ext u
  simp [← ZMod.unitsMap_comp hNL hLL', ← ZMod.unitsMap_comp hML hLL']

/-- **Uniqueness of the primitive twist** (strong multiplicity one across levels). Let `f` be a
newform of level `N` and nebentypus `χ`, `ψ` a Dirichlet character modulo `M`, and `L` a common
multiple of `N` and `M`. A newform `g` of a level `R ∣ L` whose nebentypus, read at level `L`, is
`χψ²`, and with `a_p(g) = ψ(p) a_p(f)` at all primes `p ∤ L` outside a finite set, has the level
of the primitive twist of `f` by `ψ` and is the same function. -/
theorem level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist [NeZero M] {R L : ℕ} [NeZero R]
    [NeZero L] (f : Newform N k) (ψ : DirichletCharacter ℂ M) (g : Newform R k) (hR : R ∣ L)
    (hNL : N ∣ L) (hML : M ∣ L)
    (hχ : g.χ.comp (unitsMap hR) = f.χ.comp (unitsMap hNL) *
        (ψ.toUnitHom.comp (unitsMap hML)) ^ 2)
    {S : Finset ℕ} (h : ∀ p : ℕ, p.Prime → p.Coprime L → p ∉ S →
      (qExpansion 1 g.toCuspForm).coeff p = ψ p * (qExpansion 1 f.toCuspForm).coeff p) :
    R = f.primitiveTwistLevel ψ ∧ ⇑g.toCuspForm = ⇑(f.primitiveTwist ψ).toCuspForm := by
  -- compare both newforms at the common level `L' = lcm L (N * M * M)`
  set L' := Nat.lcm L (N * M * M)
  have hL : L ∣ L' := Nat.dvd_lcm_left _ _
  have hL₀ : N * M * M ∣ L' := Nat.dvd_lcm_right _ _
  have : NeZero L' := ⟨Nat.lcm_ne_zero (NeZero.ne L) (NeZero.ne _)⟩
  have hR' := hR.trans hL
  have hT' := (f.primitiveTwistLevel_dvd_mul_mul ψ).trans hL₀
  refine Newform.level_eq_and_coe_eq_of_comp_unitsMap_eq g (f.primitiveTwist ψ) hR' hT'
    (χ := f.χ.comp (unitsMap (hNL.trans hL)) * (ψ.toUnitHom.comp (unitsMap (hML.trans hL))) ^ 2)
    ?_ ?_ (S := S) fun p hp hpL' hpS ↦ ?_
  · rw [← ZMod.unitsMap_comp hR hL, ← MonoidHom.comp_assoc, hχ, twist_χ_comp_unitsMap]
  · rw [← ZMod.unitsMap_comp (f.primitiveTwistLevel_dvd_mul_mul ψ) hL₀, ← MonoidHom.comp_assoc,
      primitiveTwist_χ_comp_unitsMap_mul_mul, twist_χ_comp_unitsMap]
  · have hpL := hpL'.coprime_dvd_right hL
    have hg := g.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ (hpL'.coprime_dvd_right hR')
    have ht := (f.primitiveTwist ψ).qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩
      (hpL'.coprime_dvd_right hT')
    rw [← hg, ← ht]
    exact (h p hp hpL hpS).trans (qExpansion_coeff_primitiveTwist f ψ hp
      (hpL.coprime_dvd_right hNL) (hpL.coprime_dvd_right hML)).symm

/-- **The level of the primitive twist** of a newform of level `N` and nebentypus `χ` by a
character `ψ` modulo `M` divides every `L` divisible by `N`, `M · cond(χψ)` and `M²`, where
`cond(χψ)` is the conductor of the product of `χ` and `ψ` at the common modulus; for instance every
common multiple of `N M` and `M²`. -/
theorem primitiveTwistLevel_dvd [NeZero M] {L : ℕ} (f : Newform N k) (ψ : DirichletCharacter ℂ M)
    (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom f.χ) ψ).conductor ∣ L) :
    f.primitiveTwistLevel ψ ∣ L := by
  rcases eq_or_ne L 0 with rfl | hL
  · exact dvd_zero _
  have : NeZero L := ⟨hL⟩
  obtain ⟨R, _, hR, g, hgχ, hg⟩ := f.exists_newform_qExpansion_coeff_prime_eq_twist ψ hNL hML hcL
  obtain ⟨rfl, -⟩ := f.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist ψ g hR hNL
    (dvd_of_mul_left_dvd hML) hgχ (S := ∅) fun p hp hpL _ ↦ hg p hp hpL
  exact hR

/-- **The level of Atkin–Li.** The primitive twist of a newform of level `N` and nebentypus `χ`
by a character `ψ` modulo `M` has level dividing `lcm(N, M · cond(χψ), M²)`, with `cond(χψ)` the
conductor of the product of `χ` and `ψ` at the common modulus. For primitive `ψ`, `M` is the
conductor of `ψ`. -/
theorem primitiveTwistLevel_dvd_lcm [NeZero M] (f : Newform N k) (ψ : DirichletCharacter ℂ M) :
    f.primitiveTwistLevel ψ ∣
      (N.lcm (M * (DirichletCharacter.mul (MulChar.ofUnitHom f.χ) ψ).conductor)).lcm (M * M) :=
  f.primitiveTwistLevel_dvd ψ ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
    (Nat.dvd_lcm_right _ _) ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _))

/-- **The nebentypus of the primitive twist** of a newform `f` of nebentypus `χ` by a character
`ψ` modulo `M`: read at a common multiple `L` of its level, `N` and `M`, it is `χψ²`. -/
theorem primitiveTwist_χ_comp_unitsMap [NeZero M] {L : ℕ} [NeZero L] (f : Newform N k)
    (ψ : DirichletCharacter ℂ M) (hL : f.primitiveTwistLevel ψ ∣ L) (hNL : N ∣ L) (hML : M ∣ L) :
    (f.primitiveTwist ψ).χ.comp (unitsMap hL) =
      f.χ.comp (unitsMap hNL) * (ψ.toUnitHom.comp (unitsMap hML)) ^ 2 := by
  -- both sides agree at `L' = lcm L (N * M * M)`, and `(ZMod L')ˣ → (ZMod L)ˣ` is onto
  have hL' : L ∣ Nat.lcm L (N * M * M) := Nat.dvd_lcm_left _ _
  have : NeZero (Nat.lcm L (N * M * M)) := ⟨Nat.lcm_ne_zero (NeZero.ne L) (NeZero.ne _)⟩
  refine (MonoidHom.cancel_right (ZMod.unitsMap_surjective hL')).mp ?_
  rw [MonoidHom.comp_assoc, ZMod.unitsMap_comp, twist_χ_comp_unitsMap,
    ← ZMod.unitsMap_comp (f.primitiveTwistLevel_dvd_mul_mul ψ) (Nat.dvd_lcm_right _ _),
    ← MonoidHom.comp_assoc, primitiveTwist_χ_comp_unitsMap_mul_mul, twist_χ_comp_unitsMap]

/-- **The nebentypus of the primitive twist at an integer.** If `g` is the primitive twist of a
newform `f` of nebentypus `χ` by `ψ` modulo `M`, then `χ_g(n) = χ(n) ψ(n)²` for every `n`
coprime to `N` and `M`. -/
theorem ofUnitHom_primitiveTwist_χ_natCast [NeZero M] (f : Newform N k)
    (ψ : DirichletCharacter ℂ M) {n : ℕ} (hnN : n.Coprime N) (hnM : n.Coprime M) :
    MulChar.ofUnitHom (f.primitiveTwist ψ).χ (n : ZMod (f.primitiveTwistLevel ψ)) =
      MulChar.ofUnitHom f.χ (n : ZMod N) * ψ n ^ 2 := by
  -- compare both characters at the common level `N M M`
  have hnL : n.Coprime (N * M * M) := (hnN.mul_right hnM).mul_right hnM
  set u := ZMod.unitOfCoprime n hnL
  have h := congrArg (fun φ : (ZMod (N * M * M))ˣ →* ℂˣ ↦ (φ u : ℂ))
    (f.primitiveTwist_χ_comp_unitsMap_mul_mul ψ)
  have hcast {m : ℕ} (hm : m ∣ N * M * M) : (n : ZMod m) = (unitsMap hm u : ZMod m) := by
    rw [unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hm]
  simp only [MonoidHom.coe_comp, Function.comp_apply, mul_apply, pow_apply,
    Units.val_mul, Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom] at h
  rw [hcast (f.primitiveTwistLevel_dvd_mul_mul ψ), hcast (dvd_mul_mul_self N M),
    hcast (dvd_mul_mul_self' N M), MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe, h]

/-- At indices coprime to the level and the twisting modulus, the primitive associate
retains the Fourier coefficients of the direct character twist. -/
theorem qExpansion_coeff_primitiveTwist_of_coprime [NeZero M] (f : Newform N k)
    (ψ : DirichletCharacter ℂ M) {n : ℕ} (hn : n.Coprime (N * M)) :
    (qExpansion 1 (f.primitiveTwist ψ).toCuspForm).coeff n =
      (qExpansion 1 f.toCuspForm).coeff n * ψ n := by
  obtain rfl | hn₀ := n.eq_zero_or_pos
  · simp
  obtain ⟨F, hχ, hF⟩ :=
    (f.exists_primitiveTwist ψ).choose_spec.choose_spec.choose_spec.choose_spec.2.2
  have hR := f.primitiveTwistLevel_dvd_mul_mul ψ
  have hnL := hn.mul_right (Nat.coprime_mul_iff_right.mp hn).2
  rw [mul_comm]
  refine ((f.primitiveTwist ψ).qExpansion_coeff_eq_eigenvalue ⟨n, hn₀⟩
    (hnL.coprime_dvd_right hR)).trans (Eq.trans ?_ (hF ⟨n, hn₀⟩ hnL))
  apply EigenformAwayFromLevel.eigenvalue_eq_of_comp_unitsMap_eq_of_forall_prime _ F hR hχ.symm
  intro p hp hpL
  refine Eq.trans ?_ (hF ⟨p, hp.pos⟩ hpL).symm
  exact ((f.primitiveTwist ψ).qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩
    (hpL.coprime_dvd_right hR)).symm.trans (f.qExpansion_coeff_primitiveTwist ψ hp
      (hpL.coprime_dvd_right (dvd_mul_mul_self N M))
      (hpL.coprime_dvd_right (dvd_mul_mul_self' N M)))

private theorem level_eq_and_coe_eq_primitiveTwist_one [NeZero M] (f : Newform N k) :
    N = f.primitiveTwistLevel (1 : DirichletCharacter ℂ M) ∧
      ⇑f.toCuspForm = ⇑(f.primitiveTwist (1 : DirichletCharacter ℂ M)).toCuspForm := by
  refine f.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist 1 f
    (dvd_mul_mul_self N M) (dvd_mul_mul_self N M)
    (dvd_mul_mul_self' N M) ?_ (S := ∅) fun p _ hpL _ ↦ ?_
  · ext u
    simp
  · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p M).mpr
      (hpL.coprime_dvd_right (dvd_mul_mul_self' N M))), one_mul]

/-- **Twisting by a trivial character** does not change the level of a newform. -/
@[simp]
theorem primitiveTwistLevel_one [NeZero M] (f : Newform N k) :
    f.primitiveTwistLevel (1 : DirichletCharacter ℂ M) = N :=
  f.level_eq_and_coe_eq_primitiveTwist_one.1.symm

/-- **The primitive twist by a trivial character** is the newform itself. -/
@[simp]
theorem coe_primitiveTwist_one [NeZero M] (f : Newform N k) :
    ⇑(f.primitiveTwist (1 : DirichletCharacter ℂ M)).toCuspForm = ⇑f.toCuspForm :=
  f.level_eq_and_coe_eq_primitiveTwist_one.2.symm

private theorem level_eq_and_coe_eq_primitiveTwist_changeLevel [NeZero M] {M' : ℕ} [NeZero M']
    (f : Newform N k) (ψ : DirichletCharacter ℂ M) (h : M ∣ M') :
    f.primitiveTwistLevel ψ = f.primitiveTwistLevel (ψ.changeLevel h) ∧
      ⇑(f.primitiveTwist ψ).toCuspForm = ⇑(f.primitiveTwist (ψ.changeLevel h)).toCuspForm := by
  -- compare at the level `L = N M'²`, a multiple of `N M²`
  set L := N * M' * M'
  have : NeZero L := ⟨by simp [L, NeZero.ne N, NeZero.ne M']⟩
  have hRL := (f.primitiveTwistLevel_dvd_mul_mul ψ).trans (mul_dvd_mul (mul_dvd_mul_left N h) h)
  have hNL : N ∣ L := dvd_mul_mul_self N M'
  have hML : M' ∣ L := dvd_mul_mul_self' N M'
  refine f.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist (ψ.changeLevel h)
    (f.primitiveTwist ψ) hRL hNL hML ?_ (S := ∅) fun p hp hpL _ ↦ ?_
  · rw [primitiveTwist_χ_comp_unitsMap f ψ hRL hNL (h.trans hML),
      DirichletCharacter.changeLevel_toUnitHom, MonoidHom.comp_assoc, ZMod.unitsMap_comp]
  · rw [qExpansion_coeff_primitiveTwist f ψ hp (hpL.coprime_dvd_right hNL)
      ((hpL.coprime_dvd_right hML).coprime_dvd_right h),
      DirichletCharacter.changeLevel_natCast_of_coprime h ψ (hpL.coprime_dvd_right hML)]

/-- **Raising the modulus** of the twisting character does not change the level of the primitive
twist. -/
@[simp]
theorem primitiveTwistLevel_changeLevel [NeZero M] {M' : ℕ} [NeZero M'] (f : Newform N k)
    (ψ : DirichletCharacter ℂ M) (h : M ∣ M') :
    f.primitiveTwistLevel (ψ.changeLevel h) = f.primitiveTwistLevel ψ :=
  (f.level_eq_and_coe_eq_primitiveTwist_changeLevel ψ h).1.symm

/-- **Raising the modulus** of the twisting character does not change the primitive twist. -/
@[simp]
theorem coe_primitiveTwist_changeLevel [NeZero M] {M' : ℕ} [NeZero M'] (f : Newform N k)
    (ψ : DirichletCharacter ℂ M) (h : M ∣ M') :
    ⇑(f.primitiveTwist (ψ.changeLevel h)).toCuspForm = ⇑(f.primitiveTwist ψ).toCuspForm :=
  (f.level_eq_and_coe_eq_primitiveTwist_changeLevel ψ h).2.symm

private theorem level_eq_and_coe_eq_primitiveTwist_primitiveTwist [NeZero M] {M' M'' : ℕ}
    [NeZero M'] [NeZero M''] (f : Newform N k) (ψ : DirichletCharacter ℂ M)
    (ψ' : DirichletCharacter ℂ M') (hM : M ∣ M'') (hM' : M' ∣ M'') :
    (f.primitiveTwist ψ).primitiveTwistLevel ψ' =
        f.primitiveTwistLevel (ψ.changeLevel hM * ψ'.changeLevel hM') ∧
      ⇑((f.primitiveTwist ψ).primitiveTwist ψ').toCuspForm =
        ⇑(f.primitiveTwist (ψ.changeLevel hM * ψ'.changeLevel hM')).toCuspForm := by
  set R := f.primitiveTwistLevel ψ
  set g := f.primitiveTwist ψ
  -- everything happens at the level `L = N M² M'² M''`, a multiple of `R M'²`
  set L := N * M * M * M' * M' * M''
  have : NeZero L := ⟨by simp [L, NeZero.ne N, NeZero.ne M, NeZero.ne M', NeZero.ne M'']⟩
  have hRL' : R * M' * M' ∣ L := (mul_dvd_mul_right (mul_dvd_mul_right
    (f.primitiveTwistLevel_dvd_mul_mul ψ) M') M').trans (Dvd.intro M'' rfl)
  have hRL : R ∣ L := dvd_of_mul_right_dvd (dvd_of_mul_right_dvd hRL')
  have hTL := (g.primitiveTwistLevel_dvd_mul_mul ψ').trans hRL'
  have hNL : N ∣ L := Dvd.intro (M * M * M' * M' * M'') (by ring)
  have hML : M ∣ L := Dvd.intro (N * M * M' * M' * M'') (by ring)
  have hM'L : M' ∣ L := Dvd.intro (N * M * M * M' * M'') (by ring)
  have hM''L : M'' ∣ L := Dvd.intro_left (N * M * M * M' * M') rfl
  refine f.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist _ (g.primitiveTwist ψ') hTL hNL
    hM''L ?_ (S := ∅) fun p hp hpL _ ↦ ?_
  · rw [primitiveTwist_χ_comp_unitsMap g ψ' hTL hRL hM'L, primitiveTwist_χ_comp_unitsMap f ψ hRL hNL
      hML]
    ext u
    simp [← ZMod.unitsMap_comp hM hM''L, ← ZMod.unitsMap_comp hM' hM''L, MulChar.coeToFun_mul,
      DirichletCharacter.changeLevel_eq_cast_of_dvd, ← ZMod.unitsMap_val hM,
      ← ZMod.unitsMap_val hM']
    ring
  · have hpM'' := hpL.coprime_dvd_right hM''L
    rw [qExpansion_coeff_primitiveTwist g ψ' hp (hpL.coprime_dvd_right hRL)
      (hpL.coprime_dvd_right hM'L), qExpansion_coeff_primitiveTwist f ψ hp
      (hpL.coprime_dvd_right hNL) (hpL.coprime_dvd_right hML), MulChar.coeToFun_mul, Pi.mul_apply,
      DirichletCharacter.changeLevel_natCast_of_coprime hM ψ hpM'',
      DirichletCharacter.changeLevel_natCast_of_coprime hM' ψ' hpM'']
    ring

/-- **Twisting a primitive twist again**, by characters of different moduli: if `M ∣ M''` and
`M' ∣ M''`, the level of the primitive twist by `ψ'` modulo `M'` of the primitive twist of `f` by
`ψ` modulo `M` is the level of the primitive twist of `f` by the product of `ψ` and `ψ'` modulo
`M''`. -/
theorem primitiveTwistLevel_primitiveTwist_of_dvd [NeZero M] {M' M'' : ℕ} [NeZero M'] [NeZero M'']
    (f : Newform N k) (ψ : DirichletCharacter ℂ M) (ψ' : DirichletCharacter ℂ M') (hM : M ∣ M'')
    (hM' : M' ∣ M'') :
    (f.primitiveTwist ψ).primitiveTwistLevel ψ' =
      f.primitiveTwistLevel (ψ.changeLevel hM * ψ'.changeLevel hM') :=
  (f.level_eq_and_coe_eq_primitiveTwist_primitiveTwist ψ ψ' hM hM').1

/-- **Twisting a primitive twist again**, by characters of different moduli: if `M ∣ M''` and
`M' ∣ M''`, the primitive twist by `ψ'` modulo `M'` of the primitive twist of `f` by `ψ` modulo
`M` is the primitive twist of `f` by the product of `ψ` and `ψ'` modulo `M''`. -/
theorem coe_primitiveTwist_primitiveTwist_of_dvd [NeZero M] {M' M'' : ℕ} [NeZero M'] [NeZero M'']
    (f : Newform N k) (ψ : DirichletCharacter ℂ M) (ψ' : DirichletCharacter ℂ M') (hM : M ∣ M'')
    (hM' : M' ∣ M'') :
    ⇑((f.primitiveTwist ψ).primitiveTwist ψ').toCuspForm =
      ⇑(f.primitiveTwist (ψ.changeLevel hM * ψ'.changeLevel hM')).toCuspForm :=
  (f.level_eq_and_coe_eq_primitiveTwist_primitiveTwist ψ ψ' hM hM').2

/-- **Twisting a primitive twist again**: the level of the primitive twist by `ψ'` of the
primitive twist of `f` by `ψ` is the level of the primitive twist of `f` by `ψψ'`. -/
@[simp]
theorem primitiveTwistLevel_primitiveTwist [NeZero M] (f : Newform N k)
    (ψ ψ' : DirichletCharacter ℂ M) :
    (f.primitiveTwist ψ).primitiveTwistLevel ψ' = f.primitiveTwistLevel (ψ * ψ') := by
  rw [primitiveTwistLevel_primitiveTwist_of_dvd f ψ ψ' (dvd_refl M) (dvd_refl M),
    DirichletCharacter.changeLevel_self, DirichletCharacter.changeLevel_self]

/-- **Twisting a primitive twist again**: the primitive twist by `ψ'` of the primitive twist of
`f` by `ψ` is the primitive twist of `f` by `ψψ'`. -/
@[simp]
theorem coe_primitiveTwist_primitiveTwist [NeZero M] (f : Newform N k)
    (ψ ψ' : DirichletCharacter ℂ M) :
    ⇑((f.primitiveTwist ψ).primitiveTwist ψ').toCuspForm =
      ⇑(f.primitiveTwist (ψ * ψ')).toCuspForm := by
  rw [coe_primitiveTwist_primitiveTwist_of_dvd f ψ ψ' (dvd_refl M) (dvd_refl M),
    DirichletCharacter.changeLevel_self, DirichletCharacter.changeLevel_self]

/-- **Twisting back**: the primitive twist by `ψ⁻¹` of the primitive twist of `f` by `ψ` has the
level of `f`. -/
theorem primitiveTwistLevel_primitiveTwist_inv [NeZero M] (f : Newform N k)
    (ψ : DirichletCharacter ℂ M) : (f.primitiveTwist ψ).primitiveTwistLevel ψ⁻¹ = N := by
  rw [primitiveTwistLevel_primitiveTwist, mul_inv_cancel, primitiveTwistLevel_one]

/-- **Twisting back**: the primitive twist by `ψ⁻¹` of the primitive twist of `f` by `ψ` is `f`.
-/
@[simp high]
theorem coe_primitiveTwist_primitiveTwist_inv [NeZero M] (f : Newform N k)
    (ψ : DirichletCharacter ℂ M) :
    ⇑((f.primitiveTwist ψ).primitiveTwist ψ⁻¹).toCuspForm = ⇑f.toCuspForm := by
  rw [coe_primitiveTwist_primitiveTwist, mul_inv_cancel, coe_primitiveTwist_one]

open TauCeti in
/-- Twisting by a Dirichlet character is twisting by the primitive character inducing it. -/
theorem coe_primitiveTwist_character_of [NeZero M] (f : Newform N k)
    (χ : DirichletCharacter ℂ M) :
    ⇑(f.primitiveTwist (PrimitiveDirichletCharacter.of χ).character).toCuspForm =
      ⇑(f.primitiveTwist χ).toCuspForm := by
  rw [← coe_primitiveTwist_changeLevel f _ (PrimitiveDirichletCharacter.level_of_dvd χ),
    PrimitiveDirichletCharacter.changeLevel_character_of]

open TauCeti in
/-- Twisting by `ψ` and then by `ψ'` is twisting by the product `ψψ'` of primitive
characters. -/
theorem coe_primitiveTwist_primitiveTwist_character (f : Newform N k)
    (ψ ψ' : PrimitiveDirichletCharacter) :
    ⇑((f.primitiveTwist ψ.character).primitiveTwist ψ'.character).toCuspForm =
      ⇑(f.primitiveTwist (ψ * ψ').character).toCuspForm := by
  rw [coe_primitiveTwist_primitiveTwist_of_dvd f _ _ (Nat.dvd_lcm_left _ _)
    (Nat.dvd_lcm_right _ _), PrimitiveDirichletCharacter.mul_def, coe_primitiveTwist_character_of,
    DirichletCharacter.mul]

/-- **Coefficients of a self-twist vanish where the twisting character is not `1`**: if a newform
`f` is its own primitive twist by `ψ`, then `a_p(f) = 0` at every prime `p ∤ NM` with
`ψ(p) ≠ 1`, since `a_p = ψ(p) a_p` (`qExpansion_coeff_primitiveTwist`). -/
theorem qExpansion_coeff_eq_zero_of_coe_primitiveTwist_eq [NeZero M] (f : Newform N k)
    (ψ : DirichletCharacter ℂ M) (h : ⇑(f.primitiveTwist ψ).toCuspForm = ⇑f.toCuspForm) {p : ℕ}
    (hp : p.Prime) (hpN : p.Coprime N) (hpM : p.Coprime M) (hψ : ψ p ≠ 1) :
    (qExpansion 1 f.toCuspForm).coeff p = 0 := by
  have ha := f.qExpansion_coeff_primitiveTwist ψ hp hpN hpM
  rw [h] at ha
  exact by_contra fun ha₀ ↦ hψ ((mul_eq_right₀ ha₀).mp ha.symm)

/-! ### Twisting and the conjugate newform -/

private theorem level_eq_and_coe_eq_primitiveTwist_dirichletLift_inv (f : Newform N k) :
    N = f.primitiveTwistLevel f.dirichletLift⁻¹ ∧
      ⇑f.conj.toCuspForm = ⇑(f.primitiveTwist f.dirichletLift⁻¹).toCuspForm := by
  refine f.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist f.dirichletLift⁻¹ f.conj
    (dvd_refl N) (dvd_refl N) (dvd_refl N) ?_ (S := ∅) fun p hp hpN _ ↦ ?_
  · -- the nebentypus `χ⁻¹` of `f_ρ` is `χ (χ⁻¹)²`
    rw [← dirichletLift_conj, dirichletLift_toUnitHom, χ_conj, ZMod.unitsMap_self]
    ext u
    simp [sq]
  · -- `a_p = χ(p) conj a_p` at a good prime, so `conj a_p = χ(p)⁻¹ a_p`
    rw [qExpansion_coeff_conj, MulChar.inv_apply_eq_inv', f.dirichletLift_apply_of_coprime hpN]
    exact (eq_inv_mul_iff_mul_eq₀ (Units.ne_zero _)).mpr
      (f.qExpansion_coeff_eq_χ_mul_conj hp hpN).symm

/-- **Twisting by the inverse nebentypus** does not change the level of a newform: the primitive
twist of `f` by `χ⁻¹` is the conjugate newform `f_ρ` (`coe_primitiveTwist_dirichletLift_inv`). -/
@[simp]
theorem primitiveTwistLevel_dirichletLift_inv (f : Newform N k) :
    f.primitiveTwistLevel f.dirichletLift⁻¹ = N :=
  f.level_eq_and_coe_eq_primitiveTwist_dirichletLift_inv.1.symm

/-- **The conjugate newform is the twist by the inverse nebentypus**: for a newform `f` of
nebentypus `χ`, the primitive twist `f ⊗ χ⁻¹` is the conjugate newform `f_ρ`, whose coefficients
are the complex conjugates of those of `f`. At a prime `p ∤ N`, `a_p = χ(p) conj a_p`, so
`conj a_p = χ(p)⁻¹ a_p`; both newforms have nebentypus `χ⁻¹ = χ (χ⁻¹)²`. In particular every
newform equals its contragredient up to a primitive twist. -/
@[simp]
theorem coe_primitiveTwist_dirichletLift_inv (f : Newform N k) :
    ⇑(f.primitiveTwist f.dirichletLift⁻¹).toCuspForm = ⇑f.conj.toCuspForm :=
  f.level_eq_and_coe_eq_primitiveTwist_dirichletLift_inv.2.symm

private theorem level_eq_and_coe_eq_primitiveTwist_conj [NeZero M] (f : Newform N k)
    (ψ : DirichletCharacter ℂ M) :
    f.primitiveTwistLevel ψ⁻¹ = f.conj.primitiveTwistLevel ψ ∧
      ⇑(f.primitiveTwist ψ⁻¹).conj.toCuspForm = ⇑(f.conj.primitiveTwist ψ).toCuspForm := by
  have : NeZero (N * M * M) := ⟨by simp [NeZero.ne N, NeZero.ne M]⟩
  have hM := dvd_mul_mul_self' N M
  refine f.conj.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist ψ
    (f.primitiveTwist ψ⁻¹).conj (f.primitiveTwistLevel_dvd_mul_mul ψ⁻¹) (dvd_mul_mul_self N M) hM
    ?_ (S := ∅) fun p hp hpL _ ↦ ?_
  · -- the nebentypus `(χ (ψ⁻¹)²)⁻¹` of the conjugate is `χ⁻¹ ψ²`
    rw [χ_conj, χ_conj, MonoidHom.inv_comp, primitiveTwist_χ_comp_unitsMap_mul_mul]
    ext u
    simp [MulChar.inv_apply_eq_inv', mul_comm]
  · -- `conj (ψ⁻¹(p) a_p) = ψ(p) conj a_p`
    simp only [qExpansion_coeff_conj]
    rw [qExpansion_coeff_primitiveTwist f ψ⁻¹ hp (hpL.coprime_dvd_right (dvd_mul_mul_self N M))
      (hpL.coprime_dvd_right hM), map_mul, ← Complex.star_def, MulChar.star_apply', inv_inv]

/-- **Conjugation and twisting**: the level of the primitive twist of the conjugate newform `f_ρ`
by `ψ` is the level of the primitive twist of `f` by `ψ⁻¹`. -/
@[simp]
theorem primitiveTwistLevel_conj [NeZero M] (f : Newform N k) (ψ : DirichletCharacter ℂ M) :
    f.conj.primitiveTwistLevel ψ = f.primitiveTwistLevel ψ⁻¹ :=
  (f.level_eq_and_coe_eq_primitiveTwist_conj ψ).1.symm

/-- **Conjugation and twisting**: the primitive twist of the conjugate newform `f_ρ` by `ψ` is the
conjugate of the primitive twist of `f` by `ψ⁻¹`, since `conj (ψ⁻¹(p) a_p) = ψ(p) conj a_p`. -/
@[simp]
theorem coe_primitiveTwist_conj [NeZero M] (f : Newform N k) (ψ : DirichletCharacter ℂ M) :
    ⇑(f.conj.primitiveTwist ψ).toCuspForm = ⇑(f.primitiveTwist ψ⁻¹).conj.toCuspForm :=
  (f.level_eq_and_coe_eq_primitiveTwist_conj ψ).2.symm

end HeckeRing.GL2.Newform
