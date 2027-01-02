/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.InnerTwist
public import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.CrossLevel

/-!
# Primitive twists giving the dual newform

For a newform `f` and a primitive character `ψ`, `f.IsSelfDualUpToTwist ψ` says that
the primitive associate of the twist by `ψ` is the conjugate newform. Keeping the
character as a parameter distinguishes literal self-duality (the trivial twist)
from the existence of such a character, which holds for every newform.

The good-prime test allows finitely many exceptions. The characters passing it form
the coset of the self-twists by the primitive character inducing the inverse nebentypus.
In particular the character is unique exactly in the absence of a nontrivial quadratic
self-twist. This uses the primitive twist composition law and the description of
self-twists in `HeckeRing.GL2.Newform.innerTwists`.

See Atkin and Li, *Twists of newforms and pseudo-eigenvalues of W-operators*, §§3–4,
and Ribet, *Twists of modular forms and endomorphisms of abelian varieties*.
-/

public section

namespace HeckeRing.GL2.Newform

open TauCeti UpperHalfPlane

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Self-duality up to the specified primitive twist. Equality compares the functions
on the upper half-plane since the primitive twist has its own level. -/
def IsSelfDualUpToTwist (f : Newform N k) (ψ : PrimitiveDirichletCharacter) : Prop :=
  ⇑(f.primitiveTwist ψ.character).toCuspForm = ⇑f.conj.toCuspForm

/-- `f` is self-dual up to the twist by `ψ` if and only if its primitive twist by `ψ` and
the conjugate newform agree as functions on the upper half-plane. -/
theorem isSelfDualUpToTwist_iff (f : Newform N k) (ψ : PrimitiveDirichletCharacter) :
    f.IsSelfDualUpToTwist ψ ↔
      ⇑(f.primitiveTwist ψ.character).toCuspForm = ⇑f.conj.toCuspForm :=
  Iff.rfl

/-- The trivial twist recovers literal self-duality. -/
@[simp]
theorem isSelfDualUpToTwist_one (f : Newform N k) :
    f.IsSelfDualUpToTwist 1 ↔ f.IsSelfDual := by
  rw [isSelfDualUpToTwist_iff, PrimitiveDirichletCharacter.character_one, coe_primitiveTwist_one,
    isSelfDual_iff_conj_eq]
  exact ⟨fun h ↦ Newform.ext (DFunLike.coe_injective h.symm), fun h ↦ by rw [h]⟩

/-- A twist giving the dual has the original primitive level. -/
theorem IsSelfDualUpToTwist.primitiveTwistLevel_eq {f : Newform N k}
    {ψ : PrimitiveDirichletCharacter} (h : f.IsSelfDualUpToTwist ψ) :
    f.primitiveTwistLevel ψ.character = N := by
  rw [isSelfDualUpToTwist_iff] at h
  exact (level_eq_and_coe_eq_of_forall_notMem_qExpansion_coeff_eq _ f.conj (S := ∅)
    fun _ _ _ _ ↦ by rw [h]).1

/-- Test twisted self-duality on the good primes outside any finite exceptional set. -/
theorem isSelfDualUpToTwist_iff_forall_notMem_prime (f : Newform N k)
    (ψ : PrimitiveDirichletCharacter) (S : Finset ℕ) :
    f.IsSelfDualUpToTwist ψ ↔ ∀ p : ℕ, p.Prime → p ∉ S → p.Coprime N →
      p.Coprime ψ.level → ψ.character p * (qExpansion 1 f.toCuspForm).coeff p =
        starRingEnd ℂ ((qExpansion 1 f.toCuspForm).coeff p) := by
  rw [isSelfDualUpToTwist_iff]
  constructor
  · intro h p hp _ hpN hpψ
    rw [← qExpansion_coeff_primitiveTwist f ψ.character hp hpN hpψ, h, qExpansion_coeff_conj]
  · intro h
    obtain ⟨_, _, he⟩ :=
      exists_level_eq_and_χ_eq_and_coe_eq_of_forall_notMem_prime_qExpansion_coeff_eq
        (f.primitiveTwist ψ.character) f.conj (S ∪ ψ.level.val.primeFactors) fun p hp hpS hpL ↦ by
          obtain ⟨hpS, hp'⟩ := not_or.mp (mt Finset.mem_union.mpr hpS)
          have hpψ := hp.coprime_iff_not_dvd.mpr fun hd ↦
            hp' (Nat.mem_primeFactors.mpr ⟨hp, hd, ψ.level.pos.ne'⟩)
          have hpN := hpL.coprime_mul_left_right
          rw [qExpansion_coeff_primitiveTwist f ψ.character hp hpN hpψ, qExpansion_coeff_conj]
          exact h p hp hpS hpN hpψ
    exact he

/-- The twists giving the dual are the inverse nebentypus times the self-twists. -/
theorem isSelfDualUpToTwist_iff_mul_mem_innerTwists (f : Newform N k)
    (ψ : PrimitiveDirichletCharacter) :
    f.IsSelfDualUpToTwist ψ ↔
      SemidirectProduct.mk (ψ * PrimitiveDirichletCharacter.of f.dirichletLift) 1 ∈
        f.innerTwists := by
  rw [isSelfDualUpToTwist_iff, ← coe_primitiveTwist_dirichletLift_inv,
    ← coe_primitiveTwist_character_of f f.dirichletLift⁻¹,
    coe_primitiveTwist_eq_iff_div_mem_innerTwists, PrimitiveDirichletCharacter.of_inv,
    div_inv_eq_mul]

/-- Every newform is self-dual up to the primitive inverse nebentypus. -/
@[simp]
theorem isSelfDualUpToTwist_inv_of_dirichletLift (f : Newform N k) :
    f.IsSelfDualUpToTwist (PrimitiveDirichletCharacter.of f.dirichletLift)⁻¹ := by
  rw [← PrimitiveDirichletCharacter.of_inv, isSelfDualUpToTwist_iff,
    coe_primitiveTwist_character_of,
    coe_primitiveTwist_dirichletLift_inv]

/-- The twist realizing the contragredient is unique precisely when the newform
has no nontrivial quadratic self-twist. -/
theorem existsUnique_isSelfDualUpToTwist_iff (f : Newform N k) :
    (∃! ψ, f.IsSelfDualUpToTwist ψ) ↔ ¬ f.HasQuadraticSelfTwist := by
  have h₀ := f.isSelfDualUpToTwist_inv_of_dirichletLift
  constructor
  · intro hu h
    obtain ⟨L, hL, χ, hχ⟩ := f.hasQuadraticSelfTwist_iff.mp h
    let : NeZero L := ⟨hL.ne'⟩
    have ht : f.IsSelfDualUpToTwist
        (PrimitiveDirichletCharacter.of χ *
          (PrimitiveDirichletCharacter.of f.dirichletLift)⁻¹) := by
      rw [isSelfDualUpToTwist_iff_mul_mem_innerTwists, inv_mul_cancel_right]
      exact (isQuadraticSelfTwist_iff_mk_one_mem_innerTwists hχ.ne_one).mp hχ
    exact hχ.ne_one (PrimitiveDirichletCharacter.of_eq_one_iff.mp
      (mul_eq_right.mp (hu.unique ht h₀)))
  · intro h
    refine ⟨_, h₀, fun ψ hψ ↦ ?_⟩
    have hm := (f.isSelfDualUpToTwist_iff_mul_mem_innerTwists ψ).mp hψ
    by_contra hn
    let φ := ψ * PrimitiveDirichletCharacter.of f.dirichletLift
    have hφ : φ.character ≠ 1 :=
      mt (PrimitiveDirichletCharacter.character_eq_one_iff φ).mp (mt eq_inv_of_mul_eq_one_left hn)
    apply h
    refine (hasQuadraticSelfTwist_iff f).mpr ⟨_, φ.level.pos, φ.character, ?_⟩
    rw [isQuadraticSelfTwist_iff_mk_one_mem_innerTwists hφ,
      PrimitiveDirichletCharacter.of_character]
    exact hm

end HeckeRing.GL2.Newform
