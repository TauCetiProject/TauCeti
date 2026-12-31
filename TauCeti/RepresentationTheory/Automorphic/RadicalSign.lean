/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Character
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.RadicalCharacter
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.Data.ZMod.IntUnitsPower

/-!
# The central sign test for a real Weil parameter

The test takes a monoid element `t` and an invariant character `χ` as independent
inputs. It says that `π t` acts by the scalar `r.radicalCharacter (φ := φ) χ hχ (-1)`.
In the application, a real cocharacter `a` of the connected centre supplies
`t = a(-1)` in the maximal compact subgroup and the corresponding dual character
`χ`. This tests the central sign at `a(-1)` alone. To recover all component
signs invisible to the infinitesimal character, test every real cocharacter of
the connected centre.

## References

J. Adams and D. A. Vogan, Jr., *Contragredient representations and characterizing the
local Langlands correspondence*, [arXiv:1201.0496](https://arxiv.org/abs/1201.0496),
Proposition 4.6 and Definition 6.6.
-/

public section

open TauCeti.ClassFieldTheory TauCeti.ClassFieldTheory.WeilGroupReal

namespace Representation

variable {N Γ K k V W : Type*} [Group N] [Group Γ] [Monoid K] [CommSemiring k]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W] {φ : Γ →* MulAut N}
  (π : Representation k K V) (t : K) (r : WeilGroupReal →* N ⋊[φ] Γ)
  (χ : N →* kˣ) (hχ : ∀ c x, χ (φ c x) = χ x)

/-- For independent inputs `t` and `χ`, the action of `t` is scalar multiplication by
`r.radicalCharacter (φ := φ) χ hχ (-1)`. To test a central sign, the caller takes `t = a(-1)`
and `χ` dual to the same real central cocharacter `a`. -/
def HasRadicalSign : Prop :=
  ∀ v, π t v = (r.radicalCharacter (φ := φ) χ hχ (-1) : k) • v

/-- The sign test says that `t` acts by `χ` of the normal component of `r j`. -/
theorem hasRadicalSign_iff :
    π.HasRadicalSign t r χ hχ ↔ ∀ v, π t v = (χ (r j).left : k) • v := by
  simp only [HasRadicalSign, MonoidHom.radicalCharacter_neg_one]

variable {π r} {σ : Representation k K W} {s : WeilGroupReal →* N ⋊[φ] Γ}

/-- The sign test depends only on the isomorphism class of the representation
and the conjugacy class of the image of `j`. -/
theorem hasRadicalSign_congr (e : π.Equiv σ) (h : IsConj (r j) (s j)) :
    π.HasRadicalSign t r χ hχ ↔ σ.HasRadicalSign t s χ hχ := by
  unfold HasRadicalSign
  have hs := MonoidHom.radicalCharacter_norm_eq_of_isConj χ hχ h
  rw [norm_j] at hs
  rw [hs, e.toLinearEquiv.surjective.forall]
  refine forall_congr' fun v ↦ ?_
  have he : e.toLinearEquiv (π t v) = σ t (e.toLinearEquiv v) := by
    simpa only [Equiv.toLinearEquiv_apply] using
      IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap t v
  rw [← he, ← map_smul, e.toLinearEquiv.injective.eq_iff]

/-- For a line the sign comparison is an equality of values of characters. -/
@[simp]
theorem hasRadicalSign_ofLinearCharacter_iff (ψ : K →* kˣ) :
    (ofLinearCharacter ψ).HasRadicalSign t r χ hχ ↔ ψ t = χ (r j).left := by
  rw [hasRadicalSign_iff]
  constructor
  · intro h
    apply Units.ext
    simpa using h 1
  · intro h v
    rw [ofLinearCharacter_apply, h, smul_eq_mul]

/-- For real `GL₁`, the central sign comparison detects exactly the parity, independently
of the two complex exponents. Here `c` is the projection of the Weil parameter to the
acting group. In particular the trivial character has parity zero and the sign character
has parity one. -/
theorem hasRadicalSign_realUnitsCharacter_iff (s t : ℂ) (ε δ : ZMod 2)
    (c : WeilGroupReal →* Γ) :
    (ofLinearCharacter (TauCeti.realUnitsCharacter s ε).toMonoidHom).HasRadicalSign (-1)
      (SemidirectProduct.mulEquivProd.symm.toMonoidHom.comp
        ((WeilGroupReal.character t δ).toMonoidHom.prod c)) (MonoidHom.id ℂˣ)
      (by simp) ↔ ε = δ := by
  rw [hasRadicalSign_ofLinearCharacter_iff, Units.ext_iff]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    SemidirectProduct.mulEquivProd_symm_apply_left, MonoidHom.prod_apply, MonoidHom.id_apply,
    ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
    TauCeti.realUnitsCharacter_neg_one, character_j]
  exact ⟨fun h ↦ TauCeti.eq_of_neg_one_pow_val_mul_eq (c := (1 : ℂ))
    (by norm_num) (congrArg (· * 1) h), fun h ↦ by rw [h]⟩

end Representation
