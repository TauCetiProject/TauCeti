/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.RadicalCharacter

/-!
# The central sign test for a real Weil parameter

For each real cocharacter of the connected centre, take its value `t`
at `-1` in the maximal compact group and the corresponding invariant
character `χ` of the dual group. Compare the action of `t` with the
value of the radical character. This checks the component of the
central character invisible to the infinitesimal character.
-/

public section

open TauCeti.ClassFieldTheory TauCeti.ClassFieldTheory.WeilGroupReal

namespace Representation

variable {N Γ K k V W : Type*} [Group N] [Group Γ] [Monoid K] [CommSemiring k]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W] {φ : Γ →* MulAut N}
  (π : Representation k K V) (t : K) (r : WeilGroupReal →* N ⋊[φ] Γ)
  (χ : N →* kˣ) (hχ : ∀ c x, χ (φ c x) = χ x)

/-- Agreement of the action of a central sign with the corresponding
radical character of the parameter. -/
@[expose] def HasRadicalSign : Prop :=
  ∀ v, π t v = (radicalCharacter r χ hχ (-1) : k) • v

theorem hasRadicalSign_iff :
    π.HasRadicalSign t r χ hχ ↔ ∀ v, π t v = (χ (r j).left : k) • v := by
  simp only [HasRadicalSign, radicalCharacter_neg_one]

variable {π r} {σ : Representation k K W} {s : WeilGroupReal →* N ⋊[φ] Γ}

/-- The sign test depends only on the isomorphism class of the compact
action and the conjugacy class of the image of `j`. -/
theorem hasRadicalSign_congr (e : π.Equiv σ) (h : IsConj (r j) (s j)) :
    π.HasRadicalSign t r χ hχ ↔ σ.HasRadicalSign t s χ hχ := by
  unfold HasRadicalSign
  have hs := radicalCharacter_norm_eq_of_isConj χ hχ h
  rw [norm_j] at hs
  rw [hs, e.toLinearEquiv.surjective.forall]
  refine forall_congr' fun v ↦ ?_
  have he : e.toLinearEquiv (π t v) = σ t (e.toLinearEquiv v) :=
    LinearMap.congr_fun (e.isIntertwining' t) v
  rw [← he, ← map_smul, e.toLinearEquiv.injective.eq_iff]

end Representation
