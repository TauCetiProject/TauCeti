/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Localizations restricted to the images of compatible idempotents

Let `f : M → M'` be a localization of modules at a submonoid `S`, and let `p` and `p'` be
endomorphisms of `M` and `M'` with `f ∘ p = p' ∘ f`. Let `P` be a submodule of `M` containing the
image of `p`, and `P'` a submodule of `M'` containing the image of `p'` and fixed pointwise by `p'`
(so `P'` is the image of `p'`, which is then idempotent), such that `f` maps `P` into `P'`. Then
the restriction `P → P'` of `f` is again a localization at `S` (`IsLocalizedModule.restrict`).

The typical case is a splitting `M = ⨁ i, Mᵢ` given by orthogonal idempotents `pᵢ` and a compatible
splitting of `M'` by idempotents `p'ᵢ`: each summand `M'ᵢ` of the localization is then the
localization of the corresponding summand `Mᵢ`. For instance, the homology of a complex split by
idempotent chain maps splits accordingly, and the splitting is compatible with localizing the
complex.

## Main statements

* `IsLocalizedModule.restrict`: the restriction of a localization to the images of compatible
  idempotents is a localization.
-/

public section

namespace IsLocalizedModule

variable {R : Type*} [CommSemiring R] (S : Submonoid R)
  {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M'] [Module R M] [Module R M']
  {f : M →ₗ[R] M'} {p : Module.End R M} {p' : Module.End R M'}
  {P : Submodule R M} {P' : Submodule R M'}

/-- **A localization restricts to the images of compatible idempotents.** Let `f : M → M'` be a
localization at `S` with `f ∘ p = p' ∘ f`. If `P` contains the image of `p`, `P'` contains the
image of `p'` and is fixed pointwise by `p'`, and `f` maps `P` into `P'`, then the restriction
`P → P'` of `f` is a localization at `S`.

The endomorphism `p'` commutes with the action of `S`, which is bijective on `M'`; so `S` acts
bijectively on `P'`. A fraction `y = f x / s` in `P'` is also `p' y = f (p x) / s`. -/
theorem restrict [IsLocalizedModule S f] (hp : ∀ x, p x ∈ P) (hp' : ∀ y, p' y ∈ P')
    (hfix : ∀ y ∈ P', p' y = y) (hf : ∀ x ∈ P, f x ∈ P') (h : f ∘ₗ p = p' ∘ₗ f) :
    IsLocalizedModule S (f.restrict hf) := by
  refine ⟨fun s => ?_, fun y => ?_, fun {x₁ x₂} hx => ?_⟩
  · -- The action of `s` on `P'` is bijective.
    have hs := (Module.End.isUnit_iff _).mp (map_units f s)
    refine (Module.End.isUnit_iff _).mpr ⟨fun y z hyz => Subtype.ext <| hs.1 ?_, fun y => ?_⟩
    · simpa using congrArg Subtype.val hyz
    · obtain ⟨z, hz⟩ := hs.2 y
      refine ⟨⟨p' z, hp' z⟩, Subtype.ext ?_⟩
      have hz' : (s : R) • z = (y : M') := by simpa using hz
      simp only [Module.algebraMap_end_apply, SetLike.val_smul]
      rw [← map_smul, hz', hfix _ y.property]
  · -- A fraction `f x / s` lying in `P'` is `f (p x) / s`.
    obtain ⟨⟨x, s⟩, hxs⟩ := surj S f (y : M')
    refine ⟨⟨⟨p x, hp x⟩, s⟩, Subtype.ext ?_⟩
    simp only [LinearMap.coe_restrict_apply]
    rw [← LinearMap.comp_apply, h, LinearMap.comp_apply, ← hxs, LinearMap.map_smul_of_tower,
      hfix _ y.property]
    rfl
  · obtain ⟨c, hc⟩ := exists_of_eq (S := S) (f := f) (congrArg Subtype.val hx)
    exact ⟨c, Subtype.ext hc⟩

end IsLocalizedModule
