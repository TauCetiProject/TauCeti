/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# Fibered categories

Supplements to Mathlib's `Functor.IsFibered` API, providing the bidirectional characterization
of fibered functors in terms of the existence of strongly cartesian lifts.

## Main declarations

* `CategoryTheory.Functor.IsFibered.iff_exists_isStronglyCartesian`: a functor `p : 𝒳 ⥤ 𝒮` is
  fibered iff every morphism into the image of an object admits a strongly cartesian lift.
* `CategoryTheory.Functor.IsPreFibered.exists_iso_hom_comp_map_eq`: for a prefibered functor `p`,
  every morphism to `p.obj x` is, up to an isomorphism of its source, the image of a morphism
  to `x`.

## References

* [A. Grothendieck, M. Raynaud, *SGA 1*](https://arxiv.org/abs/math/0206203), Exposé VI
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

/-- A functor `p : 𝒳 ⥤ 𝒮` is fibered iff every morphism into the image of an object admits a
strongly cartesian lift. -/
lemma IsFibered.iff_exists_isStronglyCartesian (p : 𝒳 ⥤ 𝒮) :
    p.IsFibered ↔
      ∀ (a : 𝒳) (R : 𝒮) (f : R ⟶ p.obj a),
        ∃ (b : 𝒳) (φ : b ⟶ a), p.IsStronglyCartesian f φ := by
  refine ⟨fun _ a R f => ?_, IsFibered.of_exists_isStronglyCartesian⟩
  obtain ⟨b, φ, hφ⟩ := IsPreFibered.exists_isCartesian' (p := p) (a := a) (R := R) f
  exact ⟨b, φ, inferInstance⟩

/-- For a prefibered functor `p`, every morphism to `p.obj x` is the image of a morphism to `x`, up
to an isomorphism of its source. -/
lemma IsPreFibered.exists_iso_hom_comp_map_eq (p : 𝒳 ⥤ 𝒮) [p.IsPreFibered] {x : 𝒳} {R : 𝒮}
    (f : R ⟶ p.obj x) : ∃ (y : 𝒳) (φ : y ⟶ x) (e : R ≅ p.obj y), e.hom ≫ p.map φ = f := by
  obtain ⟨y, φ, _⟩ := IsPreFibered.exists_isCartesian p rfl f
  exact ⟨y, φ, eqToIso (IsHomLift.domain_eq p f φ).symm, by simp [IsHomLift.fac' p f φ]⟩

end CategoryTheory.Functor
