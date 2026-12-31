/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.GlobalSections

/-!
# Affinoid morphisms are induced by their maps of global sections

Let `(A, A⁺)` and `(B, B⁺)` be Huber pairs with `A` and `B` complete and Hausdorff, and suppose the
structure presheaf of `Spa(B, B⁺)` is a sheaf. A morphism of pre-adic spaces
`f : Spa(B, B⁺) ⟶ Spa(A, A⁺)` gives a continuous ring homomorphism `A → B` by pullback on global
sections (`presentationLimitHomRingHom`). This file shows that `f` is determined by it, and that it
recovers `φ` from the morphism `Spa(φ)` induced by a continuous ring homomorphism `φ`. Hence `f` is
the morphism induced by its global-sections map. This is the affinoid case of the universal
property of `Spa(A, A⁺)`.

## Main results

* `TauCeti.ValuationSpectrum.presentationLimitAppTop_presentationLimitPreAdicSpaceComap` and
  `presentationLimitAppTop_presentationLimitPreAdicSpaceComapIso_hom`: on elements of `A`, the
  morphism and the isomorphism induced by `φ` are `φ`. Here `A` and `B` need not be complete.
* `TauCeti.ValuationSpectrum.presentationLimitPreAdicSpace_hom_ext`: two morphisms
  `Spa(B, B⁺) ⟶ Spa(A, A⁺)` with the same global-sections map are equal.
* `TauCeti.ValuationSpectrum.presentationLimitHomRingHom_presentationLimitPreAdicSpaceComap`: the
  global-sections map of `Spa(φ)` is `φ`.
* `TauCeti.ValuationSpectrum.presentationLimitPreAdicSpaceComap_presentationLimitHomRingHom`: a
  morphism is `Spa` of its global-sections map.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217 (1994),
  513–551, Proposition 2.1.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.1.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber TauCeti.Huber.PairOfDefinition

universe u

section AppTop

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (Aplus : Subring A) (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
  (hP : P.ringOfDefinition ≤ Aplus)
  {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  (P' : PairOfDefinition B) (Bplus : Subring B) (hBplus : ∀ ⦃b⦄, b ∈ Bplus → IsPowerBounded b)
  (hP' : P'.ringOfDefinition ≤ Bplus)

/-- A morphism `f : Spa(B, B⁺) ⟶ Spa(A, A⁺)` whose component on the whole space is given by
`φ : A → B` on the images of `A` and `B` has global-sections map `φ`, followed by the canonical map
from `B` to the global sections. -/
theorem presentationLimitAppTop_eq_comp_of_appLE_eq (φ : A →+* B) (hφ : Continuous φ)
    (f : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP)
    (h : presentationLimitPreAdicSpaceStructureHom P Aplus hAplus hP ⊤ ≫
        (f.toHom.appLE ⊤ ⊤ le_top).hom =
      (⟨φ, hφ⟩ : TopCommRingCat.of A ⟶ TopCommRingCat.of B) ≫
        presentationLimitPreAdicSpaceStructureHom P' Bplus hBplus hP' ⊤) :
    presentationLimitAppTop P Aplus hAplus hP f =
      (presentationLimitPreAdicSpaceStructureHom P' Bplus hBplus hP' ⊤).val.comp φ := by
  rw [presentationLimitAppTop_def]
  -- `Γ` of a morphism is by definition its component on the whole space, and the preimage of the
  -- whole space is by definition the whole space
  exact congrArg Subtype.val <| (congrArg (_ ≫ InducedCategory.Hom.hom ·)
    (PresheafedSpace.Hom.app_eq_appLE f.toHom ⊤)).trans h

/-- The global-sections map `A → 𝒪(Spa(B, B⁺))` of the morphism `Spa(B, B⁺) ⟶ Spa(A, A⁺)` induced
by a continuous ring homomorphism `φ : A → B` is `φ` followed by the canonical map from `B` to the
global sections. The rings `A` and `B` need not be complete. -/
@[simp]
theorem presentationLimitAppTop_presentationLimitPreAdicSpaceComap
    (φ : A →+* B) (hφ : Continuous φ) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
      (presentationLimitPresheaf P' Bplus)) :
    presentationLimitAppTop P Aplus hAplus hP
        (presentationLimitPreAdicSpaceComap φ hφ hplus hAplus hBplus hP hP' hsheaf) =
      (presentationLimitPreAdicSpaceStructureHom P' Bplus hBplus hP' ⊤).val.comp φ :=
  presentationLimitAppTop_eq_comp_of_appLE_eq P Aplus hAplus hP P' Bplus hBplus hP' φ hφ _
    (presentationLimitPreAdicSpaceStructureHom_comp_comap_appLE φ hφ hplus hAplus hBplus hP hP'
      hsheaf le_top)

/-- The global-sections map `A → 𝒪(Spa(B, B⁺))` of the isomorphism `Spa(B, B⁺) ≅ Spa(A, A⁺)` induced
by mutually inverse continuous ring homomorphisms `φ : A → B` and `ψ : B → A` is `φ` followed by the
canonical map from `B` to the global sections. No sheaf condition is assumed. -/
@[simp]
theorem presentationLimitAppTop_presentationLimitPreAdicSpaceComapIso_hom
    (φ : A →+* B) (hφ : Continuous φ) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus)
    (ψ : B →+* A) (hψ : Continuous ψ) (hψφ : ∀ a, ψ (φ a) = a) (hφψ : ∀ b, φ (ψ b) = b)
    (hplus' : ∀ b ∈ Bplus, ψ b ∈ Aplus) :
    presentationLimitAppTop P Aplus hAplus hP
        (presentationLimitPreAdicSpaceComapIso φ hφ hplus ψ hψ hψφ hφψ hplus' hAplus hBplus
          hP hP').hom =
      (presentationLimitPreAdicSpaceStructureHom P' Bplus hBplus hP' ⊤).val.comp φ :=
  presentationLimitAppTop_eq_comp_of_appLE_eq P Aplus hAplus hP P' Bplus hBplus hP' φ hφ _
    (presentationLimitPreAdicSpaceStructureHom_comp_comapIso_hom_appLE φ hφ hplus ψ hψ hψφ hφψ
      hplus' hAplus hBplus hP hP' le_top)

end AppTop

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T0Space A]
  {P : PairOfDefinition A} {Aplus : Subring A}

variable (P Aplus) (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
  (hP : P.ringOfDefinition ≤ Aplus)

variable {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  (P' : PairOfDefinition B) (Bplus : Subring B)
  (hBplus : ∀ ⦃b⦄, b ∈ Bplus → IsPowerBounded b) (hP' : P'.ringOfDefinition ≤ Bplus)

/-- **A morphism into an affinoid pre-adic spectrum is determined by its map of global sections**:
for complete Hausdorff `A` and `B`, two morphisms `Spa(B, B⁺) ⟶ Spa(A, A⁺)` of pre-adic spaces
with the same global-sections map `A → B` are equal, provided the structure presheaf of
`Spa(B, B⁺)` is a sheaf. -/
theorem presentationLimitPreAdicSpace_hom_ext
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
      (presentationLimitPresheaf P' Bplus))
    {f g : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP}
    (h : presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f =
      presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' g) : f = g := by
  apply presentationLimitAppTop_injective P Aplus hAplus hP
    (X := presentationLimitPreAdicSpace P' Bplus hBplus hP') hsheaf
  rw [presentationLimitHomRingHom_eq_comp_presentationLimitAppTop,
    presentationLimitHomRingHom_eq_comp_presentationLimitAppTop] at h
  exact (RingHom.cancel_left (Function.LeftInverse.injective (g :=
    (presentationLimitPreAdicSpaceTopIso P' Bplus hBplus hP').inv.val) fun b ↦
      Iso.hom_inv_id_apply (presentationLimitPreAdicSpaceTopIso P' Bplus hBplus hP') b)).mp h

/-- **The global-sections map of `Spa(φ)` is `φ`**: for complete Hausdorff `A` and `B`, pullback on
global sections recovers a continuous ring homomorphism `φ : A → B` from the morphism
`Spa(B, B⁺) ⟶ Spa(A, A⁺)` it induces. -/
@[simp]
theorem presentationLimitHomRingHom_presentationLimitPreAdicSpaceComap
    (φ : A →+* B) (hφ : Continuous φ)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
      (presentationLimitPresheaf P' Bplus)) :
    presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP'
      (presentationLimitPreAdicSpaceComap φ hφ hplus hAplus hBplus hP hP' hsheaf) = φ := by
  rw [presentationLimitHomRingHom_eq_comp_presentationLimitAppTop,
    presentationLimitAppTop_presentationLimitPreAdicSpaceComap,
    ← presentationLimitPreAdicSpaceTopIso_inv]
  ext b
  exact Iso.inv_hom_id_apply (presentationLimitPreAdicSpaceTopIso P' Bplus hBplus hP') (φ b)

/-- **A morphism into an affinoid pre-adic spectrum is induced by its map of global sections**:
for complete Hausdorff `A` and `B` and `Spa(B, B⁺)` with a sheaf as structure presheaf, a morphism
`f : Spa(B, B⁺) ⟶ Spa(A, A⁺)` is the morphism induced by its global-sections map. The plus rings
are preserved when `B⁺` is open and integrally closed (`presentationLimitHomRingHom_mem_plus`). -/
theorem presentationLimitPreAdicSpaceComap_presentationLimitHomRingHom
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
      (presentationLimitPresheaf P' Bplus))
    (f : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP)
    (hplus : ∀ a ∈ Aplus, presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f a ∈
      Bplus) :
    presentationLimitPreAdicSpaceComap
        (presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f)
        (continuous_presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f)
        hplus hAplus hBplus hP hP' hsheaf = f :=
  presentationLimitPreAdicSpace_hom_ext P Aplus hAplus hP P' Bplus hBplus hP' hsheaf
    (presentationLimitHomRingHom_presentationLimitPreAdicSpaceComap P Aplus hAplus hP P' Bplus
      hBplus hP' _ _ hplus hsheaf)

end TauCeti.ValuationSpectrum

end
