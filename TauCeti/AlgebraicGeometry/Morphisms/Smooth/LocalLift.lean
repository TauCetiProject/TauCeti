/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth

/-!
# Lifting affine points of a smooth scheme over nilpotent thickenings

Let `f : X ⟶ S` be a smooth morphism of schemes, `V ⊆ X` and `U ⊆ S` affine opens with
`V ⊆ f⁻¹ U`, and `ψ : C ⟶ D` a surjective ring map with nilpotent kernel. Every point
`x : Spec D ⟶ X` with image in `V`, lying over `Spec.map ψ ≫ t` for some `t : Spec C ⟶ S`, lifts to
a point `y : Spec C ⟶ X` over `t` (`AlgebraicGeometry.IsAffineOpen.exists_lift_of_smooth`). Since
affine opens cover `X`, every point of `X` has an open neighbourhood on which such lifts exist
(`AlgebraicGeometry.Smooth.exists_opens_forall_exists_lift`); over a local ring `D` the lift exists
for every point (`AlgebraicGeometry.Smooth.exists_lift_of_isLocalRing`).

This is the infinitesimal lifting property of [Stacks 02H6] on an affine open of the source; it
follows from formal smoothness of the ring map `Γ(S, U) ⟶ Γ(X, V)`, through
`TauCeti.AlgebraicGeometry.exists_lift_of_formallySmooth_appLE`. For smooth affine morphisms
and first-order thickenings with affine target, lifts exist globally
(`TauCeti.AlgebraicGeometry.FormallySmooth.of_smooth_of_isAffineHom`); here `f` need not be affine
and the kernel of `ψ` need only be nilpotent, and the lifts are local on the source.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Shimura/AbelianScheme/TangentCoordinates.lean` (`New.exists_isEtaleChart`, the existence
half of `New.IsEtaleChart`), there with étale coordinates and square-zero kernels.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S) {C D : CommRingCat.{u}} {ψ : C ⟶ D}

/-- **Infinitesimal lifting on an affine open.** Let `f : X ⟶ S` be smooth, `V ⊆ f⁻¹ U` affine
opens, and `ψ : C ⟶ D` surjective with nilpotent kernel. A point `x : Spec D ⟶ X` with image in
`V` and lying over `Spec.map ψ ≫ t` lifts to a point `y : Spec C ⟶ X` over `t`. -/
theorem IsAffineOpen.exists_lift_of_smooth [Smooth f] {U : S.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hψ : Function.Surjective ψ)
    (hψ_nil : IsNilpotent (RingHom.ker ψ.hom)) (t : Spec C ⟶ S) (x : Spec D ⟶ X)
    (hx : Set.range x ⊆ V) (h : x ≫ f = Spec.map ψ ≫ t) :
    ∃ y : Spec C ⟶ X, Spec.map ψ ≫ y = x ∧ y ≫ f = t := by
  have : IsClosedImmersion (Spec.map ψ) := IsClosedImmersion.spec_of_surjective ψ hψ
  refine TauCeti.AlgebraicGeometry.exists_lift_of_formallySmooth_appLE (Spec.map ψ) x f ?_ hU hV hVU
    (f.smooth_appLE hU hV hVU).formallySmooth t h hx
  -- The kernel of `Spec.map ψ` on global sections is that of `ψ`, read in `Γ(Spec C, ⊤)`.
  rw [Scheme.Hom.ker_appTop_eq_ideal_ker, Scheme.Hom.ker_Spec_map_ideal_top]
  obtain ⟨n, hn⟩ := hψ_nil
  exact ⟨n, by simp [← Ideal.map_pow, hn]⟩

/-- **Infinitesimal lifting near a point.** Every point `a` of a smooth `f : X ⟶ S` has an open
neighbourhood `V` such that, for every surjective `ψ : C ⟶ D` with nilpotent kernel, every point
`x : Spec D ⟶ X` with image in `V` and lying over `Spec.map ψ ≫ t` lifts to a point
`y : Spec C ⟶ X` over `t`. -/
theorem Smooth.exists_opens_forall_exists_lift [Smooth f] (a : X) :
    ∃ V : X.Opens, a ∈ V ∧ ∀ ⦃C D : CommRingCat.{u}⦄ ⦃ψ : C ⟶ D⦄, Function.Surjective ψ →
      IsNilpotent (RingHom.ker ψ.hom) → ∀ (t : Spec C ⟶ S) (x : Spec D ⟶ X),
        Set.range x ⊆ V → x ≫ f = Spec.map ψ ≫ t →
          ∃ y : Spec C ⟶ X, Spec.map ψ ≫ y = x ∧ y ≫ f = t := by
  obtain ⟨U, hU, haU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show f a ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨V, hV, haV, hVU⟩ := exists_isAffineOpen_mem_and_subset (show a ∈ f ⁻¹ᵁ U from haU)
  exact ⟨V, haV, fun _ _ _ hψ hψ_nil t x hx h ↦
    IsAffineOpen.exists_lift_of_smooth f hU hV (fun _ h ↦ hVU h) hψ hψ_nil t x hx h⟩

/-- **Infinitesimal lifting of local points.** Let `f : X ⟶ S` be smooth and `ψ : C ⟶ D` a
surjective ring map with nilpotent kernel onto a local ring. Every point `x : Spec D ⟶ X` lying
over `Spec.map ψ ≫ t` lifts to a point `y : Spec C ⟶ X` over `t`. -/
theorem Smooth.exists_lift_of_isLocalRing [Smooth f] [IsLocalRing D] (hψ : Function.Surjective ψ)
    (hψ_nil : IsNilpotent (RingHom.ker ψ.hom)) (t : Spec C ⟶ S) (x : Spec D ⟶ X)
    (h : x ≫ f = Spec.map ψ ≫ t) : ∃ y : Spec C ⟶ X, Spec.map ψ ≫ y = x ∧ y ≫ f = t := by
  obtain ⟨V, hV, hlift⟩ := Smooth.exists_opens_forall_exists_lift f (x (IsLocalRing.closedPoint D))
  refine hlift hψ hψ_nil t x ?_ h
  rintro _ ⟨q, rfl⟩
  exact (Scheme.preimage_eq_top_of_closedPoint_mem x hV).ge (Set.mem_univ q)

end AlgebraicGeometry
