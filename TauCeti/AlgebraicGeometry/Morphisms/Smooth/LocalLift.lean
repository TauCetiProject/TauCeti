/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Lifting affine points of a smooth scheme over nilpotent thickenings

Let `f : X ⟶ S` be a smooth morphism of schemes, `V ⊆ X` and `U ⊆ S` affine opens with
`V ⊆ f⁻¹ U`, and `ψ : C ⟶ D` a surjective ring map with nilpotent kernel. Every point
`x : Spec D ⟶ X` with image in `V`, lying over `Spec.map ψ ≫ t` for some `t : Spec C ⟶ S`, lifts to
a point `y : Spec C ⟶ X` over `t` (`AlgebraicGeometry.IsAffineOpen.exists_lift_of_smooth`). Since
affine opens cover `X`, every point of `X` has an open neighbourhood on which such lifts exist
(`AlgebraicGeometry.Smooth.exists_lift_of_range_subset`); over a local ring `D` the lift exists for
every point (`AlgebraicGeometry.Smooth.exists_lift_of_isLocalRing`).

This is the infinitesimal lifting property of [Stacks 02H6] on an affine open of the source; it
follows from formal smoothness of the ring map `Γ(S, U) ⟶ Γ(X, V)`. For smooth affine morphisms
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
  -- `t` has image in `U`, since every point of `Spec C` comes from `Spec D`.
  have : TauCeti.AlgebraicGeometry.IsThickening (Spec.map ψ) := by
    refine (TauCeti.AlgebraicGeometry.IsThickening.SpecMap_iff ψ hψ).2 fun a ha ↦ ?_
    -- An element of a nilpotent ideal is nilpotent.
    obtain ⟨n, hn⟩ := hψ_nil
    exact ⟨n, by simpa [hn] using Ideal.pow_mem_pow ha n⟩
  have ht : Set.range t ⊆ U := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := (Spec.map ψ).surjective p
    have hq : f (x q) ∈ U := hVU (hx ⟨q, rfl⟩)
    rwa [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply] at hq
  -- Write `x` and `t` as ring maps into the coordinate rings of `V` and `U`.
  let x' := IsOpenImmersion.lift hV.fromSpec x (by rwa [hV.range_fromSpec])
  let t' := IsOpenImmersion.lift hU.fromSpec t (by rwa [hU.range_fromSpec])
  let ξ := Spec.preimage x'
  let τ := Spec.preimage t'
  have hx' : Spec.map ξ ≫ hV.fromSpec = x := by
    simp [ξ, x', IsOpenImmersion.lift_fac]
  have ht' : Spec.map τ ≫ hU.fromSpec = t := by
    simp [τ, t', IsOpenImmersion.lift_fac]
  let φ := f.appLE U V hVU
  have h_comm : φ ≫ ξ = τ ≫ ψ := by
    apply Spec.map_injective
    rw [← cancel_mono hU.fromSpec, Spec.map_comp, Spec.map_comp, Category.assoc,
      Category.assoc, hU.SpecMap_appLE_fromSpec f hV hVU, reassoc_of% hx', ht', h]
  -- Lift along `ψ` by formal smoothness of `φ`.
  let := φ.hom.toAlgebra
  let := τ.hom.toAlgebra
  let := (τ ≫ ψ).hom.toAlgebra
  have : Algebra.FormallySmooth Γ(S, U) Γ(X, V) :=
    RingHom.formallySmooth_algebraMap.mp
      (HasRingHomProperty.appLE @Smooth f inferInstance ⟨U, hU⟩ ⟨V, hV⟩ hVU).formallySmooth
  let ψ' : C →ₐ[Γ(S, U)] D :=
    { ψ.hom with commutes' := fun _ ↦ by simp [RingHom.algebraMap_toAlgebra] }
  let ξ' : Γ(X, V) →ₐ[Γ(S, U)] D :=
    { ξ.hom with
      commutes' := fun r ↦ by simpa [RingHom.algebraMap_toAlgebra] using congr($h_comm r) }
  let l := Algebra.FormallySmooth.liftOfSurjective ξ' ψ' hψ hψ_nil
  refine ⟨Spec.map (CommRingCat.ofHom l.toRingHom) ≫ hV.fromSpec, ?_, ?_⟩
  · -- Reducing the lift along `ψ` gives back `ξ`.
    have hl : CommRingCat.ofHom l.toRingHom ≫ ψ = ξ := by
      ext a
      exact Algebra.FormallySmooth.liftOfSurjective_apply ξ' ψ' hψ hψ_nil a
    rw [← Category.assoc, ← Spec.map_comp, hl, hx']
  · -- The lift is a map of `Γ(S, U)`-algebras, so it lies over `τ`.
    have hl : φ ≫ CommRingCat.ofHom l.toRingHom = τ := by
      ext a
      simpa [RingHom.algebraMap_toAlgebra] using l.commutes a
    rw [Category.assoc, ← hU.SpecMap_appLE_fromSpec f hV hVU, ← Category.assoc, ← Spec.map_comp,
      hl, ht']

/-- **Infinitesimal lifting near a point.** Every point `a` of a smooth `f : X ⟶ S` has an open
neighbourhood `V` such that, for every surjective `ψ : C ⟶ D` with nilpotent kernel, every point
`x : Spec D ⟶ X` with image in `V` and lying over `Spec.map ψ ≫ t` lifts to a point
`y : Spec C ⟶ X` over `t`. -/
theorem Smooth.exists_lift_of_range_subset [Smooth f] (a : X) :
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
  obtain ⟨V, hV, hlift⟩ := Smooth.exists_lift_of_range_subset f (x (IsLocalRing.closedPoint D))
  refine hlift hψ hψ_nil t x ?_ h
  -- Every point of `Spec D` specializes to the closed point, whose image lies in the open `V`.
  rintro _ ⟨q, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint q).map x.continuous).mem_open V.isOpen hV

end AlgebraicGeometry
