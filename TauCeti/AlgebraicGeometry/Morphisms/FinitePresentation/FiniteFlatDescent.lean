/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic.Algebraize
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.RingTheory.Finiteness.FiniteProjectiveDescent

/-!
# Local finite presentation along finite locally free surjections

If a composite `Y ⟶ X ⟶ S` is locally of finite presentation and the first morphism is finite
locally free and surjective, then `X ⟶ S` is locally of finite presentation. This is the finite
cover case of the Stacks Project, Tag 02KL.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.LocallyOfFinitePresentation

universe u

/-- Local finite presentation descends through a finite, flat, locally finitely presented
surjection on the source. -/
theorem of_comp_isFinite_flat_surjective {Y X S : Scheme.{u}} (p : Y ⟶ X) (f : X ⟶ S)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [Surjective p]
    [LocallyOfFinitePresentation (p ≫ f)] : LocallyOfFinitePresentation f := by
  constructor
  intro U hU V hV hVU
  have hW := hV.preimage p
  let a : Γ(S, U) →+* Γ(X, V) := (f.appLE U V hVU).hom
  let b : Γ(X, V) →+* Γ(Y, p ⁻¹ᵁ V) := (p.app V).hom
  algebraize [a, b, b.comp a]
  have hcomp : Algebra.FinitePresentation Γ(S, U) Γ(Y, p ⁻¹ᵁ V) := by
    have h := (p ≫ f).finitePresentation_appLE hU hW (fun _ hx ↦ hVU hx)
    rw [← p.appLE_comp_appLE f U V (p ⁻¹ᵁ V) hVU le_rfl, Scheme.Hom.appLE_eq_app,
      CommRingCat.hom_comp] at h
    exact RingHom.finitePresentation_algebraMap.mp h
  have : Module.Finite Γ(X, V) Γ(Y, p ⁻¹ᵁ V) :=
    RingHom.finite_algebraMap.mp (p.finite_app V hV)
  have : Module.Projective Γ(X, V) Γ(Y, p ⁻¹ᵁ V) := p.projective_app ⟨V, hV⟩
  have : Surjective (p ∣_ V) := IsZariskiLocalAtTarget.restrict ‹Surjective p› V
  have e : Arrow.mk (p ∣_ V) ≅ Arrow.mk (Spec.map (p.app V)) :=
    Arrow.isoMk hW.isoSpec hV.isoSpec <| by
      simpa only [Arrow.mk_hom, IsAffineOpen.isoSpec_hom] using
        Scheme.Opens.toSpecΓ_naturality p V
  have : Surjective (Spec.map (p.app V)) :=
    (MorphismProperty.arrow_mk_iso_iff @Surjective e).mp inferInstance
  have : Module.FaithfullyFlat Γ(X, V) Γ(Y, p ⁻¹ᵁ V) :=
    .of_comap_surjective (Spec.map (p.app V)).surjective
  exact RingHom.finitePresentation_algebraMap.mpr
    (Algebra.FinitePresentation.of_finite_projective_of_faithfullyFlat (B := Γ(Y, p ⁻¹ᵁ V)))

end AlgebraicGeometry.LocallyOfFinitePresentation
