/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.RingTheory.Trace.Projective
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit

/-!
# The trace of a finite locally free morphism of schemes

Let `π : X ⟶ Y` be a finite, flat morphism of schemes which is locally of finite presentation.
Over an affine open `V` of `Y` the ring of functions on `π ⁻¹ᵁ V` is a finite projective algebra
over the ring of functions on `V`, so it has a trace `Algebra.projectiveTrace`. These traces
commute with restriction and glue to a morphism of `𝒪_Y`-modules `Tr_π : π_* 𝒪_X ⟶ 𝒪_Y`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.trace π`: the trace `π_* 𝒪_X ⟶ 𝒪_Y`.

## Main statements

* `AlgebraicGeometry.Scheme.Hom.trace_app_apply`: over an affine open `V`, the trace is the trace
  of the finite projective algebra `Γ(X, π ⁻¹ᵁ V)` over `Γ(Y, V)`.

## References

* The Stacks Project, Section 49.3 (0BVH), the trace of a finite locally free morphism, and
  Exercise 111.22.7 (02DV), the trace of a finite locally free algebra.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]

/-- The trace over an affine open of the target, as a linear map on the sections of `π_* 𝒪_X`. -/
private noncomputable def affineTrace {V : Y.Opens} (hV : IsAffineOpen V) :
    Γ((Scheme.Modules.pushforward π).obj (SheafOfModules.unit X.ringCatSheaf), V) →ₗ[Γ(Y, V)]
      Γ(Y, V) :=
  letI := (π.app V).hom.toAlgebra
  haveI : Module.Finite Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := π.finite_app V hV
  haveI := π.projective_app ⟨V, hV⟩
  Algebra.projectiveTrace Γ(Y, V) Γ(X, π ⁻¹ᵁ V) ∘ₗ
    (Scheme.Modules.pushforwardUnitSectionsLinearEquiv π V).toLinearMap

private theorem affineTrace_apply {V : Y.Opens} (hV : IsAffineOpen V) (s : Γ(X, π ⁻¹ᵁ V)) :
    letI := (π.app V).hom.toAlgebra
    haveI : Module.Finite Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := π.finite_app V hV
    haveI := π.projective_app ⟨V, hV⟩
    π.affineTrace hV s = Algebra.projectiveTrace Γ(Y, V) Γ(X, π ⁻¹ᵁ V) s :=
  letI := (π.app V).hom.toAlgebra
  haveI : Module.Finite Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := π.finite_app V hV
  haveI := π.projective_app ⟨V, hV⟩
  congrArg (Algebra.projectiveTrace Γ(Y, V) Γ(X, π ⁻¹ᵁ V))
    (Scheme.Modules.pushforwardUnitSectionsLinearEquiv_apply π V s)

private theorem affineTrace_restrict {V V' : Y.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (h : V' ≤ V) (s : Γ(X, π ⁻¹ᵁ V)) :
    π.affineTrace hV' (X.presheaf.map (homOfLE (π.preimage_mono h)).op s) =
      Y.presheaf.map (homOfLE h).op (π.affineTrace hV s) := by
  let := (π.app V).hom.toAlgebra
  let := (π.app V').hom.toAlgebra
  let := (Y.presheaf.map (homOfLE h).op).hom.toAlgebra
  let := (X.presheaf.map (homOfLE (π.preimage_mono h)).op).hom.toAlgebra
  let := (Y.presheaf.map (homOfLE h).op ≫ π.app V').hom.toAlgebra
  obtain ⟨_, _, _, ⟨_, _⟩, _, _⟩ := π.isPushout_and_projective_app_restrict hV hV' h
  -- The algebra maps in the pushout lemma are the two restriction maps, by the definition of the
  -- algebra structures above.
  exact (π.affineTrace_apply hV' _).trans <|
    (Algebra.projectiveTrace_algebraMap_of_isPushout Γ(Y, V') Γ(X, π ⁻¹ᵁ V') s).trans
      (congrArg (Y.presheaf.map (homOfLE h).op) (π.affineTrace_apply hV s).symm)

/-- **The trace `π_* 𝒪_X ⟶ 𝒪_Y` of a finite locally free morphism `π : X ⟶ Y`**, the morphism of
`𝒪_Y`-modules which over every affine open `V` of `Y` is the trace of the finite projective algebra
`Γ(X, π ⁻¹ᵁ V)` over `Γ(Y, V)` (`AlgebraicGeometry.Scheme.Hom.trace_app_apply`). -/
noncomputable def trace :
    (Scheme.Modules.pushforward π).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
  TauCeti.SheafOfModules.homOfIsBasis Y.isBasis_range_affineOpens
    (fun V ↦ π.affineTrace V.property)
    (fun {V V'} i s ↦ π.affineTrace_restrict V'.property V.property i.le s)

/-- Over an affine open `V` of `Y`, the trace of a finite locally free morphism is the trace of the
finite projective algebra `Γ(X, π ⁻¹ᵁ V)` over `Γ(Y, V)`. -/
theorem trace_app_apply {V : Y.Opens} (hV : IsAffineOpen V) (s : Γ(X, π ⁻¹ᵁ V)) :
    letI := (π.app V).hom.toAlgebra
    haveI : Module.Finite Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := π.finite_app V hV
    haveI := π.projective_app ⟨V, hV⟩
    Scheme.Modules.Hom.app π.trace V s = Algebra.projectiveTrace Γ(Y, V) Γ(X, π ⁻¹ᵁ V) s :=
  (TauCeti.SheafOfModules.homOfIsBasis_app Y.isBasis_range_affineOpens
    (M := (Scheme.Modules.pushforward π).obj (SheafOfModules.unit X.ringCatSheaf))
    (N := SheafOfModules.unit Y.ringCatSheaf) (fun V ↦ π.affineTrace V.property)
    (fun {V V'} i s ↦ π.affineTrace_restrict V'.property V.property i.le s) ⟨V, hV⟩ s).trans
    (π.affineTrace_apply hV s)

end AlgebraicGeometry.Scheme.Hom
