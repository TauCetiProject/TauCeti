/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Algebra
public import TauCeti.Geometry.Manifold.MFDeriv.Opens
public import TauCeti.Topology.Sets.Opens.SubtypeVal

/-!
# Pullback of forms along holomorphic maps of pairs

Let `X ⊆ M` and `Y ⊆ N` be open subsets of complex manifolds. A holomorphic map of pairs
`(N, Y) → (M, X)` is a holomorphic map `g : N → M` with `g(Y) ⊆ X`. It restricts to a holomorphic
map `Y → X`, and so acts by pullback on the algebras of complex-valued smooth forms on `X` and `Y`.
This file defines this action, as a homomorphism of algebras and as a morphism of Dolbeault
complexes, and proves that it is functorial. The restriction of the forms on `X` to `X ∩ U`, as
forms on an open subset of the complex manifold `U`, is a special case.

## Main definitions

* `TauCeti.pairPullback`: pullback along a holomorphic map of pairs, as a homomorphism of algebras.
* `TauCeti.pairPullbackHom`: pullback along a holomorphic map of pairs, as a morphism of Dolbeault
  complexes.
* `TauCeti.restrictForms`: restriction of the forms on `X` to `X ∩ U`.

## Main results

* `TauCeti.pairPullback_id`, `TauCeti.pairPullback_comp`: functoriality.
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Manifold DirectSum TauCeti.ComplexManifold

namespace TauCeti

open Hodge SmoothForm SmoothAlmostComplexStructure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℂ, F) ∞ P]
  {X : Opens M} {Y : Opens N} {g : N → M}

section CompleteSpace

variable [CompleteSpace E]

/-- Pullback of the smooth forms on `X` along a holomorphic map `g : N → M` with `g(Y) ⊆ X`, giving
smooth forms on `Y`. -/
def pairPullback (g : N → M) (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X) :
    (⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) →ₐ[ℂ] ⨁ k, SmoothForm 𝓘(ℝ, E') Y ℂ k :=
  mpullbackAlgHom ℂ ℂ (M := Y) (M' := X) (h.restrict g Y X) (hg.restrict h).contMDiff_real

/-- Pullback along a map of pairs is the pullback of forms along its restriction `Y → X`. -/
theorem pairPullback_eq_mpullbackAlgHom (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g)
    (h : MapsTo g Y X) : pairPullback g hg h =
      mpullbackAlgHom ℂ ℂ (M := Y) (M' := X) (h.restrict g Y X) (hg.restrict h).contMDiff_real :=
  (rfl)

/-- Pullback of forms along a holomorphic map `g : N → M` with `g(Y) ⊆ X`, as a morphism of
Dolbeault complexes. -/
def pairPullbackHom (g : N → M) (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X) :
    DolbeaultComplex.Hom (dolbeaultAlgebraOfComplexManifold E X).toDolbeaultComplex
      (dolbeaultAlgebraOfComplexManifold E' Y).toDolbeaultComplex :=
  mpullbackDolbeaultHomOfComplexManifold (M := Y) (M' := X) (h.restrict g Y X) (hg.restrict h)

/-- The morphism of Dolbeault complexes induced by a map of pairs is pullback of forms. -/
@[simp]
theorem pairPullbackHom_apply (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X)
    (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) : pairPullbackHom g hg h η = pairPullback g hg h η := by
  rw [pairPullbackHom, mpullbackDolbeaultHom_apply, pairPullback_eq_mpullbackAlgHom]

end CompleteSpace

section FiniteDimensional

variable [FiniteDimensional ℂ E]

/-- Pullback along the identity is the identity. -/
@[simp]
theorem pairPullback_id (h : MapsTo id (X : Set M) X) :
    pairPullback id mdifferentiable_id h = AlgHom.id ℂ (⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) := by
  have hid : h.restrict id (X : Set M) (X : Set M) = id := by
    ext x
    simp
  simp only [pairPullback_eq_mpullbackAlgHom, hid]
  exact mpullbackAlgHom_id

/-- Pullback along a composition of maps of pairs is the composition of the pullbacks. -/
theorem pairPullback_comp {Z : Opens P} {f : M → P} (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f)
    (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (hXZ : MapsTo f X Z) (hYX : MapsTo g Y X) :
    pairPullback (f ∘ g) (hf.comp hg) (hXZ.comp hYX) =
      (pairPullback g hg hYX).comp (pairPullback f hf hXZ) := by
  have hcomp : ((hXZ.comp hYX).restrict (f ∘ g) Y Z : Y → Z) =
      Function.comp (β := X) (hXZ.restrict f X Z) (hYX.restrict g Y X) :=
    funext fun y ↦ Subtype.ext ((hXZ.comp hYX).val_restrict_apply y)
  simp only [pairPullback_eq_mpullbackAlgHom, hcomp]
  exact mpullbackAlgHom_comp _ _ _ _

/-- The restriction to `X ∩ U` of the forms on `X`, where `X ∩ U` is regarded as the open subset
`X.comap U.subtypeVal` of the complex manifold `U`. -/
def restrictForms (X U : Opens M) :
    (⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) →ₐ[ℂ]
      ⨁ k, SmoothForm 𝓘(ℝ, E) (X.comap U.subtypeVal) ℂ k :=
  pairPullback (Subtype.val : U → M) (Manifold.mdifferentiable_subtype_val U)
    (show MapsTo (Subtype.val : U → M) (X.comap U.subtypeVal) X from fun _ ↦ Opens.mem_comap.1)

/-- Restriction to `X ∩ U` is the pullback along the inclusion `U → M`. -/
theorem restrictForms_eq_pairPullback (X U : Opens M) :
    restrictForms (E := E) X U =
      pairPullback (Subtype.val : U → M) (Manifold.mdifferentiable_subtype_val U)
        (show MapsTo (Subtype.val : U → M) (X.comap U.subtypeVal) X from
          fun _ ↦ Opens.mem_comap.1) :=
  (rfl)

end FiniteDimensional

end TauCeti
