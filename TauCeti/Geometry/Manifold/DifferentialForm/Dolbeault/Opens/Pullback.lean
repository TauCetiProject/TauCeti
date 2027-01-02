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
* `TauCeti.pairPullback_mem_typePiece`, `TauCeti.pairPullback_conj`, `TauCeti.pairPullback_del`,
  `TauCeti.pairPullback_delBar`, `TauCeti.pairPullback_d`: compatibility with the types, complex
  conjugation, `∂`, `∂bar` and `d`, and the same for `TauCeti.restrictForms`.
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
  rw [pairPullbackHom, mpullbackDolbeaultHomOfComplexManifold_apply,
    pairPullback_eq_mpullbackAlgHom]

/-- Pullback along a map of pairs acts on the component of each degree. -/
@[simp]
theorem pairPullback_apply (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X)
    (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) (k : ℕ) : pairPullback g hg h η k =
      SmoothForm.mpullback (M := Y) (M' := X) (h.restrict g Y X)
        (hg.restrict h).contMDiff_real (η k) := by
  rw [pairPullback_eq_mpullbackAlgHom, mpullbackAlgHom_apply]

/-- Pullback along a map of pairs of a form of degree `k`. -/
@[simp]
theorem pairPullback_of (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X) {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, E) X ℂ k) : pairPullback g hg h (DirectSum.of _ k φ) =
      DirectSum.of _ k
        (SmoothForm.mpullback (M := Y) (M' := X) (h.restrict g Y X)
          (hg.restrict h).contMDiff_real φ) := by
  rw [pairPullback_eq_mpullbackAlgHom, mpullbackAlgHom_of]

/-- Pullback along a map of pairs preserves the types of forms. -/
theorem pairPullback_mem_typePiece (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X)
    {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {i : ℤ × ℤ}
    (hη : η ∈ (ofComplexManifold E X).typePiece i) :
    pairPullback g hg h η ∈ (ofComplexManifold E' Y).typePiece i := by
  simpa only [pairPullbackHom_apply] using (pairPullbackHom g hg h).map_mem hη

/-- Pullback along a map of pairs commutes with complex conjugation. -/
@[simp]
theorem pairPullback_conj (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X)
    (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) :
    pairPullback g hg h ((dolbeaultAlgebraOfComplexManifold E X).conj.toEquiv η) =
      (dolbeaultAlgebraOfComplexManifold E' Y).conj.toEquiv (pairPullback g hg h η) := by
  simpa only [pairPullbackHom_apply] using (pairPullbackHom g hg h).map_conj η

/-- Pullback along a map of pairs commutes with `∂`. -/
@[simp]
theorem pairPullback_del (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X)
    (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) :
    pairPullback g hg h ((dolbeaultAlgebraOfComplexManifold E X).del η) =
      (dolbeaultAlgebraOfComplexManifold E' Y).del (pairPullback g hg h η) := by
  simpa only [pairPullbackHom_apply] using (pairPullbackHom g hg h).map_del η

/-- Pullback along a map of pairs commutes with `∂bar`. -/
@[simp]
theorem pairPullback_delBar (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X)
    (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) :
    pairPullback g hg h ((dolbeaultAlgebraOfComplexManifold E X).delBar η) =
      (dolbeaultAlgebraOfComplexManifold E' Y).delBar (pairPullback g hg h η) := by
  simpa only [pairPullbackHom_apply] using (pairPullbackHom g hg h).map_delBar η

/-- Pullback along a map of pairs commutes with the exterior derivative. -/
@[simp]
theorem pairPullback_d (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X)
    (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) :
    pairPullback g hg h ((dolbeaultAlgebraOfComplexManifold E X).d η) =
      (dolbeaultAlgebraOfComplexManifold E' Y).d (pairPullback g hg h η) := by
  simpa only [pairPullbackHom_apply] using (pairPullbackHom g hg h).map_d η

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
  pairPullback (Subtype.val : U → M) (Manifold.mdifferentiable_subtypeVal U)
    (show MapsTo (Subtype.val : U → M) (X.comap U.subtypeVal) X from fun _ ↦ Opens.mem_comap.1)

/-- Restriction to `X ∩ U` is the pullback along the inclusion `U → M`. -/
theorem restrictForms_eq_pairPullback (X U : Opens M) :
    restrictForms (E := E) X U =
      pairPullback (Subtype.val : U → M) (Manifold.mdifferentiable_subtypeVal U)
        (show MapsTo (Subtype.val : U → M) (X.comap U.subtypeVal) X from
          fun _ ↦ Opens.mem_comap.1) :=
  (rfl)

/-- Restriction to `X ∩ U` acts on the component of each degree. -/
@[simp]
theorem restrictForms_apply (X U : Opens M) (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) (k : ℕ) :
    restrictForms X U η k = SmoothForm.mpullback (M := X.comap U.subtypeVal) (M' := X)
      (MapsTo.restrict (Subtype.val : U → M) (X.comap U.subtypeVal) X fun _ ↦ Opens.mem_comap.1)
      ((Manifold.mdifferentiable_subtypeVal U).restrict _).contMDiff_real (η k) := by
  rw [restrictForms_eq_pairPullback, pairPullback_apply]

/-- Restriction to `X ∩ U` of a form of degree `k`. -/
@[simp]
theorem restrictForms_of (X U : Opens M) {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) X ℂ k) :
    restrictForms X U (DirectSum.of _ k φ) =
      DirectSum.of _ k (SmoothForm.mpullback (M := X.comap U.subtypeVal) (M' := X)
        (MapsTo.restrict (Subtype.val : U → M) (X.comap U.subtypeVal) X fun _ ↦ Opens.mem_comap.1)
        ((Manifold.mdifferentiable_subtypeVal U).restrict _).contMDiff_real φ) := by
  rw [restrictForms_eq_pairPullback, pairPullback_of]

/-- Restriction to `X ∩ U` preserves the types of forms. -/
theorem restrictForms_mem_typePiece (X U : Opens M) {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k}
    {i : ℤ × ℤ} (hη : η ∈ (ofComplexManifold E X).typePiece i) :
    restrictForms X U η ∈ (ofComplexManifold E (X.comap U.subtypeVal)).typePiece i :=
  pairPullback_mem_typePiece _ _ hη

/-- Restriction to `X ∩ U` commutes with complex conjugation. -/
@[simp]
theorem restrictForms_conj (X U : Opens M) (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) :
    restrictForms X U ((dolbeaultAlgebraOfComplexManifold E X).conj.toEquiv η) =
      (dolbeaultAlgebraOfComplexManifold E (X.comap U.subtypeVal)).conj.toEquiv
        (restrictForms X U η) :=
  pairPullback_conj _ _ η

/-- Restriction to `X ∩ U` commutes with `∂`. -/
@[simp]
theorem restrictForms_del (X U : Opens M) (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) :
    restrictForms X U ((dolbeaultAlgebraOfComplexManifold E X).del η) =
      (dolbeaultAlgebraOfComplexManifold E (X.comap U.subtypeVal)).del (restrictForms X U η) :=
  pairPullback_del _ _ η

/-- Restriction to `X ∩ U` commutes with `∂bar`. -/
@[simp]
theorem restrictForms_delBar (X U : Opens M) (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) :
    restrictForms X U ((dolbeaultAlgebraOfComplexManifold E X).delBar η) =
      (dolbeaultAlgebraOfComplexManifold E (X.comap U.subtypeVal)).delBar (restrictForms X U η) :=
  pairPullback_delBar _ _ η

/-- Restriction to `X ∩ U` commutes with the exterior derivative. -/
@[simp]
theorem restrictForms_d (X U : Opens M) (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) :
    restrictForms X U ((dolbeaultAlgebraOfComplexManifold E X).d η) =
      (dolbeaultAlgebraOfComplexManifold E (X.comap U.subtypeVal)).d (restrictForms X U η) :=
  pairPullback_d _ _ η

end FiniteDimensional

end TauCeti
