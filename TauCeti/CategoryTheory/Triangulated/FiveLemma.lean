/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# The four and five lemmas for homological functors

Let `F` be a homological functor with a shift sequence from a pretriangulated category to an
abelian category, and let `φ : T ⟶ T'` be a morphism of distinguished triangles. Then `φ` induces
a morphism `CategoryTheory.Functor.homologySequenceComposableArrows₅Map` between the long exact
sequences `F^{n₀}(T₁) ⟶ F^{n₀}(T₂) ⟶ F^{n₀}(T₃) ⟶ F^{n₁}(T₁) ⟶ F^{n₁}(T₂) ⟶ F^{n₁}(T₃)` of `T`
and `T'`, for `n₀ + 1 = n₁`. The four and five lemmas then control the map on the third vertex in
degree `n₀` by the maps on the first two vertices in degrees `n₀` and `n₁`:

* `CategoryTheory.Functor.isIso_shift_map_hom₃`: `F^{n₀}(φ₃)` is an isomorphism if `F^{n₀}(φ₂)`
  and `F^{n₁}(φ₁)` are isomorphisms, `F^{n₀}(φ₁)` is an epimorphism and `F^{n₁}(φ₂)` is a
  monomorphism;
* `CategoryTheory.Functor.epi_shift_map_hom₃`: `F^{n₀}(φ₃)` is an epimorphism if `F^{n₀}(φ₂)` and
  `F^{n₁}(φ₁)` are epimorphisms and `F^{n₁}(φ₂)` is a monomorphism.

For instance, with `F` the cohomology functor of a derived category, these compare the cohomology
of the cones of two morphisms related by a commutative square.
-/

public section

open CategoryTheory Limits Pretriangulated ComposableArrows

namespace CategoryTheory.Functor

variable {C A : Type*} [Category* C] [Category* A] [HasShift C ℤ] (F : C ⥤ A) [F.ShiftSequence ℤ]
  {T T' : Triangle C}

section

variable (φ : T ⟶ T') (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)

/-- The morphism between the six-term long exact sequences of two triangles induced by a
morphism of triangles. Its components are `F^{n₀}` and `F^{n₁}` applied to the components of the
morphism of triangles. -/
noncomputable def homologySequenceComposableArrows₅Map :
    F.homologySequenceComposableArrows₅ T n₀ n₁ h ⟶
      F.homologySequenceComposableArrows₅ T' n₀ n₁ h :=
  homMk₅ ((F.shift n₀).map φ.hom₁) ((F.shift n₀).map φ.hom₂) ((F.shift n₀).map φ.hom₃)
    ((F.shift n₁).map φ.hom₁) ((F.shift n₁).map φ.hom₂) ((F.shift n₁).map φ.hom₃)
    (by simp [← Functor.map_comp, φ.comm₁]) (by simp [← Functor.map_comp, φ.comm₂])
    (by simp [F.homologySequenceδ_naturality φ n₀ n₁ h])
    (by simp [← Functor.map_comp, φ.comm₁]) (by simp [← Functor.map_comp, φ.comm₂])

@[simp]
lemma homologySequenceComposableArrows₅Map_app_zero :
    (F.homologySequenceComposableArrows₅Map φ n₀ n₁ h).app 0 = (F.shift n₀).map φ.hom₁ := by
  rw [homologySequenceComposableArrows₅Map]; rfl

@[simp]
lemma homologySequenceComposableArrows₅Map_app_one :
    (F.homologySequenceComposableArrows₅Map φ n₀ n₁ h).app 1 = (F.shift n₀).map φ.hom₂ := by
  rw [homologySequenceComposableArrows₅Map]; rfl

@[simp]
lemma homologySequenceComposableArrows₅Map_app_two :
    (F.homologySequenceComposableArrows₅Map φ n₀ n₁ h).app 2 = (F.shift n₀).map φ.hom₃ := by
  rw [homologySequenceComposableArrows₅Map]; rfl

@[simp]
lemma homologySequenceComposableArrows₅Map_app_three :
    (F.homologySequenceComposableArrows₅Map φ n₀ n₁ h).app 3 = (F.shift n₁).map φ.hom₁ := by
  rw [homologySequenceComposableArrows₅Map]; rfl

@[simp]
lemma homologySequenceComposableArrows₅Map_app_four :
    (F.homologySequenceComposableArrows₅Map φ n₀ n₁ h).app 4 = (F.shift n₁).map φ.hom₂ := by
  rw [homologySequenceComposableArrows₅Map]; rfl

@[simp]
lemma homologySequenceComposableArrows₅Map_app_five :
    (F.homologySequenceComposableArrows₅Map φ n₀ n₁ h).app 5 = (F.shift n₁).map φ.hom₃ := by
  rw [homologySequenceComposableArrows₅Map]; rfl

end

variable [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Abelian A] [F.IsHomological] (hT : T ∈ distTriang C)
  (hT' : T' ∈ distTriang C) (φ : T ⟶ T') (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)

include hT hT' h

/-- **Five lemma for a homological functor.** For a morphism `φ` of distinguished triangles,
`F^{n₀}(φ₃)` is an isomorphism if `F^{n₀}(φ₁)` is an epimorphism, `F^{n₀}(φ₂)` and `F^{n₁}(φ₁)`
are isomorphisms and `F^{n₁}(φ₂)` is a monomorphism, where `n₀ + 1 = n₁`. -/
theorem isIso_shift_map_hom₃ (h₀ : Epi ((F.shift n₀).map φ.hom₁))
    (h₁ : IsIso ((F.shift n₀).map φ.hom₂)) (h₃ : IsIso ((F.shift n₁).map φ.hom₁))
    (h₄ : Mono ((F.shift n₁).map φ.hom₂)) : IsIso ((F.shift n₀).map φ.hom₃) :=
  Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono' (k := 0) (by lia)
    (F.homologySequenceComposableArrows₅_exact T hT n₀ n₁ h)
    (F.homologySequenceComposableArrows₅_exact T' hT' n₀ n₁ h)
    (F.homologySequenceComposableArrows₅Map φ n₀ n₁ h) 0 1 2 3 4 rfl rfl rfl rfl rfl h₀ h₁ h₃ h₄

/-- **Four lemma for a homological functor.** For a morphism `φ` of distinguished triangles,
`F^{n₀}(φ₃)` is an epimorphism if `F^{n₀}(φ₂)` and `F^{n₁}(φ₁)` are epimorphisms and
`F^{n₁}(φ₂)` is a monomorphism, where `n₀ + 1 = n₁`. -/
theorem epi_shift_map_hom₃ (h₁ : Epi ((F.shift n₀).map φ.hom₂))
    (h₃ : Epi ((F.shift n₁).map φ.hom₁)) (h₄ : Mono ((F.shift n₁).map φ.hom₂)) :
    Epi ((F.shift n₀).map φ.hom₃) :=
  Abelian.epi_of_epi_of_epi_of_mono'' (k := 1) (by lia)
    (F.homologySequenceComposableArrows₅_exact T hT n₀ n₁ h)
    (F.homologySequenceComposableArrows₅_exact T' hT' n₀ n₁ h)
    (F.homologySequenceComposableArrows₅Map φ n₀ n₁ h) 1 2 3 4 rfl rfl rfl rfl h₁ h₃ h₄

end CategoryTheory.Functor
