/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.UniversalConstruction.Grading
public import TauCeti.CategoryTheory.Linear.UniversalConstruction.StrongMonoidal

/-!
# Graded tensor comparisons for state spaces

In a monoidal linear category with internally graded morphisms, suppose tensoring adds
morphism degrees and the inverse unit comparison has degree zero. Placing two homogeneous
states side by side then adds their degrees. Consequently the canonical tensor comparison
is a morphism of graded modules over the full graded coefficient ring.

A finite identity resolution of the first factor makes this same comparison a graded
isomorphism. The resolution need not itself be homogeneous: a bijective degree-preserving
map between internally graded modules has a degree-preserving inverse. The unit comparison
is graded too, and is an isomorphism for a multiplicative normalized evaluation of degree
zero. These constructions use the unsigned tensor product over the coefficient ring.

The underlying universal construction and tensor comparison follow
C. Blanchet, N. Habegger, G. Masbaum and P. Vogel, *Topological quantum field theories
derived from the Kauffman bracket*, Topology 34 (1995), Proposition 1.1, and
H. Goertz, L. Marino and P. Wedrich, *Monoidal 2-categories from foam evaluation*,
arXiv:2602.11120v1, Lemmas 3.18–3.19 and 3.26(1).
-/

public section

noncomputable section

namespace TauCeti.UniversalConstruction

open CategoryTheory MonoidalCategory TensorProduct

universe u v w

-- The native monoidal graded-module category uses the carrier universe of its coefficient ring.
variable {k : Type w} [CommRing k] {R : Type v} [CommRing R] [Algebra k R]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [Linear k C]
  [∀ X Y : C, IsScalarTower k R (X ⟶ Y)]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
  (G : HomGrading k C) (ev : (𝟙_ C ⟶ 𝟙_ C) →ₗ[R] R)
  (ℛ : ℤ → Submodule k R) [GradedAlgebra ℛ]
  {e : ℤ} (hev : LinearMap.IsHomogeneous ev (G.hom (𝟙_ C) (𝟙_ C)).piece ℛ e)
  [∀ X : C, SetLike.GradedSMul ℛ (G.hom (𝟙_ C) X).piece]

section Tensor

variable
  (htensor : ∀ {X Y X' Y' : C} {p q : ℤ} {f : X ⟶ Y} {g : X' ⟶ Y'},
    f ∈ (G.hom X Y).piece p → g ∈ (G.hom X' Y').piece q →
      (f ⊗ₘ g) ∈ (G.hom (X ⊗ X') (Y ⊗ Y')).piece (p + q))
  (hunit : (λ_ (𝟙_ C)).inv ∈ (G.hom (𝟙_ C) (𝟙_ C ⊗ 𝟙_ C)).piece 0)

omit [∀ X : C, SetLike.GradedSMul ℛ (G.hom (𝟙_ C) X).piece] in
include htensor hunit in
/-- Disjoint placement adds the degrees of homogeneous states. -/
theorem stateTensor_mem {X Y : C} {p q : ℤ}
    {x : State (𝟙_ C) ev X} {y : State (𝟙_ C) ev Y}
    (hx : x ∈ (stateGrading G (𝟙_ C) ev ℛ hev X).piece p)
    (hy : y ∈ (stateGrading G (𝟙_ C) ev ℛ hev Y).piece q) :
    stateTensor ev X Y x y ∈ (stateGrading G (𝟙_ C) ev ℛ hev (X ⊗ Y)).piece (p + q) := by
  obtain ⟨a, ha, rfl⟩ := (mem_stateGrading_piece_iff G (𝟙_ C) ev ℛ hev).mp hx
  obtain ⟨b, hb, rfl⟩ := (mem_stateGrading_piece_iff G (𝟙_ C) ev ℛ hev).mp hy
  rw [stateTensor_mk]
  apply mk_mem_stateGrading_piece G (𝟙_ C) ev ℛ hev
  simpa only [zero_add] using G.comp_mem hunit (htensor ha hb)

/-- The canonical state tensor comparison as a morphism of graded coefficient modules. -/
def gradedTensorComparison (X Y : C) :
    gradedState G (𝟙_ C) ev ℛ hev X ⊗ gradedState G (𝟙_ C) ev ℛ hev Y ⟶
      gradedState G (𝟙_ C) ev ℛ hev (X ⊗ Y) :=
  GradedModuleCat.ofHom (tensorComparison ev X Y) <| by
    have := (gradedState G (𝟙_ C) ev ℛ hev X).gradedSMul
    have := (gradedState G (𝟙_ C) ev ℛ hev Y).gradedSMul
    rw [GradedModuleCat.tensorObj_grading]
    exact (gradedState G (𝟙_ C) ev ℛ hev X).grading.isHomogeneous_of_tmul_mem_tensorProductOver
      ℛ (gradedState G (𝟙_ C) ev ℛ hev Y).grading _ _ 0 fun hx hy ↦ by
        simpa only [tensorComparison_tmul, add_zero] using
          stateTensor_mem G ev ℛ hev htensor hunit hx hy

/-- Forgetting grading gives the original tensor comparison. -/
@[simp] theorem gradedTensorComparison_hom (X Y : C) :
    (gradedTensorComparison G ev ℛ hev htensor hunit X Y).hom = tensorComparison ev X Y := (rfl)

/-- A finite identity resolution in the first factor makes the canonical graded tensor
comparison an isomorphism, with no finiteness condition on the second factor. -/
def gradedTensorIsoOfIdEqSum
    (hmul : ∀ a b : 𝟙_ C ⟶ 𝟙_ C, ev (a ≫ b) = ev a * ev b)
    {X : C} {ι : Type*} (s : Finset ι)
    (a : ι → (𝟙_ C ⟶ X)) (b : ι → (X ⟶ 𝟙_ C))
    (h : ∑ i ∈ s, b i ≫ a i = 𝟙 X) (Y : C) :
    gradedState G (𝟙_ C) ev ℛ hev X ⊗ gradedState G (𝟙_ C) ev ℛ hev Y ≅
      gradedState G (𝟙_ C) ev ℛ hev (X ⊗ Y) :=
  GradedModuleCat.isoMk (tensorEquivOfIdEqSum ev hmul s a b h Y) fun p z ↦ by
    have hh := (gradedTensorComparison G ev ℛ hev htensor hunit X Y).isHomogeneous
    rw [gradedTensorComparison_hom, ← tensorEquivOfIdEqSum_toLinearMap ev hmul s a b h Y] at hh
    exact (hh.linearEquiv_mem_piece_iff p z).symm

/-- The graded isomorphism uses the canonical placement map. -/
@[simp] theorem gradedTensorIsoOfIdEqSum_hom
    (hmul : ∀ a b : 𝟙_ C ⟶ 𝟙_ C, ev (a ≫ b) = ev a * ev b)
    {X : C} {ι : Type*} (s : Finset ι)
    (a : ι → (𝟙_ C ⟶ X)) (b : ι → (X ⟶ 𝟙_ C))
    (h : ∑ i ∈ s, b i ≫ a i = 𝟙 X) (Y : C) :
    (gradedTensorIsoOfIdEqSum G ev ℛ hev htensor hunit hmul s a b h Y).hom =
      gradedTensorComparison G ev ℛ hev htensor hunit X Y := by
  apply GradedModuleCat.hom_ext
  simp only [gradedTensorIsoOfIdEqSum, GradedModuleCat.isoMk_hom_hom,
    tensorEquivOfIdEqSum_toLinearMap, gradedTensorComparison_hom]

/-- The graded inverse contracts the outgoing maps of the identity resolution. -/
@[simp] theorem gradedTensorIsoOfIdEqSum_inv_apply
    (hmul : ∀ a b : 𝟙_ C ⟶ 𝟙_ C, ev (a ≫ b) = ev a * ev b)
    {X : C} {ι : Type*} (s : Finset ι)
    (a : ι → (𝟙_ C ⟶ X)) (b : ι → (X ⟶ 𝟙_ C))
    (h : ∑ i ∈ s, b i ≫ a i = 𝟙 X) (Y : C) (z : State (𝟙_ C) ev (X ⊗ Y)) :
    (gradedTensorIsoOfIdEqSum G ev ℛ hev htensor hunit hmul s a b h Y).inv.hom z =
      ∑ i ∈ s, Submodule.Quotient.mk (a i) ⊗ₜ[R]
        stateMap (𝟙_ C) ev (b i ▷ Y ≫ (λ_ Y).hom) z := by
  simpa only [gradedTensorIsoOfIdEqSum, GradedModuleCat.isoMk_inv_hom,
    LinearEquiv.coe_coe] using tensorEquivOfIdEqSum_symm_apply ev hmul s a b h Y z

end Tensor

end TauCeti.UniversalConstruction
