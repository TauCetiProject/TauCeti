/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Lifting transformations with prescribed components

Along a right fibration, a natural transformation lifts backwards from any lift
of its target. We may prescribe the lift of each component independently. This
allows a transformation into a constant diagram to be represented by a functor
into a slice with exactly the specified arrows as its objects.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.RightFibration

variable {X Y A : SSet.{u}}

private abbrev points (A : SSet.{u}) : SSet.{u} :=
  (Functor.const _).obj (A _⦋0⦌)

private def incl (A : SSet.{u}) : points A ⟶ A where
  app n := A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun a ↦ (A.map_map_const_zero f.unop a).symm

private instance (A : SSet.{u}) : Mono (incl A) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  change Mono (A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op)
  rw [mono_iff_injective]
  refine Function.LeftInverse.injective
    (g := A.map (SimplexCategory.const ⦋0⦌ n.unop 0).op) ?_
  intro a
  rw [map_map_const_zero]
  simp

private def assemble (e : A _⦋0⦌ → X _⦋1⦌) : points A ⊗ Δ[1] ⟶ X where
  app n := ↾fun x ↦ (yonedaEquiv.symm (e x.1)).app n x.2
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    (yonedaEquiv.symm (e x.1)).naturality_apply f x.2

/-- A natural transformation lifts backwards with prescribed component edges. -/
theorem exists_lift_with_components (p : X ⟶ Y) [RightFibration p]
    {F G : A ⟶ Y} (H : Homotopy F G) (g : A ⟶ X) (hg : g ≫ p = G)
    (e : A _⦋0⦌ → X _⦋1⦌) (ht : ∀ a, X.δ 0 (e a) = g.app _ a)
    (hp : ∀ a, p.app _ (e a) = (H.component a).edge) :
    ∃ L : A ⊗ Δ[1] ⟶ X, ι₁ ≫ L = g ∧ L ≫ p = H.h ∧
      ∀ a, lift (const a) (𝟙 _) ≫ L = yonedaEquiv.symm (e a) := by
  have hL : assemble e ≫ p = incl A ▷ Δ[1] ≫ H.h := by
    ext n x
    have h : yonedaEquiv.symm (e x.1) ≫ p = lift (const x.1) (𝟙 _) ≫ H.h := by
      rw [yonedaEquiv_symm_comp, hp, Homotopy.component_edge, Equiv.symm_apply_apply]
    exact congrArg (fun f : Δ[1] ⟶ Y ↦ f.app n x.2) h
  have h₁ : incl A ≫ g = ι₁ ≫ assemble e := by
    ext n a
    have h : (const a : Δ[0] ⟶ A) ≫ g =
        stdSimplex.δ 0 ≫ yonedaEquiv.symm (e a) := by
      rw [const_comp, stdSimplex.δ_comp_yonedaEquiv_symm, ht, yonedaEquiv_symm_zero]
    rw [stdSimplex.δ_zero_eq_const] at h
    exact congrArg (fun f : Δ[0] ⟶ X ↦ f.app n (stdSimplex.const 0 0 n)) h
  obtain ⟨L, hL₁, hi, hLp⟩ := exists_lift_cylinder_ι₁_of_mono (incl A) p H.h g (assemble e)
    (hg.trans H.h₁.symm) hL h₁
  refine ⟨L, hL₁, hLp, fun a ↦ ?_⟩
  ext n x
  exact congrArg (fun f : points A ⊗ Δ[1] ⟶ X ↦ f.app n (a, x)) hi

end SSet.RightFibration
