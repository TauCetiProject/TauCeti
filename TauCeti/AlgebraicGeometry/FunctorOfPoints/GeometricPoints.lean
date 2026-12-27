/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.Yoneda

/-!
# Surjectivity from geometric points

A natural transformation surjective on geometric points induces a surjective map between its
representing schemes, by the geometric-point lifting criterion for scheme morphisms.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite

universe u v

/-- A natural transformation between represented functors over a scheme induces a surjective
scheme morphism if it is surjective at all algebraically closed field-valued test points. -/
theorem CategoryTheory.Functor.RepresentableBy.surjective_of_homEquiv_comp
    {S : Scheme.{u}} {D P : Over S} {F G : (Over S)ᵒᵖ ⥤ Type v}
    (rD : F.RepresentableBy D) (rP : G.RepresentableBy P) (α : F ⟶ G)
    (φ : D ⟶ P) (hφ : ∀ {T : Over S} (x : T ⟶ D),
      rP.homEquiv (x ≫ φ) = α.app (op T) (rD.homEquiv x))
    (hα : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      Function.Surjective (α.app (op (Over.mk g)))) :
    Surjective φ.left := by
  refine φ.left.surjective_of_geometricPoint_lifts fun K _ _ p ↦ ?_
  let q : Over.mk (p ≫ P.hom) ⟶ P := Over.homMk p rfl
  obtain ⟨x, hx⟩ := rD.exists_comp_eq_of_homEquiv_comp rP α φ hφ q (hα K (p ≫ P.hom))
  exact ⟨x.left, congrArg (fun z ↦ z.left) hx⟩
