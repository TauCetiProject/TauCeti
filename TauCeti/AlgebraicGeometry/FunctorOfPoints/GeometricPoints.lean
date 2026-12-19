/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.CategoryTheory.Yoneda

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
  apply Scheme.Hom.surjective_of_geometricPoint_lifts
  intro K _ _ p
  let q : Over.mk (p ≫ P.hom) ⟶ P := Over.homMk p rfl
  obtain ⟨a, ha⟩ := hα K (p ≫ P.hom) (rP.homEquiv q)
  let x := rD.homEquiv.symm a
  have h : x ≫ φ = q := by
    apply rP.homEquiv.injective
    rw [hφ, Equiv.apply_symm_apply]
    exact ha
  exact ⟨x.left, congrArg (fun z : Over.mk (p ≫ P.hom) ⟶ P ↦ z.left) h⟩
