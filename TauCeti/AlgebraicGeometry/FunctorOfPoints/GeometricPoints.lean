/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.Yoneda

/-!
# Surjectivity from field-valued points

A natural transformation surjective on geometric points induces a surjective map between its
representing schemes, by the geometric-point lifting criterion for scheme morphisms.

A family of morphisms to a scheme covers it as soon as every field-valued point factors through a
member of the family (`AlgebraicGeometry.Scheme.exists_mem_range_of_forall_field`).
-/

public section

open AlgebraicGeometry CategoryTheory Opposite

universe u v

/-- **A family of morphisms covers a scheme if every field-valued point factors through a member**
of the family: apply this to the residue fields. -/
theorem AlgebraicGeometry.Scheme.exists_mem_range_of_forall_field {ι : Type*} {X : ι → Scheme.{u}}
    {Y : Scheme.{u}} (f : ∀ i, X i ⟶ Y)
    (h : ∀ (K : Type u) [Field K] (p : Spec (.of K) ⟶ Y), ∃ i, ∃ q : Spec (.of K) ⟶ X i,
      q ≫ f i = p) (y : Y) :
    ∃ i, y ∈ Set.range (f i) := by
  obtain ⟨K, _, p, s, rfl⟩ := Scheme.exists_specField_apply_eq y
  obtain ⟨i, q, rfl⟩ := h K p
  exact ⟨i, q s, (Scheme.Hom.comp_apply q (f i) s).symm⟩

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
