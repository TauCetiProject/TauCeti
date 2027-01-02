/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Discrete
public import TauCeti.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Components and discrete simplicial sets

The components adjunction and the identification of the components of a
discrete simplicial set with the original type, natural in the type.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial

universe u

namespace SSet

/-- Components are left adjoint to the discrete simplicial set functor. -/
def π₀Adjunction : π₀Functor.{u} ⊣ Functor.const SimplexCategoryᵒᵖ :=
  Adjunction.mkOfHomEquiv
    { homEquiv X A := TypeCat.homEquiv.trans (homConstEquiv A X).symm
      homEquiv_naturality_left_symm := by
        intro X Y A f g
        ext t
        exact congrFun (homConstEquiv_comp A f g) t
      homEquiv_naturality_right := by
        intro X A B f g
        change (homConstEquiv B X).symm (fun t ↦ g (f t)) =
          (homConstEquiv A X).symm (fun t ↦ f t) ≫ (Functor.const _).map g
        rw [homConstEquiv_symm_apply, homConstEquiv_symm_apply]
        ext n x
        rfl }

/-- The unit of the adjunction is the canonical projection onto components. -/
theorem π₀Adjunction_unit_app (X : SSet.{u}) : π₀Adjunction.unit.app X = X.toπ₀ := by
  rw [← Adjunction.homEquiv_id, π₀Adjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change (homConstEquiv X.π₀ X).symm (fun t ↦ t) = _
  rw [homConstEquiv_symm_apply]
  change X.toπ₀ ≫ (Functor.const _).map (𝟙 X.π₀) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Components of discrete simplicial sets, naturally in their indexing sets. -/
def constπ₀Iso :
    (Functor.const SimplexCategoryᵒᵖ) ⋙ π₀Functor.{u} ≅ 𝟭 (Type u) :=
  NatIso.ofComponents (fun A ↦ (constπ₀Equiv A).toIso) fun {A B} f ↦ by
    ext x
    obtain ⟨x, rfl⟩ := π₀.mk_surjective x
    change constπ₀Equiv B (mapπ₀ ((Functor.const _).map f) (π₀.mk x)) =
      f (constπ₀Equiv A (π₀.mk x))
    rw [mapπ₀_mk, constπ₀Equiv_mk, constπ₀Equiv_mk]
    rfl

end SSet
end
end
