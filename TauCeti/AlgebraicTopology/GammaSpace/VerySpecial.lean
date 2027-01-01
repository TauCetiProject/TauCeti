/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GammaSpace.Discrete
public import TauCeti.AlgebraicTopology.GammaSpace.FinitePower

/-!
# Very special simplicial Γ-spaces

A reduced diagram is special when its Segal maps are weak equivalences.
For a very special diagram the fold on components is the addition of an
abelian group. We keep a presentation of this group. Morphisms are all
natural transformations of the underlying diagrams, with no restriction
on the presentations. The arity-zero condition supplies the basepoints.

## References

* S. Schwede, *Stable homotopical algebra and Γ-spaces*, §1.
-/

@[expose] public section
noncomputable section

open CategoryTheory HomotopicalAlgebra SSet SSet.modelCategoryQuillen

universe u

namespace TauCeti.GammaSpace

/-- The projections from a finite pointed set to the pointed singleton
induce the Segal map in its arity. -/
def segalMap (X : Diagram.{u}) (b : FinPointed.{0}) :
    X.obj b ⟶ (X.obj (.mk 1)).finitePower b.len where
  app d := ↾fun x i ↦ (X.map (FinPointed.ρ i)).app d x
  naturality d e f := by
    ext x
    funext i
    exact (X.map (FinPointed.ρ i)).naturality_apply f x

/-- Specialness in the simplicial presentation. -/
def IsSpecial (X : Diagram.{u}) : Prop := ∀ b, WeakEquivalence (segalMap X b)

/-- A reduced diagram takes the zero pointed set to a point. -/
def IsReduced (X : Diagram.{u}) : Prop :=
  ∀ d, Nonempty ((X.obj (.mk 0)).obj d) ∧ Subsingleton ((X.obj (.mk 0)).obj d)

/-- Segal equivalences induce the tuple bijections on components. -/
theorem IsSpecial.bijective_components {X : Diagram.{u}} (hs : IsSpecial X)
    (b : FinPointed.{0}) : Function.Bijective (fun x : (components.obj X).obj b ↦
      fun i : Fin b.len ↦ (components.obj X).map (FinPointed.ρ i) x) := by
  have := hs b
  have he := (bijective_finitePowerπ (X.obj (.mk 1)) b.len).comp
    (bijective_mapπ₀_of_weakEquivalence (segalMap X b))
  convert! he using 1
  funext x i
  exact mapπ₀_comp_apply (segalMap X b) ((X.obj (.mk 1)).finitePowerπ i) x

/-- The discrete Γ-space of a commutative monoid is reduced. -/
theorem isReduced_discrete_diagram (A : Type u) [AddCommMonoid A] :
    IsReduced (discrete.obj (GammaSet.diagram A)) :=
  fun _ ↦ ⟨⟨fun _ : Fin 0 ↦ (0 : A)⟩, inferInstanceAs (Subsingleton (Fin 0 → A))⟩

/-- Its Segal maps are already isomorphisms before taking components. -/
instance isIso_segalMap_discrete_diagram (A : Type u) [AddCommMonoid A] (b : FinPointed.{0}) :
    IsIso (segalMap (discrete.obj (GammaSet.diagram A)) b) := by
  have (d : SimplexCategoryᵒᵖ) : IsIso ((segalMap (discrete.obj (GammaSet.diagram A)) b).app d) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (GammaSet.bijective_segal A b)
  exact NatIso.isIso_of_isIso_app _

/-- For a discrete monoid diagram the group condition on components is
equivalent to existence of additive inverses in the original monoid. -/
theorem discrete_diagram_group_iff (A : Type u) [m : AddCommMonoid A] :
    (∃ B : AddCommGrpCat.{u}, Nonempty
      (components.obj (discrete.obj (GammaSet.diagram A)) ≅ GammaSet.ofGroup.obj B)) ↔
      ∀ a : A, ∃ b, b + a = 0 := by
  let e : components.obj (discrete.obj (GammaSet.diagram A)) ≅ GammaSet.diagram A :=
    Functor.isoWhiskerLeft (GammaSet.diagram A) constπ₀Iso
  constructor
  · rintro ⟨B, ⟨i⟩⟩ a
    let j : GammaSet.diagram A ≅ GammaSet.diagram B := e.symm ≪≫ i
    let f := GammaSet.homEquiv A B j.hom
    let g := GammaSet.homEquiv B A j.inv
    have hg : g.comp f = AddMonoidHom.id A := by
      rw [← GammaSet.homEquiv_comp, Iso.hom_inv_id, GammaSet.homEquiv_id]
    have h : g (f a) = a := DFunLike.congr_fun hg a
    refine ⟨g (-(f a)), ?_⟩
    exact (congrArg (g (-(f a)) + ·) h.symm).trans (by rw [← map_add, neg_add_cancel, map_zero])
  · intro h
    let : Neg A := ⟨fun a ↦ (h a).choose⟩
    let : AddCommGroup A :=
      { m with
        zsmul := zsmulRec
        neg_add_cancel := fun a ↦ (h a).choose_spec }
    exact ⟨AddCommGrpCat.of A, ⟨e⟩⟩

/-- The natural-number example separates specialness from the group condition. -/
theorem nat_not_group : ¬ ∃ B : AddCommGrpCat.{0}, Nonempty
    (components.obj (discrete.obj (GammaSet.diagram ℕ)) ≅ GammaSet.ofGroup.obj B) := by
  rw [discrete_diagram_group_iff]
  intro h
  obtain ⟨b, hb⟩ := h 1
  exact Nat.succ_ne_zero b hb

/-- A very special Γ-space with coordinates on the component group. -/
structure Presentation where
  /-- The underlying simplicial Γ-diagram. -/
  space : Diagram.{u}
  /-- The value at zero is a point. -/
  reduced : IsReduced space
  /-- All Segal maps are weak equivalences. -/
  special : IsSpecial space
  /-- The component group. -/
  group : AddCommGrpCat.{u}
  /-- Coordinates exhibiting addition via the fold maps. -/
  coordinates : components.obj space ≅ GammaSet.ofGroup.obj group

/-- The usual fold criterion suffices to construct the presentation.
Only the binary fold law has to be supplied for a chosen abelian group
structure on components at the pointed singleton. -/
def ofFold (X : Diagram.{u}) (hr : IsReduced X) (hs : IsSpecial X)
    (A : AddCommGrpCat.{u}) (e : π₀ (X.obj (.mk 1)) ≃ A)
    (ha : ∀ x : π₀ (X.obj (.mk 2)), e (mapπ₀ (X.map (FinPointed.fold (.mk 2))) x) =
      e (mapπ₀ (X.map (FinPointed.ρ (n := .mk 2) 0)) x) +
        e (mapπ₀ (X.map (FinPointed.ρ (n := .mk 2) 1)) x)) :
    Presentation.{u} where
  space := X
  reduced := hr
  special := hs
  group := A
  coordinates := GammaSet.segalIso (components.obj X) e ha hs.bijective_components

/-- Very special Γ-spaces with all natural transformations as morphisms. -/
abbrev VerySpecial := InducedCategory Diagram.{u} Presentation.space

/-- The Eilenberg–Mac Lane Γ-space has discrete levels, with pushforward
given by sums over the non-basepoint fibres. -/
def em : AddCommGrpCat.{u} ⥤ VerySpecial.{u} where
  obj A := (show Presentation from
    { space := emDiagram.obj A
      reduced := isReduced_discrete_diagram A
      special := fun b ↦ SSet.modelCategoryQuillen.weakEquivalence_of_isIso
        (segalMap (discrete.obj (GammaSet.diagram A)) b)
      group := A
      coordinates := emComponentsIso A })
  map f := InducedCategory.homMk (emDiagram.map f)
  map_id _ := InducedCategory.hom_ext (emDiagram.map_id _)
  map_comp _ _ := InducedCategory.hom_ext (emDiagram.map_comp _ _)

end TauCeti.GammaSpace
end
end
