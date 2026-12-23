/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Products of quasicategories

A product of quasicategories is a quasicategory: an inner horn in the product is filled
componentwise. This is used to state the Segal condition of symmetric monoidal quasicategories,
which compares a fiber with a finite power of the underlying quasicategory.
Natural equivalences of maps into a product are detected by the projections, because internal
homs preserve products and equivalence edges in products are detected componentwise.

## Main results

* `SSet.quasicategory_piObj`: the product `∏ᶜ X` of a family of quasicategories is a
  quasicategory.
* `SSet.quasicategory_tensorObj`: the binary product `X ⊗ Y` of two quasicategories is a
  quasicategory.
* `SSet.exists_isEquivalence_of_forall_comp_π`: maps into a product with naturally equivalent
  components are naturally equivalent.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace SSet

/-- The product of a family of quasicategories is a quasicategory: an inner horn is filled by
filling each of its components. -/
instance quasicategory_piObj {ι : Type*} (X : ι → SSet.{u}) [HasProduct X]
    [∀ i, Quasicategory (X i)] : Quasicategory (∏ᶜ X) where
  hornFilling' _ _ σ₀ h0 hn := by
    choose σ hσ using fun i ↦ Quasicategory.hornFilling' (σ₀ ≫ Pi.π X i) h0 hn
    exact ⟨Pi.lift σ, Pi.hom_ext _ _ fun i ↦ by
      rw [Category.assoc, limit.lift_π, Fan.mk_π_app, hσ i]⟩

/-- The product of two quasicategories is a quasicategory. -/
instance quasicategory_tensorObj {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] :
    Quasicategory (X ⊗ Y) where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ fst X Y) h0 hn
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling' (σ₀ ≫ snd X Y) h0 hn
    exact ⟨lift σ τ, CartesianMonoidalCategory.hom_ext _ _
      (by rw [hσ, Category.assoc, lift_fst]) (by rw [hτ, Category.assoc, lift_snd])⟩

/-- Two maps to a product of simplicial sets are naturally equivalent if their composites
with each projection are naturally equivalent. The index type may be empty. -/
theorem exists_isEquivalence_of_forall_comp_π {ι : Type*} {K : SSet.{u}}
    {X : ι → SSet.{u}} [HasProduct X]
    {f g : K ⟶ ∏ᶜ X}
    (h : ∀ i, ∃ α : Edge ((ihomObj₀Equiv _ _).symm (f ≫ Pi.π X i))
      ((ihomObj₀Equiv _ _).symm (g ≫ Pi.π X i)), α.IsEquivalence) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g),
      α.IsEquivalence := by
  choose α hα using h
  let H (i : ι) := ihomEdgeEquiv _ _ (α i)
  -- Assemble the component homotopies using the product universal property.
  let L : Homotopy f g := .mk' (Pi.lift fun i ↦ (H i).h)
    (Pi.hom_ext _ _ fun i ↦ by rw [Category.assoc, Pi.lift_comp_π, (H i).h₀])
    (Pi.hom_ext _ _ fun i ↦ by rw [Category.assoc, Pi.lift_comp_π, (H i).h₁])
  let β := (ihomEdgeEquiv _ _).symm L
  -- The internal hom preserves the product, so equivalence of `β` is detected by the
  -- projections to the internal homs of the factors, without a fibrancy hypothesis.
  have : HasProduct (fun i ↦ (ihom K).obj (X i)) :=
    HasLimit.mk ⟨_, isLimitOfHasProductOfPreservesLimit (ihom K) X⟩
  let c := piComparison (ihom K) X
  have hc : (β.map c).IsEquivalence := by
    apply (Edge.isEquivalence_iff_forall_isEquivalence_map_π _).2
    intro i
    refine (Edge.isEquivalence_iff_of_edge_eq (e' := α i) ?_).2 (hα i)
    rw [β.map_map_edge_of_comp_eq (piComparison_comp_π _ _ _), Edge.map_edge,
      ihom_map_app_ihomEdgeEquiv_symm_edge, Homotopy.mk'_h, Pi.lift_comp_π,
      ← ihomEdgeEquiv_symm_apply_edge, Equiv.symm_apply_apply]
  refine ⟨β, (Edge.isEquivalence_iff_of_edge_eq (e := (β.map c).map (inv c)) ?_).1
    (hc.map (inv c))⟩
  simp [β.map_map_edge_of_comp_eq (IsIso.hom_inv_id c)]

end SSet
