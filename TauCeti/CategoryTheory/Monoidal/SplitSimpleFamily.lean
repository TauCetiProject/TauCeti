/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
public import Mathlib.CategoryTheory.Monoidal.Category
import TauCeti.CategoryTheory.Monoidal.ZeroMorphisms

/-!
# Split simple families and the tensor unit

Let `S` be a split simple family of an `R`-linear monoidal category. If `S` has a member `S i` for
which `- ⊗ S i` preserves zero morphisms, then the scalars act faithfully on the tensor unit: either
the unit has a member of the family as a summand, or it is zero and then so is `S i ≅ 𝟙_ C ⊗ S i`.
Neither duals nor a tensor product that is additive on morphisms are needed.

## Main results

* `TauCeti.IsSplitSimpleFamily.injective_smul_id_tensorUnit`: scalars are determined by their
  multiples of the identity of the tensor unit.
* `TauCeti.IsSplitSimpleFamily.injective_algebraMap_end_tensorUnit`: the scalars embed in the
  endomorphisms of the tensor unit.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace TauCeti.IsSplitSimpleFamily

universe w v u

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable [MonoidalCategory C] {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)
include hS

/-- If a split simple family has a member `S i` for which `- ⊗ S i` preserves zero morphisms, then
scalars are determined by their multiples of the identity of the tensor unit. The tensor unit need
not be a member of the family. -/
theorem injective_smul_id_tensorUnit (i : ι) [(tensorRight (S i)).PreservesZeroMorphisms] :
    Function.Injective fun r : R ↦ r • 𝟙 (𝟙_ C) := fun r s h ↦ by
  have inj (j : ι) (hj : r • 𝟙 (S j) = s • 𝟙 (S j)) : r = s :=
    (hS.bijective_algebraMap j).1 <| End.ext <| by
      rwa [End.algebraMap_asHom, End.algebraMap_asHom]
  obtain ⟨κ, _, k, ⟨e⟩⟩ := hS.exists_iso_biproduct (𝟙_ C)
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    -- The tensor unit is zero, so `S i ≅ 𝟙_ C ⊗ S i` is zero.
    have h0 : 𝟙 (𝟙_ C) = 0 := by
      rw [← e.hom_inv_id, biproduct.hom_ext e.hom 0 fun j ↦ isEmptyElim j, zero_comp]
    have h1 : 𝟙 (S i) = 0 := by
      simpa using congrArg (fun f ↦ (λ_ (S i)).inv ≫ f ▷ S i ≫ (λ_ (S i)).hom) h0
    exact inj i (by rw [h1, smul_zero, smul_zero])
  | inr hκ =>
    -- The scalars act faithfully on any summand of the tensor unit.
    obtain ⟨j⟩ := hκ
    refine inj (k j) ?_
    simpa using congrArg (fun f ↦ biproduct.ι (fun j ↦ S (k j)) j ≫ e.inv ≫ f ≫ e.hom ≫
      biproduct.π (fun j ↦ S (k j)) j) h

/-- If a split simple family has a member `S i` for which `- ⊗ S i` preserves zero morphisms, then
the scalars act faithfully on the tensor unit. The tensor unit need not be a member of the
family. -/
theorem injective_algebraMap_end_tensorUnit (i : ι)
    [(tensorRight (S i)).PreservesZeroMorphisms] :
    Function.Injective (algebraMap R (End (𝟙_ C))) := fun r s h ↦
  hS.injective_smul_id_tensorUnit i <| by
    simpa only [End.algebraMap_asHom] using congrArg End.asHom h

end TauCeti.IsSplitSimpleFamily
