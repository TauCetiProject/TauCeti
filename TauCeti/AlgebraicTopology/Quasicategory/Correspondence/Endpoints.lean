/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramAnima
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Basic

/-!
# Families of arrows and diagrams with two fixed values

We express the two endpoint conditions as equations on the parameter object.
This avoids a tensor factor by the point and permits direct reindexing.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace SSet

variable {A K L C : SSet.{u}} (x y : C _⦋0⦌)

/-- Restricting to a pair of vertices amounts to fixing the two endpoint families. -/
lemma comp_descOne_iff (i : (∂Δ[1] : SSet.{u}) ⟶ A) (f : A ⊗ K ⟶ C) :
    i ▷ K ≫ f = fst _ K ≫ boundary.descOne x y ↔
      (boundary.ι 1 ≫ i) ▷ K ≫ f = const x ∧ (boundary.ι 0 ≫ i) ▷ K ≫ f = const y := by
  have h (j : Fin 2) : boundary.ι j ▷ K ≫ fst _ K ≫ boundary.descOne x y =
      ![const y, const x] j := by
    rw [whiskerRight_fst_assoc, boundary.ι_descOne]
    fin_cases j <;> exact comp_const _ _
  simp only [comp_whiskerRight_assoc]
  refine ⟨fun he ↦ ?_, fun ⟨h₁, h₀⟩ ↦ boundary.hom_ext_whiskerRight fun j ↦ ?_⟩
  · rw [he, h, h]
    exact ⟨rfl, rfl⟩
  · rw [h]
    fin_cases j
    · exact h₀
    · exact h₁

lemma const_whiskerRight_eq_const_iff {a : A _⦋0⦌} (f : A ⊗ K ⟶ C) :
    (const a : Δ[0] ⟶ A) ▷ K ≫ f = const x ↔ lift (const a) (𝟙 K) ≫ f = const x := by
  have h : (const a : Δ[0] ⟶ A) ▷ K = snd Δ[0] K ≫ lift (const a) (𝟙 K) := by
    rw [comp_lift, comp_const, Category.comp_id]
    rfl
  rw [h, Category.assoc]
  refine ⟨fun e ↦ ?_, fun e ↦ by rw [e, comp_const]⟩
  have t := lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫= e
  rwa [lift_snd_assoc, Category.id_comp, comp_const] at t

/-- A family of diagrams has prescribed values at two vertices precisely when the
two corresponding restrictions are constant. -/
lemma descOne_whiskerRight_iff (p q : A _⦋0⦌) (f : A ⊗ K ⟶ C) :
    boundary.descOne p q ▷ K ≫ f = fst _ K ≫ boundary.descOne x y ↔
      lift (const p) (𝟙 K) ≫ f = const x ∧ lift (const q) (𝟙 K) ≫ f = const y := by
  rw [comp_descOne_iff, boundary.ι_one_comp_descOne, boundary.ι_zero_comp_descOne,
    yonedaEquiv_symm_zero, yonedaEquiv_symm_zero, const_whiskerRight_eq_const_iff,
    const_whiskerRight_eq_const_iff]

namespace mappingSpace

/-- A parameterized arrow with the given endpoints. -/
def HasEndpoints (f : Δ[1] ⊗ K ⟶ C) : Prop :=
  lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ f = const x ∧
  lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ f = const y

/-- Strict maps into the two-sided mapping space as families with given endpoints. -/
noncomputable def familyEquiv :
    (K ⟶ C.mappingSpace x y) ≃ {f : Δ[1] ⊗ K ⟶ C // HasEndpoints x y f} :=
  (Subfunctor.homEquiv K (C.mappingSpace x y)).trans <|
    ((ihom.adjunction Δ[1]).homEquiv K C).symm.subtypeEquiv fun f ↦ by
      change _ ↔ HasEndpoints x y (uncurry f)
      rw [range_le_mappingSpace_iff, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const,
        const_whiskerRight_eq_const_iff, const_whiskerRight_eq_const_iff]
      rfl

lemma familyEquiv_apply (f : K ⟶ C.mappingSpace x y) :
    (familyEquiv x y f).val = uncurry (f ≫ (C.mappingSpace x y).ι) :=
  congrArg uncurry (Subfunctor.homEquiv_apply_coe f)

lemma familyEquiv_comp (g : L ⟶ K) (f : K ⟶ C.mappingSpace x y) :
    (familyEquiv x y (g ≫ f)).val = Δ[1] ◁ g ≫ (familyEquiv x y f).val :=
  by rw [familyEquiv_apply, familyEquiv_apply, Category.assoc, uncurry_natural_left]

end mappingSpace

end SSet
