/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Excursion

/-!
# Products of excursion operators

For a coherent action linear over a finite constant quotient of a split extension,
`PowerRepAction.RepLinear.excursion_tensor` identifies the operator of a tensor product
at a common tuple with the product of the two operators on the monoidal unit.
The maps at the two ends need only be equivariant for the kernel on the diagonal.

## References

* L. Fargues and (P). Scholze, [Geometrization of the local Langlands correspondence,
  Definition VIII.4.2](https://arxiv.org/abs/2102.13459).
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat WithConv TauCeti
open TauCeti.FGComoduleCat TauCeti.ConstantGroup Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.Monoidal

universe u v w x

namespace TauCeti.PowerRepAction.RepLinear

variable {R : Type u} [CommRing R] {H N : CommHopfAlgCat.{u} R}
  {Γ : Type v} [Monoid Γ] {E : Type w} [Category.{x} E] [MonoidalCategory E] [Preadditive E]
  [Linear R E] {T : PowerRepAction R H Γ E} {Q : Type u} [Group Q] [Finite Q]
  {n : H ⟶ N} {p : .of R (coordinateRing R Q) ⟶ H} {s : Q →* WithConv (H →ₐ[R] R)}
  {q : Γ →* WithConv (coordinateRing R Q →ₐ[R] R)} (L : T.RepLinear p q)
  {ρ : Representation R Q N} (h : IsSplitExtension n.hom s ρ)
  (hp : ∀ y x, n.hom.restrictMulRight (s y) (p.hom x) = algebraMap R N (eval R Q y x))

local notation "F" => T.underlying Unit
local notation "P" => repRestrictProjective n
local notation "D" => PowerRep.diagonal R H

/-- The extension preserves tensor products of equivariant maps on the kernel. -/
@[reassoc]
theorem extension_tensorHom {V U W Z : PowerRep R H Unit}
    (a : (P).obj V ⟶ (P).obj U) (b : (P).obj W ⟶ (P).obj Z) :
    μ F V W ≫ L.extension h hp (V ⊗ W) (U ⊗ Z) (δ P V W ≫ (a ⊗ₘ b) ≫ μ P U Z) =
      (L.extension h hp V U a ⊗ₘ L.extension h hp W Z b) ≫ μ F U Z := by
  have he : δ P V W ≫ (a ⊗ₘ b) ≫ μ P U Z =
      (δ P V W ≫ a ▷ _ ≫ μ P U W) ≫ (δ P U W ≫ _ ◁ b ≫ μ P U Z) := by
    simp only [tensorHom_def, Category.assoc, μ_δ_assoc]
  rw [he, extension_comp, ← Category.assoc, extension_whiskerRight]
  rw [Category.assoc, extension_whiskerLeft, tensorHom_def, Category.assoc]

variable {I : Type} [Finite I]

/-- The operator in terms of the transported action on the restriction to one leg. -/
theorem asHom_excursion_diagonalρ (V : PowerRep R H I) (γ : I → Γ)
    (a : 𝟙_ _ ⟶ (P).obj ((D I).obj V)) (b : (P).obj ((D I).obj V) ⟶ 𝟙_ _) :
    (L.excursion h hp V γ a b).asHom =
      ε F ≫ L.extension h hp (𝟙_ _) ((D I).obj V) (η P ≫ a) ≫
        (T.diagonalρ V γ).asHom ≫ L.extension h hp ((D I).obj V) (𝟙_ _) (b ≫ ε P) ≫ η F := by
  simp only [asHom_excursion, Action.coefficient_def, creation_apply, annihilation_apply,
    diagonalρ_apply_asHom, Category.assoc]

/-- Extending a pair of maps from the unit commutes with their tensor product. -/
private theorem extension_fromUnit_tensor {V W : PowerRep R H Unit}
    (a : 𝟙_ _ ⟶ (P).obj V) (b : 𝟙_ _ ⟶ (P).obj W) :
    ε F ≫ L.extension h hp (𝟙_ _) (V ⊗ W) (η P ≫ (λ_ _).inv ≫ (a ⊗ₘ b) ≫ μ P V W) =
      (λ_ _).inv ≫ ((ε F ≫ L.extension h hp (𝟙_ _) V (η P ≫ a)) ⊗ₘ
        (ε F ≫ L.extension h hp (𝟙_ _) W (η P ≫ b))) ≫ μ F V W := by
  have he : η P ≫ (λ_ _).inv ≫ (a ⊗ₘ b) ≫ μ P V W =
      (P).map (λ_ (𝟙_ _)).inv ≫ δ P _ _ ≫ ((η P ≫ a) ⊗ₘ (η P ≫ b)) ≫ μ P V W := by
    rw [← tensorHom_comp_tensorHom_assoc, δ_comp_η_tensorHom_assoc]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, leftUnitor_inv_naturality_assoc]
  rw [he, extension_comp, extension_map]
  rw [← tensorHom_comp_tensorHom_assoc (ε F) (ε F), ← extension_tensorHom]
  simp only [ε_tensorHom_comp_μ_assoc, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

/-- Extending a pair of maps to the unit commutes with their tensor product. -/
private theorem extension_toUnit_tensor {V W : PowerRep R H Unit}
    (a : (P).obj V ⟶ 𝟙_ _) (b : (P).obj W ⟶ 𝟙_ _) :
    L.extension h hp (V ⊗ W) (𝟙_ _) (δ P V W ≫ (a ⊗ₘ b) ≫ (λ_ _).hom ≫ ε P) ≫ η F =
      δ F V W ≫ ((L.extension h hp V (𝟙_ _) (a ≫ ε P) ≫ η F) ⊗ₘ
        (L.extension h hp W (𝟙_ _) (b ≫ ε P) ≫ η F)) ≫ (λ_ _).hom := by
  have he : δ P V W ≫ (a ⊗ₘ b) ≫ (λ_ _).hom ≫ ε P =
      (δ P V W ≫ ((a ≫ ε P) ⊗ₘ (b ≫ ε P)) ≫ μ P _ _) ≫ (P).map (λ_ (𝟙_ _)).hom := by
    rw [← tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, Category.assoc,
      ε_tensorHom_comp_μ_assoc]
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id,
      leftUnitor_naturality]
  rw [he, extension_comp, extension_map]
  rw [← tensorHom_comp_tensorHom_assoc _ _ (η F) (η F)]
  have hu : (η F ⊗ₘ η F) ≫ (λ_ _).hom = μ F _ _ ≫ (F).map (λ_ _).hom ≫ η F := by
    rw [← cancel_epi (δ F (𝟙_ _) (𝟙_ _)), δ_μ_assoc, δ_comp_η_tensorHom_assoc,
      leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [← cancel_epi (μ F V W), μ_δ_assoc]
  simp only [Category.assoc, hu]
  rw [← Category.assoc, extension_tensorHom, Category.assoc]

/-- At the same tuple, the operator of the tensor product of two representations with
tensor products of the two pairs of maps is the product of the operators. -/
theorem excursion_tensor (V W : PowerRep R H I) (γ : I → Γ)
    (a : 𝟙_ _ ⟶ (P).obj ((D I).obj V)) (b : (P).obj ((D I).obj V) ⟶ 𝟙_ _)
    (c : 𝟙_ _ ⟶ (P).obj ((D I).obj W)) (d : (P).obj ((D I).obj W) ⟶ 𝟙_ _) :
    L.excursion h hp (V ⊗ W) γ
      ((λ_ _).inv ≫ (a ⊗ₘ c) ≫ μ (repDiagonalRestrictProjective n I) V W)
      (δ (repDiagonalRestrictProjective n I) V W ≫ (b ⊗ₘ d) ≫ (λ_ _).hom) =
      L.excursion h hp V γ a b * L.excursion h hp W γ c d := by
  have ht : ((T.diagonalρ V γ).asHom ⊗ₘ (T.diagonalρ W γ).asHom) ≫ μ (D I ⋙ F) V W =
      μ (D I ⋙ F) V W ≫ (T.diagonalρ (V ⊗ W) γ).asHom :=
    T.toDiagonalRepAction.ρ_tensor I γ V W
  have ht' : μ F ((D I).obj V) ((D I).obj W) ≫ (F).map (μ (D I) V W) ≫
      (T.diagonalρ (V ⊗ W) γ).asHom ≫ (F).map (δ (D I) V W) ≫
        δ F ((D I).obj V) ((D I).obj W) =
      (T.diagonalρ V γ).asHom ⊗ₘ (T.diagonalρ W γ).asHom := by
    have hc : μ (D I ⋙ F) V W ≫ (T.diagonalρ (V ⊗ W) γ).asHom ≫ δ (D I ⋙ F) V W =
        (T.diagonalρ V γ).asHom ⊗ₘ (T.diagonalρ W γ).asHom := by
      rw [← Category.assoc, ← ht, Category.assoc, μ_δ (D I ⋙ F) V W]
      exact Category.comp_id _
    simpa only [comp_μ, comp_δ, Category.assoc] using hc
  have hu (x y : 𝟙_ E ⟶ 𝟙_ E) : (λ_ _).inv ≫ (x ⊗ₘ y) ≫ (λ_ _).hom = y ≫ x := by
    rw [tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality]
    rw [← unitors_equal, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  apply End.ext
  rw [End.mul_asHom, asHom_excursion_diagonalρ, asHom_excursion_diagonalρ,
    asHom_excursion_diagonalρ]
  simp only [repDiagonalRestrictProjective, comp_μ, comp_δ, Category.assoc]
  have hs : η P ≫ (λ_ _).inv ≫ (a ⊗ₘ c) ≫ μ P _ _ ≫ (P).map (μ (D I) V W) =
      (η P ≫ (λ_ _).inv ≫ (a ⊗ₘ c) ≫ μ P _ _) ≫ (P).map (μ (D I) V W) := by
    simp only [Category.assoc]
  rw [hs, extension_comp, extension_map, extension_comp, extension_map]
  simp only [Category.assoc]
  rw [← Category.assoc (ε F), extension_fromUnit_tensor, extension_toUnit_tensor]
  have hv (z : (F).obj ((D I).obj V) ⊗ (F).obj ((D I).obj W) ⟶ 𝟙_ E) :
      μ F ((D I).obj V) ((D I).obj W) ≫ (F).map (μ (D I) V W) ≫
        (T.diagonalρ (V ⊗ W) γ).asHom ≫ (F).map (δ (D I) V W) ≫
          δ F ((D I).obj V) ((D I).obj W) ≫ z =
        ((T.diagonalρ V γ).asHom ⊗ₘ (T.diagonalρ W γ).asHom) ≫ z := by
    simpa only [Category.assoc] using congrArg (· ≫ z) ht'
  simp only [Category.assoc]
  rw [hv, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  rw [hu]
  simp only [Category.assoc]

end TauCeti.PowerRepAction.RepLinear
