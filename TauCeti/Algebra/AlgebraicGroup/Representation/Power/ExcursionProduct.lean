/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Excursion

import TauCeti.CategoryTheory.Monoidal.Functor

/-!
# Products of excursion operators

For a coherent action linear over a finite constant quotient of a split extension,
`PowerRepAction.RepLinear.excursion_tensor` identifies the operator of a tensor product
at a common tuple with the product of the two operators on the monoidal unit.
The maps at the two ends need only be equivariant for the kernel on the diagonal.

For a monoidal functor with a representing point and a lax monoidal functor on the same
braided source, central points give the tensor laws
`CategoryTheory.Functor.IsRepresentingPoint.extend_tensorHom` and
`CategoryTheory.Functor.IsRepresentingPoint.extend_fromUnit_tensor`.
For a monoidal second functor there is also
`CategoryTheory.Functor.IsRepresentingPoint.extend_toUnit_tensor`.

## References

* L. Fargues and P. Scholze, [Geometrization of the local Langlands correspondence,
  Definition VIII.4.2](https://arxiv.org/abs/2102.13459).
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat WithConv TauCeti
open TauCeti.FGComoduleCat TauCeti.ConstantGroup Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.Monoidal

namespace CategoryTheory.Functor.IsRepresentingPoint

universe v₀ v₁ v₂ u₀ u₁ u₂

variable {A : Type u₀} [Category.{v₀} A] [MonoidalCategory A]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E]
  {C : A} {e : C ⟶ 𝟙_ A} {Δ : C ⟶ C ⊗ C}
  {K : A ⥤ D} [K.Monoidal] {d : 𝟙_ D ⟶ K.obj C} (hr : K.IsRepresentingPoint d)
  {F : A ⥤ E} {c : 𝟙_ E ⟶ F.obj C} {V U : A}

/-- For central points, extension preserves the tensor product of two morphisms. -/
@[reassoc]
theorem extend_tensorHom [BraidedCategory A] [F.LaxMonoidal]
    (hd : K.IsCentralPoint e Δ d) (hc : F.IsCentralPoint e Δ c) {W Z : A}
    (a : K.obj V ⟶ K.obj U) (b : K.obj W ⟶ K.obj Z) :
    μ F V W ≫ hr.extend F c (δ K V W ≫ (a ⊗ₘ b) ≫ μ K U Z) =
      (hr.extend F c a ⊗ₘ hr.extend F c b) ≫ μ F U Z := by
  have he : δ K V W ≫ (a ⊗ₘ b) ≫ μ K U Z =
      (δ K V W ≫ a ▷ _ ≫ μ K U W) ≫ (δ K U W ≫ _ ◁ b ≫ μ K U Z) := by
    simp only [tensorHom_def, Category.assoc, μ_δ_assoc]
  rw [he, hr.extend_comp hd.toIsGroupLikePoint hc.toIsGroupLikePoint, ← Category.assoc,
    hr.extend_whiskerRight hd hc]
  rw [Category.assoc, hr.extend_whiskerLeft, tensorHom_def, Category.assoc]

/-- For central points, extension preserves tensor products of maps from the unit. -/
theorem extend_fromUnit_tensor [BraidedCategory A] [F.LaxMonoidal]
    (hd : K.IsCentralPoint e Δ d) (hc : F.IsCentralPoint e Δ c) {W : A}
    (a : 𝟙_ _ ⟶ K.obj V) (b : 𝟙_ _ ⟶ K.obj W) :
    ε F ≫ hr.extend F c (η K ≫ (λ_ _).inv ≫ (a ⊗ₘ b) ≫ μ K V W) =
      (λ_ _).inv ≫ ((ε F ≫ hr.extend F c (η K ≫ a)) ⊗ₘ
        (ε F ≫ hr.extend F c (η K ≫ b))) ≫ μ F V W := by
  have he : η K ≫ (λ_ _).inv ≫ (a ⊗ₘ b) ≫ μ K V W =
      K.map (λ_ (𝟙_ _)).inv ≫ δ K _ _ ≫ ((η K ≫ a) ⊗ₘ (η K ≫ b)) ≫ μ K V W := by
    rw [← tensorHom_comp_tensorHom_assoc]
    simp only [δ_comp_η_tensorHom_assoc, Iso.inv_hom_id_map_assoc]
    rw [leftUnitor_inv_naturality_assoc]
  rw [he, hr.extend_comp hd.toIsGroupLikePoint hc.toIsGroupLikePoint,
    hr.extend_map hd.toIsGroupLikePoint hc.toIsGroupLikePoint]
  rw [← tensorHom_comp_tensorHom_assoc (ε F) (ε F), ← hr.extend_tensorHom hd hc]
  simp only [ε_tensorHom_comp_μ_assoc, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

/-- For central points and monoidal functors, extension preserves tensor products of maps
to the unit. -/
theorem extend_toUnit_tensor [BraidedCategory A] [F.Monoidal]
    (hd : K.IsCentralPoint e Δ d) (hc : F.IsCentralPoint e Δ c) {W : A}
    (a : K.obj V ⟶ 𝟙_ _) (b : K.obj W ⟶ 𝟙_ _) :
    hr.extend F c (δ K V W ≫ (a ⊗ₘ b) ≫ (λ_ _).hom ≫ ε K) ≫ η F =
      δ F V W ≫ ((hr.extend F c (a ≫ ε K) ≫ η F) ⊗ₘ
        (hr.extend F c (b ≫ ε K) ≫ η F)) ≫ (λ_ _).hom := by
  have he : δ K V W ≫ (a ⊗ₘ b) ≫ (λ_ _).hom ≫ ε K =
      (δ K V W ≫ ((a ≫ ε K) ⊗ₘ (b ≫ ε K)) ≫ μ K _ _) ≫ K.map (λ_ (𝟙_ _)).hom := by
    rw [← tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, ε_tensorHom_comp_μ_assoc, Iso.inv_hom_id_map, Category.comp_id,
      leftUnitor_naturality]
  rw [he, hr.extend_comp hd.toIsGroupLikePoint hc.toIsGroupLikePoint,
    hr.extend_map hd.toIsGroupLikePoint hc.toIsGroupLikePoint]
  rw [← tensorHom_comp_tensorHom_assoc _ _ (η F) (η F)]
  have hu : (η F ⊗ₘ η F) ≫ (λ_ _).hom = μ F _ _ ≫ F.map (λ_ _).hom ≫ η F := by
    rw [← cancel_epi (δ F (𝟙_ _) (𝟙_ _)), δ_μ_assoc, δ_comp_η_tensorHom_comp_leftUnitor_hom]
  rw [← cancel_epi (μ F V W), μ_δ_assoc]
  simp only [Category.assoc, hu]
  rw [← Category.assoc, hr.extend_tensorHom hd hc, Category.assoc]

end CategoryTheory.Functor.IsRepresentingPoint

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

variable {I : Type} [Finite I]

/-- At the same tuple, the operator of the tensor product of two representations with
tensor products of the two pairs of maps is the product of the operators. -/
theorem excursion_tensor (V W : PowerRep R H I) (γ : I → Γ)
    (a : 𝟙_ _ ⟶ (P).obj ((D I).obj V)) (b : (P).obj ((D I).obj V) ⟶ 𝟙_ _)
    (c : 𝟙_ _ ⟶ (P).obj ((D I).obj W)) (d : (P).obj ((D I).obj W) ⟶ 𝟙_ _) :
    L.excursion h hp (V ⊗ W) γ
      ((λ_ _).inv ≫ (a ⊗ₘ c) ≫ μ (repDiagonalRestrictProjective n I) V W)
      (δ (repDiagonalRestrictProjective n I) V W ≫ (b ⊗ₘ d) ≫ (λ_ _).hom) =
      L.excursion h hp V γ a b * L.excursion h hp W γ c d := by
  -- Keep the three factors together to apply tensor interchange to the full composite.
  have ht : ((T.diagonalρ V γ).asHom ⊗ₘ (T.diagonalρ W γ).asHom) ≫ μ (D I ⋙ F) V W =
      μ (D I ⋙ F) V W ≫ (T.diagonalρ (V ⊗ W) γ).asHom :=
    T.toDiagonalRepAction.ρ_tensor I γ V W
  have ht' (z : (F).obj ((D I).obj V) ⊗ (F).obj ((D I).obj W) ⟶ 𝟙_ E) :
      μ F ((D I).obj V) ((D I).obj W) ≫ (F).map (μ (D I) V W) ≫
        (T.diagonalρ (V ⊗ W) γ).asHom ≫ (F).map (δ (D I) V W) ≫
          δ F ((D I).obj V) ((D I).obj W) ≫ z =
        ((T.diagonalρ V γ).asHom ⊗ₘ (T.diagonalρ W γ).asHom) ≫ z := by
    have hc : μ (D I ⋙ F) V W ≫ (T.diagonalρ (V ⊗ W) γ).asHom ≫ δ (D I ⋙ F) V W =
        (T.diagonalρ V γ).asHom ⊗ₘ (T.diagonalρ W γ).asHom := by
      rw [← Category.assoc, ← ht, Category.assoc, μ_δ (D I ⋙ F) V W]
      exact Category.comp_id _
    simpa only [comp_μ, comp_δ, Category.assoc] using (reassoc_of% hc) z
  have hu (x y : 𝟙_ E ⟶ 𝟙_ E) : (λ_ _).inv ≫ (x ⊗ₘ y) ≫ (λ_ _).hom = y ≫ x := by
    rw [tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality]
    rw [← unitors_equal, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  have diagonal (X : PowerRep R H I)
      (i : 𝟙_ _ ⟶ (P).obj ((D I).obj X)) (j : (P).obj ((D I).obj X) ⟶ 𝟙_ _) :
      (L.excursion h hp X γ i j).asHom =
        ε F ≫ L.extension h hp (𝟙_ _) ((D I).obj X) (η P ≫ i) ≫
          (T.diagonalρ X γ).asHom ≫ L.extension h hp ((D I).obj X) (𝟙_ _) (j ≫ ε P) ≫ η F := by
    rw [asHom_excursion, Action.coefficient_def, creation_apply, annihilation_apply]
    simp only [diagonalρ_apply_asHom, Category.assoc]
  apply End.ext
  rw [End.mul_asHom, diagonal, diagonal, diagonal]
  simp only [repDiagonalRestrictProjective, comp_μ, comp_δ, Category.assoc]
  have hs : η P ≫ (λ_ _).inv ≫ (a ⊗ₘ c) ≫ μ P _ _ ≫ (P).map (μ (D I) V W) =
      (η P ≫ (λ_ _).inv ≫ (a ⊗ₘ c) ≫ μ P _ _) ≫ (P).map (μ (D I) V W) := by
    simp only [Category.assoc]
  rw [hs, extension_comp, extension_map, extension_comp, extension_map]
  simp only [Category.assoc, extension_apply]
  have hr := h.isRepresentingPoint_regularRepPoint hp
  rw [← Category.assoc (ε F),
    hr.extend_fromUnit_tensor (isCentralPoint_regularRepPoint _) L.isCentralPoint_unitMap,
    hr.extend_toUnit_tensor (isCentralPoint_regularRepPoint _) L.isCentralPoint_unitMap]
  simp only [Category.assoc]
  rw [ht', tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  rw [hu]
  simp only [Category.assoc]

end TauCeti.PowerRepAction.RepLinear
