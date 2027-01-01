/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Excursion.Basic

/-!
# Products of excursion operators

For a coherent action linear over a finite constant quotient of a split extension,
`PowerRepAction.RepLinear.excursion_tensor` identifies the operator of a tensor product
at a common tuple with the product of the two operators on the monoidal unit.
The external tensor product on disjoint legs uses the concatenated tuple.
The maps at the two ends need only be equivariant for the kernel on the diagonal.

## References

* L. Fargues and P. Scholze, [Geometrization of the local Langlands correspondence,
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

variable {I : Type} [Finite I]

/-- At the same tuple, the operator of the tensor product of two representations with
tensor products of the two pairs of maps is the product of the operators. -/
@[simp↓]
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
    rw [leftUnitor_inv_comp_tensorHom_assoc, unitors_equal, rightUnitor_naturality,
      ← unitors_equal, Iso.inv_hom_id_assoc]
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
    hr.extend_fromUnit_tensor (isCentralPoint_regularRepPoint _).toIsGroupLikePoint
      L.isCentralPoint_unitMap.toIsGroupLikePoint,
    hr.extend_toUnit_tensor (isCentralPoint_regularRepPoint _).toIsGroupLikePoint
      L.isCentralPoint_unitMap.toIsGroupLikePoint]
  simp only [Category.assoc]
  rw [ht', tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  rw [hu]
  simp only [Category.assoc]

variable {J : Type} [Finite J]

/-- At the concatenated tuple, the operator of the external tensor product is the product
of the two operators. The maps on the diagonal subgroup use the comparison
`PowerRep.diagonalExternalTensorIso` after restriction to the subgroup. -/
@[simp↓]
theorem excursion_externalTensor (V : PowerRep R H I) (W : PowerRep R H J)
    (γ : I → Γ) (γ' : J → Γ)
    (a : 𝟙_ _ ⟶ (P).obj ((D I).obj V)) (b : (P).obj ((D I).obj V) ⟶ 𝟙_ _)
    (c : 𝟙_ _ ⟶ (P).obj ((D J).obj W)) (d : (P).obj ((D J).obj W) ⟶ 𝟙_ _) :
    L.excursion h hp (PowerRep.externalTensor V W) (Sum.elim γ γ')
      ((λ_ _).inv ≫ (a ⊗ₘ c) ≫ μ P _ _ ≫ (P).map (PowerRep.diagonalExternalTensorIso V W).inv)
      ((P).map (PowerRep.diagonalExternalTensorIso V W).hom ≫ δ P _ _ ≫
        (b ⊗ₘ d) ≫ (λ_ _).hom) =
      L.excursion h hp V γ a b * L.excursion h hp W γ' c d := by
  rw [PowerRep.diagonalExternalTensorIso_inv, PowerRep.diagonalExternalTensorIso_hom,
    Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [← μ_natural_assoc, ← δ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  have hprod := L.excursion_tensor h hp
    ((repPullbackProjective R H (Sum.inl : I → I ⊕ J)).obj V)
    ((repPullbackProjective R H (Sum.inr : J → I ⊕ J)).obj W) (Sum.elim γ γ')
    (a ≫ (P).map ((PowerRep.diagonalComp R H Sum.inl).inv.app V))
    ((P).map ((PowerRep.diagonalComp R H Sum.inl).hom.app V) ≫ b)
    (c ≫ (P).map ((PowerRep.diagonalComp R H Sum.inr).inv.app W))
    ((P).map ((PowerRep.diagonalComp R H Sum.inr).hom.app W) ≫ d)
  rw [excursion_repPullbackProjective, excursion_repPullbackProjective,
    Sum.elim_comp_inl, Sum.elim_comp_inr] at hprod
  simpa only [Functor.comp_obj, repDiagonalRestrictProjective, comp_μ, comp_δ,
    Category.assoc] using hprod

end TauCeti.PowerRepAction.RepLinear
