/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.Linear
public import TauCeti.Combinatorics.PlanarMatching.Pivotal

/-!
# The pivotal structure of the linear Temperley–Lieb category

Every object of the linear Temperley–Lieb category `TauCeti.TLCat R δ` is its own dual, by nested
cups and caps, the images under the linearization functor `TauCeti.TLCat.linearize R δ` of those
of the diagram category `TauCeti.TLDiagCat`. This file shows that the identities form a pivotal
structure on `TLCat R δ`, for every commutative ring `R` and every loop value `δ : R`
(`TauCeti.TLCat.instPivotalCategory`).

Linearization sends right adjoint mates to right adjoint mates
(`TauCeti.TLCat.linearize_map_rightAdjointMate`), so the right dual of a basis morphism is the basis
morphism of the half-turn of its matching (`TauCeti.TLCat.rightAdjointMate_diagBasis`), as in
`TLDiagCat`. The double dual of every morphism is therefore the morphism itself
(`TauCeti.TLCat.rightAdjointMate_rightAdjointMate`), both sides being `R`-linear in it. The tensor
comparisons of the double right dual functor of `TLCat R δ` are identities
(`TauCeti.TLCat.doubleRightDualFunctor_μ_eq_id`): the comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` of
`TLCat R δ` is the image of that of `TLDiagCat`, where it is the identity because every
automorphism in `TLDiagCat` is. Compatibility with the unit comparison then follows
(`CategoryTheory.NatTrans.IsMonoidal.of_tensor`).

## Main results

* `TauCeti.TLCat.rightAdjointMate_diagBasis`: the right dual of a basis morphism is the basis
  morphism of the half-turn of its matching.
* `TauCeti.TLCat.rightAdjointMate_rightAdjointMate`: the double dual of every morphism is itself.
* `TauCeti.TLCat.rightAdjointMate_cup`: the right dual of the cup is the cap.
* `TauCeti.TLCat.doubleRightDualFunctor_μ_eq_id`: the tensor comparisons of the double right dual
  functor of `TLCat R δ` are identities.
* `TauCeti.TLCat.instPivotalCategory`: the identities form a pivotal structure on `TLCat R δ`,
  with components `TauCeti.TLCat.pivotalIsoApp_hom` and `TauCeti.TLCat.pivotalIsoApp_inv`.
* `TauCeti.TLCat.pivotalExactPairing_coevaluation_eq`,
  `TauCeti.TLCat.pivotalExactPairing_evaluation_eq`: the pivotal pairing has the coevaluation and
  the evaluation of the self-duality.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §2 and §5.1.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe u

namespace TauCeti

namespace TLCat

variable {R : Type u} [CommRing R] {δ : R}

/-- **The right dual of a basis morphism is the basis morphism of its half-turn**: the right
adjoint mate of the basis morphism of a matching `x` is the basis morphism of `x` mirrored left to
right and turned upside down. -/
@[simp]
theorem rightAdjointMate_diagBasis {X Y : TLCat R δ} (x : PlanarMatching (X.as + Y.as)) :
    (diagBasis X Y x)ᘁ = diagBasis Y X (TLDiagram.verticalReflect X.as Y.as
      (TLDiagram.reflect X.as Y.as ⟨x, 0⟩)).matching := by
  rw [diagBasis_eq_linearize_map, ← linearize_map_rightAdjointMate, linearize_map,
    TLDiagCat.diagram_rightAdjointMate]
  simp only [TLDiagram.circles_verticalReflect, TLDiagram.circles_reflect, pow_zero,
    one_smul]
  -- Only the objects differ: `of (TLDiagCat.of Y.as)ᘁ.as` is `Y` by definition, since every
  -- object of `TLDiagCat` is its own right dual and objects are structures over their number of
  -- points (structure eta).
  rfl

/-- **The double dual of a morphism of `TLCat R δ` is the morphism itself.** -/
@[simp]
theorem rightAdjointMate_rightAdjointMate {X Y : TLCat R δ} (f : X ⟶ Y) : fᘁᘁ = f := by
  induction f using hom_induction with
  | zero => simp only [rightAdjointMate_zero]
  | add f g hf hg => rw [rightAdjointMate_add, rightAdjointMate_add, hf, hg]
  | smul r f hf => rw [rightAdjointMate_smul, rightAdjointMate_smul, hf]
  | basis x =>
    rw [diagBasis_eq_linearize_map, ← linearize_map_rightAdjointMate,
      ← linearize_map_rightAdjointMate, TLDiagCat.rightAdjointMate_rightAdjointMate]

/-- **The right dual of the cup is the cap.** -/
@[simp]
theorem rightAdjointMate_cup : (cup : (of 0 : TLCat R δ) ⟶ of 2)ᘁ = cap := by
  rw [← linearize_map_cup, ← linearize_map_rightAdjointMate, TLDiagCat.rightAdjointMate_cup,
    linearize_map_cap]

/-- Linearization sends the comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` of `TLDiagCat` to that of
`TLCat R δ`. -/
private theorem rightDualTensorIso_linearize (X Y : TLDiagCat) :
    rightDualTensorIso ((linearize R δ).obj X) ((linearize R δ).obj Y) =
      (linearize R δ).mapIso (rightDualTensorIso X Y) := by
  -- The evaluations of `TLCat R δ` are the images of those of `TLDiagCat`, and the tensor
  -- comparisons of `linearize R δ` are identities.
  have hε (Z : TLDiagCat) : ε_ ((linearize R δ).obj Z) ((linearize R δ).obj Z)ᘁ =
      μ (linearize R δ) Zᘁ Z ≫ (linearize R δ).map (ε_ Z Zᘁ) ≫
        Functor.OplaxMonoidal.η (linearize R δ) := by
    rw [linearize_μ, linearize_η, Category.id_comp]
    -- As in `TauCeti.TLCat.linearize_mapRightDualIso`, `Category.comp_id` applies only after
    -- unfolding `linearize` on objects, which `exact` does.
    exact (linearize_map_evaluation Z).symm.trans (Category.comp_id _).symm
  have h := (linearize R δ).rightDualIso_tensor_eq_mapIso (X₁ := X) (X₂ := Y) (Y₁ := Xᘁ)
    (Y₂ := Yᘁ) (Y := (X ⊗ Y)ᘁ) HasRightDual.exact HasRightDual.exact HasRightDual.exact
    HasRightDual.exact
    (by rw [linearize_μ, MonoidalCategory.whiskerLeft_id, Category.id_comp]; exact hε (X ⊗ Y))
    (hε X) (hε Y)
  refine h.trans (Iso.ext ?_)
  rw [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, linearize_δ]
  -- As above, `Category.comp_id` applies only after unfolding `linearize` on objects.
  exact Category.comp_id _

/-- **The tensor comparison of the double right dual functor of `TLCat R δ` is the identity.** -/
theorem doubleRightDualFunctor_μ_eq_id (X Y : TLCat R δ) :
    μ (doubleRightDualFunctor (TLCat R δ)) X Y = 𝟙 (X ⊗ Y) := by
  have hD : μ (doubleRightDualFunctor TLDiagCat) (.of X.as) (.of Y.as) = 𝟙 _ :=
    (TLDiagCat.isIso_iff_eq_id _).mp
      (inferInstanceAs (IsIso (μ (doubleRightDualFunctor TLDiagCat) (.of X.as) (.of Y.as))))
  rw [doubleRightDualFunctor_μ] at hD ⊢
  -- Both comparisons `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` are images of those of `TLDiagCat`.
  have h₁ := rightDualTensorIso_linearize (R := R) (δ := δ) (TLDiagCat.of Y.as)ᘁ
    (TLDiagCat.of X.as)ᘁ
  have h₂ := rightDualTensorIso_linearize (R := R) (δ := δ) (TLDiagCat.of X.as) (TLDiagCat.of Y.as)
  -- The objects of `TLCat R δ` and their duals are images of objects of `TLDiagCat`, by
  -- definition, but not syntactically.
  change (rightDualTensorIso ((linearize R δ).obj (TLDiagCat.of Y.as)ᘁ)
    ((linearize R δ).obj (TLDiagCat.of X.as)ᘁ)).inv ≫
      ((rightDualTensorIso ((linearize R δ).obj (TLDiagCat.of X.as))
        ((linearize R δ).obj (TLDiagCat.of Y.as))).hom)ᘁ = _
  rw [h₁, h₂, Functor.mapIso_inv, Functor.mapIso_hom, ← linearize_map_rightAdjointMate,
    ← Functor.map_comp, hD]
  exact (linearize R δ).map_id _

/-- **The linear Temperley–Lieb category is pivotal**: the identities `X ⟶ Xᘁᘁ` form a monoidal
natural isomorphism from the identity functor to the double right dual functor. -/
noncomputable instance instPivotalCategory : PivotalCategory (TLCat R δ) where
  pivotalIso := NatIso.ofComponents (fun X => Iso.refl X) fun f => by
    simp only [Functor.id_map, doubleRightDualFunctor_map, Iso.refl_hom,
      rightAdjointMate_rightAdjointMate]
    exact (Category.comp_id f).trans (Category.id_comp f).symm
  -- The unit condition follows from the tensor condition.
  pivotalIso_isMonoidal := NatTrans.IsMonoidal.of_tensor _ fun X Y => by
    -- Every component is an identity. Stated with `X ⊗ Y` in place of the double dual objects,
    -- which are `X ⊗ Y` by definition, the condition is `𝟙 ≫ 𝟙 = (𝟙 ⊗ₘ 𝟙) ≫ μ`.
    change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = (𝟙 X ⊗ₘ 𝟙 Y) ≫ μ (doubleRightDualFunctor (TLCat R δ)) X Y
    rw [doubleRightDualFunctor_μ_eq_id, id_tensorHom_id]
    -- The two sides now differ only in how the endpoints of `≫` are written.
    rfl

/-- The components of the pivotal structure of `TLCat R δ` are identities. -/
@[simp]
theorem pivotalIsoApp_hom (X : TLCat R δ) : (pivotalIsoApp X).hom = 𝟙 X := by
  rw [← pivotalIso_hom_app]
  rfl

/-- The inverse components of the pivotal structure of `TLCat R δ` are identities. -/
@[simp]
theorem pivotalIsoApp_inv (X : TLCat R δ) : (pivotalIsoApp X).inv = 𝟙 X := by
  rw [← pivotalIso_inv_app]
  rfl

/-- The coevaluation of the pivotal pairing of `TLCat R δ` is the coevaluation of the
self-duality. -/
@[simp]
theorem pivotalExactPairing_coevaluation_eq (X : TLCat R δ) :
    @ExactPairing.coevaluation _ _ _ Xᘁ X (pivotalExactPairing X) = η_ X X := by
  rw [pivotalExactPairing_coevaluation, pivotalIsoApp_inv]
  -- `exact` closes the goal because `Xᘁ` is `X` by definition (`TauCeti.TLCat.rightDual_eq`).
  exact (congrArg (η_ X X ≫ ·) (MonoidalCategory.whiskerLeft_id X X)).trans (Category.comp_id _)

/-- The evaluation of the pivotal pairing of `TLCat R δ` is the evaluation of the self-duality. -/
@[simp]
theorem pivotalExactPairing_evaluation_eq (X : TLCat R δ) :
    @ExactPairing.evaluation _ _ _ Xᘁ X (pivotalExactPairing X) = ε_ X X := by
  rw [pivotalExactPairing_evaluation, pivotalIsoApp_hom]
  -- `exact` closes the goal because `Xᘁ` is `X` by definition (`TauCeti.TLCat.rightDual_eq`).
  exact (congrArg (· ≫ ε_ X X) (MonoidalCategory.id_whiskerRight X X)).trans (Category.id_comp _)

end TLCat

end TauCeti
