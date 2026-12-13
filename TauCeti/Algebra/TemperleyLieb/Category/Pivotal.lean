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
(`TauCeti.TLCat.rightAdjointMate_rightAdjointMate`), both sides being `R`-linear in it. The unit
and tensor comparisons of the double right dual functor of `TLCat R δ` are identities
(`TauCeti.TLCat.doubleRightDualFunctor_ε_eq_id`, `TauCeti.TLCat.doubleRightDualFunctor_μ_eq_id`):
the comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` of `TLCat R δ` is the image of that of `TLDiagCat`, where it
is the identity because every automorphism in `TLDiagCat` is, and the unit comparison is then
forced by the unitality of the double right dual functor.

## Main results

* `TauCeti.TLCat.rightAdjointMate_diagBasis`: the right dual of a basis morphism is the basis
  morphism of the half-turn of its matching.
* `TauCeti.TLCat.rightAdjointMate_rightAdjointMate`: the double dual of every morphism is itself.
* `TauCeti.TLCat.doubleRightDualFunctor_ε_eq_id`, `TauCeti.TLCat.doubleRightDualFunctor_μ_eq_id`:
  the double right dual functor of `TLCat R δ` is strict monoidal.
* `TauCeti.TLCat.instPivotalCategory`: the identities form a pivotal structure on `TLCat R δ`,
  with components `TauCeti.TLCat.pivotalIsoApp_hom` and `TauCeti.TLCat.pivotalIsoApp_inv`.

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
theorem rightAdjointMate_diagBasis {X Y : TLCat R δ} (x : PlanarMatching (X.as + Y.as)) :
    (diagBasis X Y x)ᘁ = diagBasis Y X (TLDiagram.verticalReflect X.as Y.as
      (TLDiagram.reflect X.as Y.as ⟨x, 0⟩)).matching := by
  rw [diagBasis_eq_linearize_map, ← linearize_map_rightAdjointMate, linearize_map,
    TLDiagCat.diagram_rightAdjointMate]
  simp only [TLDiagram.circles_verticalReflect, TLDiagram.circles_reflect, pow_zero,
    one_smul]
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

/-- Linearization sends the comparison of two right duals in `TLDiagCat` to the comparison of
their images, when it sends the evaluations to the evaluations. -/
private theorem rightDualIso_eq_mapIso {X Y₁ Y₂ : TLDiagCat}
    (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂)
    (q₁ : ExactPairing ((linearize R δ).obj X) ((linearize R δ).obj Y₁))
    (q₂ : ExactPairing ((linearize R δ).obj X) ((linearize R δ).obj Y₂))
    (h₁ : @ExactPairing.evaluation _ _ _ _ _ q₁ =
      (linearize R δ).map (@ExactPairing.evaluation _ _ _ _ _ p₁))
    (h₂ : @ExactPairing.evaluation _ _ _ _ _ q₂ =
      (linearize R δ).map (@ExactPairing.evaluation _ _ _ _ _ p₂)) :
    rightDualIso q₁ q₂ = (linearize R δ).mapIso (rightDualIso p₁ p₂) := by
  let := q₂
  apply Iso.ext
  apply ExactPairing.rightHom_ext (X := (linearize R δ).obj X)
  rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation, h₁, h₂, Functor.mapIso_hom,
    ← linearize_map_whiskerRight, ← Functor.map_comp,
    ExactPairing.rightDualIso_hom_whiskerRight_evaluation]

/-- Linearization sends the comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` of `TLDiagCat` to that of
`TLCat R δ`. -/
private theorem rightDualTensorIso_linearize (X Y : TLDiagCat) :
    rightDualTensorIso ((linearize R δ).obj X) ((linearize R δ).obj Y) =
      (linearize R δ).mapIso (rightDualTensorIso X Y) := by
  refine rightDualIso_eq_mapIso (X := X ⊗ Y) (Y₁ := (X ⊗ Y)ᘁ) (Y₂ := Yᘁ ⊗ Xᘁ)
    HasRightDual.exact (ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := Xᘁ) (Y₂ := Yᘁ))
    HasRightDual.exact (ExactPairing.tensor (X₁ := (linearize R δ).obj X)
      (X₂ := (linearize R δ).obj Y) (Y₁ := ((linearize R δ).obj X)ᘁ)
      (Y₂ := ((linearize R δ).obj Y)ᘁ)) (linearize_map_evaluation (X ⊗ Y)).symm ?_
  -- Expanded, both evaluations of the tensor product pairing are composites of associators,
  -- whiskered evaluations and a unitor, which linearization preserves.
  have hL : ε_ ((linearize R δ).obj X ⊗ (linearize R δ).obj Y)
      (((linearize R δ).obj Y)ᘁ ⊗ ((linearize R δ).obj X)ᘁ) =
        (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv ≫ _ ◁ ε_ _ _ ▷ _ ≫ _ ◁ (λ_ _).hom ≫ ε_ _ _ := by
    simp [ExactPairing.tensor_evaluation, monoidalComp]
  have hD : ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) =
      (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv ≫ _ ◁ ε_ _ _ ▷ _ ≫ _ ◁ (λ_ _).hom ≫ ε_ _ _ := by
    simp [ExactPairing.tensor_evaluation, monoidalComp]
  replace hD := congrArg (linearize R δ).map hD
  simp only [Functor.map_comp, linearize_map_associator_hom, linearize_map_associator_inv,
    linearize_map_whiskerLeft, linearize_map_whiskerRight, linearize_map_leftUnitor_hom] at hD
  exact hL.trans hD.symm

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

/-- **The unit comparison of the double right dual functor of `TLCat R δ` is the identity.** -/
theorem doubleRightDualFunctor_ε_eq_id :
    ε (doubleRightDualFunctor (TLCat R δ)) = 𝟙 (𝟙_ (TLCat R δ)) := by
  have h := Functor.LaxMonoidal.left_unitality (doubleRightDualFunctor (TLCat R δ)) (𝟙_ _)
  simp only [doubleRightDualFunctor_map, rightAdjointMate_rightAdjointMate,
    doubleRightDualFunctor_μ_eq_id] at h
  -- The double dual of `𝟙_` is `𝟙_` by definition; the unit comparison is an endomorphism `e` of
  -- `𝟙_` with `e ▷ 𝟙_ ≫ λ = λ`, hence the identity.
  have key : ∀ e : 𝟙_ (TLCat R δ) ⟶ 𝟙_ (TLCat R δ),
      (λ_ (𝟙_ (TLCat R δ))).hom = e ▷ 𝟙_ _ ≫ 𝟙 _ ≫ (λ_ _).hom → e = 𝟙 _ := by
    intro e he
    rw [Category.id_comp] at he
    have h' : e ▷ 𝟙_ (TLCat R δ) = 𝟙 _ := by
      rw [← cancel_mono (λ_ (𝟙_ (TLCat R δ))).hom, Category.id_comp]
      exact he.symm
    rw [whiskerRight_id, ← Category.assoc, Iso.comp_inv_eq_id] at h'
    exact (cancel_epi (ρ_ _).hom).mp (h'.trans (Category.comp_id _).symm)
  exact key _ h

/-- **The linear Temperley–Lieb category is pivotal**: the identities `X ⟶ Xᘁᘁ` form a monoidal
natural isomorphism from the identity functor to the double right dual functor. -/
noncomputable instance instPivotalCategory : PivotalCategory (TLCat R δ) where
  pivotalIso := NatIso.ofComponents (fun X => Iso.refl X) fun f => by
    simp only [Functor.id_map, doubleRightDualFunctor_map, Iso.refl_hom,
      rightAdjointMate_rightAdjointMate]
    exact (Category.comp_id f).trans (Category.id_comp f).symm
  pivotalIso_isMonoidal :=
    { unit := (Category.id_comp _).trans doubleRightDualFunctor_ε_eq_id.symm
      tensor X Y := (Category.id_comp _).trans (((Category.comp_id _).trans
          (id_tensorHom_id X Y)).symm.trans
            (congrArg _ (doubleRightDualFunctor_μ_eq_id X Y).symm)) }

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

end TLCat

/-- The right dual of the cup is the cap. -/
example : (TLCat.cup : (TLCat.of 0 : TLCat ℤ 2) ⟶ .of 2)ᘁ = TLCat.cap := by
  rw [← TLCat.linearize_map_cup, ← TLCat.linearize_map_rightAdjointMate,
    TLDiagCat.rightAdjointMate_cup, TLCat.linearize_map_cap]

end TauCeti
