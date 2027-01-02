/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The actor-valued internal Hom of right modules

A left module paired with the target right module supplies a balanced evaluation.
A morphism into the target is right-linear exactly when its contraction is balanced.
The relative tensor quotient then represents internal Hom by the right dual of its carrier.

See [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
Example 7.9.8, (7.28), and the proof of Proposition 7.12.28, (7.38).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite TauCeti
open MonoidalLeftAction
open scoped MonoidalLeftAction MonObj

namespace CategoryTheory.Mod.RightInternalHom

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private def evalEquiv (S L N : C) [ExactPairing L N] :
    (S ⊗ L ⟶ 𝟙_ C) ≃ (S ⟶ N) :=
  (tensorRightHomEquiv S L N (𝟙_ C)).trans ((Iso.refl S).homCongr (λ_ N))

private theorem evalEquiv_symm_apply {S L N : C} [ExactPairing L N] (f : S ⟶ N) :
    (evalEquiv S L N).symm f = f ▷ L ≫ ε_ L N := by
  have hu : ((Iso.refl S).homCongr (λ_ N)).symm f = f ≫ (λ_ N).inv := by
    simp [Iso.homCongr]
  change (tensorRightHomEquiv S L N (𝟙_ C)).symm (((Iso.refl S).homCongr (λ_ N)).symm f) = _
  rw [hu, tensorRightHomEquiv_symm_apply, comp_whiskerRight]
  monoidal

variable {A : Mon C}

attribute [local instance] Mod.rightModLeftAction

variable (L : Mod C A.X) (N : Mod Cᴹᵒᵖ (mop A.X))

/-- The action on the paired left module is the evaluation mate of the right action. -/
@[expose] def IsEvaluationMate [ExactPairing L.X N.X.unmop] : Prop :=
  N.mod.smul.unmop ▷ L.X ≫ ε_ L.X N.X.unmop =
    (α_ N.X.unmop A.X L.X).hom ≫ N.X.unmop ◁ L.mod.smul ≫ ε_ L.X N.X.unmop

variable {L N} [ExactPairing L.X N.X.unmop]

/-- Contract the carrier of a morphism using the supplied evaluation pairing. -/
@[expose] def contract {S : C} (f : S ⟶ N.X.unmop) : S ⊗ L.X ⟶ 𝟙_ C :=
  f ▷ L.X ≫ ε_ L.X N.X.unmop

variable {M : Mod Cᴹᵒᵖ (mop A.X)} {K : C}

/-- Balance of a contraction on the native left action by the actor K. -/
@[expose] def IsBalanced (M : Mod Cᴹᵒᵖ (mop A.X)) (K : C) (L : Mod C A.X)
    (g : (K ⊗ M.X.unmop) ⊗ L.X ⟶ 𝟙_ C) : Prop :=
  ((α_ K M.X.unmop A.X).hom ≫ K ◁ M.mod.smul.unmop) ▷ L.X ≫ g =
    (α_ (K ⊗ M.X.unmop) A.X L.X).hom ≫ (K ⊗ M.X.unmop) ◁ L.mod.smul ≫ g

/-- With the evaluation mate, right-linearity of a carrier map is exactly balance of its contraction. -/
theorem rightLinear_iff_isBalanced_contract (h : IsEvaluationMate L N)
    (f : K ⊗ M.X.unmop ⟶ N.X.unmop) :
    ((α_ K M.X.unmop A.X).hom ≫ K ◁ M.mod.smul.unmop ≫ f =
      f ▷ A.X ≫ N.mod.smul.unmop) ↔ IsBalanced M K L (contract f) := by
  let e := evalEquiv ((K ⊗ M.X.unmop) ⊗ A.X) L.X N.X.unmop
  let r := (α_ K M.X.unmop A.X).hom ≫ K ◁ M.mod.smul.unmop
  rw [← Category.assoc]
  change r ≫ f = f ▷ A.X ≫ N.mod.smul.unmop ↔ _
  have hleft : e.symm (r ≫ f) = r ▷ L.X ≫ contract f := by
    rw [evalEquiv_symm_apply, comp_whiskerRight, Category.assoc]
    rfl
  have hright : e.symm (f ▷ A.X ≫ N.mod.smul.unmop) =
      (α_ (K ⊗ M.X.unmop) A.X L.X).hom ≫ (K ⊗ M.X.unmop) ◁ L.mod.smul ≫ contract f := by
    rw [evalEquiv_symm_apply, comp_whiskerRight, Category.assoc, h,
      associator_naturality_left_assoc, ← whisker_exchange_assoc]
    rfl
  change _ ↔ r ▷ L.X ≫ contract f = _
  rw [← hleft, ← hright]
  exact e.symm.injective.eq_iff.symm

/-- The native right-module morphism is determined by its balanced contraction. -/
def balancedContractionEquiv (h : IsEvaluationMate L N) (K : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    (K ⊙ₗ M ⟶ N) ≃ {g : (K ⊗ M.X.unmop) ⊗ L.X ⟶ 𝟙_ C // IsBalanced M K L g} where
  toFun f := ⟨contract f.hom.unmop,
    (rightLinear_iff_isBalanced_contract h _).1 (rightModLeftAction_smul_comp_hom_unmop f)⟩
  invFun g := by
    let e := evalEquiv (K ⊗ M.X.unmop) L.X N.X.unmop
    let f := e g.val
    have hg : contract (L := L) (N := N) f = g.val :=
      (evalEquiv_symm_apply f).symm.trans (e.symm_apply_apply g.val)
    refine Hom.mk' f.mop ?_
    apply Quiver.Hom.unmop_inj
    have hf := (rightLinear_iff_isBalanced_contract h f).2 (hg ▸ g.property)
    change (K ⊙ₗ M).mod.smul.unmop ≫ f = f ▷ A.X ≫ N.mod.smul.unmop
    rw [rightModLeftAction_actionObj_smul, Category.assoc]
    exact hf
  left_inv f := by
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    exact congrArg (evalEquiv (K ⊗ M.X.unmop) L.X N.X.unmop)
      (evalEquiv_symm_apply f.hom.unmop).symm |>.trans (Equiv.apply_symm_apply _ _)
  right_inv g := by
    apply Subtype.ext
    exact (evalEquiv_symm_apply _).symm.trans (Equiv.symm_apply_apply _ _)

private theorem isBalanced_iff_native (g : (K ⊗ M.X.unmop) ⊗ L.X ⟶ 𝟙_ C) :
    IsBalanced M K L g ↔
    (K ⊙ₗ M).mod.smul.unmop ▷ L.X ≫ g =
      (α_ (K ⊗ M.X.unmop) A.X L.X).hom ≫ (K ⊗ M.X.unmop) ◁ L.mod.smul ≫ g := by
  rw [rightModLeftAction_actionObj_smul]
  rfl

private theorem eval_rightMate {W W' : C} [HasRightDual W] [HasRightDual W']
    (m : W ⟶ W') (f : K ⟶ W'ᘁ) :
    (f ≫ mᘁ) ▷ W ≫ ε_ W Wᘁ = K ◁ m ≫ f ▷ W' ≫ ε_ W' W'ᘁ := by
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc]

section RelativeTensor

variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

variable (L M K)

/-- The balanced tensor carrier of the source right module and the paired left module. -/
abbrev tensorCarrier : C := (((Bimod.rightModTensor ((Bimod.ofLeftMod A).obj L)).obj M).X).unmop

/-- The balanced quotient projection with an actor on the left. -/
@[expose] def quotientProjection : (K ⊗ M.X.unmop) ⊗ L.X ⟶ K ⊗ tensorCarrier L M :=
  (α_ K M.X.unmop L.X).hom ≫ K ◁ Bimod.rightModTensorπ ((Bimod.ofLeftMod A).obj L) M

variable {K M L}

private theorem quotientProjection_eq :
    quotientProjection L M K = Bimod.rightModTensorπ ((Bimod.ofLeftMod A).obj L) (K ⊙ₗ M) ≫
      (Bimod.rightModTensorLineatorIso ((Bimod.ofLeftMod A).obj L) K M).inv.hom.unmop :=
  (Bimod.rightModTensorπ_rightModTensorLineatorIso_inv_hom ((Bimod.ofLeftMod A).obj L) K M).symm

instance : Epi (quotientProjection L M K) := by
  unfold quotientProjection
  infer_instance

/-- The native coequalizer and its lineator descend a balanced contraction. -/
def descend (g : (K ⊗ M.X.unmop) ⊗ L.X ⟶ 𝟙_ C) (hg : IsBalanced M K L g) :
    K ⊗ tensorCarrier L M ⟶ 𝟙_ C :=
  (Bimod.rightModTensorLineatorIso ((Bimod.ofLeftMod A).obj L) K M).hom.hom.unmop ≫
    Bimod.rightModTensorDesc ((Bimod.ofLeftMod A).obj L) (M := K ⊙ₗ M) g
      ((isBalanced_iff_native g).1 hg)

private theorem lineator_inv_hom_comp_hom_hom :
    (Bimod.rightModTensorLineatorIso ((Bimod.ofLeftMod A).obj L) K M).inv.hom.unmop ≫
      (Bimod.rightModTensorLineatorIso ((Bimod.ofLeftMod A).obj L) K M).hom.hom.unmop =
      𝟙 (tensorCarrier L (K ⊙ₗ M)) :=
  congrArg (fun f ↦ Mod.Hom.hom f |>.unmop)
    (Iso.inv_hom_id (Bimod.rightModTensorLineatorIso ((Bimod.ofLeftMod A).obj L) K M))

/-- The descended contraction agrees with the original contraction on quotient representatives. -/
@[reassoc]
theorem quotientProjection_descend (g : (K ⊗ M.X.unmop) ⊗ L.X ⟶ 𝟙_ C)
    (hg : IsBalanced M K L g) : quotientProjection L M K ≫ descend g hg = g := by
  rw [quotientProjection_eq, descend, Category.assoc, ← Category.assoc
    (Bimod.rightModTensorLineatorIso ((Bimod.ofLeftMod A).obj L) K M).inv.hom.unmop,
    lineator_inv_hom_comp_hom_hom, Category.id_comp]
  exact Bimod.rightModTensorπ_rightModTensorDesc _ _ _

private theorem isBalanced_quotientProjection_comp (d : K ⊗ tensorCarrier L M ⟶ 𝟙_ C) :
    IsBalanced M K L (quotientProjection L M K ≫ d) := by
  apply (isBalanced_iff_native _).2
  rw [quotientProjection_eq, Category.assoc]
  exact Bimod.rightModTensorπ_condition_assoc ((Bimod.ofLeftMod A).obj L) (K ⊙ₗ M) _

private def quotientEquiv :
    {g : (K ⊗ M.X.unmop) ⊗ L.X ⟶ 𝟙_ C // IsBalanced M K L g} ≃
      (K ⊗ tensorCarrier L M ⟶ 𝟙_ C) where
  toFun g := descend g.val g.property
  invFun d := ⟨quotientProjection L M K ≫ d, isBalanced_quotientProjection_comp d⟩
  left_inv g := Subtype.ext (quotientProjection_descend g.val g.property)
  right_inv d := (cancel_epi (quotientProjection L M K)).1
    (quotientProjection_descend (quotientProjection L M K ≫ d) (isBalanced_quotientProjection_comp d))

variable [HasRightDual (tensorCarrier L M)]

/-- Right module morphisms out of the action are represented by the right dual of the quotient. -/
def homEquiv (h : IsEvaluationMate L N) :
    (K ⊙ₗ M ⟶ N) ≃ (K ⟶ (tensorCarrier L M)ᘁ) :=
  (balancedContractionEquiv h K M).trans
    (quotientEquiv.trans (evalEquiv K (tensorCarrier L M) (tensorCarrier L M)ᘁ))

/-- The representing equivalence is determined by evaluation on balanced representatives. -/
@[reassoc]
theorem homEquiv_evaluation (h : IsEvaluationMate L N) (f : K ⊙ₗ M ⟶ N) :
    quotientProjection L M K ≫ homEquiv h f ▷ tensorCarrier L M ≫
      ε_ (tensorCarrier L M) (tensorCarrier L M)ᘁ = contract f.hom.unmop := by
  let g := balancedContractionEquiv h K M f
  change quotientProjection L M K ≫
    (evalEquiv K (tensorCarrier L M) (tensorCarrier L M)ᘁ
      (descend g.val g.property)) ▷ tensorCarrier L M ≫ ε_ (tensorCarrier L M) (tensorCarrier L M)ᘁ = _
  rw [← evalEquiv_symm_apply, Equiv.symm_apply_apply]
  exact quotientProjection_descend g.val g.property

/-- The counit of the representation is the inverse image of the identity. -/
def counit (h : IsEvaluationMate L N) : (tensorCarrier L M)ᘁ ⊙ₗ M ⟶ N :=
  (homEquiv h).symm (𝟙 _)

/-- On representatives the counit contracts to the evaluation of the balanced tensor dual. -/
theorem counit_evaluation (h : IsEvaluationMate L N) :
    contract (counit (M := M) h).hom.unmop =
      quotientProjection L M (tensorCarrier L M)ᘁ ≫ ε_ (tensorCarrier L M) (tensorCarrier L M)ᘁ := by
  have he := homEquiv_evaluation h (counit (M := M) h)
  rw [counit, Equiv.apply_symm_apply, id_whiskerRight, Category.id_comp] at he
  exact he.symm

private theorem hom_ext_evaluation {f g : K ⟶ (tensorCarrier L M)ᘁ}
    (h : quotientProjection L M K ≫ f ▷ tensorCarrier L M ≫
        ε_ (tensorCarrier L M) (tensorCarrier L M)ᘁ =
      quotientProjection L M K ≫ g ▷ tensorCarrier L M ≫
        ε_ (tensorCarrier L M) (tensorCarrier L M)ᘁ) : f = g := by
  apply (evalEquiv K (tensorCarrier L M) (tensorCarrier L M)ᘁ).symm.injective
  simp only [evalEquiv_symm_apply]
  exact (cancel_epi (quotientProjection L M K)).1 h

/-- The representing equivalence is natural in the actor. -/
theorem homEquiv_naturality_actor (h : IsEvaluationMate L N)
    {J : C} (a : J ⟶ K) (f : K ⊙ₗ M ⟶ N) :
    homEquiv h (actionHomLeft a M ≫ f) = a ≫ homEquiv h f := by
  apply hom_ext_evaluation (L := L) (M := M)
  rw [homEquiv_evaluation]
  simp only [comp_whiskerRight, Category.assoc]
  have hπ : quotientProjection L M J ≫ a ▷ tensorCarrier L M =
      (a ▷ M.X.unmop) ▷ L.X ≫ quotientProjection L M K := by
    unfold quotientProjection
    rw [Category.assoc, whisker_exchange, ← associator_naturality_left_assoc]
  rw [← Category.assoc (quotientProjection L M J) (a ▷ tensorCarrier L M),
    hπ, Category.assoc, homEquiv_evaluation]
  change ((a ▷ M.X.unmop ≫ f.hom.unmop) ▷ L.X) ≫ ε_ L.X N.X.unmop =
    ((a ▷ M.X.unmop) ▷ L.X) ≫ contract f.hom.unmop
  rw [comp_whiskerRight, Category.assoc]
  rfl

/-- The quotient carrier is covariant in the source right module. -/
abbrev tensorCarrierMapSource {M' : Mod Cᴹᵒᵖ (mop A.X)} (m : M ⟶ M') :
    tensorCarrier L M ⟶ tensorCarrier L M' :=
  ((Bimod.rightModTensor ((Bimod.ofLeftMod A).obj L)).map m).hom.unmop

omit [HasRightDual (tensorCarrier L M)] in
/-- On representatives, the source map of the tensor carrier acts on the right-module factor. -/
@[reassoc]
theorem quotientProjection_mapSource {M' : Mod Cᴹᵒᵖ (mop A.X)} (m : M ⟶ M') :
    quotientProjection L M K ≫ K ◁ tensorCarrierMapSource (L := L) m =
      (K ◁ m.hom.unmop) ▷ L.X ≫ quotientProjection L M' K := by
  unfold quotientProjection
  rw [Category.assoc, ← whiskerLeft_comp, Bimod.rightModTensorπ_map_hom,
    whiskerLeft_comp, ← associator_naturality_middle_assoc]

/-- The representing equivalence is contravariantly natural in the source right module. -/
theorem homEquiv_naturality_source {M' : Mod Cᴹᵒᵖ (mop A.X)}
    [HasRightDual (tensorCarrier L M')] (h : IsEvaluationMate L N)
    (m : M ⟶ M') (f : K ⊙ₗ M' ⟶ N) :
    homEquiv h (actionHomRight K m ≫ f) =
      homEquiv h f ≫ (tensorCarrierMapSource (L := L) m)ᘁ := by
  apply hom_ext_evaluation (L := L) (M := M)
  rw [homEquiv_evaluation, eval_rightMate, ← Category.assoc
    (quotientProjection L M K), quotientProjection_mapSource, Category.assoc, homEquiv_evaluation]
  change ((K ◁ m.hom.unmop ≫ f.hom.unmop) ▷ L.X) ≫ ε_ L.X N.X.unmop =
    (K ◁ m.hom.unmop) ▷ L.X ≫ contract f.hom.unmop
  rw [comp_whiskerRight, Category.assoc]
  rfl

/-- The quotient carrier is covariant in the paired left module. -/
abbrev tensorCarrierMapLeft {L' : Mod C A.X} (l : L' ⟶ L) :
    tensorCarrier L' M ⟶ tensorCarrier L M :=
  ((Bimod.rightModTensorMap ((Bimod.ofLeftMod A).map l)).app M).hom.unmop

omit [HasRightDual (tensorCarrier L M)] in
/-- On representatives, the left-module map of the tensor carrier acts on the paired factor. -/
@[reassoc]
theorem quotientProjection_mapLeft {L' : Mod C A.X} (l : L' ⟶ L) :
    quotientProjection L' M K ≫ K ◁ tensorCarrierMapLeft (M := M) l =
      (K ⊗ M.X.unmop) ◁ l.hom ≫ quotientProjection L M K := by
  unfold quotientProjection
  rw [Category.assoc, ← whiskerLeft_comp, Bimod.rightModTensorπ_rightModTensorMap_app_hom,
    Bimod.ofLeftMod_map_hom, whiskerLeft_comp, ← associator_naturality_right_assoc]

/-- Covariant naturality in the target right module with a compatible mate on the paired factor. -/
theorem homEquiv_naturality_target {L' : Mod C A.X} {N' : Mod Cᴹᵒᵖ (mop A.X)}
    [ExactPairing L'.X N'.X.unmop] [HasRightDual (tensorCarrier L' M)]
    (h : IsEvaluationMate L N) (h' : IsEvaluationMate L' N')
    (n : N ⟶ N') (l : L' ⟶ L)
    (mate : n.hom.unmop ▷ L'.X ≫ ε_ L'.X N'.X.unmop =
      N.X.unmop ◁ l.hom ≫ ε_ L.X N.X.unmop)
    (f : K ⊙ₗ M ⟶ N) :
    homEquiv h' (f ≫ n) = homEquiv h f ≫ (tensorCarrierMapLeft (M := M) l)ᘁ := by
  apply hom_ext_evaluation (L := L') (M := M)
  rw [homEquiv_evaluation, eval_rightMate, ← Category.assoc
    (quotientProjection L' M K), quotientProjection_mapLeft, Category.assoc, homEquiv_evaluation]
  change (f.hom.unmop ≫ n.hom.unmop) ▷ L'.X ≫ ε_ L'.X N'.X.unmop =
    (K ⊗ M.X.unmop) ◁ l.hom ≫ contract f.hom.unmop
  rw [comp_whiskerRight, Category.assoc, mate, ← whisker_exchange_assoc]
  rfl

variable {R : Mod Cᴹᵒᵖ (mop A.X) ⥤ C}
  (adj : actionRight C M ⊣ R) (h : IsEvaluationMate L N)

private def comparisonEquiv (J : C) : (J ⟶ R.obj N) ≃ (J ⟶ (tensorCarrier L M)ᘁ) :=
  (adj.homEquiv J N).symm.trans (homEquiv h)

/-- Yoneda identifies any supplied representing right adjoint at the target with the quotient dual. -/
def comparisonIso : R.obj N ≅ (tensorCarrier L M)ᘁ :=
  Yoneda.ext _ _ (fun {J} f ↦ comparisonEquiv adj h J f)
    (fun {J} f ↦ (comparisonEquiv adj h J).symm f)
    (fun {J} f ↦ (comparisonEquiv adj h J).symm_apply_apply f)
    (fun {J} f ↦ (comparisonEquiv adj h J).apply_symm_apply f) (by
      intro J J' a f
      change homEquiv h ((adj.homEquiv J' N).symm (a ≫ f)) =
        a ≫ homEquiv h ((adj.homEquiv J N).symm f)
      rw [adj.homEquiv_naturality_left_symm]
      exact homEquiv_naturality_actor h a _)

/-- The Yoneda comparison evaluates at the supplied counit. -/
theorem comparisonIso_hom : (comparisonIso adj h).hom = homEquiv h (adj.counit.app N) := by
  change homEquiv h ((adj.homEquiv (R.obj N) N).symm (𝟙 (R.obj N))) = _
  rw [Adjunction.homEquiv_counit, Functor.map_id, Category.id_comp]

/-- The Yoneda comparison intertwines the evaluated quotient counit and the supplied counit. -/
theorem comparisonIso_hom_evaluation :
    quotientProjection L M (R.obj N) ≫ (comparisonIso adj h).hom ▷ tensorCarrier L M ≫
      ε_ (tensorCarrier L M) (tensorCarrier L M)ᘁ =
        contract (N := N) (adj.counit.app N).hom.unmop := by
  let c : R.obj N ⊙ₗ M ⟶ N := adj.counit.app N
  exact (congrArg (fun f : R.obj N ⟶ (tensorCarrier L M)ᘁ ↦
    quotientProjection L M (R.obj N) ≫ f ▷ tensorCarrier L M ≫
      ε_ (tensorCarrier L M) (tensorCarrier L M)ᘁ) (comparisonIso_hom adj h)).trans
    (homEquiv_evaluation h c)

/-- The left dual of the represented internal Hom identifies with the original tensor carrier. -/
def comparisonLeftDualIso [HasLeftDual (R.obj N)] : (ᘁ(R.obj N) : C) ≅ tensorCarrier L M :=
  leftDualIso (inferInstance : ExactPairing (ᘁ(R.obj N)) (R.obj N))
    (exactPairingCongrRight (comparisonIso adj h))

end RelativeTensor

section RigidAbelian

variable [Abelian C] [RigidCategory C]

local instance (X : C) : PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X) :=
  (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits

local instance (X : C) : PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X) :=
  (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits

/-- In a rigid abelian category, tensor adjunctions supply both preservation assumptions. -/
abbrev rigidHomEquiv (h : IsEvaluationMate L N) :
    (K ⊙ₗ M ⟶ N) ≃ (K ⟶ (tensorCarrier L M)ᘁ) :=
  homEquiv h

end RigidAbelian

end CategoryTheory.Mod.RightInternalHom
