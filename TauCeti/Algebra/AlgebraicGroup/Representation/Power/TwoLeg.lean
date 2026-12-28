/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Excursion
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Action
public import TauCeti.LinearAlgebra.Trace.Projective
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Trace

/-!
# Excursion operators of a pair of representations

Let `T` be a coherent action of the representations of the powers of an affine group `G` on a
monoidal category `E`, with an action of a monoid `Γ` on each leg. Let `V` and `W` be
representations of `G^I`, and let `a : 1 ⟶ V ⊗ W` and `b : V ⊗ W ⟶ 1` be `G^I`-equivariant maps. The
external tensor product `V ⊠ W` is a representation of `G^(I ⊕ I)`, with two blocks of legs. The
maps `a` and `b` are not equivariant for `G^(I ⊕ I)`, but they are equivariant for the diagonal `G`.
So `V ⊠ W`, `a`, `b` and two tuples `γ₁, γ₂ : I → Γ` are an excursion datum
(`TauCeti.ExcursionDatum.twoLeg`).

This file shows that the excursion operator of this datum is the composite

`1 ⟶ T_I V ⊗ T_I W ⟶ T_I V ⊗ T_I W ⟶ 1`

of the image of `a`, the action of `γ₁` on the first factor and of `γ₂` on the second, and the image
of `b` (`CategoryTheory.Functor.twoLegCoefficient`). The outer maps come from the monoidal functor
`T_I`, without the extension of `T_1` to maps that are equivariant for a smaller group.

The main case is a dual pair `(V, W)`, with the coevaluation as `a` and the braiding followed by the
evaluation as `b`. Then the outer maps are the coevaluation of the image of `(V, W)` and the
evaluation of the image of `(W, V)`: the creation and the annihilation of a pair of legs. They are
fixed by the pairs `(γ, γ)`. The operator depends only on `γ₁ * γ₂⁻¹`, and for `γ₁ = γ₂` it is
multiplication by the rank of `V`. If the module of `V` is not free, the rank is the trace of the
identity (`LinearMap.projectiveTrace`), which is locally constant on the spectrum of `R`.

For `E` the endofunctors of a category, `T_I V` and `T_I W` are adjoint in both directions, and the
composite above is the unit of one adjunction followed by the counit of the other
(`CategoryTheory.Functor.twoLegCoefficient_exactPairing_eq_unit_comp_counit`).

## Main definitions

* `TauCeti.PowerRep.toDiagonalExternalTensor` and `TauCeti.PowerRep.ofDiagonalExternalTensor`: the
  maps `a` and `b` as maps to and from the restriction of `V ⊠ W` to the diagonal.
* `TauCeti.ExcursionDatum.twoLeg`: the excursion datum of `a`, `b`, `γ₁` and `γ₂`.

## Main results

* `TauCeti.PowerRepAction.RepLinear.creation_toDiagonalExternalTensor` and
  `TauCeti.PowerRepAction.RepLinear.annihilation_ofDiagonalExternalTensor`: the creation and
  annihilation maps of the datum are the images of `a` and `b`.
* `TauCeti.PowerRepAction.RepLinear.asHom_excursionOperator_twoLeg`: the formula for the operator.
* `TauCeti.PowerRepAction.RepLinear.excursionOperator_twoLeg_eq_mul_inv`: the operator depends only
  on `γ₁ * γ₂⁻¹`.
* `TauCeti.PowerRepAction.RepLinear.excursionOperator_twoLeg_exactPairing_self`: for a dual pair and
  `γ₁ = γ₂`, the operator is the rank of `V`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.4.2, Theorem IX.2.2 and Proposition IX.6.5](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat WithConv
open TauCeti.FGComoduleCat TauCeti.ConstantGroup Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe u v w x

namespace TauCeti

variable {R : Type u} [CommRing R] {H N : CommHopfAlgCat.{u} R}

/-! ### Maps between the unit and an external tensor product on the diagonal -/

namespace PowerRep

variable {I : Type*} [Finite I] {V W : PowerRep R H I}

/-- A map `a : 1 ⟶ V ⊗ W` of representations of `G^I`, as a map from the unit to the restriction of
`V ⊠ W` to the diagonal `G` of `G^(I ⊕ I)`. -/
noncomputable def toDiagonalExternalTensor (a : 𝟙_ _ ⟶ V ⊗ W) :
    𝟙_ _ ⟶ (diagonal R H (I ⊕ I)).obj (externalTensor V W) :=
  ε (diagonal R H I) ≫ (diagonal R H I).map a ≫ δ (diagonal R H I) V W ≫
    (diagonalExternalTensorIso V W).inv

/-- The defining formula of `toDiagonalExternalTensor`. -/
theorem toDiagonalExternalTensor_def (a : 𝟙_ _ ⟶ V ⊗ W) :
    toDiagonalExternalTensor a = ε (diagonal R H I) ≫ (diagonal R H I).map a ≫
      δ (diagonal R H I) V W ≫ (diagonalExternalTensorIso V W).inv :=
  (rfl)

/-- A map `b : V ⊗ W ⟶ 1` of representations of `G^I`, as a map to the unit from the restriction of
`V ⊠ W` to the diagonal `G` of `G^(I ⊕ I)`. -/
noncomputable def ofDiagonalExternalTensor (b : V ⊗ W ⟶ 𝟙_ _) :
    (diagonal R H (I ⊕ I)).obj (externalTensor V W) ⟶ 𝟙_ _ :=
  (diagonalExternalTensorIso V W).hom ≫ μ (diagonal R H I) V W ≫ (diagonal R H I).map b ≫
    η (diagonal R H I)

/-- The defining formula of `ofDiagonalExternalTensor`. -/
theorem ofDiagonalExternalTensor_def (b : V ⊗ W ⟶ 𝟙_ _) :
    ofDiagonalExternalTensor b = (diagonalExternalTensorIso V W).hom ≫ μ (diagonal R H I) V W ≫
      (diagonal R H I).map b ≫ η (diagonal R H I) :=
  (rfl)

/-- The map `toDiagonalExternalTensor a` has the same linear map as `a`. -/
@[simp]
theorem toDiagonalExternalTensor_toLinearMap (a : 𝟙_ _ ⟶ V ⊗ W) :
    (toDiagonalExternalTensor a).hom.hom.toLinearMap = a.hom.hom.toLinearMap := by
  have hε : (ε (diagonal R H I)).hom.hom.toLinearMap = LinearMap.id := by
    rw [repPullbackProjective_ε_hom]
    exact repPullback_ε_toLinearMap R H _
  have hδ : (δ (diagonal R H I) V W).hom.hom.toLinearMap = LinearMap.id := by
    rw [repPullbackProjective_δ_hom]
    exact repPullback_δ_toLinearMap R H _ _ _
  rw [toDiagonalExternalTensor_def]
  -- The restriction to the diagonal keeps the modules and the linear maps, by definition.
  refine LinearMap.ext fun (r : R) ↦ ?_
  refine (LinearMap.congr_fun (diagonalExternalTensorIso_inv_toLinearMap V W) _).trans ?_
  refine (LinearMap.congr_fun hδ _).trans ?_
  exact congrArg a.hom.hom.toLinearMap (LinearMap.congr_fun hε r)

/-- The map `ofDiagonalExternalTensor b` has the same linear map as `b`. -/
@[simp]
theorem ofDiagonalExternalTensor_toLinearMap (b : V ⊗ W ⟶ 𝟙_ _) :
    (ofDiagonalExternalTensor b).hom.hom.toLinearMap = b.hom.hom.toLinearMap := by
  have hη : (η (diagonal R H I)).hom.hom.toLinearMap = LinearMap.id := by
    rw [repPullbackProjective_η_hom]
    exact repPullback_η_toLinearMap R H _
  have hμ : (μ (diagonal R H I) V W).hom.hom.toLinearMap = LinearMap.id := by
    rw [repPullbackProjective_μ_hom]
    exact repPullback_μ_toLinearMap R H _ _ _
  rw [ofDiagonalExternalTensor_def]
  -- The restriction to the diagonal keeps the modules and the linear maps, by definition.
  refine LinearMap.ext fun (x : V.obj ⊗[R] W.obj) ↦ ?_
  refine (LinearMap.congr_fun hη _).trans (congrArg b.hom.hom.toLinearMap ?_)
  exact (LinearMap.congr_fun hμ _).trans
    (LinearMap.congr_fun (diagonalExternalTensorIso_hom_toLinearMap V W) x)

/-- The composite of the two maps on the diagonal is the restriction of `a ≫ b`. -/
@[reassoc]
theorem toDiagonalExternalTensor_comp_ofDiagonalExternalTensor (a : 𝟙_ _ ⟶ V ⊗ W)
    (b : V ⊗ W ⟶ 𝟙_ _) :
    toDiagonalExternalTensor a ≫ ofDiagonalExternalTensor b =
      ε (diagonal R H I) ≫ (diagonal R H I).map (a ≫ b) ≫ η (diagonal R H I) := by
  simp [toDiagonalExternalTensor_def, ofDiagonalExternalTensor_def]

end PowerRep

/-! ### Creation and annihilation in the form with two blocks of legs -/

namespace PowerRepAction

section Fusion

variable {Γ : Type v} [Monoid Γ] {E : Type w} [Category.{x} E] [MonoidalCategory E] [Preadditive E]
  [Linear R E] (T : PowerRepAction R H Γ E) {I : Type} [Finite I] {V W : PowerRep R H I}

/-- The value of the functor of one leg at `toDiagonalExternalTensor a` is the image of `a`
under the functor for `I`, up to the comparisons with the value at `V ⊠ W`. -/
theorem map_toDiagonalExternalTensor_comp_diagonalIso_hom (a : 𝟙_ _ ⟶ V ⊗ W) :
    (ε (T.functor Unit) ≫ (T.functor Unit).map (PowerRep.toDiagonalExternalTensor a)).hom ≫
        (T.diagonalIso (PowerRep.externalTensor V W)).hom =
      (ε (T.functor I) ≫ (T.functor I).map a ≫ δ (T.functor I) V W).hom ≫
        (T.externalTensorIso V W).inv.hom := by
  rw [PowerRep.toDiagonalExternalTensor_def]
  -- `e` is the comparison with the tensor product, not the external product, as target.
  let e : ((T.functor (I ⊕ I)).obj (PowerRep.externalTensor V W)).V ≅
      ((T.functor I).obj V).V ⊗ ((T.functor I).obj W).V :=
    (Action.forget E _).mapIso (T.externalTensorIso V W)
  have h1 : _ = (T.diagonalIso (PowerRep.externalTensor V W)).hom ≫ e.hom :=
    T.map_diagonalExternalTensorIso_hom_comp_δ V W
  have h2 := T.diagonalIso_hom_comp_δ V W
  have h3 := T.diagonalIso_hom_naturality a
  have h4 := T.ε_comp_diagonalIso_hom (I := I)
  rw [Functor.OplaxMonoidal.comp_δ, Action.comp_hom, Category.assoc] at h2
  rw [Functor.LaxMonoidal.comp_ε, Action.comp_hom, Category.assoc] at h4
  have h5 : ((T.functor Unit).map (PowerRep.diagonalExternalTensorIso V W).inv).hom ≫
      ((T.functor Unit).map (PowerRep.diagonalExternalTensorIso V W).hom).hom = 𝟙 _ := by
    rw [← Action.comp_hom, Iso.inv_hom_id_map, Action.id_hom]
  refine e.eq_comp_inv.mpr ((Category.assoc _ _ _).trans ?_)
  rw [← h1]
  simp only [Functor.map_comp, Action.comp_hom, Category.assoc, reassoc_of% h5]
  rw [← h2, reassoc_of% h3, reassoc_of% h4]

/-- The value of the functor of one leg at `ofDiagonalExternalTensor b` is the image of `b`
under the functor for `I`, up to the comparisons with the value at `V ⊠ W`. -/
theorem diagonalIso_inv_comp_map_ofDiagonalExternalTensor (b : V ⊗ W ⟶ 𝟙_ _) :
    (T.diagonalIso (PowerRep.externalTensor V W)).inv ≫
      ((T.functor Unit).map (PowerRep.ofDiagonalExternalTensor b) ≫ η (T.functor Unit)).hom =
      (T.externalTensorIso V W).hom.hom ≫
        (μ (T.functor I) V W ≫ (T.functor I).map b ≫ η (T.functor I)).hom := by
  rw [PowerRep.ofDiagonalExternalTensor_def]
  let e : ((T.functor (I ⊕ I)).obj (PowerRep.externalTensor V W)).V ≅
      ((T.functor I).obj V).V ⊗ ((T.functor I).obj W).V :=
    (Action.forget E _).mapIso (T.externalTensorIso V W)
  have h1 : _ = (T.diagonalIso (PowerRep.externalTensor V W)).hom ≫ e.hom :=
    T.map_diagonalExternalTensorIso_hom_comp_δ V W
  have h2 := T.μ_comp_diagonalIso_hom V W
  have h3 := T.diagonalIso_hom_naturality b
  have h4 := T.diagonalIso_hom_comp_η (I := I)
  rw [Functor.OplaxMonoidal.comp_η, Action.comp_hom] at h4
  have h5 : (δ (T.functor Unit) ((PowerRep.diagonal R H I).obj V)
      ((PowerRep.diagonal R H I).obj W)).hom ≫ (μ (T.functor Unit) _ _).hom = 𝟙 _ := by
    rw [← Action.comp_hom, Functor.Monoidal.δ_μ, Action.id_hom]
  rw [Functor.LaxMonoidal.comp_μ, Action.comp_hom, Category.assoc] at h2
  refine (T.diagonalIso (PowerRep.externalTensor V W)).inv_comp_eq.mpr ?_
  refine Eq.trans ?_ (Category.assoc _ e.hom _)
  rw [← h1]
  simp only [Functor.map_comp, Action.comp_hom, Category.assoc]
  rw [← reassoc_of% h2, ← reassoc_of% h3, h4, reassoc_of% h5]

end Fusion

end PowerRepAction

/-- The excursion datum of two blocks of legs: the representation `V ⊠ W` of `G^(I ⊕ I)`, the maps
of `a : 1 ⟶ V ⊗ W` and `b : V ⊗ W ⟶ 1` on the diagonal, and the tuple with the entries of `γ₁` on
the first block and of `γ₂` on the second. -/
-- Exposed: the statements of the `simps` lemmas for `α` and `β` have a type only if `V` unfolds.
@[expose, simps]
noncomputable def ExcursionDatum.twoLeg (n : H ⟶ N) {Γ : Type v} {I : Type} [Finite I]
    {V W : PowerRep R H I} (a : 𝟙_ _ ⟶ V ⊗ W) (b : V ⊗ W ⟶ 𝟙_ _) (γ₁ γ₂ : I → Γ) :
    ExcursionDatum n Γ where
  I := I ⊕ I
  V := PowerRep.externalTensor V W
  α := ε (repRestrictProjective n) ≫
    (repRestrictProjective n).map (PowerRep.toDiagonalExternalTensor a)
  β := (repRestrictProjective n).map (PowerRep.ofDiagonalExternalTensor b) ≫
    η (repRestrictProjective n)
  γ := Sum.elim γ₁ γ₂

namespace PowerRepAction.RepLinear

variable {E : Type w} [Category.{x} E] [MonoidalCategory E] [Preadditive E] [Linear R E]
  {Q : Type u} [Group Q] [Finite Q] {n : H ⟶ N} {p : .of R (coordinateRing R Q) ⟶ H}
  {s : Q →* WithConv (H →ₐ[R] R)} {ρ : Representation R Q N} (h : IsSplitExtension n.hom s ρ)
  (hp : ∀ y x, n.hom.restrictMulRight (s y) (p.hom x) = algebraMap R N (eval R Q y x))
  {I : Type} [Finite I] {V W : PowerRep R H I}

section Monoid

variable {Γ : Type v} [Monoid Γ] {T : PowerRepAction R H Γ E}
  {q : Γ →* WithConv (coordinateRing R Q →ₐ[R] R)} (L : T.RepLinear p q)

/-- The creation map of `a : 1 ⟶ V ⊗ W`, as a map of the diagonal, is the image of `a` under the
functor for `I`. -/
theorem creation_toDiagonalExternalTensor (a : 𝟙_ _ ⟶ V ⊗ W) :
    L.creation h hp (PowerRep.externalTensor V W)
        (ε (repRestrictProjective n) ≫
          (repRestrictProjective n).map (PowerRep.toDiagonalExternalTensor a)) =
      (ε (T.functor I) ≫ (T.functor I).map a ≫ δ (T.functor I) V W).hom ≫
        (T.externalTensorIso V W).inv.hom :=
  (L.creation_map h hp _ _).trans (T.map_toDiagonalExternalTensor_comp_diagonalIso_hom a)

/-- The annihilation map of `b : V ⊗ W ⟶ 1`, as a map of the diagonal, is the image of `b` under the
functor for `I`. -/
theorem annihilation_ofDiagonalExternalTensor (b : V ⊗ W ⟶ 𝟙_ _) :
    L.annihilation h hp (PowerRep.externalTensor V W)
        ((repRestrictProjective n).map (PowerRep.ofDiagonalExternalTensor b) ≫
          η (repRestrictProjective n)) =
      (T.externalTensorIso V W).hom.hom ≫
        (μ (T.functor I) V W ≫ (T.functor I).map b ≫ η (T.functor I)).hom :=
  (L.annihilation_map h hp _ _).trans (T.diagonalIso_inv_comp_map_ofDiagonalExternalTensor b)

/-- The creation map of `a : 1 ⟶ V ⊗ W` is fixed by the tuples that are equal on the two blocks of
legs. -/
theorem creation_toDiagonalExternalTensor_comp_ρ (a : 𝟙_ _ ⟶ V ⊗ W) (γ : I → Γ) :
    L.creation h hp (PowerRep.externalTensor V W)
          (ε (repRestrictProjective n) ≫
            (repRestrictProjective n).map (PowerRep.toDiagonalExternalTensor a)) ≫
        (((T.functor (I ⊕ I)).obj (PowerRep.externalTensor V W)).ρ (Sum.elim γ γ)).asHom =
      L.creation h hp (PowerRep.externalTensor V W)
        (ε (repRestrictProjective n) ≫
          (repRestrictProjective n).map (PowerRep.toDiagonalExternalTensor a)) := by
  rw [creation_toDiagonalExternalTensor]
  -- The external product has the underlying object of the tensor product, by definition.
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((T.externalTensorIso V W).inv.comm (Sum.elim γ γ)).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact Action.hom_comp_externalProduct_ρ
    (ε (T.functor I) ≫ (T.functor I).map a ≫ δ (T.functor I) V W) γ

/-- The annihilation map of `b : V ⊗ W ⟶ 1` is fixed by the tuples that are equal on the two blocks
of legs. -/
theorem ρ_comp_annihilation_ofDiagonalExternalTensor (b : V ⊗ W ⟶ 𝟙_ _) (γ : I → Γ) :
    (((T.functor (I ⊕ I)).obj (PowerRep.externalTensor V W)).ρ (Sum.elim γ γ)).asHom ≫
        L.annihilation h hp (PowerRep.externalTensor V W)
          ((repRestrictProjective n).map (PowerRep.ofDiagonalExternalTensor b) ≫
            η (repRestrictProjective n)) =
      L.annihilation h hp (PowerRep.externalTensor V W)
        ((repRestrictProjective n).map (PowerRep.ofDiagonalExternalTensor b) ≫
          η (repRestrictProjective n)) := by
  rw [annihilation_ofDiagonalExternalTensor]
  -- The external product has the underlying object of the tensor product, by definition.
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((T.externalTensorIso V W).hom.comm (Sum.elim γ γ))).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact Action.externalProduct_ρ_comp_hom
    (μ (T.functor I) V W ≫ (T.functor I).map b ≫ η (T.functor I)) γ

/-- **The excursion operator of the two-leg datum** is the composite of the image of `a`, the action
of `γ₁` on the value at `V` and of `γ₂` on the value at `W`, and the image of `b`. The composite
uses the functor for `I` only. -/
theorem asHom_excursionOperator_twoLeg (a : 𝟙_ _ ⟶ V ⊗ W) (b : V ⊗ W ⟶ 𝟙_ _) (γ₁ γ₂ : I → Γ) :
    (L.excursionOperator h hp (ExcursionDatum.twoLeg n a b γ₁ γ₂)).asHom =
      (T.functor I).twoLegCoefficient a b γ₁ γ₂ := by
  rw [excursionOperator_def, asHom_excursion, Functor.twoLegCoefficient_eq_coefficient]
  refine (congrArg₂ (((T.functor (I ⊕ I)).obj (PowerRep.externalTensor V W)).coefficient · ·
    (Sum.elim γ₁ γ₂)) (L.creation_toDiagonalExternalTensor h hp a)
      (L.annihilation_ofDiagonalExternalTensor h hp b)).trans ?_
  exact Action.coefficient_iso (T.externalTensorIso V W).symm _ _ _

/-- For an exact pairing `(V, W)`, the creation map of the coevaluation is the coevaluation of the
image pairing. -/
theorem creation_toDiagonalExternalTensor_coevaluation [ExactPairing V W] :
    L.creation h hp (PowerRep.externalTensor V W)
        (ε (repRestrictProjective n) ≫
          (repRestrictProjective n).map (PowerRep.toDiagonalExternalTensor (η_ V W))) =
      (@ExactPairing.coevaluation _ _ _ ((T.functor I).obj V) ((T.functor I).obj W)
        ((T.functor I).mapExactPairing V W)).hom ≫ (T.externalTensorIso V W).inv.hom := by
  rw [creation_toDiagonalExternalTensor, Functor.mapExactPairing_coevaluation]

/-- For an exact pairing `(V, W)`, the annihilation map of the braiding followed by the evaluation
is the evaluation of the image of the swapped pairing `(W, V)`. -/
theorem annihilation_ofDiagonalExternalTensor_evaluation [ExactPairing V W] :
    L.annihilation h hp (PowerRep.externalTensor V W)
        ((repRestrictProjective n).map
            (PowerRep.ofDiagonalExternalTensor ((β_ V W).hom ≫ ε_ V W)) ≫
          η (repRestrictProjective n)) =
      (T.externalTensorIso V W).hom.hom ≫
        (@ExactPairing.evaluation _ _ _ ((T.functor I).obj W) ((T.functor I).obj V)
          (letI := BraidedCategory.exactPairing_swap V W
           (T.functor I).mapExactPairing W V)).hom := by
  rw [annihilation_ofDiagonalExternalTensor, Functor.mapExactPairing_evaluation,
    exactPairing_swap_evaluation]

/-- Maps `f : V ⟶ V'` and `g : W ⟶ W'` can be moved from `a` to `b`. -/
theorem excursionOperator_twoLeg_comp_tensorHom {V' W' : PowerRep R H I} (a : 𝟙_ _ ⟶ V ⊗ W)
    (f : V ⟶ V') (g : W ⟶ W') (b : V' ⊗ W' ⟶ 𝟙_ _) (γ₁ γ₂ : I → Γ) :
    L.excursionOperator h hp (ExcursionDatum.twoLeg n (a ≫ (f ⊗ₘ g)) b γ₁ γ₂) =
      L.excursionOperator h hp (ExcursionDatum.twoLeg n a ((f ⊗ₘ g) ≫ b) γ₁ γ₂) := by
  apply End.ext
  rw [asHom_excursionOperator_twoLeg, asHom_excursionOperator_twoLeg]
  exact (T.functor I).twoLegCoefficient_comp_tensorHom a f g b γ₁ γ₂

/-- If `a ≫ b` is multiplication by `r`, then the operator at equal tuples is multiplication by
`r`. -/
theorem excursionOperator_twoLeg_self_eq_smul {a : 𝟙_ _ ⟶ V ⊗ W} {b : V ⊗ W ⟶ 𝟙_ _} {r : R}
    (hr : a ≫ b = r • 𝟙 (𝟙_ _)) (γ : I → Γ) :
    L.excursionOperator h hp (ExcursionDatum.twoLeg n a b γ γ) = r • 1 := by
  apply End.ext
  rw [asHom_excursionOperator_twoLeg, End.smul_asHom, End.one_asHom]
  exact (T.functor I).twoLegCoefficient_self_eq_smul hr γ

/-- For the trivial representations, the operator does not depend on the tuples: if `a ≫ b` is
multiplication by `r`, then so is the operator. -/
theorem excursionOperator_twoLeg_tensorUnit {a : 𝟙_ (PowerRep R H I) ⟶ 𝟙_ _ ⊗ 𝟙_ _}
    {b : 𝟙_ (PowerRep R H I) ⊗ 𝟙_ _ ⟶ 𝟙_ _} {r : R} (hr : a ≫ b = r • 𝟙 (𝟙_ _))
    (γ₁ γ₂ : I → Γ) :
    L.excursionOperator h hp (ExcursionDatum.twoLeg n a b γ₁ γ₂) = r • 1 := by
  rw [← L.excursionOperator_twoLeg_self_eq_smul h hp hr 1]
  apply End.ext
  rw [asHom_excursionOperator_twoLeg, asHom_excursionOperator_twoLeg,
    Functor.twoLegCoefficient_tensorUnit, Functor.twoLegCoefficient_tensorUnit]

/-- **For an exact pairing `(V, W)`, creation followed by annihilation is the rank of `V`**, the
trace of the identity of `V`. -/
theorem excursionOperator_twoLeg_exactPairing_self [ExactPairing V W] (γ : I → Γ) :
    L.excursionOperator h hp
        (ExcursionDatum.twoLeg n (η_ V W) ((β_ V W).hom ≫ ε_ V W) γ γ) =
      LinearMap.projectiveTrace R V.obj LinearMap.id • 1 :=
  L.excursionOperator_twoLeg_self_eq_smul h hp
    ((braidedDim_def V W).symm.trans (braidedDim_eq_projectiveTrace_smul W)) γ

/-- For an exact pairing `(V, W)` with `V` free, creation followed by annihilation is multiplication
by the rank of `V`. -/
theorem excursionOperator_twoLeg_exactPairing_self_of_free [ExactPairing V W]
    [Module.Free R V.obj] (γ : I → Γ) :
    L.excursionOperator h hp
        (ExcursionDatum.twoLeg n (η_ V W) ((β_ V W).hom ≫ ε_ V W) γ γ) =
      (Module.finrank R V.obj : R) • 1 := by
  rw [excursionOperator_twoLeg_exactPairing_self, LinearMap.projectiveTrace_eq_trace,
    LinearMap.trace_id]

end Monoid

section Group

variable {Γ : Type v} [Group Γ] {T : PowerRepAction R H Γ E}
  {q : Γ →* WithConv (coordinateRing R Q →ₐ[R] R)} (L : T.RepLinear p q)

/-- The operator depends only on `γ₁ * γ₂⁻¹`. -/
theorem excursionOperator_twoLeg_eq_mul_inv (a : 𝟙_ _ ⟶ V ⊗ W) (b : V ⊗ W ⟶ 𝟙_ _)
    (γ₁ γ₂ : I → Γ) :
    L.excursionOperator h hp (ExcursionDatum.twoLeg n a b γ₁ γ₂) =
      L.excursionOperator h hp (ExcursionDatum.twoLeg n a b (γ₁ * γ₂⁻¹) 1) := by
  apply End.ext
  rw [asHom_excursionOperator_twoLeg, asHom_excursionOperator_twoLeg]
  exact (T.functor I).twoLegCoefficient_eq_mul_inv a b γ₁ γ₂

end Group

end PowerRepAction.RepLinear

end TauCeti
