/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Directed
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Fan
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.TorusAction.Affine

/-!
# The torus action on the toric scheme of a fan over an arbitrary commutative ring

For a finite fan `Φ` and a commutative ring `R`, the split torus `T = Spec R[M]` of the zero cone
acts on every affine chart `Spec R[P_σ]` of `Φ` (`TauCeti.Toric.affineChartModObj`), and the face
chart morphisms are equivariant. This file glues these actions to an internal action
`T ×_{Spec R} X_{Φ,R} ⟶ X_{Φ,R}` of the split torus on the toric scheme `X_{Φ,R}` of the fan, in
schemes over `Spec R`, for which every chart inclusion is equivariant.

The fibre product `T' ×_{Spec R} X_{Φ,R}`, for any scheme `T'` over `Spec R`, is covered by the
open subschemes `T' ×_{Spec R} U_σ`: the pullback of the locally directed chart cover of `X_{Φ,R}`
is again a locally directed open cover. Morphisms out of the fibre product are therefore
determined on these opens (`TauCeti.Toric.Fan.whiskerLeft_affineChartι_hom_ext`), and the affine
actions glue along the face maps. The unit and associativity laws are checked on these opens,
where they are the laws of the affine actions. Changing coefficients along `R → S` intertwines
the actions, because it does so on every chart.

No regularity or nonemptiness assumption is placed on the fan, and none on `R`: the ring may be
zero, nonreduced or non-noetherian.

The gluing follows the complex-coefficient construction of
`TauCeti.Toric.Fan.algebraicRealizationModObj` (in the modules
`TauCeti.Geometry.Toric.Algebraic.Fan.TorusAction.Basic` and `.Action`), carried over to the toric
scheme `finiteFanScheme R` over an arbitrary commutative ring.

## Main declarations

* `TauCeti.Toric.Fan.finiteFanSchemeAction`: the action morphism `T ⊗ X_{Φ,R} ⟶ X_{Φ,R}` over
  `Spec R`, and `TauCeti.Toric.Fan.whiskerLeft_affineChartι_finiteFanSchemeAction`, its
  restriction to the product of `T` with a chart.
* `TauCeti.Toric.Fan.finiteFanSchemeModObj`: the internal action of the split torus on the toric
  scheme of a fan over `Spec R`, with its unit and associativity laws.
* `TauCeti.Toric.Fan.isModHom_affineChartι`: the affine chart inclusions are equivariant.
* `TauCeti.Toric.Fan.whiskerLeft_affineChartι_hom_ext`: morphisms out of `T' ⊗ X_{Φ,R}` are
  determined on the charts `T' ⊗ U_σ`.
* `TauCeti.Toric.Fan.eq_finiteFanSchemeModObj_of_isModHom`: the action is the only one for which
  every chart inclusion is equivariant.
* `TauCeti.Toric.Fan.map_finiteFanSchemeMap_comp_finiteFanSchemeAction_left`: for an `R`-algebra
  `S`, the coefficient change `X_{Φ,S} ⟶ X_{Φ,R}` intertwines the actions over `S` and over `R`.

## References

* W. Fulton, *Introduction to Toric Varieties*, §§1.3–1.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §§1.3 and 3.1.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, 6.1.1–6.1.2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} (Φ : Fan i)

/-! ### Products with the charts -/

section Cover

variable (T : Over (Spec (.of R)))

/-- The product of `T` with the chart of `σ` maps into the product of `T` with the toric scheme,
by the identity on `T` and the chart inclusion. It is the underlying morphism of
`T ◁ (Φ.affineChartι R σ).asOver (Spec (.of R))`, see `tensorChartMap_eq`. -/
private noncomputable def tensorChartMap (σ : Φ.cones) :
    pullback T.hom (Spec.algebraMap R (affineChartRing R Φ.lattice σ.val)) ⟶
      pullback T.hom (Φ.finiteFanSchemeToSpec R) :=
  pullback.map _ _ _ _ (𝟙 _) (Φ.affineChartι R σ) (𝟙 _) (by simp) (by simp)

private theorem tensorChartMap_eq (σ : Φ.cones) :
    tensorChartMap R Φ T σ = (T ◁ (Φ.affineChartι R σ).asOver (Spec (.of R))).left := by
  rw [Over.whiskerLeft_left]
  rfl

/-- The pullback to `T ×_{Spec R} X_{Φ,R}` of the chart cover of the toric scheme. Its member
indexed by `σ` is identified with `T ×_{Spec R} U_σ` by `tensorChartIso`. -/
private noncomputable abbrev tensorChartCover :
    (pullback T.hom (Φ.finiteFanSchemeToSpec R)).OpenCover :=
  (Φ.affineChartOpenCover R).pullback₁ (pullback.snd T.hom (Φ.finiteFanSchemeToSpec R))

private theorem tensorChartCover_f (σ : Φ.cones) :
    (tensorChartCover R Φ T).f σ =
      pullback.fst (pullback.snd T.hom (Φ.finiteFanSchemeToSpec R)) (Φ.affineChartι R σ) :=
  rfl

private theorem tensorChartCover_trans {τ σ : Φ.cones} (h : τ ⟶ σ) :
    (tensorChartCover R Φ T).trans h =
      pullback.map _ (Φ.affineChartι R τ) _ (Φ.affineChartι R σ) (𝟙 _)
        (faceAffineChartMap R Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property (leOfHom h)))
        (𝟙 _) (by simp) (by simp [faceAffineChartMap_comp_affineChartι]) :=
  rfl

private noncomputable def tensorChartIso (σ : Φ.cones) :
    pullback (pullback.snd T.hom (Φ.finiteFanSchemeToSpec R)) (Φ.affineChartι R σ) ≅
      pullback T.hom (Spec.algebraMap R (affineChartRing R Φ.lattice σ.val)) :=
  pullbackLeftPullbackSndIso _ _ _ ≪≫
    pullback.congrHom rfl (Φ.affineChartι_finiteFanSchemeToSpec R σ)

@[reassoc]
private theorem tensorChartIso_hom_comp_tensorChartMap (σ : Φ.cones) :
    (tensorChartIso R Φ T σ).hom ≫ tensorChartMap R Φ T σ = pullback.fst _ _ := by
  apply pullback.hom_ext
  · simp [tensorChartIso, tensorChartMap]
  · simp [tensorChartIso, tensorChartMap, pullback.condition]

@[reassoc]
private theorem map_comp_tensorChartIso_hom {τ σ : Φ.cones} (h : τ.val.IsFaceOf σ.val) :
    pullback.map _ (Φ.affineChartι R τ) _ (Φ.affineChartι R σ) (𝟙 _)
        (faceAffineChartMap R Φ.lattice h) (𝟙 _) (by simp)
        (by simp [faceAffineChartMap_comp_affineChartι]) ≫ (tensorChartIso R Φ T σ).hom =
      (tensorChartIso R Φ T τ).hom ≫
        pullback.map _ _ _ _ (𝟙 _) (faceAffineChartMap R Φ.lattice h) (𝟙 _) (by simp)
          (by simp [faceAffineChartMap_comp_specAlgebraMap]) := by
  apply pullback.hom_ext <;> simp [tensorChartIso]

private theorem tensorChartMap_hom_ext {Y : Scheme.{u}}
    {f g : pullback T.hom (Φ.finiteFanSchemeToSpec R) ⟶ Y}
    (H : ∀ σ, tensorChartMap R Φ T σ ≫ f = tensorChartMap R Φ T σ ≫ g) : f = g := by
  refine (tensorChartCover R Φ T).hom_ext _ _ fun (σ : Φ.cones) ↦ ?_
  have h := (tensorChartIso R Φ T σ).hom ≫= H σ
  rw [tensorChartIso_hom_comp_tensorChartMap_assoc,
    tensorChartIso_hom_comp_tensorChartMap_assoc] at h
  rw [tensorChartCover_f]
  exact h

end Cover

/-- Morphisms out of the product of a scheme `T` over `Spec R` with the toric scheme of a fan
are determined by their restrictions to the products of `T` with the affine charts. -/
theorem whiskerLeft_affineChartι_hom_ext {T Y : Over (Spec (.of R))}
    {f g : T ⊗ (Φ.finiteFanScheme R).asOver (Spec (.of R)) ⟶ Y}
    (H : ∀ σ, T ◁ (Φ.affineChartι R σ).asOver (Spec (.of R)) ≫ f =
      T ◁ (Φ.affineChartι R σ).asOver (Spec (.of R)) ≫ g) :
    f = g :=
  Over.OverMorphism.ext <| tensorChartMap_hom_ext R Φ T fun σ ↦ by
    have h := congrArg Over.Hom.left (H σ)
    rwa [Over.comp_left, Over.comp_left, ← tensorChartMap_eq] at h

/-! ### The glued action -/

private noncomputable abbrev torus : Over (Spec (.of R)) :=
  (affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R))

/-- The action of the torus on the chart of `σ`, as a morphism of schemes. -/
private noncomputable def chartAction (σ : Φ.cones) :
    pullback (torus R Φ).hom (Spec.algebraMap R (affineChartRing R Φ.lattice σ.val)) ⟶
      affineChart R Φ.lattice σ.val :=
  γ[torus R Φ, (affineChart R Φ.lattice σ.val).asOver (Spec (.of R))].left

@[reassoc]
private theorem chartAction_comp_specAlgebraMap (σ : Φ.cones) :
    chartAction R Φ σ ≫ Spec.algebraMap R (affineChartRing R Φ.lattice σ.val) =
      pullback.fst _ _ ≫ (torus R Φ).hom :=
  Over.w γ[torus R Φ, (affineChart R Φ.lattice σ.val).asOver (Spec (.of R))]

@[reassoc]
private theorem map_comp_chartAction {τ σ : Φ.cones} (h : τ.val.IsFaceOf σ.val) :
    pullback.map _ _ _ _ (𝟙 _) (faceAffineChartMap R Φ.lattice h) (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        (by simp [faceAffineChartMap_comp_specAlgebraMap]) ≫ chartAction R Φ σ =
      chartAction R Φ τ ≫ faceAffineChartMap R Φ.lattice h := by
  have hmod := congrArg Over.Hom.left
    (IsModHom.smul_hom (A := torus R Φ)
      (f := (faceAffineChartMap R Φ.lattice h).asOver (Spec (.of R))))
  rw [Over.comp_left, Over.comp_left, selfLeftAction_actionHomRight, Over.whiskerLeft_left] at hmod
  rw [chartAction, chartAction]
  exact hmod.symm

private noncomputable def actionOnCover (σ : Φ.cones) :
    pullback (pullback.snd (torus R Φ).hom (Φ.finiteFanSchemeToSpec R)) (Φ.affineChartι R σ) ⟶
      Φ.finiteFanScheme R :=
  (tensorChartIso R Φ (torus R Φ) σ).hom ≫ chartAction R Φ σ ≫ Φ.affineChartι R σ

private theorem trans_comp_actionOnCover {τ σ : Φ.cones} (h : τ ⟶ σ) :
    (tensorChartCover R Φ (torus R Φ)).trans h ≫ actionOnCover R Φ σ = actionOnCover R Φ τ := by
  have hτσ := Φ.isFaceOf_of_le σ.property τ.property (leOfHom h)
  have key := map_comp_tensorChartIso_hom_assoc R Φ (torus R Φ) hτσ
    (chartAction R Φ σ ≫ Φ.affineChartι R σ)
  simp only [map_comp_chartAction_assoc, faceAffineChartMap_comp_affineChartι] at key
  rw [tensorChartCover_trans]
  exact key

/-- The glued torus action on the toric scheme of a fan, as a morphism of schemes. -/
private noncomputable def actionLeft :
    pullback (torus R Φ).hom (Φ.finiteFanSchemeToSpec R) ⟶ Φ.finiteFanScheme R :=
  (tensorChartCover R Φ (torus R Φ)).glueMorphismsOfLocallyDirected
    (actionOnCover R Φ) (trans_comp_actionOnCover R Φ)

@[reassoc]
private theorem tensorChartMap_comp_actionLeft (σ : Φ.cones) :
    tensorChartMap R Φ (torus R Φ) σ ≫ actionLeft R Φ = chartAction R Φ σ ≫ Φ.affineChartι R σ := by
  rw [← cancel_epi (tensorChartIso R Φ (torus R Φ) σ).hom,
    tensorChartIso_hom_comp_tensorChartMap_assoc]
  exact (tensorChartCover R Φ (torus R Φ)).map_glueMorphismsOfLocallyDirected
    (actionOnCover R Φ) (trans_comp_actionOnCover R Φ) σ

private theorem actionLeft_comp_over :
    actionLeft R Φ ≫ Φ.finiteFanSchemeToSpec R = pullback.fst _ _ ≫ (torus R Φ).hom := by
  refine tensorChartMap_hom_ext R Φ (torus R Φ) fun σ ↦ ?_
  rw [tensorChartMap_comp_actionLeft_assoc, affineChartι_finiteFanSchemeToSpec,
    chartAction_comp_specAlgebraMap, tensorChartMap, pullback.lift_fst_assoc, Category.comp_id]

/-- The action of the split torus `Spec R[M]` on the toric scheme of a fan over `R`, as a
morphism over `Spec R`: it is glued from the actions on the affine charts, which is expressed by
`TauCeti.Toric.Fan.whiskerLeft_affineChartι_finiteFanSchemeAction`. -/
noncomputable def finiteFanSchemeAction :
    (affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R)) ⊗
        (Φ.finiteFanScheme R).asOver (Spec (.of R)) ⟶
      (Φ.finiteFanScheme R).asOver (Spec (.of R)) :=
  Over.homMk (actionLeft R Φ) (actionLeft_comp_over R Φ)

/-- On the product of the torus with the affine chart of a cone, the torus action on the toric
scheme of a fan is the torus action on the chart followed by the chart inclusion. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_affineChartι_finiteFanSchemeAction (σ : Φ.cones) :
    (affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R)) ◁
        (Φ.affineChartι R σ).asOver (Spec (.of R)) ≫ Φ.finiteFanSchemeAction R =
      γ[(affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R)),
          (affineChart R Φ.lattice σ.val).asOver (Spec (.of R))] ≫
        (Φ.affineChartι R σ).asOver (Spec (.of R)) :=
  Over.OverMorphism.ext <| by
    rw [Over.comp_left, Over.comp_left, ← tensorChartMap_eq]
    -- The remaining underlying morphisms are `actionLeft` and `chartAction` by their definitions
    -- (`finiteFanSchemeAction` is `Over.homMk (actionLeft R Φ) _`); rewriting them would change
    -- the types of the composed morphisms.
    exact tensorChartMap_comp_actionLeft R Φ σ

private theorem action_one :
    η[torus R Φ] ▷ (Φ.finiteFanScheme R).asOver (Spec (.of R)) ≫ Φ.finiteFanSchemeAction R =
      (λ_ ((Φ.finiteFanScheme R).asOver (Spec (.of R)))).hom := by
  refine whiskerLeft_affineChartι_hom_ext R Φ fun σ ↦ ?_
  have h := ModObj.one_smul_self (torus R Φ)
    ((affineChart R Φ.lattice σ.val).asOver (Spec (.of R)))
  rw [whisker_exchange_assoc, whiskerLeft_affineChartι_finiteFanSchemeAction, reassoc_of% h,
    leftUnitor_naturality]

private theorem action_mul :
    μ[torus R Φ] ▷ (Φ.finiteFanScheme R).asOver (Spec (.of R)) ≫ Φ.finiteFanSchemeAction R =
      (α_ (torus R Φ) (torus R Φ) ((Φ.finiteFanScheme R).asOver (Spec (.of R)))).hom ≫
        torus R Φ ◁ Φ.finiteFanSchemeAction R ≫ Φ.finiteFanSchemeAction R := by
  refine whiskerLeft_affineChartι_hom_ext R Φ fun σ ↦ ?_
  have h := ModObj.mul_smul_self (torus R Φ)
    ((affineChart R Φ.lattice σ.val).asOver (Spec (.of R)))
  rw [whisker_exchange_assoc, whiskerLeft_affineChartι_finiteFanSchemeAction, reassoc_of% h,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    whiskerLeft_affineChartι_finiteFanSchemeAction, whiskerLeft_comp_assoc,
    whiskerLeft_affineChartι_finiteFanSchemeAction]

/-- The split torus `Spec R[M]` acts on the toric scheme of a fan over `R`, in schemes over
`Spec R`, by the glued actions of the affine charts. -/
noncomputable instance finiteFanSchemeModObj :
    ModObj ((affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R)))
      ((Φ.finiteFanScheme R).asOver (Spec (.of R))) where
  smul := Φ.finiteFanSchemeAction R
  one_smul := by
    simpa only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] using action_one R Φ
  mul_smul := by
    simpa only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso] using action_mul R Φ

/-- The internal action of the torus on the toric scheme of a fan is `finiteFanSchemeAction`. -/
theorem finiteFanSchemeModObj_smul :
    γ[(affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R)),
      (Φ.finiteFanScheme R).asOver (Spec (.of R))] = Φ.finiteFanSchemeAction R := (rfl)

/-- The inclusion of the affine chart of each cone is equivariant for the torus actions. -/
instance isModHom_affineChartι (σ : Φ.cones) :
    IsModHom ((affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R)))
      ((Φ.affineChartι R σ).asOver (Spec (.of R))) where
  smul_hom := by
    rw [selfLeftAction_actionHomRight, finiteFanSchemeModObj_smul]
    exact (whiskerLeft_affineChartι_finiteFanSchemeAction R Φ σ).symm

/-- The torus action on the toric scheme of a fan is the only action for which every affine chart
inclusion is equivariant. -/
theorem eq_finiteFanSchemeModObj_of_isModHom
    (m : ModObj ((affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R)))
      ((Φ.finiteFanScheme R).asOver (Spec (.of R))))
    (hm : ∀ σ, letI := m
      IsModHom ((affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R)))
        ((Φ.affineChartι R σ).asOver (Spec (.of R)))) :
    m = finiteFanSchemeModObj R Φ := by
  apply ModObj.ext
  refine whiskerLeft_affineChartι_hom_ext R Φ fun σ ↦ ?_
  have h₁ := (hm σ).smul_hom
  have h₂ := (isModHom_affineChartι R Φ σ).smul_hom
  simp only [selfLeftAction_actionHomRight] at h₁ h₂
  rw [← h₁, ← h₂]

/-- On the chart of the zero cone, which is the split torus itself, the torus action on the toric
scheme of a fan is the multiplication of the torus. -/
theorem whiskerLeft_affineChartι_bot_finiteFanSchemeAction
    (h : (⊥ : PointedCone ℝ V) ∈ Φ.cones) :
    (affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R)) ◁
        (Φ.affineChartι R ⟨⊥, h⟩).asOver (Spec (.of R)) ≫ Φ.finiteFanSchemeAction R =
      μ[(affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R))] ≫
        (Φ.affineChartι R ⟨⊥, h⟩).asOver (Spec (.of R)) := by
  have h₁ : γ[(affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R)),
      (affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R))] =
        μ[(affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R))] :=
    congrArg (fun m : ModObj _ _ ↦ m.smul) (affineChartModObj_bot R Φ.lattice)
  rw [← h₁]
  exact whiskerLeft_affineChartι_finiteFanSchemeAction R Φ ⟨⊥, h⟩

/-! ### Coefficient change -/

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S]

private theorem finiteFanSchemeAction_left :
    (Φ.finiteFanSchemeAction R).left = actionLeft R Φ :=
  rfl

-- Coefficient change of the product of a scheme with the toric scheme, restricted to a chart.
@[reassoc]
private theorem tensorChartMap_comp_map_finiteFanSchemeMap {T' : Over (Spec (.of S))}
    {T : Over (Spec (.of R))} (t : T'.left ⟶ T.left)
    (ht : T'.hom ≫ Spec.algebraMap R S = t ≫ T.hom) (σ : Φ.cones) :
    tensorChartMap S Φ T' σ ≫
        pullback.map T'.hom (Φ.finiteFanSchemeToSpec S) T.hom (Φ.finiteFanSchemeToSpec R) t
          (Φ.finiteFanSchemeMap R S) (Spec.algebraMap R S) ht
          (Φ.finiteFanSchemeMap_comp_finiteFanSchemeToSpec R S).symm =
      pullback.map T'.hom (Spec.algebraMap S (affineChartRing S Φ.lattice σ.val))
          T.hom (Spec.algebraMap R (affineChartRing R Φ.lattice σ.val)) t
          (Spec.algebraMap (affineChartRing R Φ.lattice σ.val) (affineChartRing S Φ.lattice σ.val))
          (Spec.algebraMap R S) ht
          (TauCeti.AlgebraicGeometry.isPullback_addMonoidAlgebraSpec R S _).w.symm ≫
        tensorChartMap R Φ T σ := by
  apply pullback.hom_ext <;> simp [tensorChartMap]

/-- Changing coefficients along `R → S` intertwines the torus actions on toric schemes: the
coefficient change of the torus and of the toric scheme, followed by the action over `R`, is the
action over `S` followed by the coefficient change `X_{Φ,S} ⟶ X_{Φ,R}`. -/
@[reassoc]
theorem map_finiteFanSchemeMap_comp_finiteFanSchemeAction_left :
    pullback.map ((affineChart S Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of S))).hom
        (Φ.finiteFanSchemeToSpec S)
        ((affineChart R Φ.lattice (⊥ : PointedCone ℝ V)).asOver (Spec (.of R))).hom
        (Φ.finiteFanSchemeToSpec R)
        (Spec.algebraMap (affineChartRing R Φ.lattice ⊥) (affineChartRing S Φ.lattice ⊥))
        (Φ.finiteFanSchemeMap R S) (Spec.algebraMap R S)
        (TauCeti.AlgebraicGeometry.isPullback_addMonoidAlgebraSpec R S _).w.symm
        (Φ.finiteFanSchemeMap_comp_finiteFanSchemeToSpec R S).symm ≫
      (Φ.finiteFanSchemeAction R).left =
    (Φ.finiteFanSchemeAction S).left ≫ Φ.finiteFanSchemeMap R S := by
  rw [finiteFanSchemeAction_left, finiteFanSchemeAction_left]
  refine tensorChartMap_hom_ext S Φ (torus S Φ) fun σ ↦ ?_
  have h := tensorChartMap_comp_actionLeft_assoc S Φ σ (Φ.finiteFanSchemeMap R S)
  rw [affineChartι_finiteFanSchemeMap] at h
  refine (tensorChartMap_comp_map_finiteFanSchemeMap_assoc R Φ S
    (T' := torus S Φ) (T := torus R Φ)
    (Spec.algebraMap (affineChartRing R Φ.lattice ⊥) (affineChartRing S Φ.lattice ⊥))
    (TauCeti.AlgebraicGeometry.isPullback_addMonoidAlgebraSpec R S _).w.symm σ
    (actionLeft R Φ)).trans ?_
  rw [tensorChartMap_comp_actionLeft]
  -- Both sides are now the chart actions, compared by the affine coefficient-change square.
  exact (map_specAlgebraMap_comp_affineChartModObj_smul_left_assoc R Φ.lattice S σ.val
    (Φ.affineChartι R σ)).trans h.symm

end BaseChange

end TauCeti.Toric.Fan
