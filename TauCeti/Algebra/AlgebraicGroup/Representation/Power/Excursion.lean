/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Action

/-!
# Excursion data and excursion operators

Let `G` be an affine group over `R`, let `Γ` be a monoid, and let `T` be a coherent action of the
representations of the powers of `G` on an `R`-linear monoidal category `E`. An excursion datum
consists of a finite type `I`, a finite projective representation `V` of `G^I`, two maps
`α : 1 ⟶ V` and `β : V ⟶ 1` on the diagonal, and a tuple `γ : I → Γ`. This file defines its
excursion operator, the endomorphism

`1 ⟶ T_I V ⟶ T_I V ⟶ 1`

of the unit of `E`, in which the outer maps come from `α` and `β`, and the middle map is the action
of `γ`. For `E = End(C)` it is an endomorphism of the identity functor of `C`.

The maps `α` and `β` are often equivariant only for a subgroup of the diagonal. For example, for the
semidirect product `G = Ĝ ⋊ Q` in Fargues and Scholze they are equivariant for `Ĝ`. For this reason
they are morphisms in a monoidal category `D` with a monoidal functor `K : Rep(G) ⥤ D`, for example
the restriction to a subgroup, and the operator needs an extension of the functor `T_1` of one leg
along `K`. For `D = Rep(G)` the functor `T_1` itself is such an extension.

## Main definitions

* `TauCeti.PowerRepAction.DiagonalExtension`: an extension of the functor of one leg along `K`.
* `TauCeti.PowerRepAction.DiagonalExtension.self`: the extension along the identity functor.
* `TauCeti.PowerRepAction.DiagonalExtension.creation` and
  `TauCeti.PowerRepAction.DiagonalExtension.annihilation`: the maps `1 ⟶ T_I V` and `T_I V ⟶ 1` of
  `α` and `β`.
* `TauCeti.PowerRepAction.DiagonalExtension.excursion`: the excursion operator, as a bilinear map in
  `α` and `β`.
* `TauCeti.ExcursionDatum` and `TauCeti.PowerRepAction.DiagonalExtension.operator`: excursion data
  and their operators.

## Main results

* `TauCeti.PowerRepAction.DiagonalExtension.excursion_comp_map`: a morphism of representations moves
  from `α` to `β`.
* `TauCeti.PowerRepAction.DiagonalExtension.excursion_one_of_comp_eq_smul`: at the tuple `1`, the
  operator is the scalar `β ∘ α`.
* `TauCeti.PowerRepAction.DiagonalExtension.operator_unit`: the operator of the unit datum is `1`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.4.2](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v w x y z

namespace TauCeti

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} {Γ : Type v}
  {E : Type w} [Category.{x} E] [MonoidalCategory E] [Preadditive E] [Linear R E]
  {D : Type y} [Category.{z} D]

/-- The restriction of the representations of `G^I` to the diagonal `G`, followed by a functor `K`
on the representations of `G`. -/
-- Reducible, because instance search must find the monoidal structure of the composite.
noncomputable abbrev diagonalRestriction (K : PowerRep R H Unit ⥤ D) (I : Type) [Finite I] :
    PowerRep R H I ⥤ D :=
  repPullbackProjective R H (fun _ : I ↦ ()) ⋙ K

variable [MonoidalCategory D]

/-- An excursion datum: a finite type `I`, a representation `V` of `G^I` on a finite projective
module, maps `α` from the unit to `V` and `β` from `V` to the unit on the diagonal, and a tuple `γ`
of elements of `Γ`. The maps are morphisms in the target of a functor `K` on the representations of
the diagonal `G`, for example the restriction to a subgroup. -/
structure ExcursionDatum (K : PowerRep R H Unit ⥤ D) (Γ : Type v) where
  /-- The finite type of the legs. -/
  I : Type
  /-- The type of the legs is finite. -/
  [finite : Finite I]
  /-- The representation of `G^I`. -/
  V : PowerRep R H I
  /-- The map from the unit to `V` on the diagonal. -/
  α : 𝟙_ D ⟶ (diagonalRestriction K I).obj V
  /-- The map from `V` to the unit on the diagonal. -/
  β : (diagonalRestriction K I).obj V ⟶ 𝟙_ D
  /-- The tuple that acts on the legs. -/
  γ : I → Γ

namespace ExcursionDatum

attribute [instance] finite

/-- The unit datum at the tuple `γ`: the trivial representation, with the structure maps of the
restriction to the diagonal. -/
-- Exposed: the projection lemmas of `simps` are used as definitional equalities by other files.
@[expose, simps]
noncomputable def unit (K : PowerRep R H Unit ⥤ D) [K.Monoidal] {I : Type} [Finite I]
    (γ : I → Γ) : ExcursionDatum K Γ where
  I := I
  V := 𝟙_ _
  α := ε (diagonalRestriction K I)
  β := η (diagonalRestriction K I)
  γ := γ

end ExcursionDatum

namespace PowerRepAction

variable [Monoid Γ] [Preadditive D] [Linear R D]

/-- An extension of the functor of one leg of `T`, without the action of `Γ`, along a monoidal
functor `K` on the representations of `G`. It is an `R`-linear monoidal functor on the target of
`K`, with a monoidal isomorphism from its composite with `K` to the functor of one leg. -/
structure DiagonalExtension (T : PowerRepAction R H Γ E) (K : PowerRep R H Unit ⥤ D)
    [K.Monoidal] where
  /-- The functor on the target of `K`. -/
  functor : D ⥤ E
  /-- The functor is monoidal. -/
  [monoidal : functor.Monoidal]
  /-- The functor is additive. -/
  [additive : functor.Additive]
  /-- The functor is `R`-linear. -/
  [linear : functor.Linear R]
  /-- The composite with `K` is the functor of one leg. -/
  iso : K ⋙ functor ≅ T.functor Unit ⋙ Action.forget E (Unit → Γ)
  /-- The comparison with the functor of one leg is monoidal. -/
  [isMonoidal_iso : NatTrans.IsMonoidal iso.hom]

namespace DiagonalExtension

attribute [instance] monoidal additive linear isMonoidal_iso

/-- The functor of one leg extends itself along the identity functor. -/
-- Exposed: the statement of `self_iso_hom_app` needs the functor to unfold.
@[expose, simps functor]
noncomputable def self (T : PowerRepAction R H Γ E) :
    T.DiagonalExtension (𝟭 (PowerRep R H Unit)) where
  functor := T.functor Unit ⋙ Action.forget E (Unit → Γ)
  iso := Functor.leftUnitor _

/-- The comparison of the extension `self` with the functor of one leg is the identity. -/
theorem self_iso_hom_app (T : PowerRepAction R H Γ E) (V : PowerRep R H Unit) :
    (self T).iso.hom.app V = 𝟙 ((T.functor Unit).obj V).V :=
  (rfl)

variable {T : PowerRepAction R H Γ E} {K : PowerRep R H Unit ⥤ D} [K.Monoidal]
  (S : T.DiagonalExtension K) {I : Type} [Finite I]

variable (I) in
/-- The extension at the restriction to the diagonal is the functor for `I`, without the action. -/
noncomputable def diagonalNatIso :
    diagonalRestriction K I ⋙ S.functor ≅ T.functor I ⋙ Action.forget E (I → Γ) :=
  -- `Functor.comp` is associative by definition, and `Action.res` does not change the objects and
  -- morphisms in `E`. So the two isomorphisms can be composed, and the composite has this type.
  Functor.isoWhiskerLeft (repPullbackProjective R H (fun _ : I ↦ ())) S.iso ≪≫
    Functor.isoWhiskerRight (T.pullbackIso (fun _ : I ↦ ())) (Action.forget E (Unit → Γ))

/-- The value of the extension at the restriction of `V` to the diagonal is `T_I V`, without the
action. This is the component of `diagonalNatIso` at `V`. -/
noncomputable def diagonalIso (V : PowerRep R H I) :
    S.functor.obj ((diagonalRestriction K I).obj V) ≅ ((T.functor I).obj V).V :=
  (S.diagonalNatIso I).app V

/-- The comparison `diagonalIso` is the comparison of the extension with the functor of one leg,
followed by the comparison for the map from `I` to the point. -/
theorem diagonalIso_hom (V : PowerRep R H I) :
    (S.diagonalIso V).hom =
      S.iso.hom.app ((repPullbackProjective R H (fun _ : I ↦ ())).obj V) ≫
        ((T.pullbackIso (fun _ : I ↦ ())).hom.app V).hom :=
  (rfl)

/-- The comparison `diagonalIso` is natural in the representation. -/
theorem diagonalIso_hom_naturality {V V' : PowerRep R H I} (g : V ⟶ V') :
    S.functor.map ((diagonalRestriction K I).map g) ≫ (S.diagonalIso V').hom =
      (S.diagonalIso V).hom ≫ ((T.functor I).map g).hom :=
  (S.diagonalNatIso I).hom.naturality g

/-- The inverse of the comparison `diagonalIso` is natural in the representation. -/
theorem diagonalIso_inv_naturality {V V' : PowerRep R H I} (g : V ⟶ V') :
    ((T.functor I).map g).hom ≫ (S.diagonalIso V').inv =
      (S.diagonalIso V).inv ≫ S.functor.map ((diagonalRestriction K I).map g) :=
  (S.diagonalNatIso I).inv.naturality g

/-- The creation map `1 ⟶ T_I V` of a map `α : 1 ⟶ V` on the diagonal, linear in `α`. -/
noncomputable def creation (V : PowerRep R H I) :
    (𝟙_ D ⟶ (diagonalRestriction K I).obj V) →ₗ[R] (𝟙_ E ⟶ ((T.functor I).obj V).V) :=
  Linear.leftComp R _ (ε S.functor) ∘ₗ Linear.rightComp R _ (S.diagonalIso V).hom ∘ₗ
    S.functor.mapLinearMap R

/-- The creation map is the unit map of the extension, followed by its value at `α` and the
comparison `diagonalIso`. -/
theorem creation_apply (V : PowerRep R H I) (α : 𝟙_ D ⟶ (diagonalRestriction K I).obj V) :
    S.creation V α = ε S.functor ≫ S.functor.map α ≫ (S.diagonalIso V).hom :=
  (rfl)

/-- The annihilation map `T_I V ⟶ 1` of a map `β : V ⟶ 1` on the diagonal, linear in `β`. -/
noncomputable def annihilation (V : PowerRep R H I) :
    ((diagonalRestriction K I).obj V ⟶ 𝟙_ D) →ₗ[R] (((T.functor I).obj V).V ⟶ 𝟙_ E) :=
  Linear.leftComp R _ (S.diagonalIso V).inv ∘ₗ Linear.rightComp R _ (η S.functor) ∘ₗ
    S.functor.mapLinearMap R

/-- The annihilation map is the inverse of the comparison `diagonalIso`, followed by the value of
the extension at `β` and its counit map. -/
theorem annihilation_apply (V : PowerRep R H I) (β : (diagonalRestriction K I).obj V ⟶ 𝟙_ D) :
    S.annihilation V β = (S.diagonalIso V).inv ≫ S.functor.map β ≫ η S.functor :=
  (rfl)

/-- The creation map is natural in the representation. -/
theorem creation_comp_map {V V' : PowerRep R H I} (g : V ⟶ V')
    (α : 𝟙_ D ⟶ (diagonalRestriction K I).obj V) :
    S.creation V α ≫ ((T.functor I).map g).hom =
      S.creation V' (α ≫ (diagonalRestriction K I).map g) := by
  simp only [creation_apply, Functor.map_comp, Category.assoc, diagonalIso_hom_naturality]

/-- The annihilation map is natural in the representation. -/
theorem map_comp_annihilation {V V' : PowerRep R H I} (g : V ⟶ V')
    (β : (diagonalRestriction K I).obj V' ⟶ 𝟙_ D) :
    ((T.functor I).map g).hom ≫ S.annihilation V' β =
      S.annihilation V ((diagonalRestriction K I).map g ≫ β) := by
  simp only [annihilation_apply, Functor.map_comp, ← Category.assoc, diagonalIso_inv_naturality]

/-- The creation map of `α`, followed by the annihilation map of `β`, is the value of the extension
at `α ≫ β`, between the unit maps of the extension. -/
theorem creation_comp_annihilation (V : PowerRep R H I)
    (α : 𝟙_ D ⟶ (diagonalRestriction K I).obj V) (β : (diagonalRestriction K I).obj V ⟶ 𝟙_ D) :
    S.creation V α ≫ S.annihilation V β =
      ε S.functor ≫ S.functor.map (α ≫ β) ≫ η S.functor := by
  simp only [creation_apply, annihilation_apply, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- The excursion operator of the representation `V` of `G^I` at the tuple `γ`: the creation map of
`α`, the action of `γ` on `T_I V`, and the annihilation map of `β`. It is linear in `α` and in
`β`. -/
noncomputable def excursion (V : PowerRep R H I) (γ : I → Γ) :
    (𝟙_ D ⟶ (diagonalRestriction K I).obj V) →ₗ[R]
      ((diagonalRestriction K I).obj V ⟶ 𝟙_ D) →ₗ[R] End (𝟙_ E) :=
  ((Linear.comp (S := R) (𝟙_ E) ((T.functor I).obj V).V (𝟙_ E)).compl₁₂
    (Linear.rightComp R _ (((T.functor I).obj V).ρ γ).asHom ∘ₗ S.creation V)
    (S.annihilation V)).compr₂ (End.linearEquiv (R := R) (X := 𝟙_ E)).symm.toLinearMap

/-- The excursion operator is the composite of the creation map, the action of the tuple and the
annihilation map. -/
theorem asHom_excursion (V : PowerRep R H I) (γ : I → Γ)
    (α : 𝟙_ D ⟶ (diagonalRestriction K I).obj V) (β : (diagonalRestriction K I).obj V ⟶ 𝟙_ D) :
    (S.excursion V γ α β).asHom =
      S.creation V α ≫ (((T.functor I).obj V).ρ γ).asHom ≫ S.annihilation V β :=
  Category.assoc _ _ _

/-- A morphism `g : V ⟶ V'` of representations moves from `α` to `β`: the operator of `V'` at the
image of `α` and at `β` is the operator of `V` at `α` and at the pullback of `β`. -/
theorem excursion_comp_map {V V' : PowerRep R H I} (g : V ⟶ V') (γ : I → Γ)
    (α : 𝟙_ D ⟶ (diagonalRestriction K I).obj V) (β : (diagonalRestriction K I).obj V' ⟶ 𝟙_ D) :
    S.excursion V' γ (α ≫ (diagonalRestriction K I).map g) β =
      S.excursion V γ α ((diagonalRestriction K I).map g ≫ β) := by
  have h : (((T.functor I).obj V).ρ γ).asHom ≫ ((T.functor I).map g).hom =
      ((T.functor I).map g).hom ≫ (((T.functor I).obj V').ρ γ).asHom :=
    ((T.functor I).map g).comm γ
  apply End.ext
  simp only [asHom_excursion, ← creation_comp_map, ← map_comp_annihilation, Category.assoc,
    reassoc_of% h]

/-- If the tuple acts trivially on `T_I V`, the excursion operator is the value of the extension at
`α ≫ β`, between the unit maps of the extension. -/
theorem asHom_excursion_of_ρ_eq_id (V : PowerRep R H I) {γ : I → Γ}
    (hγ : (((T.functor I).obj V).ρ γ).asHom = 𝟙 _)
    (α : 𝟙_ D ⟶ (diagonalRestriction K I).obj V) (β : (diagonalRestriction K I).obj V ⟶ 𝟙_ D) :
    (S.excursion V γ α β).asHom = ε S.functor ≫ S.functor.map (α ≫ β) ≫ η S.functor := by
  rw [asHom_excursion, hγ, Category.id_comp, creation_comp_annihilation]

/-- If the composite of `α` and `β` is the scalar `c`, the excursion operator at the tuple `1` is
the scalar `c`. -/
theorem excursion_one_of_comp_eq_smul (V : PowerRep R H I)
    {α : 𝟙_ D ⟶ (diagonalRestriction K I).obj V} {β : (diagonalRestriction K I).obj V ⟶ 𝟙_ D}
    {c : R} (h : α ≫ β = c • 𝟙 (𝟙_ D)) : S.excursion V 1 α β = c • 1 := by
  apply End.ext
  rw [S.asHom_excursion_of_ρ_eq_id V (γ := 1) (by rw [map_one, End.one_asHom]), End.smul_asHom,
    End.one_asHom]
  simp only [h, CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]

/-- The excursion operator of the trivial representation, with the structure maps of the restriction
to the diagonal, is the identity at each tuple. -/
theorem excursion_tensorUnit (γ : I → Γ) :
    S.excursion (𝟙_ _) γ (ε (diagonalRestriction K I)) (η (diagonalRestriction K I)) = 1 := by
  have h : ε (diagonalRestriction K I) ≫ η (diagonalRestriction K I) = 𝟙 _ :=
    Functor.Monoidal.ε_η _
  apply End.ext
  rw [S.asHom_excursion_of_ρ_eq_id _ (T.ρ_tensorUnit γ), h, CategoryTheory.Functor.map_id,
    Category.id_comp, Functor.Monoidal.ε_η, End.one_asHom]

/-- The excursion operator of an excursion datum. -/
noncomputable def operator (A : ExcursionDatum K Γ) : End (𝟙_ E) :=
  S.excursion A.V A.γ A.α A.β

/-- The operator of a datum is the value of the bilinear map `excursion` at its two maps. -/
theorem operator_def (A : ExcursionDatum K Γ) : S.operator A = S.excursion A.V A.γ A.α A.β :=
  (rfl)

/-- The operator of the unit datum is the identity, at each tuple. -/
@[simp]
theorem operator_unit (γ : I → Γ) : S.operator (ExcursionDatum.unit K γ) = 1 :=
  S.excursion_tensorUnit γ

end DiagonalExtension

end PowerRepAction

end TauCeti
