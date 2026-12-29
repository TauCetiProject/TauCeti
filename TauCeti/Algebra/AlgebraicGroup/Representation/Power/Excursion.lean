/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Linear
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.RegularRepresentation
public import TauCeti.CategoryTheory.Action.Coefficient

/-!
# Excursion data and excursion operators

Let `G` be an affine group over `R` that is the semidirect product `N ⋊ Q` of a normal subgroup and
a finite constant group, for example `H^∨ ⋊ Q` for a dual group `H^∨` with an action of `Q`. Let `T`
be a coherent action of the representations of the powers of `G` on an `R`-linear monoidal category
`E`, with a homomorphism `Γ → Q(R)`, and let `T` be linear over the representations of the powers
of `Q` (`TauCeti.PowerRepAction.RepLinear`). An excursion datum consists of a finite type `I`, a
finite projective representation `V` of `G^I`, two `N`-equivariant maps `α : 1 ⟶ V` and `β : V ⟶ 1`
on the diagonal, and a tuple `γ : I → Γ`. This file defines its excursion operator, the endomorphism

`1 ⟶ T_I V ⟶ T_I V ⟶ 1`

of the unit of `E`, in which the outer maps come from `α` and `β`, and the middle map is the action
of `γ`: a matrix coefficient (`Action.coefficient`) of `T_I V`. For `E = End(C)` it is an
endomorphism of the identity functor of `C`.

The functor `T_1` of one leg is defined on `G`-equivariant maps, but `α` and `β` are only
`N`-equivariant. The linearity over the representations of `Q` gives the extension: an
`N`-equivariant map `V ⟶ U` is the same as a `G`-equivariant map `V ⊗ R[Q] ⟶ U`, and the linearity
gives the element `1` of the regular representation `R[Q]` as a morphism `𝟙 ⟶ T_1(R[Q])`. This
extension is unique (`TauCeti.PowerRepAction.RepLinear.isExtension_iff`), so the excursion operator
depends only on `T`, its linearity and the excursion datum, and not on the section of `G ⟶ Q`
(`TauCeti.PowerRepAction.RepLinear.excursionOperator_eq_excursionOperator`).

The hypothesis `hp` of the statements says that `p` is the coordinate map of the projection
`n * y ↦ y` from `G` to `Q`: the function `p x` has the value `x y` at `n * y`. Exactly one map has
this property (`TauCeti.ConstantGroup.IsSplitExtension.eq_projection`). It is an argument, because
the linearity of `T` is a structure over `p`.

## Main definitions

* `TauCeti.ExcursionDatum`: excursion data.
* `TauCeti.PowerRepAction.RepLinear.extension`: the extension of the functor of one leg to the
  `N`-equivariant maps.
* `TauCeti.PowerRepAction.RepLinear.creation` and `TauCeti.PowerRepAction.RepLinear.annihilation`:
  the maps `1 ⟶ T_I V` and `T_I V ⟶ 1` of `α` and `β`.
* `TauCeti.PowerRepAction.RepLinear.excursion` and
  `TauCeti.PowerRepAction.RepLinear.excursionOperator`: the excursion operator, as a bilinear map in
  `α` and `β`, and as a function of the excursion datum.
* `TauCeti.PowerRepAction.RepLinear.IsExtension`: the properties which determine the extension.

## Main results

* `TauCeti.PowerRepAction.RepLinear.isExtension_iff`: existence and uniqueness of the extension.
* `TauCeti.PowerRepAction.RepLinear.creation_map` and
  `TauCeti.PowerRepAction.RepLinear.annihilation_map`: the creation and annihilation maps of a
  `G`-equivariant map are values of the functor of one leg. So they are fixed by the constant
  tuples, and `TauCeti.PowerRepAction.RepLinear.excursion_mul_const` and
  `TauCeti.PowerRepAction.RepLinear.excursion_const_mul` follow.
* `TauCeti.PowerRepAction.RepLinear.excursionOperator_tensorUnit`: the operator of the unit datum is
  the identity.
* `TauCeti.PowerRepAction.RepLinear.excursion_repInflateProjective`: for a representation of `Q^I`,
  the operator is the scalar `β (γ • α 1)`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.4.2](https://arxiv.org/abs/2102.13459), which does not construct the extension
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat WithConv TauCeti
open TauCeti.FGComoduleCat TauCeti.ConstantGroup Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct MonoidAlgebra

universe u v w x

namespace TauCeti

/-! ### Excursion data -/

variable {R : Type u} [CommRing R] {H N : CommHopfAlgCat.{u} R}

/-- An excursion datum: a finite type `I`, a representation `V` of `G^I` on a finite projective
module, maps `α` from the unit to `V` and `β` from `V` to the unit that are equivariant for the
subgroup `N` of the diagonal, and a tuple `γ` of elements of `Γ`. -/
structure ExcursionDatum (n : H ⟶ N) (Γ : Type v) where
  /-- The finite type of the legs. -/
  I : Type
  /-- The type of the legs is finite. -/
  [finite : Finite I]
  /-- The representation of `G^I`. -/
  V : PowerRep R H I
  /-- The map from the unit to `V` on the subgroup `N` of the diagonal. -/
  α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V
  /-- The map from `V` to the unit on the subgroup `N` of the diagonal. -/
  β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _
  /-- The tuple that acts on the legs. -/
  γ : I → Γ

namespace ExcursionDatum

attribute [instance] finite

/-- The unit datum at the tuple `γ`: the trivial representation, with the structure maps of the
restriction. -/
-- Exposed: the statements of the `simps` lemmas for `α` and `β` have a type only if `V` unfolds.
@[expose, simps]
noncomputable def tensorUnit (n : H ⟶ N) {Γ : Type v} {I : Type} [Finite I] (γ : I → Γ) :
    ExcursionDatum n Γ where
  I := I
  V := 𝟙_ _
  α := ε (repDiagonalRestrictProjective n I)
  β := η (repDiagonalRestrictProjective n I)
  γ := γ

end ExcursionDatum

/-! ### The extension of the functor of one leg, and the excursion operators -/

namespace PowerRepAction

variable {Γ : Type v} [Monoid Γ] {E : Type w} [Category.{x} E] [MonoidalCategory E] [Preadditive E]
  [Linear R E]

namespace RepLinear

variable {T : PowerRepAction R H Γ E} {Q : Type u} [Group Q] [Finite Q]
  {n : H ⟶ N} {p : .of R (coordinateRing R Q) ⟶ H} {s : Q →* WithConv (H →ₐ[R] R)}
  {q : Γ →* WithConv (coordinateRing R Q →ₐ[R] R)} (L : T.RepLinear p q)
  {ρ : Representation R Q N} (h : IsSplitExtension n.hom s ρ)
  (hp : ∀ y x, n.hom.restrictMulRight (s y) (p.hom x) = algebraMap R N (eval R Q y x))
  {V U Y : PowerRep R H Unit}

/-- The value of the linearity map at the element `1` of the regular representation is compatible
with the counit, the comultiplication and the symmetry. -/
theorem isCentralPoint_unitMap :
    (T.underlying Unit).IsCentralPoint (inflatedRegularRepCounit p) (inflatedRegularRepComul p)
      (L.unitMap Unit (regularRep R Q) (regularRepSingle R Q 1)) where
  comp_counit := by
    have h1 := L.unitMap_naturality (regularRepCounit R Q) (regularRepSingle R Q 1)
    rw [regularRepCounit_apply_one, L.unitMap_one] at h1
    rw [inflatedRegularRepCounit_def, Functor.map_comp, ← Category.assoc]
    refine (congrArg (· ≫ _) h1.symm).trans ?_
    rw [Functor.LaxMonoidal.comp_ε, Category.assoc, ← Functor.map_comp, Functor.Monoidal.ε_η,
      CategoryTheory.Functor.map_id, Category.comp_id]
  comp_comul := by
    let x := L.unitMap Unit (regularRep R Q) (regularRepSingle R Q 1)
    calc
      _ = (x ≫ (T.underlying Unit).map
          ((repInflateProjective R p Unit).map (regularRepComul R Q))) ≫
          (T.underlying Unit).map (δ (repInflateProjective R p Unit) _ _) := by
        simp only [inflatedRegularRepComul_def, Functor.map_comp, Category.assoc, x]
      _ = ((λ_ _).inv ≫ (x ⊗ₘ x) ≫ μ (repInflateProjective R p Unit ⋙ T.underlying Unit) _ _) ≫
          (T.underlying Unit).map (δ (repInflateProjective R p Unit) _ _) := by
        rw [← L.unitMap_naturality, regularRepComul_apply_one, L.unitMap_tmul]
      _ = _ := by
        simp only [Functor.LaxMonoidal.comp_μ, Category.assoc, ← Functor.map_comp,
          Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id, Category.comp_id, x]
  comp_braiding Z :=
    (L.unitMap_braiding (regularRep R Q) (regularRepSingle R Q 1) Z).trans
      (Functor.tensorPoint_def _ _ _).symm

variable (V U) in
/-- The extension of the functor of one leg to the `N`-equivariant maps. -/
noncomputable def extension :
    ((repRestrictProjective n).obj V ⟶ (repRestrictProjective n).obj U) →ₗ[R]
      ((T.underlying Unit).obj V ⟶ (T.underlying Unit).obj U) :=
  (h.isRepresentingPoint_regularRepPoint hp).extendLinearMap V U (T.underlying Unit)
    (L.unitMap Unit (regularRep R Q) (regularRepSingle R Q 1)) R

/-- The extension is the extension of a monoidal functor along the restriction to `N`, for the point
that the linearity gives at the element `1` of the regular representation. -/
theorem extension_apply (a : (repRestrictProjective n).obj V ⟶ (repRestrictProjective n).obj U) :
    L.extension h hp V U a = (h.isRepresentingPoint_regularRepPoint hp).extend (T.underlying Unit)
      (L.unitMap Unit (regularRep R Q) (regularRepSingle R Q 1)) a :=
  (h.isRepresentingPoint_regularRepPoint hp).extendLinearMap_apply R a

/-- The extension agrees with the functor of one leg on the `G`-equivariant maps. -/
theorem extension_map (j : V ⟶ U) :
    L.extension h hp V U ((repRestrictProjective n).map j) = (T.underlying Unit).map j :=
  (L.extension_apply h hp _).trans
    ((h.isRepresentingPoint_regularRepPoint hp).extend_map
      (isCentralPoint_regularRepPoint _).toIsGroupLikePoint
        L.isCentralPoint_unitMap.toIsGroupLikePoint j)

/-- The extension respects the identity morphisms. -/
-- Not a `simp` lemma: `simp` first unfolds the object `(T.underlying Unit).obj V` in its type.
theorem extension_id (V : PowerRep R H Unit) : L.extension h hp V V (𝟙 _) = 𝟙 _ :=
  (L.extension_apply h hp _).trans
    ((h.isRepresentingPoint_regularRepPoint hp).extend_id
      (isCentralPoint_regularRepPoint _).toIsGroupLikePoint
        L.isCentralPoint_unitMap.toIsGroupLikePoint V)

/-- The extension respects composition. -/
@[reassoc]
theorem extension_comp (a : (repRestrictProjective n).obj V ⟶ (repRestrictProjective n).obj U)
    (a' : (repRestrictProjective n).obj U ⟶ (repRestrictProjective n).obj Y) :
    L.extension h hp V Y (a ≫ a') = L.extension h hp V U a ≫ L.extension h hp U Y a' := by
  simp only [extension_apply]
  exact (h.isRepresentingPoint_regularRepPoint hp).extend_comp
    (isCentralPoint_regularRepPoint _).toIsGroupLikePoint
      L.isCentralPoint_unitMap.toIsGroupLikePoint a a'

/-- The extension respects the tensor product with a representation on the left. -/
theorem extension_whiskerLeft (Z : PowerRep R H Unit)
    (a : (repRestrictProjective n).obj V ⟶ (repRestrictProjective n).obj U) :
    μ (T.underlying Unit) Z V ≫ L.extension h hp (Z ⊗ V) (Z ⊗ U)
        (δ (repRestrictProjective n) Z V ≫ _ ◁ a ≫ μ (repRestrictProjective n) Z U) =
      _ ◁ L.extension h hp V U a ≫ μ (T.underlying Unit) Z U := by
  simp only [extension_apply]
  exact (h.isRepresentingPoint_regularRepPoint hp).extend_whiskerLeft Z a

/-- The extension respects the tensor product with a representation on the right. -/
theorem extension_whiskerRight
    (a : (repRestrictProjective n).obj V ⟶ (repRestrictProjective n).obj U)
    (Z : PowerRep R H Unit) :
    μ (T.underlying Unit) V Z ≫ L.extension h hp (V ⊗ Z) (U ⊗ Z)
        (δ (repRestrictProjective n) V Z ≫ a ▷ _ ≫ μ (repRestrictProjective n) U Z) =
      L.extension h hp V U a ▷ _ ≫ μ (T.underlying Unit) U Z := by
  simp only [extension_apply]
  exact (h.isRepresentingPoint_regularRepPoint hp).extend_whiskerRight
    (isCentralPoint_regularRepPoint _) L.isCentralPoint_unitMap a Z

variable {I : Type} [Finite I]

variable (T) in
/-- The isomorphism `diagonalIso` between values of the functors `underlying`. By `Functor.comp_obj`
and `Action.forget_obj` its two objects are definitionally those of `diagonalIso`. In this form they
also agree syntactically with the objects of `extension`, so that `rw` can use
`Category.assoc`. -/
private noncomputable def underlyingIso (V : PowerRep R H I) :
    (T.underlying Unit).obj ((PowerRep.diagonal R H I).obj V) ≅ (T.underlying I).obj V :=
  T.diagonalIso V

/-- `underlyingIso` is the underlying morphism of the comparison for the map to one point. -/
private theorem underlyingIso_hom (V : PowerRep R H I) :
    (underlyingIso T V).hom = ((T.pullbackIso fun _ : I ↦ ()).hom.app V).hom :=
  T.diagonalIso_hom V

/-- `underlyingIso` is natural in the representation. -/
private theorem underlyingIso_hom_naturality {V V' : PowerRep R H I} (g : V ⟶ V') :
    (T.underlying Unit).map ((PowerRep.diagonal R H I).map g) ≫ (underlyingIso T V').hom =
      (underlyingIso T V).hom ≫ (T.underlying I).map g :=
  T.diagonalIso_hom_naturality g

/-- The inverse of `underlyingIso` is natural in the representation. -/
private theorem underlyingIso_inv_naturality {V V' : PowerRep R H I} (g : V ⟶ V') :
    (T.underlying I).map g ≫ (underlyingIso T V').inv =
      (underlyingIso T V).inv ≫ (T.underlying Unit).map ((PowerRep.diagonal R H I).map g) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← underlyingIso_hom_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The creation map `1 ⟶ T_I V` of an `N`-equivariant map `α : 1 ⟶ V`, linear in `α`. -/
noncomputable def creation (V : PowerRep R H I) :
    (𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V) →ₗ[R] (𝟙_ E ⟶ (T.underlying I).obj V) :=
  Linear.rightComp R _ (T.diagonalIso V).hom ∘ₗ
    Linear.leftComp R _ (ε (T.underlying Unit)) ∘ₗ
      L.extension h hp (𝟙_ _) ((PowerRep.diagonal R H I).obj V) ∘ₗ
        Linear.leftComp R _ (η (repRestrictProjective n))

/-- The creation map is the value of the extension at `α`, between the unit map and the comparison
with the functor for `I`. -/
theorem creation_apply (V : PowerRep R H I)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V) :
    L.creation h hp V α = (ε (T.underlying Unit) ≫
      L.extension h hp (𝟙_ _) ((PowerRep.diagonal R H I).obj V)
        (η (repRestrictProjective n) ≫ α)) ≫ (T.diagonalIso V).hom :=
  (rfl)

/-- The form of `creation_apply` in which the objects are values of `underlying`. -/
private theorem creation_eq (V : PowerRep R H I)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V) :
    L.creation h hp V α = ε (T.underlying Unit) ≫
      L.extension h hp (𝟙_ _) ((PowerRep.diagonal R H I).obj V) (η (repRestrictProjective n) ≫ α) ≫
        (underlyingIso T V).hom :=
  (L.creation_apply h hp V α).trans (Category.assoc _ _ (underlyingIso T V).hom)

/-- The annihilation map `T_I V ⟶ 1` of an `N`-equivariant map `β : V ⟶ 1`, linear in `β`. -/
noncomputable def annihilation (V : PowerRep R H I) :
    ((repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) →ₗ[R] ((T.underlying I).obj V ⟶ 𝟙_ E) :=
  Linear.leftComp R _ (T.diagonalIso V).inv ∘ₗ
    Linear.rightComp R _ (η (T.underlying Unit)) ∘ₗ
      L.extension h hp ((PowerRep.diagonal R H I).obj V) (𝟙_ _) ∘ₗ
        Linear.rightComp R _ (ε (repRestrictProjective n))

/-- The annihilation map is the value of the extension at `β`, between the comparison with the
functor for `I` and the counit map. -/
theorem annihilation_apply (V : PowerRep R H I)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) :
    L.annihilation h hp V β = (T.diagonalIso V).inv ≫
      L.extension h hp ((PowerRep.diagonal R H I).obj V) (𝟙_ _)
        (β ≫ ε (repRestrictProjective n)) ≫ η (T.underlying Unit) :=
  (rfl)

/-- The form of `annihilation_apply` in which the objects are values of `underlying`. -/
private theorem annihilation_eq (V : PowerRep R H I)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) :
    L.annihilation h hp V β = (underlyingIso T V).inv ≫
      L.extension h hp ((PowerRep.diagonal R H I).obj V) (𝟙_ _)
        (β ≫ ε (repRestrictProjective n)) ≫ η (T.underlying Unit) :=
  L.annihilation_apply h hp V β

/-- The creation map is natural in the representation. -/
theorem creation_comp_map {V V' : PowerRep R H I} (g : V ⟶ V')
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V) :
    L.creation h hp V α ≫ (T.underlying I).map g =
      L.creation h hp V' (α ≫ (repDiagonalRestrictProjective n I).map g) := by
  have h1 : η (repRestrictProjective n) ≫ α ≫ (repDiagonalRestrictProjective n I).map g =
      (η (repRestrictProjective n) ≫ α) ≫
        (repRestrictProjective n).map ((PowerRep.diagonal R H I).map g) :=
    -- `repDiagonalRestrictProjective` is a composite, so its value at `g` is the last map here.
    (Category.assoc _ _ _).symm
  rw [creation_eq, creation_eq, h1, extension_comp, extension_map]
  simp only [Category.assoc, underlyingIso_hom_naturality]

/-- The annihilation map is natural in the representation. -/
theorem map_comp_annihilation {V V' : PowerRep R H I} (g : V ⟶ V')
    (β : (repDiagonalRestrictProjective n I).obj V' ⟶ 𝟙_ _) :
    (T.underlying I).map g ≫ L.annihilation h hp V' β =
      L.annihilation h hp V ((repDiagonalRestrictProjective n I).map g ≫ β) := by
  have h1 : ((repDiagonalRestrictProjective n I).map g ≫ β) ≫ ε (repRestrictProjective n) =
      (repRestrictProjective n).map ((PowerRep.diagonal R H I).map g) ≫
        β ≫ ε (repRestrictProjective n) :=
    -- `repDiagonalRestrictProjective` is a composite, so its value at `g` is the last map here.
    Category.assoc _ _ _
  rw [annihilation_eq, annihilation_eq, h1, extension_comp, extension_map, ← Category.assoc,
    underlyingIso_inv_naturality]
  simp only [Category.assoc]

/-- The creation map of a `G`-equivariant map `j` is the value of the functor of one leg at `j`,
between the unit map and the comparison with the functor for `I`. -/
theorem creation_map (V : PowerRep R H I) (j : 𝟙_ _ ⟶ (PowerRep.diagonal R H I).obj V) :
    L.creation h hp V (ε (repRestrictProjective n) ≫ (repRestrictProjective n).map j) =
      (ε (T.functor Unit) ≫ (T.functor Unit).map j).hom ≫ (T.diagonalIso V).hom := by
  rw [creation_apply, Functor.Monoidal.η_ε_assoc, extension_map, Action.comp_forget_ε,
    Action.comp_hom]
  -- `Functor.comp_map` and `Action.forget_map` give the value of `T.underlying Unit` at `j`.
  rfl

/-- The annihilation map of a `G`-equivariant map `j` is the value of the functor of one leg at `j`,
between the comparison with the functor for `I` and the counit map. -/
theorem annihilation_map (V : PowerRep R H I) (j : (PowerRep.diagonal R H I).obj V ⟶ 𝟙_ _) :
    L.annihilation h hp V ((repRestrictProjective n).map j ≫ η (repRestrictProjective n)) =
      (T.diagonalIso V).inv ≫ ((T.functor Unit).map j ≫ η (T.functor Unit)).hom := by
  rw [annihilation_apply, Category.assoc, Functor.Monoidal.η_ε, Category.comp_id, extension_map,
    Action.comp_hom, Action.comp_forget_η]
  -- `Functor.comp_map` and `Action.forget_map` give the value of `T.underlying Unit` at `j`.
  rfl

/-- The creation map of a `G`-equivariant map is fixed by the constant tuples: the elements of `Γ`
that act on all legs at once. For a map that is only `N`-equivariant this fails in general. -/
@[reassoc]
theorem creation_map_comp_ρ_const (V : PowerRep R H I)
    (j : 𝟙_ _ ⟶ (PowerRep.diagonal R H I).obj V) (γ : Γ) :
    L.creation h hp V (ε (repRestrictProjective n) ≫ (repRestrictProjective n).map j) ≫
        (((T.functor I).obj V).ρ fun _ ↦ γ).asHom =
      L.creation h hp V (ε (repRestrictProjective n) ≫ (repRestrictProjective n).map j) := by
  rw [creation_map, Category.assoc, ← T.ρ_const_comp_diagonalIso_hom,
    Action.tensorUnit_hom_comp_ρ_assoc]

/-- The annihilation map of a `G`-equivariant map is fixed by the constant tuples. -/
@[reassoc]
theorem ρ_const_comp_annihilation_map (V : PowerRep R H I)
    (j : (PowerRep.diagonal R H I).obj V ⟶ 𝟙_ _) (γ : Γ) :
    (((T.functor I).obj V).ρ fun _ ↦ γ).asHom ≫
        L.annihilation h hp V ((repRestrictProjective n).map j ≫ η (repRestrictProjective n)) =
      L.annihilation h hp V ((repRestrictProjective n).map j ≫ η (repRestrictProjective n)) := by
  rw [annihilation_map, T.ρ_const_comp_diagonalIso_inv_assoc, Action.ρ_comp_tensorUnit_hom]

/-- The creation map of `α`, followed by the annihilation map of `β`, is the value of the extension
at `α ≫ β`. -/
theorem creation_comp_annihilation (V : PowerRep R H I)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) :
    L.creation h hp V α ≫ L.annihilation h hp V β =
      ε (T.underlying Unit) ≫ L.extension h hp (𝟙_ _) (𝟙_ _)
        (η (repRestrictProjective n) ≫ (α ≫ β) ≫ ε (repRestrictProjective n)) ≫
          η (T.underlying Unit) := by
  have h1 : η (repRestrictProjective n) ≫ (α ≫ β) ≫ ε (repRestrictProjective n) =
      (η (repRestrictProjective n) ≫ α) ≫ β ≫ ε (repRestrictProjective n) := by
    simp only [Category.assoc]
  rw [creation_eq, annihilation_eq, h1, extension_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The excursion operator of the representation `V` of `G^I` at the tuple `γ`: the creation map of
`α`, the action of `γ` on `T_I V`, and the annihilation map of `β`. It is linear in `α` and in
`β`. -/
noncomputable def excursion (V : PowerRep R H I) (γ : I → Γ) :
    (𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V) →ₗ[R]
      ((repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) →ₗ[R] End (𝟙_ E) :=
  ((Linear.comp (S := R) (𝟙_ E) ((T.underlying I).obj V) (𝟙_ E)).compl₁₂
    (Linear.rightComp R _ (((T.functor I).obj V).ρ γ).asHom ∘ₗ L.creation h hp V)
    (L.annihilation h hp V)).compr₂ (End.linearEquiv (R := R) (X := 𝟙_ E)).symm.toLinearMap

/-- The operator as a composite whose outer maps have values of `underlying` as objects. -/
private theorem asHom_excursion_eq (V : PowerRep R H I) (γ : I → Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) :
    (L.excursion h hp V γ α β).asHom =
      (L.creation h hp V α ≫ (((T.functor I).obj V).ρ γ).asHom) ≫ L.annihilation h hp V β :=
  rfl -- the bilinear maps in `excursion` unfold

/-- The excursion operator is the matrix coefficient of `T_I V` at the creation map and the
annihilation map. -/
theorem asHom_excursion (V : PowerRep R H I) (γ : I → Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) :
    (L.excursion h hp V γ α β).asHom =
      ((T.functor I).obj V).coefficient (L.creation h hp V α) (L.annihilation h hp V β) γ := by
  rw [asHom_excursion_eq, Category.assoc]
  exact (Action.coefficient_def _ _ _ _).symm

/-- For a map of finite types `f : I → J`, the excursion operator of the pullback of `V` at
`γ : J → Γ` equals the operator of `V` at `γ ∘ f`. The two invariant maps are transported by
the comparison of the restrictions to the diagonal. -/
@[simp↓]
theorem excursion_repPullbackProjective {J : Type} [Finite J] (f : I → J) (V : PowerRep R H I)
    (γ : J → Γ) (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) :
    L.excursion h hp ((repPullbackProjective R H f).obj V) γ
        (α ≫ (repRestrictProjective n).map ((PowerRep.diagonalComp R H f).inv.app V))
        ((repRestrictProjective n).map ((PowerRep.diagonalComp R H f).hom.app V) ≫ β) =
      L.excursion h hp V (γ ∘ f) α β := by
  apply End.ext
  have hpull : (T.diagonalρ ((repPullbackProjective R H f).obj V) γ).asHom ≫
      (T.underlying Unit).map ((PowerRep.diagonalComp R H f).hom.app V) =
      (T.underlying Unit).map ((PowerRep.diagonalComp R H f).hom.app V) ≫
        (T.diagonalρ V (γ ∘ f)).asHom := by
    -- The one-leg functor of the diagonal action is `T.underlying Unit`.
    -- Its action is definitionally `diagonalρ` by `toDiagonalRepAction_ρ`.
    exact T.toDiagonalRepAction.ρ_pullback f γ V
  simp only [asHom_excursion_eq, creation_apply, annihilation_apply, Category.assoc]
  rw [← Category.assoc (η (repRestrictProjective n)) α, extension_comp, extension_map,
    extension_comp, extension_map]
  simp only [Category.assoc, ← reassoc_of% (T.diagonalρ_apply_asHom _ _)]
  -- The objects of `diagonalρ` use the projection `V` of an action. Those of `extension`
  -- use `underlying`. The two unfold to the same objects, but `rw` does not match them.
  erw [reassoc_of% hpull, Iso.inv_hom_id_app_map_assoc]

/-- A morphism `g : V ⟶ V'` of representations moves from `α` to `β`: the operator of `V'` at the
image of `α` and at `β` is the operator of `V` at `α` and at the pullback of `β`. -/
theorem excursion_comp_map {V V' : PowerRep R H I} (g : V ⟶ V') (γ : I → Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V' ⟶ 𝟙_ _) :
    L.excursion h hp V' γ (α ≫ (repDiagonalRestrictProjective n I).map g) β =
      L.excursion h hp V γ α ((repDiagonalRestrictProjective n I).map g ≫ β) := by
  apply End.ext
  rw [asHom_excursion, asHom_excursion, ← creation_comp_map, ← map_comp_annihilation]
  -- By `Functor.comp_map` and `Action.forget_map`, `(T.underlying I).map g` is the underlying
  -- morphism of `(T.functor I).map g`. The lemma is stated for this underlying morphism.
  exact Action.coefficient_comp_hom_left ((T.functor I).map g) _ _ γ

/-- If `α` is `G`-equivariant, then the excursion operator does not change when the tuple is
multiplied on the right by a constant tuple. -/
theorem excursion_mul_const (V : PowerRep R H I) (γ : I → Γ) (δ : Γ)
    (j : 𝟙_ _ ⟶ (PowerRep.diagonal R H I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) :
    L.excursion h hp V (γ * fun _ ↦ δ)
        (ε (repRestrictProjective n) ≫ (repRestrictProjective n).map j) β =
      L.excursion h hp V γ (ε (repRestrictProjective n) ≫ (repRestrictProjective n).map j) β := by
  apply End.ext
  rw [asHom_excursion, asHom_excursion]
  exact Action.coefficient_mul_right _ _ (L.creation_map_comp_ρ_const h hp V j δ) γ

/-- If `β` is `G`-equivariant, then the excursion operator does not change when the tuple is
multiplied on the left by a constant tuple. -/
theorem excursion_const_mul (V : PowerRep R H I) (γ : I → Γ) (δ : Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (j : (PowerRep.diagonal R H I).obj V ⟶ 𝟙_ _) :
    L.excursion h hp V ((fun _ ↦ δ) * γ) α
        ((repRestrictProjective n).map j ≫ η (repRestrictProjective n)) =
      L.excursion h hp V γ α
        ((repRestrictProjective n).map j ≫ η (repRestrictProjective n)) := by
  apply End.ext
  rw [asHom_excursion, asHom_excursion]
  exact Action.coefficient_mul_left _ _ (L.ρ_const_comp_annihilation_map h hp V j δ) γ

private theorem creation_comp_annihilation_of_comp_eq_smul (V : PowerRep R H I)
    {α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V}
    {β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _} {c : R} (hc : α ≫ β = c • 𝟙 _) :
    L.creation h hp V α ≫ L.annihilation h hp V β = c • 𝟙 (𝟙_ E) := by
  rw [creation_comp_annihilation, hc]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.η_ε, map_smul,
    extension_id, Functor.Monoidal.ε_η]

/-- If the composite of `α` and `β` is the scalar `c`, the excursion operator at the tuple `1` is
the scalar `c`. -/
theorem excursion_one_of_comp_eq_smul (V : PowerRep R H I)
    {α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V}
    {β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _}
    {c : R} (hc : α ≫ β = c • 𝟙 _) : L.excursion h hp V 1 α β = c • 1 := by
  apply End.ext
  rw [asHom_excursion, Action.coefficient_one, End.smul_asHom, End.one_asHom]
  exact L.creation_comp_annihilation_of_comp_eq_smul h hp V hc

/-- The excursion operator of an excursion datum. -/
noncomputable def excursionOperator (A : ExcursionDatum n Γ) : End (𝟙_ E) :=
  L.excursion h hp A.V A.γ A.α A.β

/-- The operator of a datum is the value of the bilinear map `excursion` at its two maps. -/
theorem excursionOperator_def (A : ExcursionDatum n Γ) :
    L.excursionOperator h hp A = L.excursion h hp A.V A.γ A.α A.β :=
  (rfl)

/-- The operator does not depend on the section `s` of the split extension: it depends only on the
coherent action, its linearity and the excursion datum. -/
theorem excursionOperator_eq_excursionOperator {s' : Q →* WithConv (H →ₐ[R] R)}
    {ρ' : Representation R Q N} (h' : IsSplitExtension n.hom s' ρ')
    (hp' : ∀ y x, n.hom.restrictMulRight (s' y) (p.hom x) = algebraMap R N (eval R Q y x))
    (A : ExcursionDatum n Γ) :
    L.excursionOperator h hp A = L.excursionOperator h' hp' A :=
  (rfl) -- `s` occurs only in proofs: `regularRepPoint` does not depend on it

/-- The operator of the unit datum is the identity, at each tuple. -/
@[simp]
theorem excursionOperator_tensorUnit (γ : I → Γ) :
    L.excursionOperator h hp (ExcursionDatum.tensorUnit n γ) = 1 := by
  -- The tuple acts trivially, so the operator has the value at the tuple `1`.
  have h1 : L.excursion h hp (𝟙_ _) γ (ε (repDiagonalRestrictProjective n I))
      (η (repDiagonalRestrictProjective n I)) = L.excursion h hp (𝟙_ _) 1
        (ε (repDiagonalRestrictProjective n I)) (η (repDiagonalRestrictProjective n I)) := by
    apply End.ext
    rw [asHom_excursion, asHom_excursion, Action.coefficient_def, Action.coefficient_def,
      T.ρ_tensorUnit γ, T.ρ_tensorUnit 1]
  refine h1.trans ((L.excursion_one_of_comp_eq_smul h hp (𝟙_ _) (c := 1) ?_).trans (one_smul R _))
  exact (Functor.Monoidal.ε_η (repDiagonalRestrictProjective n I)).trans (one_smul R _).symm

attribute [reassoc] creation_comp_map map_comp_annihilation creation_comp_annihilation

/-! ### Representations of the finite quotient -/

private theorem ε_comp_extension_eq_unitMap (M : PowerRep R (.of R (coordinateRing R Q)) Unit)
    (α : 𝟙_ _ ⟶ (repRestrictProjective n).obj ((repInflateProjective R p Unit).obj M)) :
    ε (T.underlying Unit) ≫ L.extension h hp (𝟙_ _) _ (η (repRestrictProjective n) ≫ α) =
      L.unitMap Unit M (α.hom.hom.toLinearMap (1 : R)) := by
  obtain ⟨f, hf⟩ : ∃ f : regularRep R Q ⟶ M, f.hom.hom.toLinearMap (regularRepSingle R Q 1) =
      α.hom.hom.toLinearMap (1 : R) := ⟨_, regularRepHomEquiv_symm_apply_one _⟩
  have hj := regularRepPoint_comp_map (apply_eq_eval_one hp) f α hf
  have h1 : L.extension h hp (𝟙_ _) (inflatedRegularRep p)
      (η (repRestrictProjective n) ≫ regularRepPoint (apply_eq_eval_one hp)) =
      η (T.underlying Unit) ≫ L.unitMap Unit (regularRep R Q) (regularRepSingle R Q 1) :=
    (L.extension_apply h hp _).trans (h.isRepresentingPoint_regularRepPoint hp).extend_point
  refine Eq.trans ?_ (congrArg (L.unitMap Unit M) hf)
  rw [← hj, ← Category.assoc (η (repRestrictProjective n)), extension_comp, extension_map, h1,
    Category.assoc, Functor.Monoidal.ε_η_assoc]
  exact (L.unitMap_naturality f (regularRepSingle R Q 1)).symm

/-- The creation map of an element of a representation of `Q^I` is the value of the linearity
map at this element. -/
theorem creation_eq_unitMap (M : PowerRep R (.of R (coordinateRing R Q)) I)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj ((repInflateProjective R p I).obj M)) :
    L.creation h hp _ α = L.unitMap I M (α.hom.hom.toLinearMap (1 : R)) := by
  -- The type of `e` names the values of the composite functors, so that `rw` finds them below.
  let e : (repInflateProjective R p Unit).obj ((repPullbackProjective R _ (fun _ : I ↦ ())).obj M) ≅
      (PowerRep.diagonal R H I).obj ((repInflateProjective R p I).obj M) :=
    (repInflateProjectivePullbackIso R p (fun _ : I ↦ ())).app M
  let α' := α ≫ (repRestrictProjective n).map e.inv
  have h0 : α = α' ≫ (repRestrictProjective n).map e.hom :=
    (Iso.comp_inv_eq ((repRestrictProjective n).mapIso e)).mp rfl
  have h1 : η (repRestrictProjective n) ≫ α =
      (η (repRestrictProjective n) ≫ α') ≫ (repRestrictProjective n).map e.hom := by
    rw [Category.assoc, ← h0]
  have h2 : α'.hom.hom.toLinearMap (1 : R) = α.hom.hom.toLinearMap (1 : R) :=
    LinearMap.congr_fun (repInflateProjectivePullbackIso_inv_app_toLinearMap R p
      (fun _ : I ↦ ()) M) (α.hom.hom.toLinearMap (1 : R))
  calc
    _ = ε (T.underlying Unit) ≫ L.extension h hp (𝟙_ _) _ (η (repRestrictProjective n) ≫ α') ≫
          (T.underlying Unit).map e.hom ≫ (underlyingIso T _).hom := by
      rw [creation_eq, h1, extension_comp, extension_map, Category.assoc]
    _ = L.unitMap Unit ((repPullbackProjective R _ (fun _ : I ↦ ())).obj M)
          (α.hom.hom.toLinearMap (1 : R)) ≫
          (T.underlying Unit).map e.hom ≫ (underlyingIso T _).hom := by
      rw [← h2, ← L.ε_comp_extension_eq_unitMap h hp _ α', Category.assoc]
    _ = _ := by
      rw [underlyingIso_hom]
      exact L.unitMap_pullback (fun _ : I ↦ ()) M _

/-- **The excursion operators of the representations of `Q^I` are scalars.** For a representation
of `Q^I`, the operator of `α` and `β` at the tuple `γ` is the scalar `β (γ • α 1)`. -/
theorem excursion_repInflateProjective (M : PowerRep R (.of R (coordinateRing R Q)) I) (γ : I → Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj ((repInflateProjective R p I).obj M))
    (β : (repDiagonalRestrictProjective n I).obj ((repInflateProjective R p I).obj M) ⟶ 𝟙_ _) :
    L.excursion h hp _ γ α β = (β.hom.hom.toLinearMap (Comodule.basePointsRepresentation
        (H := tensorPower R (.of R (coordinateRing R Q)) I) M.obj
          ((iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R R)
            fun _ : I ↦ .of R (coordinateRing R Q)).symm fun i ↦ q (γ i))
              (α.hom.hom.toLinearMap (1 : R))) : R) • 1 := by
  obtain ⟨α', hα'⟩ := exists_apply_one_eq (n := n) (p := p)
    (fun x ↦ (apply_eq_eval_one hp x).trans
      (congrArg (algebraMap R N) (DFunLike.congr_fun (eval_one_eq_counitAlgHom R Q) x))) M
    (Comodule.basePointsRepresentation (H := tensorPower R (.of R (coordinateRing R Q)) I) M.obj
      ((iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R R)
        fun _ : I ↦ .of R (coordinateRing R Q)).symm fun i ↦ q (γ i))
          (α.hom.hom.toLinearMap (1 : R)))
  have h1 : L.creation h hp _ α ≫
      (((T.functor I).obj ((repInflateProjective R p I).obj M)).ρ γ).asHom =
        L.creation h hp _ α' := by
    rw [creation_eq_unitMap, creation_eq_unitMap, hα']
    exact L.unitMap_comp_ρ M _ γ
  apply End.ext
  rw [asHom_excursion_eq, h1, ← hα', End.smul_asHom, End.one_asHom]
  exact L.creation_comp_annihilation_of_comp_eq_smul h hp _
    (isProjective_hom_ext (LinearMap.ext_ring (mul_one (M := R) _).symm))

variable (n) in
/-- A family of maps extends the functor of one leg to the `N`-equivariant maps if it respects
composition and the tensor product with a representation on the left, agrees with the functor on
the `G`-equivariant maps, and is linear over the representations of `Q`: its value at an element of
a representation of `Q` is the value of the linearity map. -/
structure IsExtension (S : ∀ V U : PowerRep R H Unit,
    ((repRestrictProjective n).obj V ⟶ (repRestrictProjective n).obj U) →
      ((T.underlying Unit).obj V ⟶ (T.underlying Unit).obj U)) : Prop where
  /-- The family respects composition. -/
  comp {V U Y : PowerRep R H Unit}
    (a : (repRestrictProjective n).obj V ⟶ (repRestrictProjective n).obj U)
    (a' : (repRestrictProjective n).obj U ⟶ (repRestrictProjective n).obj Y) :
    S V Y (a ≫ a') = S V U a ≫ S U Y a'
  /-- The family agrees with the functor on the `G`-equivariant maps. -/
  map {V U : PowerRep R H Unit} (j : V ⟶ U) :
    S V U ((repRestrictProjective n).map j) = (T.underlying Unit).map j
  /-- The family respects the tensor product with a representation on the left. -/
  whiskerLeft (Z : PowerRep R H Unit) {V U : PowerRep R H Unit}
    (a : (repRestrictProjective n).obj V ⟶ (repRestrictProjective n).obj U) :
    μ (T.underlying Unit) Z V ≫ S (Z ⊗ V) (Z ⊗ U)
        (δ (repRestrictProjective n) Z V ≫ _ ◁ a ≫ μ (repRestrictProjective n) Z U) =
      _ ◁ S V U a ≫ μ (T.underlying Unit) Z U
  /-- The value at an element of a representation of `Q` is the value of the linearity map. -/
  unitMap (M : PowerRep R (.of R (coordinateRing R Q)) Unit)
    (α : 𝟙_ _ ⟶ (repRestrictProjective n).obj ((repInflateProjective R p Unit).obj M)) :
    ε (T.underlying Unit) ≫ S (𝟙_ _) _ (η (repRestrictProjective n) ≫ α) =
      L.unitMap Unit M (α.hom.hom.toLinearMap (1 : R))

/-- **Existence and uniqueness of the extension.** The functor of one leg has exactly one extension
to the `N`-equivariant maps that is compatible with the linearity over the representations of
`Q`. -/
theorem isExtension_iff {S : ∀ V U : PowerRep R H Unit,
    ((repRestrictProjective n).obj V ⟶ (repRestrictProjective n).obj U) →
      ((T.underlying Unit).obj V ⟶ (T.underlying Unit).obj U)} :
    L.IsExtension n S ↔ ∀ V U a, S V U a = L.extension h hp V U a := by
  refine ⟨fun hS V U a ↦ ?_, fun hS ↦ ?_⟩
  · refine Eq.trans ?_ (L.extension_apply h hp a).symm
    refine (h.isRepresentingPoint_regularRepPoint hp).eq_extend (F := T.underlying Unit)
      (fun {V U} a ↦ S V U a) hS.comp hS.map hS.whiskerLeft ?_ a
    have h1 (M : PowerRep R (.of R (coordinateRing R Q)) Unit) (m : M.obj)
        (α : 𝟙_ _ ⟶ (repRestrictProjective n).obj ((repInflateProjective R p Unit).obj M))
        (hα : α.hom.hom.toLinearMap (1 : R) = m) :=
      (hS.unitMap M α).trans (congrArg (L.unitMap Unit M) hα)
    rw [← h1 (regularRep R Q) (regularRepSingle R Q 1) (regularRepPoint (apply_eq_eval_one hp))
      ((regularRepPoint_apply_one (apply_eq_eval_one hp)).trans
        (regularRepSingle_def R Q 1).symm),
      Functor.Monoidal.η_ε_assoc]
  · obtain rfl : S = fun V U a ↦ L.extension h hp V U a :=
      funext fun V ↦ funext fun U ↦ funext (hS V U)
    exact ⟨L.extension_comp h hp, L.extension_map h hp,
      fun Z _ _ a ↦ L.extension_whiskerLeft h hp Z a,
      fun M α ↦ L.ε_comp_extension_eq_unitMap h hp M α⟩

end RepLinear

end PowerRepAction

end TauCeti
