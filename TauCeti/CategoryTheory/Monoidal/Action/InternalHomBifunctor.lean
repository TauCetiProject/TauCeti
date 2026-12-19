/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHomEnrichment

/-!
# The represented internal-Hom bifunctor

A family of supplied action representing adjunctions determines a functor
`Mᵒᵖ ⥤ M ⥤ C`. Its source maps use Mathlib's conjugation of adjunctions, while its target
maps are those of the supplied right adjoints. Evaluation identifies source maps with
precomposition, and enriched whiskering gives the same maps.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §7.9, Definition 7.9.1 and Exercise 7.9.9.
-/

public section

open CategoryTheory MonoidalCategory Opposite MonoidalOpposite
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  (R : M → M ⥤ C) (adj : ∀ m, actionRight C m ⊣ R m)

/-- A source morphism acts contravariantly on represented internal Homs by adjunction
conjugation of its action natural transformation. -/
noncomputable def internalHomPrecomp {m n : M} (f : m ⟶ n) : R n ⟶ R m :=
  conjugateEquiv (adj n) (adj m) ((curriedAction C M).flip.map f)

/-- Evaluation of a source map is precomposition by the acted-on source morphism. -/
@[reassoc] theorem internalHomPrecomp_eval {m n : M} (f : m ⟶ n) (p : M) :
    (internalHomPrecomp R adj f).app p ⊵ₗ m ≫ internalHomEval (adj m) p =
      (R n).obj p ⊴ₗ f ≫ internalHomEval (adj n) p := by
  rw [internalHomPrecomp, internalHomEval_eq_counit_app, internalHomEval_eq_counit_app]
  exact conjugateEquiv_counit (adj n) (adj m) ((curriedAction C M).flip.map f) p

/-- Source identity morphisms induce the identity natural transformation. -/
@[simp] theorem internalHomPrecomp_id (m : M) :
    internalHomPrecomp R adj (𝟙 m) = 𝟙 (R m) := by
  rw [internalHomPrecomp, Functor.map_id, conjugateEquiv_id]

/-- Source composition induces composition in the reverse order. -/
@[simp] theorem internalHomPrecomp_comp {m n p : M} (f : m ⟶ n) (g : n ⟶ p) :
    internalHomPrecomp R adj (f ≫ g) = internalHomPrecomp R adj g ≫
      internalHomPrecomp R adj f := by
  rw [internalHomPrecomp, Functor.map_comp]
  exact (conjugateEquiv_comp (adj p) (adj n) (adj m)
    ((curriedAction C M).flip.map g) ((curriedAction C M).flip.map f)).symm

/-- The represented internal-Hom functors form a contravariant functor in their source. -/
noncomputable abbrev internalHomBifunctor : Mᵒᵖ ⥤ M ⥤ C where
  obj m := R m.unop
  map f := internalHomPrecomp R adj f.unop
  map_id m := internalHomPrecomp_id R adj m.unop
  map_comp f g := internalHomPrecomp_comp R adj g.unop f.unop

/-- The bifunctor's value at a fixed source is the supplied representing functor. -/
@[simp] theorem internalHomBifunctor_obj (m : M) :
    (internalHomBifunctor R adj).obj (op m) = R m := rfl

/-- The bifunctor's source map is adjunction precomposition. -/
@[simp] theorem internalHomBifunctor_map {m n : M} (f : m ⟶ n) :
    (internalHomBifunctor R adj).map f.op = internalHomPrecomp R adj f := rfl

/-- Source maps commute with target maps of the represented internal-Hom functors. -/
@[reassoc] theorem internalHomPrecomp_naturality {m n p q : M} (f : m ⟶ n) (g : p ⟶ q) :
    (R n).map g ≫ (internalHomPrecomp R adj f).app q =
      (internalHomPrecomp R adj f).app p ≫ (R m).map g :=
  (internalHomPrecomp R adj f).naturality g

/-- Enriched source whiskering is the same source map as adjunction conjugation. -/
theorem internalHomPrecomp_eq_enriched {m n : M} (f : m ⟶ n) (p : M) :
    (internalHomPrecomp R adj f).app p = (ρ_ ((R n).obj p)).inv ≫
      (R n).obj p ◁ internalHomHomEquiv R adj f ≫ internalHomComp (adj m) (adj n) p := by
  apply ((adj m).homEquiv _ p).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change (internalHomPrecomp R adj f).app p ⊵ₗ m ≫ internalHomEval (adj m) p =
    ((ρ_ ((R n).obj p)).inv ≫ (R n).obj p ◁ internalHomHomEquiv R adj f ≫
      internalHomComp (adj m) (adj n) p) ⊵ₗ m ≫ internalHomEval (adj m) p
  simp only [internalHomPrecomp_eval, comp_actionHomLeft, Category.assoc,
    internalHomComp_eval, whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp_assoc, internalHomHomEquiv_eval]
  simp only [actionHomRight_comp, Category.assoc]
  rw [← rightUnitor_actionHom_assoc, ← comp_actionHomLeft_assoc, Iso.inv_hom_id,
    id_actionHomLeft, Category.id_comp]

/-- A source map applied to the target's internal identity recovers the ordinary morphism. -/
theorem internalHomPrecomp_one {m n : M} (f : m ⟶ n) :
    internalEndOne (adj n) ≫ (internalHomPrecomp R adj f).app n =
      internalHomHomEquiv R adj f := by
  apply ((adj m).homEquiv _ n).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change (internalEndOne (adj n) ≫ (internalHomPrecomp R adj f).app n) ⊵ₗ m ≫
    internalHomEval (adj m) n =
      internalHomHomEquiv R adj f ⊵ₗ m ≫ internalHomEval (adj m) n
  rw [comp_actionHomLeft, Category.assoc, internalHomPrecomp_eval,
    ← action_exchange_assoc, internalHomEval_self, internalEndOne_eval,
    internalHomHomEquiv_eval, actionUnitIso_hom_naturality]

/-- Represented internal Homs distinguish source morphisms. -/
theorem internalHomPrecomp_injective {m n : M} :
    Function.Injective (internalHomPrecomp R adj : (m ⟶ n) → (R n ⟶ R m)) := by
  intro f g h
  apply (internalHomHomEquiv R adj).injective
  rw [← internalHomPrecomp_one, ← internalHomPrecomp_one]
  exact congrArg (fun t : R n ⟶ R m => internalEndOne (adj n) ≫ t.app n) h

/-- The contravariant internal-Hom functor is faithful. -/
instance internalHomBifunctor_faithful : (internalHomBifunctor R adj).Faithful where
  map_injective := by
    intro m n f g h
    apply Quiver.Hom.unop_inj
    exact internalHomPrecomp_injective R adj h

/-- Ordinary morphisms are the target functor's images of its internal identity. -/
theorem internalHomHomEquiv_eq_map {m n : M} (f : m ⟶ n) :
    internalHomHomEquiv R adj f = internalEndOne (adj m) ≫ (R m).map f := by
  apply ((adj m).homEquiv _ n).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change internalHomHomEquiv R adj f ⊵ₗ m ≫ internalHomEval (adj m) n =
    (internalEndOne (adj m) ≫ (R m).map f) ⊵ₗ m ≫ internalHomEval (adj m) n
  rw [internalHomHomEquiv_eval, comp_actionHomLeft, Category.assoc,
    internalHomEval_naturality, ← Category.assoc, internalHomEval_self, internalEndOne_eval]

include adj in
/-- The family of represented internal-Hom functors is jointly faithful in the target. -/
theorem internalHom_map_jointly_injective {m n : M} {f g : m ⟶ n}
    (h : ∀ p, (R p).map f = (R p).map g) : f = g := by
  apply (internalHomHomEquiv R adj).injective
  rw [internalHomHomEquiv_eq_map, internalHomHomEquiv_eq_map, h m]

/-- Enriched target whiskering is the original target functor map. -/
theorem internalHom_map_eq_enriched {m n p : M} (f : n ⟶ p) :
    (λ_ ((R m).obj n)).inv ≫ internalHomHomEquiv R adj f ▷ (R m).obj n ≫
      internalHomComp (adj m) (adj n) p = (R m).map f := by
  apply ((adj m).homEquiv _ p).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change ((λ_ ((R m).obj n)).inv ≫ internalHomHomEquiv R adj f ▷ (R m).obj n ≫
      internalHomComp (adj m) (adj n) p) ⊵ₗ m ≫ internalHomEval (adj m) p =
    (R m).map f ⊵ₗ m ≫ internalHomEval (adj m) p
  simp only [comp_actionHomLeft, Category.assoc, internalHomComp_eval,
    whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc, internalHomEval_naturality]
  rw [← action_exchange_assoc, internalHomHomEquiv_eval,
    ← actionUnitIso_hom_naturality_assoc, ← leftUnitor_actionHom_assoc,
    ← comp_actionHomLeft_assoc, Iso.inv_hom_id, id_actionHomLeft, Category.id_comp]

/-- Internal-Hom composition is contravariantly natural in its source. -/
@[reassoc] theorem internalHomComp_naturality_source {m n : M} (f : m ⟶ n) (p q : M) :
    internalHomComp (adj n) (adj p) q ≫ (internalHomPrecomp R adj f).app q =
      (R p).obj q ◁ (internalHomPrecomp R adj f).app p ≫
        internalHomComp (adj m) (adj p) q := by
  apply ((adj m).homEquiv _ q).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change (internalHomComp (adj n) (adj p) q ≫ (internalHomPrecomp R adj f).app q) ⊵ₗ m ≫
      internalHomEval (adj m) q =
    ((R p).obj q ◁ (internalHomPrecomp R adj f).app p ≫
      internalHomComp (adj m) (adj p) q) ⊵ₗ m ≫ internalHomEval (adj m) q
  simp only [comp_actionHomLeft, Category.assoc, internalHomPrecomp_eval,
    internalHomComp_eval, whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, internalHomComp_eval, ← actionHomRight_comp_assoc,
    internalHomPrecomp_eval]
  simp only [actionHomRight_comp, Category.assoc]
  have h := actionAssocIso_hom_naturality (𝟙 ((R p).obj q)) (𝟙 ((R n).obj p)) f
  simp only [id_tensorHom_id, id_actionHom] at h
  rw [reassoc_of% h]

/-- Internal-Hom composition is natural across its contravariant/covariant middle variable. -/
@[reassoc] theorem internalHomComp_naturality_middle {n p : M} (f : n ⟶ p) (m q : M) :
    (internalHomPrecomp R adj f).app q ▷ (R m).obj n ≫
      internalHomComp (adj m) (adj n) q =
    (R p).obj q ◁ (R m).map f ≫ internalHomComp (adj m) (adj p) q := by
  apply ((adj m).homEquiv _ q).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change ((internalHomPrecomp R adj f).app q ▷ (R m).obj n ≫
      internalHomComp (adj m) (adj n) q) ⊵ₗ m ≫ internalHomEval (adj m) q =
    ((R p).obj q ◁ (R m).map f ≫ internalHomComp (adj m) (adj p) q) ⊵ₗ m ≫
      internalHomEval (adj m) q
  simp only [comp_actionHomLeft, Category.assoc, internalHomComp_eval,
    whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, internalHomPrecomp_eval]
  have h := congrArg (fun k : (R m).obj n ⊙ₗ m ⟶ p =>
    (αₗ ((R p).obj q) ((R m).obj n) m).hom ≫
      (R p).obj q ⊴ₗ k ≫ internalHomEval (adj p) q)
    (internalHomEval_naturality (adj m) f).symm
  simpa only [actionHomRight_comp, Category.assoc] using h

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
