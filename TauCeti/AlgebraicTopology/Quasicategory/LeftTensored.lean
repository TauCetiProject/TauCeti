/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.LM
public import TauCeti.AlgebraicTopology.Quasicategory.Monoidal
import TauCeti.CategoryTheory.CategoryOfOperators.Nerve.Projection
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi

/-!
# Left-tensored quasicategories

A left-tensored quasicategory is a coCartesian fibration of `∞`-operads `p : O^⊗ ⟶ N(LM^⊗)` over
the `∞`-operad `LM` of left modules (`SSet.LeftTensoredQuasicategory`). Concretely, it is a
coCartesian fibration such that for every word `w` of colors the functors `O_w ⟶ O_{w i}`
associated to the projections `TauCeti.LM.ρ i` together give a categorical equivalence
`O_w ⟶ ∏ᵢ O_{w i}` (`SSet.leftTensoredQuasicategory_iff`).

It has two underlying quasicategories, the fibres over the two colors of `LM`. Restricting `p` along
the inclusion `N(Assoc^⊗) ⟶ N(LM^⊗)` of the algebra color `a` gives a monoidal quasicategory
`C^⊗ ⟶ N(Assoc^⊗)` (`SSet.LeftTensoredQuasicategory.monoidalQuasicategory_of_isPullback`), with
underlying quasicategory the fibre over `a`
(`SSet.LeftTensoredQuasicategory.algebraFiberIsoOfIsPullback`). The fibre over the module color
`m` is the quasicategory `M` on which `C` acts (`SSet.LeftTensoredQuasicategory.moduleFiber`): the
functor associated to the active map from the word `(a, m)` to `m` is the action `C × M ⟶ M`.

A monoidal quasicategory `p : C^⊗ ⟶ N(Assoc^⊗)` is left-tensored over itself: its base change along
the map `N(LM^⊗) ⟶ N(Assoc^⊗)` forgetting colors is left-tensored
(`SSet.MonoidalQuasicategory.leftTensoredQuasicategory_of_isPullback`), its module quasicategory is
the underlying quasicategory `C` (`SSet.MonoidalQuasicategory.moduleFiberIsoOfIsPullback`), and its
restriction to `N(Assoc^⊗)` is `p` again
(`SSet.MonoidalQuasicategory.isIso_comp_of_isPullback_of_isPullback`), since forgetting the colors
of the algebra color is the identity of `Assoc^⊗`. The algebra-color inclusion
`SSet.MonoidalQuasicategory.selfAlgebraInclusion` of `C^⊗` into that base change exhibits `p` as its
pullback along `N(Assoc^⊗) ⟶ N(LM^⊗)`
(`SSet.MonoidalQuasicategory.isPullback_selfAlgebraInclusion`).

## Main definitions

* `SSet.LeftTensoredQuasicategory p`: the map `p : O^⊗ ⟶ N(LM^⊗)` is a left-tensored
  quasicategory.
* `SSet.LeftTensoredQuasicategory.algebraFiber p`, `SSet.LeftTensoredQuasicategory.moduleFiber p`:
  the fibres over the algebra color and over the module color.

## Main results

* `SSet.leftTensoredQuasicategory_iff`: the Segal condition for the projections of `LM^⊗`.
* `SSet.LeftTensoredQuasicategory.isCategoricalEquivalence_fiberMap_of_colors`: a map of
  left-tensored quasicategories preserving the coCartesian edges over the projections is a
  categorical equivalence on every fibre as soon as it is one on the fibres over the two colors.
* `SSet.LeftTensoredQuasicategory.monoidalQuasicategory_of_isPullback`: the monoidal quasicategory
  acting on a left-tensored quasicategory.
* `SSet.MonoidalQuasicategory.leftTensoredQuasicategory_of_isPullback`: a monoidal quasicategory is
  left-tensored over itself.

## References

* J. Lurie, *Higher Algebra*, §4.2.1 (Definitions 4.2.1.7 and 4.2.1.19).
-/

public section

universe u

open CategoryTheory Limits Simplicial TauCeti

namespace SSet

variable {X X' X'' Y : SSet.{u}}

/-- A left-tensored quasicategory: a coCartesian fibration of `∞`-operads `p : O^⊗ ⟶ N(LM^⊗)` over
the `∞`-operad of left modules. The fibre over the module color is left-tensored over the monoidal
quasicategory obtained by restriction to the algebra color. -/
abbrev LeftTensoredQuasicategory (p : X ⟶ nerve LM.{u}) : Prop :=
  OperadicCoCartesianFibration.{u} (nerveMap LM.toFinPointed.{u}) p

/-- **The Segal condition for left-tensored quasicategories**: a coCartesian fibration
`p : O^⊗ ⟶ N(LM^⊗)` is a left-tensored quasicategory exactly when, for every word `w` of colors,
the functors associated to the projections `LM.ρ i : w ⟶ w i` give a categorical equivalence
`O_w ⟶ ∏ᵢ O_{w i}`. -/
theorem leftTensoredQuasicategory_iff (p : X ⟶ nerve LM.{u}) [CoCartesianFibration p] :
    LeftTensoredQuasicategory p ↔
      ∀ w : LM.{u}, IsSegalAlong p fun i : Fin w.len ↦ nerve.edgeMk (LM.ρ i) :=
  operadicCoCartesianFibration_nerveMap_iff LM.toFinPointed p (fun w (i : Fin w.len) ↦ LM.ρ i)
    (fun w (i : Fin w.len) ↦ LM.isCoCartesian_edgeMk_of_isInert _ (by
      rw [LM.ρ_toAssoc, Assoc.ρ_base]
      exact FinPointed.isInert_ρ (n := FinPointed.mk w.len) i))
    (fun w i ↦ congrArg Edge.edge (LM.edgeMk_ρ_map_toFinPointed w i))
    (fun _ i _ ↦ LM.edge_eq_edgeMk_ρ_of_map_edge i)

namespace LeftTensoredQuasicategory

/-- **Categorical equivalences on all fibres are detected on the two colors.** Let `f` be a map over
`N(LM^⊗)` between left-tensored quasicategories `p` and `q`, sending the `p`-coCartesian edges over
the projections `LM.ρ i : w ⟶ w i` to `q`-coCartesian edges. If `f` is a categorical equivalence on
the fibres over the two colors, then it is one on every fibre. -/
theorem isCategoricalEquivalence_fiberMap_of_colors {p : X ⟶ nerve LM.{u}}
    {q : Y ⟶ nerve LM.{u}} [LeftTensoredQuasicategory p] [LeftTensoredQuasicategory q] (f : X ⟶ Y)
    (hf : f ≫ q = p)
    (hfρ : ∀ (w : LM.{u}) (i : Fin w.len) ⦃x y : X _⦋0⦌⦄ (g : Edge x y), g.IsCoCartesian p →
      p.app _ g.edge = (nerve.edgeMk (LM.ρ i)).edge → (g.map f).IsCoCartesian q)
    (h : ∀ c : LM.Color, QCat.IsCategoricalEquivalence
      (X := ⟨fiber p c.vertex, inferInstance⟩) (Y := ⟨fiber q c.vertex, inferInstance⟩)
      (ObjectProperty.homMk (fiber.map f hf c.vertex))) (b : (nerve LM.{u}) _⦋0⦌) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p b, inferInstance⟩)
      (Y := ⟨fiber q b, inferInstance⟩) (ObjectProperty.homMk (fiber.map f hf b)) := by
  obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective b
  exact ((leftTensoredQuasicategory_iff p).1 inferInstance w).isCategoricalEquivalence_fiberMap
    ((leftTensoredQuasicategory_iff q).1 inferInstance w) f hf (hfρ w) fun i ↦ h (w.color i)

/-- The fibre of `p : O^⊗ ⟶ N(LM^⊗)` over the algebra color `a`. When `p` is left-tensored, it is
the underlying quasicategory of the monoidal quasicategory obtained by restriction to `Assoc^⊗`
(`LeftTensoredQuasicategory.algebraFiberIsoOfIsPullback`). -/
abbrev algebraFiber (p : X ⟶ nerve LM.{u}) : SSet.{u} :=
  fiber p LM.Color.a.vertex

/-- The module quasicategory of `p : O^⊗ ⟶ N(LM^⊗)`: the fibre over the module color `m`. When `p`
is left-tensored, it is left-tensored over the monoidal quasicategory obtained by restriction to
`Assoc^⊗`. -/
abbrev moduleFiber (p : X ⟶ nerve LM.{u}) : SSet.{u} :=
  fiber p LM.Color.m.vertex

/-- **The monoidal quasicategory acting on a left-tensored quasicategory**: the base change of a
left-tensored quasicategory along the inclusion `N(Assoc^⊗) ⟶ N(LM^⊗)` of the algebra color is a
monoidal quasicategory. -/
theorem monoidalQuasicategory_of_isPullback {p : X ⟶ nerve LM.{u}} [LeftTensoredQuasicategory p]
    {t : X' ⟶ X} {p' : X' ⟶ nerve Assoc.{u}} (sq : IsPullback t p' p (nerveMap Assoc.toLM.{u})) :
    MonoidalQuasicategory p' :=
  .of_isPullback Assoc.toLMOperadHom (p := p) (t := t) (by rwa [Assoc.toLMOperadHom_hom])

/-- The underlying quasicategory of the restriction of `p : O^⊗ ⟶ N(LM^⊗)` to `N(Assoc^⊗)` is the
fibre of `p` over the algebra color. -/
noncomputable def algebraFiberIsoOfIsPullback {p : X ⟶ nerve LM.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve Assoc.{u}} (sq : IsPullback t p' p (nerveMap Assoc.toLM.{u})) :
    (fiber p' (nerveEquiv.symm (Assoc.mk 1)) : SSet) ≅ algebraFiber p :=
  fiber.isoOfIsPullbackOfEq sq (nerveMap_app_nerveEquiv_symm _ _)

@[reassoc (attr := simp)]
lemma algebraFiberIsoOfIsPullback_hom_ι {p : X ⟶ nerve LM.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve Assoc.{u}} (sq : IsPullback t p' p (nerveMap Assoc.toLM.{u})) :
    (algebraFiberIsoOfIsPullback sq).hom ≫ (fiber p LM.Color.a.vertex).ι =
      (fiber p' (nerveEquiv.symm (Assoc.mk 1))).ι ≫ t :=
  fiber.isoOfIsPullbackOfEq_hom_ι sq _

@[reassoc (attr := simp)]
lemma algebraFiberIsoOfIsPullback_inv_ι {p : X ⟶ nerve LM.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve Assoc.{u}} (sq : IsPullback t p' p (nerveMap Assoc.toLM.{u})) :
    (algebraFiberIsoOfIsPullback sq).inv ≫ (fiber p' (nerveEquiv.symm (Assoc.mk 1))).ι =
      sq.lift (fiber p LM.Color.a.vertex).ι (const (nerveEquiv.symm (Assoc.mk 1)))
        ((fiber.ι_comp _ _).trans
          ((congrArg const (nerveMap_app_nerveEquiv_symm Assoc.toLM.{u} (Assoc.mk 1))).symm.trans
            (const_comp _ _).symm)) :=
  fiber.isoOfIsPullbackOfEq_inv_ι sq _

end LeftTensoredQuasicategory

/-- For a coCartesian functor of left-tensored quasicategories, categorical equivalences on
the two color fibres imply categorical equivalences on all the fibres over `N(LM^⊗)`. -/
theorem CoCartesianFunctor.isCategoricalEquivalence_fiberMap_of_colors {p : X ⟶ nerve LM.{u}}
    {q : Y ⟶ nerve LM.{u}} [LeftTensoredQuasicategory p] [LeftTensoredQuasicategory q]
    (F : CoCartesianFunctor p q)
    (h : ∀ c : LM.Color, QCat.IsCategoricalEquivalence
      (X := ⟨fiber p c.vertex, inferInstance⟩) (Y := ⟨fiber q c.vertex, inferInstance⟩)
      (ObjectProperty.homMk (F.fiberMap c.vertex))) (b : (nerve LM.{u}) _⦋0⦌) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p b, inferInstance⟩)
      (Y := ⟨fiber q b, inferInstance⟩) (ObjectProperty.homMk (F.fiberMap b)) :=
  LeftTensoredQuasicategory.isCategoricalEquivalence_fiberMap_of_colors F.hom F.hom_comp
    (fun _ _ _ _ g hg _ ↦ F.isCoCartesian_map g hg) h b

/-! ### A monoidal quasicategory is left-tensored over itself -/

namespace MonoidalQuasicategory

/-- **A monoidal quasicategory is left-tensored over itself**: the base change of a monoidal
quasicategory along the map `N(LM^⊗) ⟶ N(Assoc^⊗)` forgetting colors is a left-tensored
quasicategory. -/
theorem leftTensoredQuasicategory_of_isPullback {p : X ⟶ nerve Assoc.{u}}
    [MonoidalQuasicategory p] {t : X' ⟶ X} {p' : X' ⟶ nerve LM.{u}}
    (sq : IsPullback t p' p (nerveMap LM.toAssoc.{u})) : LeftTensoredQuasicategory p' :=
  .of_isPullback LM.toAssocOperadHom (p := p) (t := t) (by rwa [LM.toAssocOperadHom_hom])

/-- The module quasicategory of the base change of `p : C^⊗ ⟶ N(Assoc^⊗)` along the map
`N(LM^⊗) ⟶ N(Assoc^⊗)` forgetting colors is the underlying quasicategory of `p`. -/
noncomputable def moduleFiberIsoOfIsPullback {p : X ⟶ nerve Assoc.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve LM.{u}} (sq : IsPullback t p' p (nerveMap LM.toAssoc.{u})) :
    LeftTensoredQuasicategory.moduleFiber p' ≅
      (fiber p (nerveEquiv.symm (Assoc.mk 1)) : SSet) :=
  fiber.isoOfIsPullbackOfEq sq (nerveMap_app_nerveEquiv_symm _ _)

@[reassoc (attr := simp)]
lemma moduleFiberIsoOfIsPullback_hom_ι {p : X ⟶ nerve Assoc.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve LM.{u}} (sq : IsPullback t p' p (nerveMap LM.toAssoc.{u})) :
    (moduleFiberIsoOfIsPullback sq).hom ≫ (fiber p (nerveEquiv.symm (Assoc.mk 1))).ι =
      (fiber p' LM.Color.m.vertex).ι ≫ t :=
  fiber.isoOfIsPullbackOfEq_hom_ι sq _

/-- On simplices, the identification of the module quasicategory with the underlying quasicategory
of `p` is the projection `t`. -/
@[simp]
lemma coe_moduleFiberIsoOfIsPullback_hom_app {p : X ⟶ nerve Assoc.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve LM.{u}} (sq : IsPullback t p' p (nerveMap LM.toAssoc.{u}))
    {n : SimplexCategoryᵒᵖ} (x : (LeftTensoredQuasicategory.moduleFiber p').obj n) :
    dsimp% ((moduleFiberIsoOfIsPullback sq).hom.app n x).val = t.app n x.val :=
  congrArg (fun φ ↦ φ.app n x) (moduleFiberIsoOfIsPullback_hom_ι sq)

@[reassoc (attr := simp)]
lemma moduleFiberIsoOfIsPullback_inv_ι {p : X ⟶ nerve Assoc.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve LM.{u}} (sq : IsPullback t p' p (nerveMap LM.toAssoc.{u})) :
    (moduleFiberIsoOfIsPullback sq).inv ≫ (fiber p' LM.Color.m.vertex).ι =
      sq.lift (fiber p (nerveEquiv.symm (Assoc.mk 1))).ι (const LM.Color.m.vertex)
        ((fiber.ι_comp _ _).trans
          ((congrArg const (nerveMap_app_nerveEquiv_symm LM.toAssoc.{u} ⟨1, fun _ ↦ .m⟩)).symm.trans
            (const_comp _ _).symm)) :=
  fiber.isoOfIsPullbackOfEq_inv_ι sq _

/-- **The monoidal quasicategory acting on a monoidal quasicategory `p` left-tensored over itself
is `p`**: restricting the base change of `p : C^⊗ ⟶ N(Assoc^⊗)` along `N(LM^⊗) ⟶ N(Assoc^⊗)` to the
algebra color gives back `C^⊗`, since the composite `N(Assoc^⊗) ⟶ N(LM^⊗) ⟶ N(Assoc^⊗)` is the
identity. The isomorphism `t' ≫ t` lies over `N(Assoc^⊗)`, by the two squares. -/
theorem isIso_comp_of_isPullback_of_isPullback {p : X ⟶ nerve Assoc.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ nerve LM.{u}} (sq : IsPullback t p' p (nerveMap LM.toAssoc.{u}))
    {t' : X'' ⟶ X'} {p'' : X'' ⟶ nerve Assoc.{u}}
    (sq' : IsPullback t' p'' p' (nerveMap Assoc.toLM.{u})) : IsIso (t' ≫ t) := by
  have h := sq'.paste_horiz sq
  rw [← Functor.nerveMap_comp, Assoc.toLM_comp_toAssoc, nerveMap_id] at h
  exact h.isIso_fst_of_isIso

section SelfAlgebra

variable {p : X ⟶ nerve Assoc.{u}} {q : X' ⟶ nerve LM.{u}} {t : X' ⟶ X}
  (sq : IsPullback t q p (nerveMap LM.toAssoc.{u}))

/-- The algebra-color inclusion of a monoidal quasicategory acting on itself. -/
noncomputable def selfAlgebraInclusion : X ⟶ X' :=
  sq.lift (𝟙 _) (p ≫ nerveMap Assoc.toLM.{u}) (by
    rw [Category.id_comp, Category.assoc, ← Functor.nerveMap_comp, Assoc.toLM_comp_toAssoc,
      nerveMap_id, Category.comp_id])

/-- Projecting the algebra-color inclusion to the original total space gives the identity. -/
@[reassoc (attr := simp)]
lemma selfAlgebraInclusion_comp_t : selfAlgebraInclusion sq ≫ t = 𝟙 _ :=
  sq.lift_fst _ _ _

/-- The algebra-color inclusion lies over the inclusion of `Assoc` into `LM`. -/
@[reassoc (attr := simp)]
lemma selfAlgebraInclusion_comp_q : selfAlgebraInclusion sq ≫ q = p ≫ nerveMap Assoc.toLM.{u} :=
  sq.lift_snd _ _ _

/-- Restricting a monoidal quasicategory acting on itself to the algebra color gives the original
monoidal quasicategory, since `Assoc ⟶ LM ⟶ Assoc` is the identity. -/
lemma isPullback_selfAlgebraInclusion :
    IsPullback (selfAlgebraInclusion sq) p q (nerveMap Assoc.toLM.{u}) :=
  sq.flip.of_sections (selfAlgebraInclusion_comp_t sq)
    (by rw [← Functor.nerveMap_comp, Assoc.toLM_comp_toAssoc, nerveMap_id])
    (selfAlgebraInclusion_comp_q sq)

end SelfAlgebra

end MonoidalQuasicategory

end SSet
