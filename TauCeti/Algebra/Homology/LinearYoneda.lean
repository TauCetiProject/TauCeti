/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import TauCeti.Algebra.Homology.Linear
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.CategoryTheory.Linear.Yoneda

/-!
# Morphisms from a chain complex into an object

For a chain complex `X` in a `k`-linear abelian category `C` and an object `Y : C`, Mathlib's
`ChainComplex.linearYonedaObj` is the cochain complex of `k`-modules which in degree `i` is the
module of morphisms `X.X i ⟶ Y`, with differential given by precomposition with the differential
of `X`.  This file makes the construction a contravariant functor of `X`, shows that it takes a
chain homotopy to a cochain homotopy, and shows that it takes a short exact sequence of chain
complexes which is split in each degree to a short exact sequence of cochain complexes.  It also
records elementwise descriptions of the differential, cocycles, coboundaries and cohomology classes
of `Hom(X, Y)`, and of the maps between them induced by chain maps. Postcomposition
with coefficient morphisms is provided by `ChainComplex.linearYonedaObjMap`; it commutes with the
maps induced by chain maps (`ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map`),
also after extending along an embedding of complex shapes
(`ChainComplex.extendMap_linearYonedaObjMap_comp_extendMap_linearYonedaFunctor_map`).
It makes `Hom(X, -)` a functor of the coefficient object (`ChainComplex.linearYonedaObjFunctor`),
which is exact when every term of `X` is projective: it takes short exact sequences of
coefficients to short exact sequences of cochain complexes. For singular chains this gives the long
exact cohomology sequence of a short exact sequence of coefficients.

It also sends colimits of chain complexes, in particular coproducts, to limits of cochain
complexes. This uses the preservation of limits by `Hom(-, Y)`
(`CategoryTheory.preservesLimits_linearYoneda_obj`) and Mathlib's transfer of limit preservation
across opposite categories (Markus Himmel).

The functor and its action on homotopies require only a preadditive `k`-linear category.
Preservation of degreewise split short exact sequences additionally uses kernels,
cokernels and balancedness. The elementwise API uses Mathlib's
`ChainComplex.linearYonedaObj`, which is defined for abelian categories.

The functor `Hom(-, Y)` is only left exact, so the splitting hypothesis cannot be dropped.  It
holds for the singular chains of a pair of spaces, which is how the long exact sequence in
singular cohomology is obtained from the one of chain complexes.

## Main declarations

* `TauCeti.ChainComplex.linearYonedaFunctor`: the functor `X ↦ Hom(X, Y)` from chain complexes to
  cochain complexes of `k`-modules.
* `TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor`: `Hom(-, Y)` preserves short
  exactness of degreewise split sequences.
* `TauCeti.ChainComplex.mono_linearYonedaFunctor_map_op_of_epi_f`: `Hom(-, Y)` takes a degreewise
  epimorphism to a monomorphism, and
  `TauCeti.ChainComplex.mono_biprod_lift_linearYonedaFunctor_map_op_of_epi_f` does the same for a
  degreewise epimorphism `X₂ ⊞ X₃ ⟶ X₄` and the map `Hom(X₄, Y) ⟶ Hom(X₂, Y) ⊞ Hom(X₃, Y)`.
* `Homotopy.linearYonedaFunctorMap`: `Hom(-, Y)` takes a chain homotopy to a cochain homotopy.
* `HomotopyEquiv.linearYonedaFunctorMap`,
  `TauCeti.ChainComplex.homotopyEquivalences_linearYonedaFunctor_map`: `Hom(-, Y)` takes a chain
  homotopy equivalence to a cochain homotopy equivalence in the opposite direction.
* `ChainComplex.linearYonedaObjFunctor`: the functor `Y ↦ Hom(X, Y)` of the coefficients, with
  `ChainComplex.linearYonedaObjFunctorMap` the natural transformation induced by a chain map.
* `ChainComplex.shortExact_map_linearYonedaObjFunctor`: for `X` with projective terms, `Hom(X, -)`
  preserves short exact sequences.
* `TauCeti.ChainComplex.exists_d_comp_eq_of_δ_eq`: cochain representatives of the connecting
  morphism of a coefficient sequence, for `X` with projective terms.
* `TauCeti.ChainComplex.linearYonedaObjSingle₀Iso`: `Hom(-, Y)` sends the chain complex `X[0]`
  concentrated in degree zero to the cochain complex `Hom(X, Y)[0]`. It follows the unmerged Tau
  Ceti pull request https://github.com/TauCetiProject/TauCeti/pull/20882.
* `ChainComplex.exactAt_linearYonedaObj_zero_iff` and
  `ChainComplex.exactAt_linearYonedaObj_succ_iff`: exactness of `Hom(K, Y)` for a chain complex
  `K` indexed by `ℕ`, in terms of morphisms out of the terms of `K`, and
  `ChainComplex.exactAt_linearYonedaObj_iff` in a degree with neighbours on both sides, for any
  indexing.
* `ChainComplex.bijective_smul_homology_linearYonedaObj`: multiplication by a scalar `r` on the
  cohomology of `Hom(X, Y)` is bijective when `r • 𝟙 Y` is an isomorphism, and
  `ChainComplex.eq_zero_of_isOfFinAddOrder_homology_linearYonedaObj`: so this cohomology has no
  torsion when every positive integer acts invertibly on `Y`.
-/

public section

open CategoryTheory Limits Opposite

universe v u

namespace TauCeti.ChainComplex

variable {C : Type u} [Category.{v} C] {α : Type*} [AddRightCancelSemigroup α] [One α]
  (k : Type*) [Ring k]

section Preadditive

variable [Preadditive C] [Linear k C] (Y : C)

/-- The contravariant functor sending a chain complex `X` to the cochain complex of `k`-modules
`Hom(X, Y)`, which in degree `i` is the module of morphisms `X.X i ⟶ Y`. -/
-- `@[expose]` is mandated by the module system: exported statements downstream (the singular
-- cochain maps, typed between `ChainComplex.linearYonedaObj` complexes) need
-- `(linearYonedaFunctor k Y).obj X` to unfold to `X.unop.linearYonedaObj k Y`, and an exported
-- statement may unfold only exposed definitions.
@[expose]
noncomputable def linearYonedaFunctor : (ChainComplex C α)ᵒᵖ ⥤ CochainComplex (ModuleCat k) α :=
  (((linearYoneda k C).obj Y).rightOp.mapHomologicalComplex _).op ⋙
    HomologicalComplex.unopFunctor _ _

instance : (linearYonedaFunctor (α := α) k Y).Additive :=
  inferInstanceAs ((((linearYoneda k C).obj Y).rightOp.mapHomologicalComplex _).op ⋙
    HomologicalComplex.unopFunctor _ _).Additive

/-- The contravariant chain-to-cochain functor `Hom(-, Y)` preserves limits of shape `J` in the
opposite category of chain complexes, equivalently it sends colimits of shape `Jᵒᵖ` of chains to
limits of cochains. -/
instance linearYonedaFunctor_preservesLimitsOfShape {J : Type*} [Category* J]
    [HasColimitsOfShape Jᵒᵖ C] :
    PreservesLimitsOfShape J (linearYonedaFunctor (α := α) k Y) := by
  let _ : PreservesLimitsOfShape J
      (((linearYoneda k C).obj Y).rightOp.mapHomologicalComplex (ComplexShape.down α)).op :=
    preservesLimitsOfShape_op _ _
  exact inferInstanceAs (PreservesLimitsOfShape J
    ((((linearYoneda k C).obj Y).rightOp.mapHomologicalComplex _).op ⋙
      HomologicalComplex.unopFunctor _ _))

/-- The contravariant chain-to-cochain functor `Hom(-, Y)` preserves products in the opposite
category of chain complexes, equivalently it sends coproducts of chains to products of cochains. -/
instance linearYonedaFunctor_preservesLimitsOfShape_discrete {ι : Type*}
    [HasColimitsOfShape (Discrete ι) C] :
    PreservesLimitsOfShape (Discrete ι) (linearYonedaFunctor (α := α) k Y) :=
  have : HasColimitsOfShape (Discrete ι)ᵒᵖ C :=
    hasColimitsOfShape_of_equivalence (Discrete.opposite ι).symm
  inferInstance

/-- `Hom(-, Y)` takes a chain homotopy between two chain maps `φ, ψ : X ⟶ X'` to a cochain
homotopy between the two maps `Hom(X', Y) ⟶ Hom(X, Y)` obtained by precomposition. -/
noncomputable def _root_.Homotopy.linearYonedaFunctorMap {X X' : ChainComplex C α} {φ ψ : X ⟶ X'}
    (h : Homotopy φ ψ) :
    Homotopy ((linearYonedaFunctor k Y).map φ.op) ((linearYonedaFunctor k Y).map ψ.op) :=
  (((linearYoneda k C).obj Y).rightOp.mapHomotopy h).unop

/-- `Hom(-, Y)` takes a chain homotopy equivalence to a cochain homotopy equivalence in
the opposite direction, with maps given by precomposition. -/
noncomputable def _root_.HomotopyEquiv.linearYonedaFunctorMap
    {X X' : ChainComplex C α} (h : _root_.HomotopyEquiv X X') :
    _root_.HomotopyEquiv ((linearYonedaFunctor k Y).obj (op X'))
      ((linearYonedaFunctor k Y).obj (op X)) where
  hom := (linearYonedaFunctor k Y).map h.hom.op
  inv := (linearYonedaFunctor k Y).map h.inv.op
  homotopyHomInvId := by
    simpa only [← Functor.map_comp, ← op_comp] using
      (h.homotopyInvHomId.linearYonedaFunctorMap k Y).trans
        (Homotopy.ofEq ((linearYonedaFunctor k Y).map_id _))
  homotopyInvHomId := by
    simpa only [← Functor.map_comp, ← op_comp] using
      (h.homotopyHomInvId.linearYonedaFunctorMap k Y).trans
        (Homotopy.ofEq ((linearYonedaFunctor k Y).map_id _))

/-- The forward map of the induced homotopy equivalence is precomposition with `h.hom`. -/
@[simp]
lemma _root_.HomotopyEquiv.linearYonedaFunctorMap_hom
    {X X' : ChainComplex C α} (h : _root_.HomotopyEquiv X X') :
    (h.linearYonedaFunctorMap k Y).hom =
      (linearYonedaFunctor k Y).map h.hom.op := (rfl)

/-- The inverse map of the induced homotopy equivalence is precomposition with `h.inv`. -/
@[simp]
lemma _root_.HomotopyEquiv.linearYonedaFunctorMap_inv
    {X X' : ChainComplex C α} (h : _root_.HomotopyEquiv X X') :
    (h.linearYonedaFunctorMap k Y).inv =
      (linearYonedaFunctor k Y).map h.inv.op := (rfl)

/-- `Hom(-, Y)` takes a chain homotopy equivalence `φ : X ⟶ X'` to a cochain homotopy equivalence
`Hom(X', Y) ⟶ Hom(X, Y)`. -/
lemma homotopyEquivalences_linearYonedaFunctor_map {X X' : ChainComplex C α} {φ : X ⟶ X'}
    (hφ : HomologicalComplex.homotopyEquivalences _ _ φ) :
    HomologicalComplex.homotopyEquivalences _ _ ((linearYonedaFunctor k Y).map φ.op) := by
  obtain ⟨e, rfl⟩ := hφ
  exact ⟨e.linearYonedaFunctorMap k Y, e.linearYonedaFunctorMap_hom k Y⟩

/-- `Hom(-, Y)` takes a chain map that is an epimorphism in every degree to a monomorphism. -/
lemma mono_linearYonedaFunctor_map_op_of_epi_f {X X' : ChainComplex C α} (φ : X ⟶ X')
    (h : ∀ i, Epi (φ.f i)) : Mono ((linearYonedaFunctor k Y).map φ.op) := by
  refine HomologicalComplex.mono_of_mono_f _ fun i ↦ ?_
  rw [ModuleCat.mono_iff_injective]
  -- The component in degree `i` is precomposition with `φ.f i`, by definition.
  exact fun a a' he ↦ (cancel_epi (φ.f i)).1 he

/-- `Hom(-, Y)` takes two chain maps `f : X₂ ⟶ X₄` and `g : X₃ ⟶ X₄` whose descent
`X₂ ⊞ X₃ ⟶ X₄` is an epimorphism in every degree to a monomorphism
`Hom(X₄, Y) ⟶ Hom(X₂, Y) ⊞ Hom(X₃, Y)`. -/
lemma mono_biprod_lift_linearYonedaFunctor_map_op_of_epi_f {X₂ X₃ X₄ : ChainComplex C α}
    [HasBinaryBiproduct X₂ X₃] (f : X₂ ⟶ X₄) (g : X₃ ⟶ X₄)
    (h : ∀ i, Epi ((biprod.desc f g).f i)) :
    Mono (biprod.lift ((linearYonedaFunctor k Y).map f.op)
      ((linearYonedaFunctor k Y).map g.op)) := by
  have := mono_linearYonedaFunctor_map_op_of_epi_f k Y _ h
  have fac : biprod.lift ((linearYonedaFunctor k Y).map f.op) ((linearYonedaFunctor k Y).map g.op) ≫
      biprod.desc ((linearYonedaFunctor k Y).map biprod.fst.op)
        ((linearYonedaFunctor k Y).map biprod.snd.op) =
      (linearYonedaFunctor k Y).map (biprod.desc f g).op := by
    rw [biprod.lift_desc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, ← op_comp,
      ← op_comp, ← op_add, biprod.desc_eq]
  exact mono_of_mono_fac fac

/-- The functor `Hom(-, Y)` takes a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of chain
complexes which is split in each degree to a short exact sequence
`0 ⟶ Hom(X₃, Y) ⟶ Hom(X₂, Y) ⟶ Hom(X₁, Y) ⟶ 0` of cochain complexes. -/
lemma shortExact_map_linearYonedaFunctor
    [HasKernels C] [HasCokernels C] [Balanced C] {S : ShortComplex (ChainComplex C α)}
    (hS : S.ShortExact) [∀ i, IsSplitMono (S.f.f i)] :
    (S.op.map (linearYonedaFunctor k Y)).ShortExact := by
  let := Preadditive.hasEqualizers_of_hasKernels (C := C)
  let := Preadditive.hasCoequalizers_of_hasCokernels (C := C)
  have := hS.exact.hasZeroObject
  have := hS.epi_g
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  let : (HomologicalComplex.eval C (ComplexShape.down α) i).PreservesHomology := {}
  have hi := hS.exact.map (HomologicalComplex.eval C _ i)
  have := hi.hasZeroObject
  exact ((ShortComplex.Splitting.ofExactOfRetraction _ hi (retraction (S.f.f i))
    (IsSplitMono.id (S.f.f i))
    (inferInstance : Epi ((HomologicalComplex.eval C _ i).map S.g))).op.map
      ((linearYoneda k C).obj Y)).shortExact

end Preadditive

section Abelian

variable [Abelian C] [Linear k C] (Y : C)

@[simp]
lemma linearYonedaFunctor_obj (X : (ChainComplex C α)ᵒᵖ) :
    (linearYonedaFunctor k Y).obj X = X.unop.linearYonedaObj k Y := rfl

/-- The map `Hom(X', Y) ⟶ Hom(X, Y)` induced by a chain map `X ⟶ X'` is precomposition. -/
@[simp]
lemma linearYonedaFunctor_map_f_hom_apply {X X' : (ChainComplex C α)ᵒᵖ} (φ : X ⟶ X') (i : α)
    (g : (X.unop.linearYonedaObj k Y).X i) :
    dsimp% only [ChainComplex.linearYonedaObj_X, linearYoneda_obj_obj_carrier,
      linearYonedaFunctor_obj]
    ConcreteCategory.hom (X := (X.unop.linearYonedaObj k Y).X i)
      (Y := (X'.unop.linearYonedaObj k Y).X i) (((linearYonedaFunctor k Y).map φ).f i) g =
        φ.unop.f i ≫ g := rfl

/-- Precomposition with a scalar multiple of the identity is scalar multiplication on
`Hom(X, Y)`. -/
lemma _root_.ChainComplex.linearYonedaFunctor_map_smul_id {S : Type*} [CommRing S] [Linear S C]
    (X : ChainComplex C α) (r : S) :
    (linearYonedaFunctor S Y).map (r • 𝟙 X).op = r • 𝟙 (X.linearYonedaObj S Y) := by
  -- The functor's object and `linearYonedaObj` are definitionally the same Hom complex, so the
  -- components are `g ↦ (r • 𝟙) ≫ g` and `g ↦ r • g`; `simp` cannot see through this.
  ext i (g : X.X i ⟶ Y)
  exact (Linear.smul_comp _ _ _ r _ g).trans (congrArg (r • ·) (Category.id_comp g))

/-- The cochain homotopy induced by a chain homotopy `h` is precomposition with `h`. -/
@[simp]
lemma _root_.Homotopy.linearYonedaFunctorMap_hom_apply {X X' : ChainComplex C α} {φ ψ : X ⟶ X'}
    (h : Homotopy φ ψ) (i j : α) (g : (X'.linearYonedaObj k Y).X i) :
    dsimp% only [ChainComplex.linearYonedaObj_X, linearYoneda_obj_obj_carrier,
      linearYonedaFunctor_obj]
    ConcreteCategory.hom (X := (X'.linearYonedaObj k Y).X i) (Y := (X.linearYonedaObj k Y).X j)
      ((h.linearYonedaFunctorMap k Y).hom i j) g = h.hom j i ≫ g := (rfl)

/-- Postcomposition with a coefficient morphism induces a map of cochain complexes
`Hom(X, Y) ⟶ Hom(X, Z)`. -/
noncomputable def _root_.ChainComplex.linearYonedaObjMap (X : ChainComplex C α)
    {Y Z : C} (g : Y ⟶ Z) : X.linearYonedaObj k Y ⟶ X.linearYonedaObj k Z :=
  (HomologicalComplex.unopFunctor _ _).map
    ((((linearYoneda k C).map g).rightOp.mapHomologicalComplex _).app X).op

/-- The coefficient map on cochains is postcomposition. -/
@[simp↓]
lemma _root_.ChainComplex.linearYonedaObjMap_f_hom_apply (X : ChainComplex C α)
    {Y Z : C} (g : Y ⟶ Z) (i : α) (a : X.X i ⟶ Y) :
    (X.linearYonedaObjMap k g).f i a = a ≫ g := (rfl)

/-- Identity coefficient maps induce identity maps of cochain complexes. -/
@[simp]
lemma _root_.ChainComplex.linearYonedaObjMap_id (X : ChainComplex C α) (Y : C) :
    X.linearYonedaObjMap k (𝟙 Y) = 𝟙 (X.linearYonedaObj k Y) := by
  -- The coefficient map is postcomposition by definition (`linearYonedaObjMap_f_hom_apply`).
  ext i (a : X.X i ⟶ Y)
  exact Category.comp_id a

/-- Coefficient maps on cochain complexes preserve composition. -/
@[simp]
lemma _root_.ChainComplex.linearYonedaObjMap_comp (X : ChainComplex C α)
    {Y Z T : C} (g : Y ⟶ Z) (h : Z ⟶ T) :
    X.linearYonedaObjMap k (g ≫ h) = X.linearYonedaObjMap k g ≫ X.linearYonedaObjMap k h := by
  -- The coefficient maps are postcomposition by definition (`linearYonedaObjMap_f_hom_apply`).
  ext i (a : X.X i ⟶ Y)
  exact (Category.assoc a g h).symm

/-- Coefficient maps on cochain complexes are linear in the coefficient morphism: the coefficient
map of `r • g` is `r` times the coefficient map of `g`. -/
@[simp]
lemma _root_.ChainComplex.linearYonedaObjMap_smul {S : Type*} [CommRing S] [Linear S C]
    (X : ChainComplex C α) {Y Z : C} (r : S) (g : Y ⟶ Z) :
    X.linearYonedaObjMap S (r • g) = r • X.linearYonedaObjMap S g := by
  -- The coefficient maps are postcomposition by definition (`linearYonedaObjMap_f_hom_apply`).
  ext i (a : X.X i ⟶ Y)
  exact Linear.comp_smul _ _ _ a r g

/-- Coefficient maps on cochain complexes are additive in the coefficient morphism: the coefficient
map of `g + h` is the sum of the coefficient maps of `g` and `h`. -/
@[simp]
lemma _root_.ChainComplex.linearYonedaObjMap_add (X : ChainComplex C α) {Y Z : C} (g h : Y ⟶ Z) :
    X.linearYonedaObjMap k (g + h) = X.linearYonedaObjMap k g + X.linearYonedaObjMap k h := by
  -- The coefficient maps are postcomposition by definition (`linearYonedaObjMap_f_hom_apply`).
  ext i (a : X.X i ⟶ Y)
  exact Preadditive.comp_add _ _ _ a g h

/-- Coefficient maps commute with the maps induced by chain maps: postcomposing with `g : Y ⟶ Z`
and precomposing with `β : X ⟶ X'` can be done in either order. -/
@[reassoc]
lemma _root_.ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map {X X' : ChainComplex C α}
    (β : X ⟶ X') {Y Z : C} (g : Y ⟶ Z) :
    X'.linearYonedaObjMap k g ≫ (linearYonedaFunctor k Z).map β.op =
      (linearYonedaFunctor k Y).map β.op ≫ X.linearYonedaObjMap k g := by
  ext i (a : X'.X i ⟶ Y)
  -- Both components send `a` to `β ≫ a ≫ g`. They are precomposition and postcomposition by
  -- definition (`linearYonedaFunctor_map_f_hom_apply`, `linearYonedaObjMap_f_hom_apply`), but
  -- `simp` cannot split the composite: its components live in `X.linearYonedaObj k Z` and in
  -- `(linearYonedaFunctor k Z).obj (op X)`, which agree only by unfolding.
  exact (Category.assoc (β.f i) a g).symm

/-- Coefficient maps commute on cohomology with the maps induced by chain maps: postcomposing
cocycles with `g : Y ⟶ Z` and precomposing them with `β : X ⟶ X'` can be done in either order. -/
@[reassoc]
lemma _root_.ChainComplex.homologyMap_linearYonedaObjMap_comp_homologyMap_linearYonedaFunctor_map
    {X X' : ChainComplex C α} (β : X ⟶ X') {Y Z : C} (g : Y ⟶ Z) (i : α) :
    HomologicalComplex.homologyMap (X'.linearYonedaObjMap k g) i ≫
        HomologicalComplex.homologyMap ((linearYonedaFunctor k Z).map β.op) i =
      HomologicalComplex.homologyMap ((linearYonedaFunctor k Y).map β.op) i ≫
        HomologicalComplex.homologyMap (X.linearYonedaObjMap k g) i :=
  (HomologicalComplex.homologyMap_comp _ _ i).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · i)
      (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k β g)).trans
      (HomologicalComplex.homologyMap_comp _ _ i))

/-- Coefficient maps commute with the maps induced by chain maps after extending along an
embedding `e` of complex shapes: postcomposing with `g : Y ⟶ Z` and precomposing with
`β : X ⟶ X'` can be done in either order. -/
@[reassoc]
lemma _root_.ChainComplex.extendMap_linearYonedaObjMap_comp_extendMap_linearYonedaFunctor_map
    {X X' : ChainComplex C α} (β : X ⟶ X') {Y Z : C} (g : Y ⟶ Z) {ι : Type*}
    {c : ComplexShape ι} (e : (ComplexShape.up α).Embedding c) :
    HomologicalComplex.extendMap (X'.linearYonedaObjMap k g) e ≫
        HomologicalComplex.extendMap ((linearYonedaFunctor k Z).map β.op) e =
      HomologicalComplex.extendMap ((linearYonedaFunctor k Y).map β.op) e ≫
        HomologicalComplex.extendMap (X.linearYonedaObjMap k g) e :=
  (HomologicalComplex.extendMap_comp _ _ e).symm.trans
    ((congrArg (HomologicalComplex.extendMap · e)
      (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k β g)).trans
      (HomologicalComplex.extendMap_comp _ _ e))

/-- The coefficient map sends the class of a cocycle to the class of its image. -/
@[simp]
lemma _root_.ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply
    (X : ChainComplex C α) {Y Z : C} (g : Y ⟶ Z) (i : α)
    (a : (X.linearYonedaObj k Y).cycles i) :
    HomologicalComplex.homologyMap (X.linearYonedaObjMap k g) i
        ((X.linearYonedaObj k Y).homologyπ i a) =
      (X.linearYonedaObj k Z).homologyπ i
        (HomologicalComplex.cyclesMap (X.linearYonedaObjMap k g) i a) :=
  ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality _ i) a

/-- The coefficient map on cocycles is postcomposition. -/
@[simp↓]
lemma _root_.ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply
    (X : ChainComplex C α) {Y Z : C} (g : Y ⟶ Z) (i : α)
    (a : (X.linearYonedaObj k Y).cycles i) :
    (X.linearYonedaObj k Z).iCycles i
        (HomologicalComplex.cyclesMap (X.linearYonedaObjMap k g) i a) =
      (X.linearYonedaObj k Y).iCycles i a ≫ g :=
  (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i _ i) a).trans
    (X.linearYonedaObjMap_f_hom_apply k g i _)

/-- The identity of a chain complex `X` induces the identity on the cohomology of `Hom(X, Y)`.
The map is typed between `linearYonedaObj` complexes, as in the statements downstream that
`rw` with it; the identity morphism's type is matched only up to unfolding
`linearYonedaFunctor`. -/
lemma _root_.ChainComplex.homologyMap_linearYonedaFunctor_map_id (X : ChainComplex C α) (i : α) :
    HomologicalComplex.homologyMap (K := X.linearYonedaObj k Y) (L := X.linearYonedaObj k Y)
      ((linearYonedaFunctor k Y).map (𝟙 X).op) i = 𝟙 _ := by
  rw [op_id, CategoryTheory.Functor.map_id]
  exact HomologicalComplex.homologyMap_id _ _

section Elementwise

variable {k Y} {X : ChainComplex C α}

/-- The differential of `Hom(X, Y)` is precomposition with the differential of `X`. -/
lemma linearYonedaObj_d_apply (i j : α) (g : (X.linearYonedaObj k Y).X i) :
    (X.linearYonedaObj k Y).d i j g = X.d j i ≫ g :=
  rfl

/-- A cocycle `a` of `Hom(X, Y)` vanishes on boundaries: `a ∘ d` is the zero of the module
`(X.linearYonedaObj k Y).X j`. -/
lemma d_comp_linearYonedaObj_iCycles (i j : α) (a : (X.linearYonedaObj k Y).cycles i) :
    X.d j i ≫ (X.linearYonedaObj k Y).iCycles i a = (0 : (X.linearYonedaObj k Y).X j) :=
  ConcreteCategory.congr_hom ((X.linearYonedaObj k Y).iCycles_d i j) a

/-- The coboundary of a cochain `g` of `Hom(X, Y)` is `g ∘ d`. -/
lemma linearYonedaObj_iCycles_toCycles_apply (i j : α) (g : (X.linearYonedaObj k Y).X i) :
    (X.linearYonedaObj k Y).iCycles j ((X.linearYonedaObj k Y).toCycles i j g) = X.d j i ≫ g :=
  ConcreteCategory.congr_hom ((X.linearYonedaObj k Y).toCycles_i i j) g

/-- A coboundary of `Hom(X, Y)` has zero cohomology class. -/
lemma linearYonedaObj_homologyπ_toCycles_apply (i j : α) (g : (X.linearYonedaObj k Y).X i) :
    (X.linearYonedaObj k Y).homologyπ j ((X.linearYonedaObj k Y).toCycles i j g) = 0 :=
  ConcreteCategory.congr_hom ((X.linearYonedaObj k Y).toCycles_comp_homologyπ i j) g

/-- The map on cohomology `H(Hom(X, Y)) ⟶ H(Hom(X', Y))` induced by a chain map `f : X' ⟶ X`
sends the class of a cocycle to the class of its image in the cocycles of `Hom(X', Y)`. -/
lemma homologyMap_linearYonedaFunctor_map_homologyπ_apply {X' : ChainComplex C α} (f : X' ⟶ X)
    (i : α) (a : (X.linearYonedaObj k Y).cycles i) :
    HomologicalComplex.homologyMap (K := X.linearYonedaObj k Y) (L := X'.linearYonedaObj k Y)
        ((linearYonedaFunctor k Y).map f.op) i ((X.linearYonedaObj k Y).homologyπ i a) =
      (X'.linearYonedaObj k Y).homologyπ i
        (HomologicalComplex.cyclesMap (K := X.linearYonedaObj k Y) (L := X'.linearYonedaObj k Y)
          ((linearYonedaFunctor k Y).map f.op) i a) :=
  ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality _ i) a

/-- The map on cohomology `H(Hom(-, Y))` induced by a composite of chain maps `f : X'' ⟶ X'` and
`g : X' ⟶ X` is the composite of the induced maps, evaluated at a class. -/
lemma homologyMap_linearYonedaFunctor_map_comp_apply {X' X'' : ChainComplex C α} (f : X'' ⟶ X')
    (g : X' ⟶ X) (i : α) (a : (X.linearYonedaObj k Y).homology i) :
    HomologicalComplex.homologyMap (K := X.linearYonedaObj k Y) (L := X''.linearYonedaObj k Y)
        ((linearYonedaFunctor k Y).map (f ≫ g).op) i a =
      HomologicalComplex.homologyMap (K := X'.linearYonedaObj k Y) (L := X''.linearYonedaObj k Y)
        ((linearYonedaFunctor k Y).map f.op) i
        (HomologicalComplex.homologyMap (K := X.linearYonedaObj k Y)
          (L := X'.linearYonedaObj k Y) ((linearYonedaFunctor k Y).map g.op) i a) := by
  rw [op_comp, Functor.map_comp]
  exact ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
    (K := X.linearYonedaObj k Y) (L := X'.linearYonedaObj k Y) (M := X''.linearYonedaObj k Y)
    ((linearYonedaFunctor k Y).map g.op) ((linearYonedaFunctor k Y).map f.op) i) a

/-- The map on cocycles `Z(Hom(X, Y)) ⟶ Z(Hom(X', Y))` induced by a chain map `f : X' ⟶ X` is
precomposition with `f`. -/
lemma iCycles_cyclesMap_linearYonedaFunctor_map_apply {X' : ChainComplex C α} (f : X' ⟶ X)
    (i : α) (a : (X.linearYonedaObj k Y).cycles i) :
    (X'.linearYonedaObj k Y).iCycles i
        (HomologicalComplex.cyclesMap (K := X.linearYonedaObj k Y) (L := X'.linearYonedaObj k Y)
          ((linearYonedaFunctor k Y).map f.op) i a) =
      f.f i ≫ (X.linearYonedaObj k Y).iCycles i a :=
  ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i _ i) a

end Elementwise

section CoefficientSequence

/-- For a chain complex `X`, the covariant functor `Y ↦ Hom(X, Y)` from the coefficient category to
cochain complexes of `k`-modules. Its action on morphisms is postcomposition. -/
-- `@[expose]` is mandated by the module system, as for `linearYonedaFunctor`: without it `map`
-- cannot be characterised at all, since `linearYonedaObjFunctorMap_app` and the `simps` lemmas only
-- typecheck once `obj` unfolds to `X.linearYonedaObj k Y`, and an exported statement may unfold
-- only exposed definitions. Downstream, the terms of `S.map (X.linearYonedaObjFunctor k)` must be
-- the singular cochain complexes with coefficients in the terms of `S`, for the same reason.
@[expose, simps]
noncomputable def _root_.ChainComplex.linearYonedaObjFunctor (X : ChainComplex C α) :
    C ⥤ CochainComplex (ModuleCat k) α where
  obj Y := X.linearYonedaObj k Y
  map g := X.linearYonedaObjMap k g
  map_id Y := X.linearYonedaObjMap_id k Y
  map_comp g h := X.linearYonedaObjMap_comp k g h

instance _root_.ChainComplex.linearYonedaObjFunctor_additive (X : ChainComplex C α) :
    (X.linearYonedaObjFunctor k).Additive where
  map_add {_ _ g h} := X.linearYonedaObjMap_add k g h

/-- For a commutative ring `S`, the functor `Y ↦ Hom(X, Y)` to cochain complexes of `S`-modules is
`S`-linear. -/
instance _root_.ChainComplex.linearYonedaObjFunctor_linear {S : Type*} [CommRing S] [Linear S C]
    (X : ChainComplex C α) : (X.linearYonedaObjFunctor S).Linear S where
  map_smul g r := X.linearYonedaObjMap_smul r g

/-- A chain map `β : X ⟶ X'` induces, by precomposition, a natural transformation from
`Hom(X', -)` to `Hom(X, -)`. -/
noncomputable def _root_.ChainComplex.linearYonedaObjFunctorMap {X X' : ChainComplex C α}
    (β : X ⟶ X') : X'.linearYonedaObjFunctor k ⟶ X.linearYonedaObjFunctor k where
  app Y := (linearYonedaFunctor k Y).map β.op
  naturality _ _ g := X.linearYonedaObjMap_comp_linearYonedaFunctor_map k β g

@[simp]
lemma _root_.ChainComplex.linearYonedaObjFunctorMap_app {X X' : ChainComplex C α} (β : X ⟶ X')
    (Y : C) :
    (ChainComplex.linearYonedaObjFunctorMap k β).app Y = (linearYonedaFunctor k Y).map β.op :=
  (rfl)

/-- If every term of the chain complex `X` is projective, then `Hom(X, -)` takes a short exact
sequence `0 ⟶ Y₁ ⟶ Y₂ ⟶ Y₃ ⟶ 0` of coefficients to a short exact sequence of cochain complexes
`0 ⟶ Hom(X, Y₁) ⟶ Hom(X, Y₂) ⟶ Hom(X, Y₃) ⟶ 0`. -/
lemma _root_.ChainComplex.shortExact_map_linearYonedaObjFunctor (X : ChainComplex C α)
    [∀ i, Projective (X.X i)] {S : ShortComplex C} (hS : S.ShortExact) :
    (S.map (X.linearYonedaObjFunctor k)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro (a : X.X i ⟶ S.X₂) (ha : a ≫ S.g = 0)
    exact ⟨hS.exact.lift a ha, hS.exact.lift_f a ha⟩
  · rw [ModuleCat.mono_iff_injective]
    intro (a : X.X i ⟶ S.X₁) (b : X.X i ⟶ S.X₁) (h : a ≫ S.f = b ≫ S.f)
    exact (cancel_mono S.f).1 h
  · rw [ModuleCat.epi_iff_surjective]
    intro (a : X.X i ⟶ S.X₃)
    exact ⟨Projective.factorThru a S.g, Projective.factorThru_comp a S.g⟩

end CoefficientSequence

section Lift

variable {X : _root_.ChainComplex C α} [∀ i, Projective (X.X i)] {S : ShortComplex C}
  (hS : S.ShortExact)

/-- **Cochain representatives of the connecting morphism of a coefficient sequence.** Let
`0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be a short exact sequence of coefficients and `X` a chain complex with
projective terms. If the cocycle `z` of `Hom(X, M₁)` in degree `p'` represents the image of
`x ∈ Hᵖ(Hom(X, M₃))` under the connecting morphism, where `p + 1 = p'`, then `x` is represented by
a cocycle `a` which lifts to a cochain `φ : X_p ⟶ M₂` whose coboundary is `z` followed by
`M₁ ⟶ M₂`, on the nose. -/
lemma exists_d_comp_eq_of_δ_eq (p p' : α) (hp : p + 1 = p')
    (x : (X.linearYonedaObj k S.X₃).homology p) (z : (X.linearYonedaObj k S.X₁).cycles p')
    (hz : (X.linearYonedaObj k S.X₁).homologyπ p' z =
      (X.shortExact_map_linearYonedaObjFunctor k hS).δ p p' hp x) :
    ∃ (φ : X.X p ⟶ S.X₂) (a : (X.linearYonedaObj k S.X₃).cycles p),
      X.d p' p ≫ φ = (X.linearYonedaObj k S.X₁).iCycles p' z ≫ S.f ∧
        φ ≫ S.g = (X.linearYonedaObj k S.X₃).iCycles p a ∧
          (X.linearYonedaObj k S.X₃).homologyπ p a = x := by
  obtain ⟨φ, a, hφ, ha, hx⟩ :=
    (X.shortExact_map_linearYonedaObjFunctor k hS).moduleCat_exists_d_eq_of_δ_eq p p' hp x z
      hz.symm
  -- The maps of the coefficient sequence of cochain complexes are postcomposition.
  refine ⟨φ, a, ?_, ?_, hx⟩
  · exact hφ.trans (X.linearYonedaObjMap_f_hom_apply k S.f p' _)
  · exact (X.linearYonedaObjMap_f_hom_apply k S.g p φ).symm.trans ha

end Lift

end Abelian

section Single

variable [Abelian C] [Linear k C] (X Y : C)

/-- `Hom(-, Y)` sends the chain complex with `X` in degree zero to the cochain complex with the
module `Hom(X, Y)` in degree zero. -/
noncomputable def linearYonedaObjSingle₀Iso :
    ((_root_.ChainComplex.single₀ C).obj X).linearYonedaObj k Y ≅
      (CochainComplex.single₀ (ModuleCat.{v} k)).obj (ModuleCat.of k (X ⟶ Y)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun
      | 0 => ((linearYoneda k C).obj Y).mapIso
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 X).symm.op ≪≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 _).symm
      | n + 1 => IsZero.iso
          (((linearYoneda k C).obj Y).map_isZero
            (HomologicalComplex.isZero_single_obj_X _ 0 X (n + 1) n.succ_ne_zero).op)
          (HomologicalComplex.isZero_single_obj_X _ 0 _ (n + 1) n.succ_ne_zero))
    (fun i j hij ↦ (HomologicalComplex.isZero_single_obj_X _ 0 _ j (by
      simp only [ComplexShape.up_Rel] at hij; omega)).eq_of_tgt _ _)

/-- In degree zero, the comparison `Hom(X[0], Y) ≅ Hom(X, Y)[0]` sends a morphism out of the
degree-zero term of `X[0]` to its composite with the identification of `X` with that term. -/
lemma linearYonedaObjSingle₀Iso_hom_f_zero_apply
    (g : (((_root_.ChainComplex.single₀ C).obj X).linearYonedaObj k Y).X 0) :
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (ModuleCat.of k (X ⟶ Y))).hom
        ((linearYonedaObjSingle₀Iso k X Y).hom.f 0 g) =
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 X).inv ≫ g :=
  -- This is the degree-zero component of the definition, followed by `singleObjXSelf`.
  (rfl)

end Single

section Exactness

variable [Abelian C] [Linear k C]

/-- The complex `Hom(K, Y)` is exact in degree `i` exactly when every morphism `Kᵢ ⟶ Y` killed by
the differential `Kₕ ⟶ Kᵢ` factors through the differential `Kᵢ ⟶ Kⱼ`, where `j + 1 = i` and
`i + 1 = h`. -/
theorem _root_.ChainComplex.exactAt_linearYonedaObj_iff (K : _root_.ChainComplex C α) (Y : C)
    {j i h : α} (hji : j + 1 = i) (hih : i + 1 = h) :
    (K.linearYonedaObj k Y).ExactAt i ↔
      ∀ f : K.X i ⟶ Y, K.d h i ≫ f = 0 → ∃ g : K.X j ⟶ Y, K.d i j ≫ g = f := by
  rw [HomologicalComplex.exactAt_iff' _ j i h ((ComplexShape.up α).prev_eq' hji)
    ((ComplexShape.up α).next_eq' hih), ShortComplex.moduleCat_exact_iff]
  -- The differentials of `Hom(K, Y)` are precomposition with those of `K`
  -- (`ChainComplex.linearYonedaObj_d`), so both sides are the same statement.
  rfl

variable (K : _root_.ChainComplex C ℕ) (Y : C)

/-- The complex `Hom(K, Y)` is exact in degree `0` exactly when every morphism `K₀ ⟶ Y` killed by
the differential `K₁ ⟶ K₀` is zero. -/
theorem _root_.ChainComplex.exactAt_linearYonedaObj_zero_iff :
    (K.linearYonedaObj k Y).ExactAt 0 ↔ ∀ f : K.X 0 ⟶ Y, K.d 1 0 ≫ f = 0 → f = 0 := by
  rw [HomologicalComplex.exactAt_iff' _ 0 0 1 CochainComplex.prev_nat_zero (by simp),
    ShortComplex.moduleCat_exact_iff]
  have h00 : (K.linearYonedaObj k Y).d 0 0 = 0 :=
    HomologicalComplex.shape _ 0 0 (Nat.succ_ne_zero 0)
  -- The elements of `Hom(K, Y)` in degree `0` are the morphisms `K₀ ⟶ Y`, and the zero element
  -- of `ModuleCat.of k (K₀ ⟶ Y)` is the zero morphism; `exact` uses this identification.
  refine forall_congr' fun f ↦ imp_congr Iff.rfl ⟨fun ⟨x, hx⟩ ↦ ?_, fun hf ↦ ⟨0, ?_⟩⟩
  · have h : f = 0 := by simpa [h00] using hx.symm
    exact h
  · subst hf
    exact map_zero _

/-- The complex `Hom(K, Y)` is exact in degree `n + 1` exactly when every morphism `Kₙ₊₁ ⟶ Y`
killed by the differential `Kₙ₊₂ ⟶ Kₙ₊₁` factors through the differential `Kₙ₊₁ ⟶ Kₙ`. -/
theorem _root_.ChainComplex.exactAt_linearYonedaObj_succ_iff (n : ℕ) :
    (K.linearYonedaObj k Y).ExactAt (n + 1) ↔
      ∀ f : K.X (n + 1) ⟶ Y, K.d (n + 2) (n + 1) ≫ f = 0 →
        ∃ g : K.X n ⟶ Y, K.d (n + 1) n ≫ g = f :=
  K.exactAt_linearYonedaObj_iff k Y rfl rfl

end Exactness

section Scalar

variable {k} [Abelian C] {S : Type*} [CommRing S] [Linear S C] {Y : C}

/-- **A scalar acting invertibly on the coefficients acts invertibly on cohomology.** If `r • 𝟙 Y`
is an isomorphism, then multiplication by `r` on the cohomology of `Hom(X, Y)` is bijective: it is
the map induced by the coefficient map `r • 𝟙 Y`. -/
theorem _root_.ChainComplex.bijective_smul_homology_linearYonedaObj (X : _root_.ChainComplex C α)
    (i : α) {r : S} (hr : IsIso (r • 𝟙 Y)) :
    Function.Bijective (fun x : (X.linearYonedaObj S Y).homology i ↦ r • x) := by
  have h : HomologicalComplex.homologyMap (X.linearYonedaObjMap S (r • 𝟙 Y)) i = r • 𝟙 _ := by
    rw [_root_.ChainComplex.linearYonedaObjMap_smul, _root_.ChainComplex.linearYonedaObjMap_id,
      HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id]
  have hiso : IsIso (HomologicalComplex.homologyMap (X.linearYonedaObjMap S (r • 𝟙 Y)) i) :=
    Functor.map_isIso (X.linearYonedaObjFunctor S ⋙ HomologicalComplex.homologyFunctor _ _ i)
      (r • 𝟙 Y)
  rw [h] at hiso
  simpa only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.coe_smul, LinearMap.id_coe,
    Pi.smul_def, id_eq] using
    ConcreteCategory.bijective_of_isIso (r • 𝟙 ((X.linearYonedaObj S Y).homology i))

/-- **Cohomology with uniquely divisible coefficients has no torsion.** If multiplication by every
positive integer is an automorphism of `Y`, then every class of finite additive order in the
cohomology of `Hom(X, Y)` vanishes. -/
theorem _root_.ChainComplex.eq_zero_of_isOfFinAddOrder_homology_linearYonedaObj
    (hY : ∀ m : ℕ, m ≠ 0 → IsIso ((m : S) • 𝟙 Y)) (X : _root_.ChainComplex C α) {i : α}
    {x : (X.linearYonedaObj S Y).homology i} (hx : IsOfFinAddOrder x) : x = 0 := by
  obtain ⟨m, hm, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hx
  refine (X.bijective_smul_homology_linearYonedaObj i (hY m hm.ne')).1 ?_
  simp only [smul_zero, Nat.cast_smul_eq_nsmul, hmx]

end Scalar

end TauCeti.ChainComplex
