/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.Augmented
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Freely adjoining a bottom vertex to a finite ordinal

Adjoining a new least vertex gives a functor from the augmented simplex category
to the category of bottom-preserving simplex maps. It is left adjoint to the
forgetful functor. The hom equivalence restricts a bottom-preserving map to the
old vertices; its inverse extends an arbitrary monotone map by sending the new
bottom vertex to zero.

The unit inserts a bottom vertex, and the counit identifies the new bottom with
the old one. Thus this adjunction is a concrete finite-ordinal model of the
generating adjunction of the walking adjunction. In particular, repeated
application of its monad to the empty ordinal gives the ordinals of every finite
cardinality, including zero.

The same construction restricts to top-preserving maps. Adjoining a new least vertex to
`⦋n⦌` in `Δ_⊤` gives `⦋n + 1⦌` in the category `Δ_∂` of endpoint-preserving maps, and this
functor `TauCeti.SimplexCategory.TopPreserving.adjoinBot` is left adjoint to forgetting
bottom preservation. Repeated application of its comonad to the one-vertex interval gives
every finite interval. This is a second finite-ordinal model of the generating adjunction,
in which the paths from the target of the left adjoint back to its source become functors
to `Δ_⊤`.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory of
  monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

open CategoryTheory Simplicial
open SimplexCategory

namespace TauCeti.AugmentedSimplexCategory

open _root_.AugmentedSimplexCategory TauCeti.SimplexCategory

/-- Freely adjoin a bottom vertex to a finite ordinal. Its body is exposed so
the cardinalities indexing the underlying order maps compute. -/
@[expose]
def adjoinBot : AugmentedSimplexCategory ⥤ BotPreserving where
  obj X := BotPreserving.mk X.card
  map f := BotPreserving.homMk (Hom.mk {
    toFun := Fin.cases 0 (fun i ↦ (toOrderHom f i).succ)
    monotone' := by
      intro i j hij
      induction i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (Fin.succ_ne_zero i (le_antisymm hij (Fin.zero_le _))).elim
        | succ j => exact Fin.succ_le_succ_iff.mpr ((toOrderHom f).monotone
            (Fin.succ_le_succ_iff.mp hij)) }) rfl
  map_id X := by
    apply BotPreserving.hom_ext'
    ext i : 2
    induction i using Fin.cases <;> simp [toOrderHom_id]
  map_comp f g := by
    apply BotPreserving.hom_ext'
    ext i : 2
    induction i using Fin.cases <;> simp [toOrderHom_comp]

@[simp]
theorem _root_.AugmentedSimplexCategory.adjoinBot_obj (X : AugmentedSimplexCategory) :
    adjoinBot.obj X = BotPreserving.mk X.card := (rfl)

@[simp]
theorem adjoinBot_map_succ {X Y : AugmentedSimplexCategory} (f : X ⟶ Y)
    (i : Fin X.card) :
    (adjoinBot.map f).hom.toOrderHom i.succ = (toOrderHom f i).succ := (rfl)

/-- Adjoining a bottom vertex shifts the index of a nonempty coface by one. -/
@[simp]
theorem adjoinBot_map_δ {n : ℕ} (i : Fin (n + 2)) :
    adjoinBot.map (X := .of ⦋n⦌) (Y := .of ⦋n + 1⦌) (SimplexCategory.δ i) =
      BotPreserving.δ i := by
  apply BotPreserving.hom_ext'
  ext j : 2
  induction j using Fin.cases with
  | zero =>
    -- Extended rewriting sees the common endpoint type through the ordinal wrappers.
    erw [BotPreserving.hom_toOrderHom_zero, BotPreserving.hom_toOrderHom_zero]
  | succ j =>
    -- Extended rewriting reduces the coerced map via WithInitial.down in toOrderHom_of.
    erw [adjoinBot_map_succ, toOrderHom_of, SimplexCategory.toOrderHom_δ_apply,
      BotPreserving.δ_hom, SimplexCategory.toOrderHom_δ_apply]
    exact (Fin.succ_succAbove_succ i j).symm

/-- Adjoining a bottom vertex shifts the index of a nonempty codegeneracy by one. -/
@[simp]
theorem adjoinBot_map_σ {n : ℕ} (i : Fin (n + 1)) :
    adjoinBot.map (X := .of ⦋n + 1⦌) (Y := .of ⦋n⦌) (SimplexCategory.σ i) =
      BotPreserving.σ i.succ := by
  apply BotPreserving.hom_ext'
  ext j : 2
  induction j using Fin.cases with
  | zero =>
    -- Extended rewriting sees the common endpoint type through the ordinal wrappers.
    erw [BotPreserving.hom_toOrderHom_zero, BotPreserving.hom_toOrderHom_zero]
  | succ j =>
    -- Extended rewriting reduces the coerced map via WithInitial.down in toOrderHom_of.
    erw [adjoinBot_map_succ, toOrderHom_of, SimplexCategory.toOrderHom_σ_apply,
      BotPreserving.σ_hom, SimplexCategory.toOrderHom_σ_apply]
    exact (Fin.succ_predAbove_succ i j).symm

/-- Forget the condition that a simplex map preserves its least vertex. Its body is
exposed so underlying ordinals compute in dependent morphism types. -/
@[expose]
def forgetBot : BotPreserving ⥤ AugmentedSimplexCategory :=
  wideSubcategoryInclusion _ ⋙ inclusion

@[simp]
theorem forgetBot_obj (X : BotPreserving) : forgetBot.obj X = .of X.obj := (rfl)

@[simp]
theorem forgetBot_map_toOrderHom {X Y : BotPreserving} (f : X ⟶ Y) :
    toOrderHom (forgetBot.map f) = f.hom.toOrderHom :=
  toOrderHom_inclusion_map f.hom

/-- Adjoining and then forgetting a bottom vertex shifts a coface by one. -/
theorem adjoinBot_forgetBot_map_δ {n : ℕ} (i : Fin (n + 2)) :
    (adjoinBot ⋙ forgetBot).map (X := .of ⦋n⦌) (Y := .of ⦋n + 1⦌)
      (SimplexCategory.δ i) = inclusion.map (SimplexCategory.δ i.succ) := by
  dsimp only [Functor.comp_map]
  rw [adjoinBot_map_δ]
  -- Forgetting bottom preservation applies inclusion to the underlying simplex map.
  exact congrArg inclusion.map (BotPreserving.δ_hom i)

/-- Adjoining and then forgetting a bottom vertex shifts a codegeneracy by one. -/
theorem adjoinBot_forgetBot_map_σ {n : ℕ} (i : Fin (n + 1)) :
    (adjoinBot ⋙ forgetBot).map (X := .of ⦋n + 1⦌) (Y := .of ⦋n⦌)
      (SimplexCategory.σ i) = inclusion.map (SimplexCategory.σ i.succ) := by
  dsimp only [Functor.comp_map]
  rw [adjoinBot_map_σ]
  -- Forgetting bottom preservation applies inclusion to the underlying simplex map.
  exact congrArg inclusion.map (BotPreserving.σ_hom i.succ)

private def _root_.AugmentedSimplexCategory.unitApp : (X : AugmentedSimplexCategory) →
    X ⟶ forgetBot.obj (adjoinBot.obj X)
  | .star => WithInitial.starInitial.to _
  | .of X => Hom.mk (Fin.succOrderEmb (X.len + 1)).toOrderHom

private theorem _root_.AugmentedSimplexCategory.unitApp_apply
    (X : AugmentedSimplexCategory) (i : Fin X.card) :
    toOrderHom (unitApp X) i = i.succ := by
  cases X with
  | star => exact i.elim0
  | of X =>
    dsimp only [unitApp]
    erw [toOrderHom_of]
    rfl

private def counitApp (Y : BotPreserving) : adjoinBot.obj (forgetBot.obj Y) ⟶ Y :=
  BotPreserving.σ (n := Y.obj.len) 0

private theorem counitApp_succ (Y : BotPreserving) (i : Fin (Y.obj.len + 1)) :
    (counitApp Y).hom.toOrderHom i.succ = i := by
  dsimp only [counitApp]
  erw [BotPreserving.σ_hom]
  exact Fin.predAbove_zero_succ

/-- The natural inclusion into the ordinal with a new bottom vertex. -/
private def adjoinBotUnit : 𝟭 AugmentedSimplexCategory ⟶ adjoinBot ⋙ forgetBot where
  app := unitApp
  naturality {X Y} f := by
    apply _root_.AugmentedSimplexCategory.hom_ext
    ext i : 2
    simp only [Functor.id_map, Functor.comp_map, toOrderHom_comp,
      forgetBot_map_toOrderHom]
    -- Evaluate the two bundled composites before rewriting successor vertices.
    change toOrderHom (unitApp Y) (toOrderHom f i) =
      (adjoinBot.map f).hom.toOrderHom (toOrderHom (unitApp X) i)
    rw [unitApp_apply, unitApp_apply]
    exact (adjoinBot_map_succ f i).symm

/-- The natural collapse identifying the newly adjoined bottom with the old bottom. -/
private def adjoinBotCounit : forgetBot ⋙ adjoinBot ⟶ 𝟭 BotPreserving where
  app := counitApp
  naturality {X Y} f := by
    apply BotPreserving.hom_ext'
    ext i : 2
    simp only [Functor.comp_map, Functor.id_map, WideSubcategory.comp_def,
      comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    induction i using Fin.cases with
    | zero => simp only [BotPreserving.hom_toOrderHom_zero]
    | succ i =>
      erw [adjoinBot_map_succ, counitApp_succ, forgetBot_map_toOrderHom]
      exact congrArg f.hom.toOrderHom (counitApp_succ X i).symm

/-- Freely adjoining a bottom vertex is left adjoint to forgetting it. -/
def adjoinBotAdjunction : adjoinBot ⊣ forgetBot :=
  Adjunction.mkOfUnitCounit {
    unit := adjoinBotUnit
    counit := adjoinBotCounit
    left_triangle := by
      apply NatTrans.ext
      funext X
      -- Compute the functor-category coherence before evaluating the simplex maps.
      change adjoinBot.map (unitApp X) ≫ (𝟙 _ ≫ counitApp (adjoinBot.obj X)) = 𝟙 _
      rw [Category.id_comp]
      apply BotPreserving.hom_ext'
      ext i : 2
      simp only [WideSubcategory.comp_def, comp_toOrderHom, WideSubcategory.id_def,
        id_toOrderHom, OrderHom.comp_coe, Function.comp_apply, OrderHom.id_coe, id_eq]
      induction i using Fin.cases with
      | zero => simp only [BotPreserving.hom_toOrderHom_zero]
      | succ i =>
        erw [adjoinBot_map_succ, unitApp_apply]
        exact counitApp_succ (adjoinBot.obj X) i.succ
    right_triangle := by
      apply NatTrans.ext
      funext X
      -- The associator of functor composition is the identity at every object.
      change unitApp (forgetBot.obj X) ≫ (𝟙 _ ≫ forgetBot.map (counitApp X)) = 𝟙 _
      rw [Category.id_comp]
      apply _root_.AugmentedSimplexCategory.hom_ext
      ext i : 2
      simp only [toOrderHom_comp, toOrderHom_id, OrderHom.id_coe, id_eq,
        forgetBot_map_toOrderHom]
      -- Reduce composition of order maps without unfolding the unit or counit.
      change (counitApp X).hom.toOrderHom (toOrderHom (unitApp (forgetBot.obj X)) i) = i
      rw [unitApp_apply]
      exact counitApp_succ X i }

/-- The unit embeds each old vertex immediately above the new bottom. -/
@[simp]
theorem _root_.AugmentedSimplexCategory.adjoinBotAdjunction_unit_app
    (X : AugmentedSimplexCategory) (i : Fin X.card) :
    toOrderHom (X := X) (Y := forgetBot.obj (adjoinBot.obj X))
      (adjoinBotAdjunction.unit.app X) i = i.succ :=
  unitApp_apply X i

/-- The counit fixes the old vertices, undoing their successor indexing. -/
@[simp]
theorem adjoinBotAdjunction_counit_app_succ (Y : BotPreserving)
    (i : Fin (Y.obj.len + 1)) :
    (adjoinBotAdjunction.counit.app Y).hom.toOrderHom i.succ = i :=
  counitApp_succ Y i

/-- Restriction along the unit simply removes the newly adjoined bottom vertex. -/
@[simp]
theorem _root_.AugmentedSimplexCategory.adjoinBotAdjunction_homEquiv_apply
    (X : AugmentedSimplexCategory)
    (Y : BotPreserving) (f : adjoinBot.obj X ⟶ Y) (i : Fin X.card) :
    toOrderHom (adjoinBotAdjunction.homEquiv X Y f) i = f.hom.toOrderHom i.succ := by
  rw [Adjunction.homEquiv_unit, toOrderHom_comp, forgetBot_map_toOrderHom]
  -- Evaluate composition of bundled order maps before applying the unit formula.
  change f.hom.toOrderHom (toOrderHom (adjoinBotAdjunction.unit.app X) i) = _
  exact congrArg f.hom.toOrderHom (adjoinBotAdjunction_unit_app X i)

/-- On old vertices the inverse hom equivalence is the original monotone map. -/
@[simp]
theorem _root_.AugmentedSimplexCategory.adjoinBotAdjunction_homEquiv_symm_apply_succ
    (X : AugmentedSimplexCategory)
    (Y : BotPreserving) (f : X ⟶ forgetBot.obj Y) (i : Fin X.card) :
    ((adjoinBotAdjunction.homEquiv X Y).symm f).hom.toOrderHom i.succ = toOrderHom f i := by
  rw [Adjunction.homEquiv_counit, WideSubcategory.comp_def, comp_toOrderHom]
  -- Evaluate the composite before using the two characteristic formulas.
  change (adjoinBotAdjunction.counit.app Y).hom.toOrderHom
    ((adjoinBot.map f).hom.toOrderHom i.succ) = _
  rw [adjoinBot_map_succ]
  exact adjoinBotAdjunction_counit_app_succ Y (toOrderHom f i)

/-- On a nonempty ordinal, the unit is the initial coface. -/
@[simp]
theorem adjoinBotAdjunction_unit_app_of (n : ℕ) :
    adjoinBotAdjunction.unit.app (.of ⦋n⦌) = inclusion.map (SimplexCategory.δ 0) := by
  apply _root_.AugmentedSimplexCategory.hom_ext
  ext i : 2
  erw [adjoinBotAdjunction_unit_app]

/-- Applying the bottom monad to the unit at the empty ordinal gives the final coface. -/
theorem adjoinBot_forgetBot_map_unit_app_star :
    (adjoinBot ⋙ forgetBot).map (adjoinBotAdjunction.unit.app .star) =
      inclusion.map (SimplexCategory.δ (1 : Fin 2)) := by
  apply _root_.AugmentedSimplexCategory.hom_ext
  ext i : 2
  fin_cases i
  simp only [Functor.comp_map, forgetBot_map_toOrderHom]
  -- The source is a singleton. Unfold its endpoint wrapper to use bottom preservation.
  erw [BotPreserving.hom_toOrderHom_zero, toOrderHom_inclusion_map, toOrderHom_δ_apply]
  -- Expose the concrete vertex types hidden by the endpoint-category objects.
  change (0 : Fin 2) = (1 : Fin 2).succAbove (0 : Fin 1)
  decide

/-- The counit is the first degeneracy, identifying the first two vertices. -/
@[simp]
theorem adjoinBotAdjunction_counit_app_mk (n : ℕ) :
    adjoinBotAdjunction.counit.app (BotPreserving.mk n) = BotPreserving.σ 0 := (rfl)

/-- Iterating the monad on the empty ordinal gives the ordinal with `n` elements. -/
@[simp]
theorem iterate_adjoinBot_forgetBot_obj_star (n : ℕ) :
    ((adjoinBot ⋙ forgetBot).obj)^[n] .star = ofCard n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    cases n <;> rfl

/-- The two unit insertions into a one-element ordinal are distinct. -/
theorem adjoinBotAdjunction_unit_app_ne_map_unit :
    adjoinBotAdjunction.unit.app ((adjoinBot ⋙ forgetBot).obj .star) ≠
      (adjoinBot ⋙ forgetBot).map (adjoinBotAdjunction.unit.app .star) := by
  intro h
  have hi := congrArg
    (fun f : (.of ⦋0⦌ : AugmentedSimplexCategory) ⟶ .of ⦋1⦌ ↦ toOrderHom f (0 : Fin 1)) h
  erw [adjoinBotAdjunction_unit_app] at hi
  simp only [Functor.comp_map] at hi
  erw [forgetBot_map_toOrderHom, BotPreserving.hom_toOrderHom_zero] at hi
  exact (by decide : (0 : Fin 1).succ ≠ (0 : Fin 2)) hi

end TauCeti.AugmentedSimplexCategory

namespace TauCeti.SimplexCategory

open _root_.AugmentedSimplexCategory (inclusion toOrderHom_inclusion_map)

namespace EndpointPreserving

/-- Forget that an endpoint-preserving simplex map preserves the least vertex. -/
@[expose]
def forgetBot : EndpointPreserving ⥤ TopPreserving where
  obj X := ⟨X.obj⟩
  map f := ⟨f.hom, ((preservesEndpoints_iff _).1 f.property).2⟩

@[simp]
theorem forgetBot_obj (X : EndpointPreserving) : (forgetBot.obj X).obj = X.obj := (rfl)

@[simp]
theorem forgetBot_map_hom {X Y : EndpointPreserving} (f : X ⟶ Y) :
    (forgetBot.map f).hom = f.hom := (rfl)

/-- Forgetting bottom preservation keeps each degeneracy. -/
@[simp]
theorem forgetBot_map_σ {n : ℕ} (i : Fin (n + 1)) : forgetBot.map (σ i) = TopPreserving.σ i :=
  WideSubcategory.hom_ext _ (by rw [forgetBot_map_hom, σ_hom, TopPreserving.σ_hom])

end EndpointPreserving

namespace TopPreserving

open EndpointPreserving (forgetBot forgetBot_map_hom)

/-- Adjoining a bottom vertex to the vertices of a top-preserving map preserves both
endpoints of the extended map. -/
theorem preservesEndpoints_adjoinBot_map {X Y : TopPreserving} (f : X ⟶ Y) :
    preservesEndpoints (AugmentedSimplexCategory.adjoinBot.map (inclusion.map f.hom)).hom := by
  refine (preservesEndpoints_iff _).2
    ⟨(preservesBot_iff _).2 (BotPreserving.hom_toOrderHom_zero _), ?_⟩
  rw [preservesTop_iff]
  -- The adjoined ordinals are the literal ordinals with one more vertex.
  change (AugmentedSimplexCategory.adjoinBot.map (inclusion.map f.hom)).hom.toOrderHom
    (Fin.last X.obj.len).succ = (Fin.last Y.obj.len).succ
  erw [AugmentedSimplexCategory.adjoinBot_map_succ, toOrderHom_inclusion_map]
  exact congrArg Fin.succ (TopPreserving.hom_toOrderHom_last f)

/-- Freely adjoin a bottom vertex to a top-preserving ordinal, `⦋n⦌ ↦ ⦋n + 1⦌`. The new vertex
is `0` and the old vertices move up by one. On maps this is the restriction of
`TauCeti.AugmentedSimplexCategory.adjoinBot`. Its body is exposed so the adjoined ordinals
compute in dependent morphism types. -/
@[expose]
def adjoinBot : TopPreserving ⥤ EndpointPreserving where
  obj X := EndpointPreserving.mk (X.obj.len + 1)
  map f := ⟨(AugmentedSimplexCategory.adjoinBot.map (inclusion.map f.hom)).hom,
    preservesEndpoints_adjoinBot_map f⟩
  map_id X := WideSubcategory.hom_ext _
    ((congrArg (fun φ ↦ (AugmentedSimplexCategory.adjoinBot.map φ).hom)
      (inclusion.map_id X.obj)).trans
      (congrArg InducedWideCategory.Hom.hom (AugmentedSimplexCategory.adjoinBot.map_id _)))
  map_comp f g := WideSubcategory.hom_ext _
    ((congrArg (fun φ ↦ (AugmentedSimplexCategory.adjoinBot.map φ).hom)
      (inclusion.map_comp f.hom g.hom)).trans
      (congrArg InducedWideCategory.Hom.hom (AugmentedSimplexCategory.adjoinBot.map_comp _ _)))

@[simp]
theorem adjoinBot_obj (X : TopPreserving) :
    adjoinBot.obj X = EndpointPreserving.mk (X.obj.len + 1) := (rfl)

/-- The old vertices are mapped as before, one place higher. -/
@[simp]
theorem adjoinBot_map_succ {X Y : TopPreserving} (f : X ⟶ Y) (i : Fin (X.obj.len + 1)) :
    (adjoinBot.map f).hom.toOrderHom i.succ = (f.hom.toOrderHom i).succ :=
  (AugmentedSimplexCategory.adjoinBot_map_succ (inclusion.map f.hom) i).trans
    (congrArg Fin.succ (congrArg (· i) (toOrderHom_inclusion_map f.hom)))

/-- Adjoining and then forgetting a bottom vertex shifts a nonfinal face by one. -/
theorem adjoinBot_forgetBot_map_δ {n : ℕ} (i : Fin (n + 1)) :
    (adjoinBot ⋙ forgetBot).map (TopPreserving.δ i) = TopPreserving.δ i.succ := by
  apply TopPreserving.hom_ext'
  ext j : 2
  induction j using Fin.cases with
  | zero =>
    -- The adjoined bottom is fixed, and the shifted face does not omit it.
    erw [EndpointPreserving.hom_toOrderHom_zero, TopPreserving.δ_hom]
    exact (Fin.succAbove_ne_zero_zero (Fin.castSucc_ne_zero_iff.2 i.succ_ne_zero)).symm
  | succ j =>
    -- Extended rewriting sees the adjoined ordinal through the functor composite.
    erw [Functor.comp_map, forgetBot_map_hom, adjoinBot_map_succ, TopPreserving.δ_hom,
      TopPreserving.δ_hom]
    have key (j : Fin (n + 1)) :
        (i.castSucc.succAbove j).succ = i.succ.castSucc.succAbove j.succ := by
      rw [← Fin.succ_castSucc, Fin.succ_succAbove_succ]
    exact key j

/-- Adjoining and then forgetting a bottom vertex shifts a degeneracy by one. -/
theorem adjoinBot_forgetBot_map_σ {n : ℕ} (i : Fin (n + 1)) :
    (adjoinBot ⋙ forgetBot).map (TopPreserving.σ i) = TopPreserving.σ i.succ := by
  apply TopPreserving.hom_ext'
  ext j : 2
  induction j using Fin.cases with
  | zero =>
    -- The adjoined bottom is fixed, and so is the least vertex under any degeneracy.
    erw [EndpointPreserving.hom_toOrderHom_zero, TopPreserving.σ_hom]
    have key : i.succ.predAbove (0 : Fin (n + 3)) = 0 := by simp [Fin.predAbove]
    exact key.symm
  | succ j =>
    -- Extended rewriting sees the adjoined ordinal through the functor composite.
    erw [Functor.comp_map, forgetBot_map_hom, adjoinBot_map_succ, TopPreserving.σ_hom,
      TopPreserving.σ_hom]
    exact (Fin.succ_predAbove_succ i j).symm

/-- The order maps of `Δ_∂` from an ordinal with an adjoined bottom are determined by their
values on the old vertices. -/
private theorem hom_ext_succ {n : ℕ} {Y : EndpointPreserving}
    {f f' : EndpointPreserving.mk (n + 1) ⟶ Y}
    (h : ∀ i : Fin (n + 1), f.hom.toOrderHom i.succ = f'.hom.toOrderHom i.succ) : f = f' := by
  apply EndpointPreserving.hom_ext'
  ext i : 2
  induction i using Fin.cases with
  | zero => simp only [EndpointPreserving.hom_toOrderHom_zero]
  | succ i => exact h i

/-- The face omitting the new bottom vertex shifts every vertex up by one. -/
private theorem δ_zero_apply {n : ℕ} (i : Fin (n + 1)) :
    (TopPreserving.δ 0).hom.toOrderHom i = i.succ := by
  rw [TopPreserving.δ_hom, Fin.castSucc_zero, toOrderHom_δ_apply, Fin.succAbove_zero]

/-- The first degeneracy undoes the shift of the old vertices. -/
private theorem σ_zero_apply_succ {n : ℕ} (i : Fin (n + 1)) :
    (EndpointPreserving.σ 0).hom.toOrderHom i.succ = i := by
  rw [EndpointPreserving.σ_hom, toOrderHom_σ_apply, Fin.predAbove_zero_succ]

/-- The natural inclusion of a top-preserving ordinal into the ordinal with a new bottom. -/
private def adjoinBotUnit : 𝟭 TopPreserving ⟶ adjoinBot ⋙ forgetBot where
  app X := TopPreserving.δ (n := X.obj.len) 0
  naturality {X Y} f := by
    apply TopPreserving.hom_ext'
    ext i : 2
    -- Evaluate the two composites of order maps.
    change (TopPreserving.δ 0).hom.toOrderHom (f.hom.toOrderHom i) =
      (adjoinBot.map f).hom.toOrderHom ((TopPreserving.δ 0).hom.toOrderHom i)
    rw [δ_zero_apply, δ_zero_apply, adjoinBot_map_succ]

/-- The natural collapse identifying the newly adjoined bottom with the old bottom. -/
private def adjoinBotCounit : forgetBot ⋙ adjoinBot ⟶ 𝟭 EndpointPreserving where
  app Y := EndpointPreserving.σ (n := Y.obj.len) 0
  naturality {X Y} f := by
    apply hom_ext_succ
    intro i
    -- Evaluate the two composites of order maps.
    change (EndpointPreserving.σ 0).hom.toOrderHom
        ((adjoinBot.map (forgetBot.map f)).hom.toOrderHom i.succ) =
      f.hom.toOrderHom ((EndpointPreserving.σ 0).hom.toOrderHom i.succ)
    -- The degeneracy lemma is stated at literal ordinals; extended rewriting sees through
    -- the functor images of the objects. Forgetting bottom preservation keeps the map itself.
    erw [adjoinBot_map_succ, σ_zero_apply_succ, σ_zero_apply_succ]
    rfl

/-- Freely adjoining a bottom vertex to a top-preserving ordinal is left adjoint to forgetting
that an endpoint-preserving map preserves the bottom. The unit inserts the new bottom vertex and
the counit identifies it with the old bottom. -/
def adjoinBotAdjunction : adjoinBot ⊣ forgetBot :=
  Adjunction.mkOfUnitCounit {
    unit := adjoinBotUnit
    counit := adjoinBotCounit
    left_triangle := by
      apply NatTrans.ext
      funext X
      apply hom_ext_succ
      intro i
      -- The functor-category coherence maps are identities at every object.
      change (EndpointPreserving.σ 0).hom.toOrderHom
        ((adjoinBot.map (TopPreserving.δ 0)).hom.toOrderHom i.succ) = i.succ
      rw [adjoinBot_map_succ, σ_zero_apply_succ, δ_zero_apply]
    right_triangle := by
      apply NatTrans.ext
      funext Y
      apply TopPreserving.hom_ext'
      ext i : 2
      -- The functor-category coherence maps are identities at every object.
      change (EndpointPreserving.σ 0).hom.toOrderHom
        ((TopPreserving.δ 0).hom.toOrderHom i) = i
      -- The face and degeneracy lemmas are stated at literal ordinals; extended rewriting sees
      -- through the functor images of the objects.
      erw [δ_zero_apply, σ_zero_apply_succ] }

/-- The unit is the face omitting the new bottom vertex. -/
@[simp]
theorem adjoinBotAdjunction_unit_app_mk (n : ℕ) :
    adjoinBotAdjunction.unit.app (mk n) = TopPreserving.δ 0 := (rfl)

/-- The counit is the first degeneracy, identifying the first two vertices. -/
@[simp]
theorem adjoinBotAdjunction_counit_app_mk (n : ℕ) :
    adjoinBotAdjunction.counit.app (EndpointPreserving.mk n) = EndpointPreserving.σ 0 := (rfl)

/-- Iterating the comonad on the one-vertex interval gives every finite interval. -/
@[simp]
theorem iterate_forgetBot_adjoinBot_obj_mk_zero (n : ℕ) :
    ((forgetBot ⋙ adjoinBot).obj)^[n] (EndpointPreserving.mk 0) = EndpointPreserving.mk n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

end TopPreserving

end TauCeti.SimplexCategory
