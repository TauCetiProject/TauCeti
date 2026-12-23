/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory

/-!
# Continuity of functor cohomology along cofiltered systems

Let `D` be a cofiltered system of functors `C ⥤ AddCommGrpCat`, indexed by `Jᵒᵖ` for a filtered
category `J`, and `c` a cone over it. Pulling back along the projections of `c` gives maps
`colim_j Extⁿ(D j, F) ⟶ Extⁿ(c.pt, F)`. The cone is *continuous up to level `r`* for `F` if these
maps satisfy the first `r` of the conditions of `TauCeti.BijectiveUpTo`: injective in degree `0`,
surjective in degree `0`, injective in degree `1`, and so on. For a system of functors to sets this
is applied to the free abelian functors `ℤ[D j]`, that is, to the cohomology of the `D j`.
The index category `J` lives in the universe `t` of the `Ext` groups, so that the colimits are
taken in `AddCommGrpCat.{t}`.

The main result is the descent of continuity along covers. Let `a` be a cone over a cofiltered
system of maps `E j ⟶ Y j`, written as functors `C ⥤ Arrow (Type w)`, each a cover for `F`, with a
vertex `E ⟶ Y` that is also a cover. If continuity holds at level `r` along the `E j` and at level
`r - 1` along every system of fibre powers `E j ×_{Y j} ⋯ ×_{Y j} E j` with at least two factors,
then it holds at level `r` along the `Y j`. The fibre powers are the witnessed functors
(`CategoryTheory.Witnessed.functor`) of the graph of `E ⟶ im(E ⟶ Y)`; the proof runs the four lemma
on the colimit of the long exact `Ext` sequences of their short exact pieces, which stays exact
because filtered colimits of abelian groups are exact.

## Main definitions

* `CategoryTheory.extSystem F D n`: the system `j ↦ Extⁿ(D j, F)`, and
  `CategoryTheory.extColimitMap F c n` the comparison map from its colimit; their maps pull classes
  back (`CategoryTheory.extSystem_map_apply`, `CategoryTheory.extCocone_ι_app_apply`,
  `CategoryTheory.extSystemMap_app_apply`, `CategoryTheory.extColimitMap_ι_apply`).
* `CategoryTheory.IsExtContinuousUpTo F c r`: continuity up to level `r` along a cone of functors
  to abelian groups, and `CategoryTheory.IsCohomContinuousUpTo F c r` its version for functors to
  sets.

The fibre powers in the descent theorem are `TauCeti.CategoryTheory.Limits.fiberPower`.

## Main results

* `CategoryTheory.isExtContinuousUpTo_iff_of_iso` and
  `CategoryTheory.isCohomContinuousUpTo_iff_of_iso`: continuity is invariant under isomorphisms of
  cones.
* `CategoryTheory.isExtContinuousUpTo_X₃_of_shortExact`: the four lemma for continuity along a
  short exact sequence of coefficient systems.
* `CategoryTheory.IsCohomContinuousUpTo.of_cech`: descent of continuity along covers.

## Provenance

Adapted from `New.Variety.ContinuousUpTo` and `New.Variety.ContinuousUpTo.of_cech` in
`src/Lib/Cohomology/Etale/FilteredLimits.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), restated with Mathlib's `Ext` groups, colimits in
`AddCommGrpCat` and `TauCeti.LongExactSeq`, with the Čech complex given by
`CategoryTheory.Witnessed`.
-/

public section

open CategoryTheory Abelian Limits Opposite TauCeti
open TauCeti.CategoryTheory.Limits (fiberPower)

universe t w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  (F : C ⥤ AddCommGrpCat.{w}) {J : Type t} [SmallCategory J]

section Definitions

/-- For a cofiltered system `D` of functors to abelian groups, the system `j ↦ Extⁿ(D j, F)`, with
transition maps given by pulling back along the maps of `D`: the composite of `D` with Mathlib's
`Abelian.extFunctor n` evaluated at `F`. -/
@[expose]
noncomputable def extSystem (D : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    J ⥤ AddCommGrpCat.{t} :=
  D.rightOp ⋙ (extFunctor.{t} n).flip.obj F

/-- A cone `c` over `D` gives a cocone over `extSystem F D n` with vertex `Extⁿ(c.pt, F)`, by
pulling back along the projections of `c`. -/
@[expose]
noncomputable def extCocone {D : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}} (c : Cone D) (n : ℕ) :
    Cocone (extSystem.{t} F D n) :=
  ((extFunctor.{t} n).flip.obj F).mapCocone (coconeRightOpOfCone c)

/-- The comparison map `colim_j Extⁿ(D j, F) ⟶ Extⁿ(c.pt, F)` for a cone `c` over `D`. -/
noncomputable def extColimitMap {D : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}} (c : Cone D) (n : ℕ) :
    colimit (extSystem.{t} F D n) ⟶ (extCocone F c n).pt :=
  colimit.desc _ (extCocone F c n)

/-- Continuity up to level `r` along a cone `c` over a cofiltered system `D` of functors to abelian
groups: the maps `colim_j Extⁿ(D j, F) ⟶ Extⁿ(c.pt, F)` satisfy the first `r` of the conditions
injective in degree `0`, surjective in degree `0`, injective in degree `1`, and so on. -/
def IsExtContinuousUpTo {D : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}} (c : Cone D) (r : ℕ) : Prop :=
  BijectiveUpTo (fun n ↦ ⇑(extColimitMap.{t} F c n).hom) r

/-- Continuity up to level `r` of cohomology with coefficients `F` along a cone `c` over a
cofiltered system `D` of functors to sets: `IsExtContinuousUpTo` for the free abelian functors. -/
def IsCohomContinuousUpTo {D : Jᵒᵖ ⥤ C ⥤ Type w} (c : Cone D) (r : ℕ) : Prop :=
  IsExtContinuousUpTo.{t} F
    (((Functor.whiskeringRight C _ _).obj AddCommGrpCat.free).mapCone c) r

/-- A morphism `η : D ⟶ D'` of systems induces the pull-back map of systems
`extSystem F D' n ⟶ extSystem F D n`. -/
@[expose]
noncomputable def extSystemMap {D D' : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}} (η : D ⟶ D') (n : ℕ) :
    extSystem.{t} F D' n ⟶ extSystem.{t} F D n :=
  Functor.whiskerRight (NatTrans.rightOp η) ((extFunctor.{t} n).flip.obj F)

variable {F}

/-- On the `j`-th member, the comparison map is the pull-back along the projection of `c`. -/
@[reassoc (attr := simp)]
theorem ι_extColimitMap {D : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}} (c : Cone D) (n : ℕ) (j : J) :
    colimit.ι (extSystem.{t} F D n) j ≫ extColimitMap F c n = (extCocone F c n).ι.app j :=
  colimit.ι_desc _ _

/-- The transition map of `extSystem F D n` along `f : j ⟶ j'` pulls a class back along
`D.map f.op`. -/
@[simp]
theorem extSystem_map_apply (D : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) (n : ℕ) {j j' : J} (f : j ⟶ j')
    (x : (extSystem.{t} F D n).obj j) :
    (extSystem.{t} F D n).map f x = (Ext.mk₀ (D.map f.op)).comp x (zero_add n) :=
  (rfl)

/-- The `j`-th leg of `extCocone F c n` pulls a class back along the projection `c.π.app (op j)`.
-/
@[simp]
theorem extCocone_ι_app_apply {D : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}} (c : Cone D) (n : ℕ) (j : J)
    (x : (extSystem.{t} F D n).obj j) :
    dsimp% only [Functor.const_obj_obj]
      ((extCocone F c n).ι.app j x = (Ext.mk₀ (c.π.app (op j))).comp x (zero_add n)) :=
  (rfl)

/-- The `j`-th component of `extSystemMap F η n` pulls a class back along `η.app (op j)`. -/
@[simp]
theorem extSystemMap_app_apply {D D' : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}} (η : D ⟶ D') (n : ℕ) (j : J)
    (x : (extSystem.{t} F D' n).obj j) :
    (extSystemMap.{t} F η n).app j x = (Ext.mk₀ (η.app (op j))).comp x (zero_add n) :=
  (rfl)

/-- On the class of `x` in the `j`-th member, the comparison map is the pull-back of `x` along the
projection of `c`. -/
@[simp]
theorem extColimitMap_ι_apply {D : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}} (c : Cone D) (n : ℕ) (j : J)
    (x : (extSystem.{t} F D n).obj j) :
    extColimitMap F c n (colimit.ι (extSystem.{t} F D n) j x) =
      (Ext.mk₀ (c.π.app (op j))).comp x (zero_add n) :=
  (ConcreteCategory.congr_hom (ι_extColimitMap c n j) x).trans (extCocone_ι_app_apply c n j x)

/-- If pulling back along every `η.app (op j)` is an equivalence for `F`, then `extSystemMap F η n`
is an isomorphism. -/
theorem isIso_extSystemMap {D D' : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}} (η : D ⟶ D')
    (hη : ∀ j, IsExtEquivFor.{t} F (η.app j)) (n : ℕ) : IsIso (extSystemMap.{t} F η n) := by
  have (j : J) : IsIso ((extSystemMap.{t} F η n).app j) := by
    have e : ⇑((extSystemMap.{t} F η n).app j).hom =
        (Ext.mk₀ (η.app (op j))).precomp F (zero_add n) :=
      funext (extSystemMap_app_apply η n j)
    rw [ConcreteCategory.isIso_iff_bijective]
    exact e ▸ (hη (op j)).bijective n
  exact NatIso.isIso_of_isIso_app _

/-- Continuity up to level `r` unfolds to `BijectiveUpTo` of the comparison maps. -/
theorem isExtContinuousUpTo_iff {D : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}} (c : Cone D) (r : ℕ) :
    IsExtContinuousUpTo.{t} F c r ↔ BijectiveUpTo (fun n ↦ ⇑(extColimitMap.{t} F c n).hom) r :=
  Iff.rfl

/-- Continuity of cohomology along a system of functors to sets unfolds to continuity along the
free abelian functors on its members. -/
theorem isCohomContinuousUpTo_iff {D : Jᵒᵖ ⥤ C ⥤ Type w} (c : Cone D) (r : ℕ) :
    IsCohomContinuousUpTo.{t} F c r ↔
      IsExtContinuousUpTo.{t} F (((Functor.whiskeringRight C _ _).obj AddCommGrpCat.free).mapCone c)
        r :=
  Iff.rfl

/-- Continuity up to level `r` is antitone in `r`. -/
theorem IsExtContinuousUpTo.mono {D : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}} {c : Cone D} {r s : ℕ}
    (h : IsExtContinuousUpTo.{t} F c r) (hsr : s ≤ r) : IsExtContinuousUpTo.{t} F c s :=
  BijectiveUpTo.mono h hsr

/-- Continuity up to level `0` holds for every cone. -/
@[simp]
theorem isExtContinuousUpTo_zero {D : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}} (c : Cone D) :
    IsExtContinuousUpTo.{t} F c 0 :=
  bijectiveUpTo_zero _

/-- Continuity of cohomology up to level `r` is antitone in `r`. -/
theorem IsCohomContinuousUpTo.mono {D : Jᵒᵖ ⥤ C ⥤ Type w} {c : Cone D} {r s : ℕ}
    (h : IsCohomContinuousUpTo.{t} F c r) (hsr : s ≤ r) : IsCohomContinuousUpTo.{t} F c s :=
  (isCohomContinuousUpTo_iff c s).2 (((isCohomContinuousUpTo_iff c r).1 h).mono hsr)

/-- Continuity of cohomology up to level `0` holds for every cone. -/
@[simp]
theorem isCohomContinuousUpTo_zero {D : Jᵒᵖ ⥤ C ⥤ Type w} (c : Cone D) :
    IsCohomContinuousUpTo.{t} F c 0 :=
  (isCohomContinuousUpTo_iff c 0).2 (isExtContinuousUpTo_zero _)

/-- The comparison maps commute with maps of systems `τ` and of vertices `v` that are compatible
with the projections. -/
theorem extColimitMap_colimMap_apply {D D' : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}}
    {c : Cone D} {c' : Cone D'} {n n' : ℕ} (τ : extSystem.{t} F D n ⟶ extSystem.{t} F D' n')
    (v : Ext.{t} c.pt F n →+ Ext.{t} c'.pt F n')
    (h : ∀ j x, (extCocone F c' n').ι.app j (τ.app j x) = v ((extCocone F c n).ι.app j x))
    (x : (colimit (extSystem.{t} F D n) : AddCommGrpCat.{t})) :
    extColimitMap F c' n' (colimMap τ x) = v (extColimitMap F c n x) := by
  have key : colimMap τ ≫ extColimitMap F c' n' =
      extColimitMap F c n ≫ AddCommGrpCat.ofHom v := colimit.hom_ext fun j ↦ by
    have e₁ : colimit.ι _ j ≫ colimMap τ ≫ extColimitMap F c' n' =
        τ.app j ≫ (extCocone F c' n').ι.app j := by
      rw [ι_colimMap_assoc, ι_extColimitMap]
    have e₂ := ι_extColimitMap (F := F) c n j
    ext y
    exact (ConcreteCategory.congr_hom e₁ y).trans
      ((h j y).trans (congrArg v (ConcreteCategory.congr_hom e₂ y).symm))
  exact ConcreteCategory.congr_hom key x

/-- Continuity is invariant under isomorphisms of cones: an isomorphism `e : D ≅ D'` of systems and
an isomorphism `i : c.pt ≅ c'.pt` of vertices compatible with the projections. -/
theorem isExtContinuousUpTo_iff_of_iso {D D' : Jᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}} (e : D ≅ D')
    {c : Cone D} {c' : Cone D'} (i : c.pt ≅ c'.pt)
    (hi : ∀ j, i.hom ≫ c'.π.app j = c.π.app j ≫ e.hom.app j) {r : ℕ} :
    IsExtContinuousUpTo.{t} F c r ↔ IsExtContinuousUpTo.{t} F c' r := by
  have (n : ℕ) : IsIso (extSystemMap.{t} F e.inv n) :=
    isIso_extSystemMap e.inv (fun _ ↦ isExtEquivFor_of_isIso _) n
  refine bijectiveUpTo_iff_of_comm (fun n ↦ ⇑(colimMap (extSystemMap.{t} F e.inv n)).hom)
    (fun n ↦ (Ext.mk₀ i.inv).precomp F (zero_add n)) (fun n ↦ ConcreteCategory.bijective_of_isIso _)
    (fun n ↦ (isExtEquivFor_of_isIso i.inv).bijective n)
    (fun n x ↦ (extColimitMap_colimMap_apply _ _ (fun j y ↦ ?_) x).symm)
  -- both sides pull `y` back along `c'.π.app (op j) ≫ e.inv.app (op j) = i.inv ≫ c.π.app (op j)`
  have h : c'.π.app (op j) ≫ e.inv.app (op j) = i.inv ≫ c.π.app (op j) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, hi, Category.assoc, Iso.hom_inv_id_app,
      Category.comp_id]
  exact (extCocone_ι_app_apply c' n j _).trans
    ((congrArg (fun z ↦ (Ext.mk₀ (c'.π.app (op j))).comp z (zero_add n))
      (extSystemMap_app_apply e.inv n j y)).trans
    ((Ext.mk₀_comp_mk₀_assoc _ _ y).trans
    ((congrArg (fun k ↦ (Ext.mk₀ k).comp y (zero_add n)) h).trans
    ((Ext.mk₀_comp_mk₀_assoc _ _ y).symm.trans
    (congrArg (fun z ↦ (Ext.mk₀ i.inv).comp z (zero_add n))
      (extCocone_ι_app_apply c n j y).symm)))))

/-- Continuity of cohomology is invariant under isomorphisms of cones of functors to sets: an
isomorphism `e : D ≅ D'` of systems and an isomorphism `i : c.pt ≅ c'.pt` of vertices compatible
with the projections. -/
theorem isCohomContinuousUpTo_iff_of_iso {D D' : Jᵒᵖ ⥤ C ⥤ Type w} (e : D ≅ D')
    {c : Cone D} {c' : Cone D'} (i : c.pt ≅ c'.pt)
    (hi : ∀ j, i.hom ≫ c'.π.app j = c.π.app j ≫ e.hom.app j) {r : ℕ} :
    IsCohomContinuousUpTo.{t} F c r ↔ IsCohomContinuousUpTo.{t} F c' r := by
  let G := (Functor.whiskeringRight C _ _).obj AddCommGrpCat.free
  rw [isCohomContinuousUpTo_iff, isCohomContinuousUpTo_iff]
  exact isExtContinuousUpTo_iff_of_iso (Functor.isoWhiskerRight e G) (G.mapIso i) fun j ↦ by
    simp only [Functor.mapIso_hom, Functor.mapCone_π_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, G, ← Functor.map_comp, hi]

end Definitions

section Coefficients

variable {F} {B : Type*} [Category* B] {P : Jᵒᵖ ⥤ C ⥤ B} (a : Cone P)

/-- Continuity of cohomology along the values of a cone `a` in a functor `G : B ⥤ Type w` is
continuity along the values of `a` in the free abelian functor `G ⋙ ℤ[-]`. The two cones agree by
definition: whiskering by `G` and then by `AddCommGrpCat.free` is whiskering by their composite. -/
theorem isCohomContinuousUpTo_mapCone_iff (G : B ⥤ Type w) {r : ℕ} :
    IsCohomContinuousUpTo.{t} F (((Functor.whiskeringRight C B _).obj G).mapCone a) r ↔
      IsExtContinuousUpTo.{t} F
        (((Functor.whiskeringRight C B _).obj (G ⋙ AddCommGrpCat.free)).mapCone a) r :=
  isCohomContinuousUpTo_iff _ r

/-- The comparison maps commute with the change of coefficients along `β : N ⟶ N'`: pulling back
along `β` on the members and then comparing agrees with comparing and then pulling back along `β`
at the vertex. -/
theorem extColimitMap_colimMap_extSystemMap_apply {N N' : B ⥤ AddCommGrpCat.{w}} (β : N ⟶ N')
    (n : ℕ) (x : (colimit (extSystem.{t} F (P ⋙ (Functor.whiskeringRight C B _).obj N') n) :
      AddCommGrpCat.{t})) :
    extColimitMap F (((Functor.whiskeringRight C B _).obj N).mapCone a) n
        (colimMap (extSystemMap.{t} F
          (Functor.whiskerLeft P ((Functor.whiskeringRight C B _).map β)) n) x) =
      (Ext.mk₀ (Functor.whiskerLeft a.pt β)).precomp F (zero_add n)
        (extColimitMap F (((Functor.whiskeringRight C B _).obj N').mapCone a) n x) := by
  refine extColimitMap_colimMap_apply (c := ((Functor.whiskeringRight C B _).obj N').mapCone a)
    (c' := ((Functor.whiskeringRight C B _).obj N).mapCone a)
    (extSystemMap.{t} F (Functor.whiskerLeft P ((Functor.whiskeringRight C B _).map β)) n)
    ((Ext.mk₀ (Functor.whiskerLeft a.pt β)).precomp F (zero_add n)) (fun j y ↦ ?_) x
  -- both sides pull `y` back along one side of the square `whiskerLeft_comp_whiskerRight`
  let K (N : B ⥤ AddCommGrpCat.{w}) := ((Functor.whiskeringRight C B _).obj N).mapCone a
  let η := Functor.whiskerLeft P ((Functor.whiskeringRight C B _).map β)
  exact (extCocone_ι_app_apply (K N) n j ((extSystemMap.{t} F η n).app j y)).trans
    ((congrArg (fun z ↦ (Ext.mk₀ ((K N).π.app (op j))).comp z (zero_add n))
      (extSystemMap_app_apply η n j y)).trans
    ((Ext.mk₀_comp_mk₀_assoc ((K N).π.app (op j)) (η.app (op j)) y).trans
    ((congrArg (fun k ↦ (Ext.mk₀ k).comp y (zero_add n))
      (Functor.whiskerLeft_comp_whiskerRight (a.π.app (op j)) β).symm).trans
    ((Ext.mk₀_comp_mk₀_assoc (Functor.whiskerLeft a.pt β) ((K N').π.app (op j)) y).symm.trans
    (congrArg (fun z ↦ (Ext.mk₀ (Functor.whiskerLeft a.pt β)).comp z (zero_add n))
      (extCocone_ι_app_apply (K N') n j y).symm)))))

/-- Continuity along the values of a cone `a` in two coefficient functors agrees when a morphism
`β : N ⟶ N'` is an equivalence for `F` at every member and at the vertex. -/
theorem isExtContinuousUpTo_iff_of_isExtEquivFor {N N' : B ⥤ AddCommGrpCat.{w}}
    (β : N ⟶ N')
    (hβ : ∀ j, IsExtEquivFor.{t} F (Functor.whiskerLeft (P.obj j) β))
    (hpt : IsExtEquivFor.{t} F (Functor.whiskerLeft a.pt β)) {r : ℕ} :
    IsExtContinuousUpTo.{t} F (((Functor.whiskeringRight C B _).obj N').mapCone a) r ↔
      IsExtContinuousUpTo.{t} F (((Functor.whiskeringRight C B _).obj N).mapCone a) r := by
  let τ (n : ℕ) :=
    extSystemMap.{t} F (Functor.whiskerLeft P ((Functor.whiskeringRight C B _).map β)) n
  -- the `j`-th component of the map of systems is `whiskerLeft (P.obj (op j)) β`
  have (n : ℕ) : IsIso (τ n) := isIso_extSystemMap _ hβ n
  refine bijectiveUpTo_iff_of_comm (fun n ↦ ⇑(colimMap (τ n)).hom)
    (fun n ↦ (Ext.mk₀ (Functor.whiskerLeft a.pt β)).precomp F (zero_add n))
    (fun n ↦ ConcreteCategory.bijective_of_isIso _) hpt.bijective
    (fun n x ↦ (extColimitMap_colimMap_extSystemMap_apply a β n x).symm)

open AddCommGrpCat in
/-- **The four lemma for continuity.** For a short exact sequence `S` of coefficient functors on
`B` and a cone `a` over a cofiltered system in `C ⥤ B`, continuity at level `r + 1` along the
values in `S.X₂` and at level `r` along the values in `S.X₁` give continuity at level `r + 1` along
the values in `S.X₃`. -/
theorem isExtContinuousUpTo_X₃_of_shortExact [IsFiltered J]
    {S : ShortComplex (B ⥤ AddCommGrpCat.{w})} (hS : S.ShortExact) {r : ℕ}
    (h₂ : IsExtContinuousUpTo.{t} F (((Functor.whiskeringRight C B _).obj S.X₂).mapCone a)
      (r + 1))
    (h₁ : IsExtContinuousUpTo.{t} F (((Functor.whiskeringRight C B _).obj S.X₁).mapCone a) r) :
    IsExtContinuousUpTo.{t} F (((Functor.whiskeringRight C B _).obj S.X₃).mapCone a)
      (r + 1) := by
  -- the short exact sequence read on `X : C ⥤ B`, and its long exact sequence of `Ext` groups
  have hX (X : C ⥤ B) :
      (S.map ((Functor.whiskeringLeft C B AddCommGrpCat.{w}).obj X)).ShortExact :=
    hS.map_of_exact _
  let E (X : C ⥤ B) := (hX X).extContravariantLongExactSeq F
  let K (N : B ⥤ AddCommGrpCat.{w}) := ((Functor.whiskeringRight C B _).obj N).mapCone a
  let W (N : B ⥤ AddCommGrpCat.{w}) := P ⋙ (Functor.whiskeringRight C B _).obj N
  let pre {N N' : B ⥤ AddCommGrpCat.{w}} (γ : N ⟶ N') (n : ℕ) :=
    extSystemMap.{t} F (Functor.whiskerLeft P ((Functor.whiskeringRight C B _).map γ)) n
  -- the components of `pre γ n` are the pull-backs along `whiskerLeft (P.obj (op j)) γ`, which
  -- are the maps of the long exact sequences `E (P.obj (op j))` (`ShortComplex.map_f`, `map_g`)
  have hpre {N N' : B ⥤ AddCommGrpCat.{w}} (γ : N ⟶ N') (n : ℕ) (j : J) :
      ⇑((pre γ n).app j) =
        (Ext.mk₀ (Functor.whiskerLeft (P.obj (op j)) γ)).precomp F (zero_add n) :=
    funext (extSystemMap_app_apply _ n j)
  -- the connecting maps, natural in `j` by the naturality of extension classes
  let δ (n : ℕ) : extSystem.{t} F (W S.X₁) n ⟶ extSystem.{t} F (W S.X₃) (n + 1) :=
    { app j := AddCommGrpCat.ofHom ((E (P.obj (op j))).δ n)
      naturality j j' f := ConcreteCategory.hom_ext _ _ fun x ↦
        (congrArg ((E (P.obj (op j'))).δ n) (extSystem_map_apply (W S.X₁) n f x)).trans
          (((hX _).extClass_comp_mk₀_comp (hX _)
            (S.mapNatTrans ((Functor.whiskeringLeft C B AddCommGrpCat.{w}).map (P.map f.op)))
              x).trans
            (extSystem_map_apply (W S.X₃) (n + 1) f ((E (P.obj (op j))).δ n x)).symm) }
  -- the colimit of the long exact sequences of the members
  let L : LongExactSeq :=
    { A n := (colimit (extSystem.{t} F (W S.X₃) n) : AddCommGrpCat.{t})
      B n := (colimit (extSystem.{t} F (W S.X₂) n) : AddCommGrpCat.{t})
      C n := (colimit (extSystem.{t} F (W S.X₁) n) : AddCommGrpCat.{t})
      f n := (colimMap (pre S.g n)).hom
      g n := (colimMap (pre S.f n)).hom
      δ n := (colimMap (δ n)).hom
      injective_f := by
        have (j : J) : Mono ((pre S.g 0).app j) := by
          rw [AddCommGrpCat.mono_iff_injective, hpre]
          exact (E (P.obj (op j))).injective_f
        have : Mono (pre S.g 0) := NatTrans.mono_of_mono_app _
        exact (AddCommGrpCat.mono_iff_injective _).1 (colim.map_mono (pre S.g 0))
      exact_f_g n := exact_colimMap _ _ fun j ↦ by
        rw [hpre, hpre]
        exact (E (P.obj (op j))).exact_f_g n
      exact_g_delta n := exact_colimMap _ _ fun j ↦ by
        rw [hpre]
        exact (E (P.obj (op j))).exact_g_delta n
      exact_delta_f n := exact_colimMap _ _ fun j ↦ by
        rw [hpre]
        exact (E (P.obj (op j))).exact_delta_f n }
  refine LongExactSeq.IsHom.four_lemma (L := L) (L' := E a.pt)
    (a := fun n ↦ (extColimitMap.{t} F (((Functor.whiskeringRight C B _).obj S.X₃).mapCone a)
      n).hom)
    (b := fun n ↦ (extColimitMap.{t} F (((Functor.whiskeringRight C B _).obj S.X₂).mapCone a)
      n).hom)
    (c := fun n ↦ (extColimitMap.{t} F (((Functor.whiskeringRight C B _).obj S.X₁).mapCone a)
      n).hom)
    ⟨fun n x ↦ ?_, fun n x ↦ ?_, fun n x ↦ ?_⟩ h₂ h₁
  · exact extColimitMap_colimMap_extSystemMap_apply a S.g n x
  · exact extColimitMap_colimMap_extSystemMap_apply a S.f n x
  · refine extColimitMap_colimMap_apply (c := K _) (c' := K _) _ ((E a.pt).δ n)
      (fun j y ↦ ?_) x
    exact (extCocone_ι_app_apply (K S.X₃) (n + 1) j ((E (P.obj (op j))).δ n y)).trans
      (((hX _).extClass_comp_mk₀_comp (hX _)
        (S.mapNatTrans ((Functor.whiskeringLeft C B AddCommGrpCat.{w}).map (a.π.app (op j))))
          y).symm.trans
        (congrArg ((E a.pt).δ n) (extCocone_ι_app_apply (K S.X₁) n j y).symm))

end Coefficients

section Cech

variable {F}

/-- **Descent of continuity along covers.** Let `a` be a cone over a cofiltered system of maps
`E j ⟶ Y j` of functors `C ⥤ Type w`, given as functors `C ⥤ Arrow (Type w)`, each a cover for
`F`, with a vertex `E ⟶ Y` that is also a cover for `F`. If cohomology is continuous at level `r`
along the `E j`, and at level `r - 1` along every system of fibre powers `E j ×_{Y j} ⋯ ×_{Y j} E j`
with at least two factors, then it is continuous at level `r` along the `Y j`. (For `r = 0` the
statement is trivial.) -/
theorem IsCohomContinuousUpTo.of_cech [IsFiltered J] {P : Jᵒᵖ ⥤ C ⥤ Arrow (Type w)}
    (a : Cone P) (hp : ∀ j, IsCoverFor.{t} F (Functor.whiskerLeft (P.obj j) Arrow.leftToRight))
    (hq : IsCoverFor.{t} F (Functor.whiskerLeft a.pt Arrow.leftToRight)) {r : ℕ}
    (h_src : IsCohomContinuousUpTo.{t} F
      (((Functor.whiskeringRight C _ _).obj Arrow.leftFunc).mapCone a) r)
    (h_cech : ∀ m : ℕ, IsCohomContinuousUpTo.{t} F
      (((Functor.whiskeringRight C _ _).obj
        (fiberPower (Arrow.leftToRight (C := Type w)) (Fin (m + 2)))).mapCone a) (r - 1)) :
    IsCohomContinuousUpTo.{t} F
      (((Functor.whiskeringRight C _ _).obj Arrow.rightFunc).mapCone a) r := by
  -- continuity along the values of `a` is invariant under isomorphisms of coefficient functors
  have hiso {N N' : Arrow (Type w) ⥤ AddCommGrpCat.{w}} (e : N ≅ N') {k : ℕ} :=
    isExtContinuousUpTo_iff_of_isExtEquivFor (F := F) (r := k) a e.hom
      (fun j ↦ isExtEquivFor_of_isIso (Functor.isoWhiskerLeft (P.obj j) e).hom)
      (isExtEquivFor_of_isIso (Functor.isoWhiskerLeft a.pt e).hom)
  let R := Subfunctor.graph (Subfunctor.toRange (Arrow.leftToRight (C := Type w)))
  have hR (f : Arrow (Type w)) (y : (Subfunctor.range Arrow.leftToRight).toFunctor.obj f) :
      ∃ e, (y, e) ∈ R.obj f := by
    obtain ⟨_, e, rfl⟩ := y
    exact ⟨e, (Subfunctor.mem_graph_obj _ _).2 rfl⟩
  -- continuity along the cokernel of the first boundary map, by the four lemma along the Čech
  -- resolution; the witnessed functors of `R` are `E` (`functorOneGraphIso`) and the fibre powers
  -- (`functorGraphToRangeIso`)
  have h_one : IsExtContinuousUpTo.{t} F
      (((Functor.whiskeringRight C _ _).obj (cokernel (Witnessed.boundary R 1))).mapCone a) r :=
    Witnessed.cokernel_boundary_one_induction R
      (fun N k ↦ IsExtContinuousUpTo.{t} F (((Functor.whiskeringRight C _ _).obj N).mapCone a) k)
      (fun _ ↦ isExtContinuousUpTo_zero _) (fun hk h ↦ h.mono hk)
      (fun hS _ h₂ h₁ ↦ isExtContinuousUpTo_X₃_of_shortExact a hS h₂ h₁)
      ((hiso (Functor.isoWhiskerRight
        (Witnessed.functorOneGraphIso (Subfunctor.toRange (Arrow.leftToRight (C := Type w))))
        AddCommGrpCat.free)).1 ((isCohomContinuousUpTo_mapCone_iff a Arrow.leftFunc).1 h_src))
      fun m ↦ (hiso (Functor.isoWhiskerRight
        (Witnessed.functorGraphToRangeIso (Arrow.leftToRight (C := Type w)) (m + 1))
        AddCommGrpCat.free)).1 ((isCohomContinuousUpTo_mapCone_iff a _).1 (h_cech m))
  -- the cokernel in degree one is the free functor on the image
  have : IsIso (Witnessed.boundaryFromCoker R 0) := Witnessed.isIso_boundaryFromCoker_zero R hR
  have h_image := (hiso (asIso (Witnessed.boundaryFromCoker R 0) ≪≫
      Functor.isoWhiskerRight (Witnessed.functorZeroIso R) AddCommGrpCat.free)).2 h_one
  -- and the inclusion of the image is an equivalence at every member and at the vertex: the range
  -- of a whiskered map is by definition the whiskered range, so the covers give these directly
  have hpj (j : Jᵒᵖ) : IsExtEquivFor.{t} F (Functor.whiskerLeft (P.obj j)
      (Functor.whiskerRight (Subfunctor.range Arrow.leftToRight).ι AddCommGrpCat.free)) :=
    (isCoverFor_iff _).1 (hp j)
  have hqa : IsExtEquivFor.{t} F (Functor.whiskerLeft a.pt
      (Functor.whiskerRight (Subfunctor.range Arrow.leftToRight).ι AddCommGrpCat.free)) :=
    (isCoverFor_iff _).1 hq
  exact (isCohomContinuousUpTo_mapCone_iff a Arrow.rightFunc).2
    ((isExtContinuousUpTo_iff_of_isExtEquivFor a _ hpj hqa).2 h_image)

end Cech

end CategoryTheory
