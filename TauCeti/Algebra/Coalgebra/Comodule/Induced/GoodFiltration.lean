/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.DirectSum.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
public import TauCeti.Algebra.Coalgebra.Comodule.Limits
public import TauCeti.CategoryTheory.Filtration.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Subobject.Lattice
import TauCeti.Algebra.Coalgebra.Comodule.Abelian
import TauCeti.Algebra.Coalgebra.Comodule.Zero

/-!
# Good filtrations by induced comodules

Fix a family `X` of comodules over a coalgebra `C` over a commutative ring `k`.
`ComoduleCat.FiltrationBy` records the images of an exhaustive categorical filtration
starting at zero. The cokernels of its successive transition maps must be isomorphic
to direct sums of members of `X`. When `C` is flat over `k`, these cokernels identify
with the successive quotients of the recorded subcomodules.
For a lower Borel restriction, the induced comodules of dominant characters give the
family for a good filtration.

## Main results

* `ComoduleCat.IsDirectSumOf` specifies the allowed quotients, including the empty sum.
  This predicate and its direct-sum lemmas work over a commutative semiring.
* `ComoduleCat.FiltrationBy` records the subcomodules of the filtration.
* `CategoryTheory.Filtration.toFiltrationBy` takes the images of a categorical filtration.
* `CategoryTheory.Iso.nonempty_filtrationBy_iff` transports existence along an isomorphism.
* `ComoduleCat.IsDirectSumOf.hasOneStepFiltrationBy` gives a one-step filtration on a sum.

* `ComoduleCat.hasOneStepFiltrationBy_iff` characterizes coverage at stage one
  when the comodule category is balanced.

For C flat over the base ring, the following results also hold.

* `OrderHom.toFiltrationBy` uses subcomodules directly.
* `ComoduleCat.FiltrationBy.isDirectSumOf_cokernel` gives the successive quotient condition.
* `CoalgHom.GoodFiltration`, `CoalgHom.IsDirectSumOfInduced` and `CoalgHom.HasOneStepGoodFiltration`
  specialize these notions to a family induced along a coalgebra map.

## References

* Fargues and Scholze, *Geometrization of the local Langlands correspondence*, §VIII.5.1, p. 294.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

open TauCeti TauCeti.ComoduleCat

namespace TauCeti.ComoduleCat

universe u v w y

section DirectSum

variable {k : Type u} {C : Type v} [CommSemiring k]
  [AddCommMonoid C] [Module k C] [Coalgebra k C]
  {Λ : Type y} (M : ComoduleCat.{u, v, w} k C) (X : Λ → ComoduleCat.{u, v, w} k C)

/-- `M` is isomorphic to a direct sum of members of `X`.
The family may have repetitions and may be empty. -/
def IsDirectSumOf : Prop :=
  ∃ (ι : Type w) (_ : DecidableEq ι) (weight : ι → Λ),
    let W := fun i ↦ ↥(X (weight i))
    let _ := Comodule.directSum (R := k) (C := C) W
    Nonempty (M ≅ of k C (⨁ i, W i))

/-- A direct-sum presentation of `M` specifies an index type with decidable equality,
a weight for each index and an isomorphism to the corresponding sum of members of `X`. -/
theorem isDirectSumOf_iff :
    IsDirectSumOf M X ↔
      ∃ (ι : Type w) (_ : DecidableEq ι) (weight : ι → Λ),
        let W := fun i ↦ ↥(X (weight i))
        let _ := Comodule.directSum (R := k) (C := C) W
        Nonempty (M ≅ of k C (⨁ i, W i)) :=
  Iff.rfl

/-- A direct sum indexed by weights in `Λ` is a sum of members of `X`. -/
theorem isDirectSumOf_directSum {ι : Type w} [dec : DecidableEq ι] (weight : ι → Λ) :
    let W := fun i ↦ ↥(X (weight i))
    let _ := Comodule.directSum (R := k) (C := C) W
    IsDirectSumOf (of k C (⨁ i, W i)) X :=
  ⟨ι, dec, weight, ⟨Iso.refl _⟩⟩

/-- A single member of `X` is the sum over a singleton. -/
theorem isDirectSumOf_self (a : Λ) :
    IsDirectSumOf (X a) X := by
  let W := fun _ : PUnit.{w + 1} ↦ ↥(X a)
  let _ := Comodule.directSum (R := k) (C := C) W
  let e := (DirectSum.lid k ↥(X a) PUnit.{w + 1}).symm
  have he : e.toLinearMap = (Comodule.directSumLof (R := k) (C := C) W default).toLinearMap := by
    rw [Comodule.directSumLof_toLinearMap]
    exact LinearMap.ext fun m ↦ DirectSum.lid_symm_apply k m
  refine ⟨PUnit.{w + 1}, inferInstance, fun _ ↦ a, ⟨isoOfLinearEquiv k C e ?_⟩⟩
  rw [he]
  exact (Comodule.directSumLof (R := k) (C := C) W default).map_coact

/-- A zero comodule is the empty sum of members of `X`, even when `Λ` is empty. -/
theorem isDirectSumOf_of_isZero {M : ComoduleCat.{u, v, w} k C} (h : IsZero M) :
    IsDirectSumOf M X := by
  let W := fun i : PEmpty.{w + 1} ↦ ↥(X (PEmpty.elim i))
  let _ := Comodule.directSum (R := k) (C := C) W
  exact ⟨PEmpty.{w + 1}, inferInstance, PEmpty.elim,
    ⟨h.iso (isZero_of_subsingleton k C (of k C (⨁ i, W i)))⟩⟩

variable {X M} {N : ComoduleCat.{u, v, w} k C}

/-- An isomorphism preserves the property of being a sum of members of `X`. -/
theorem IsDirectSumOf.of_iso (h : IsDirectSumOf M X) (e : M ≅ N) :
    IsDirectSumOf N X := by
  obtain ⟨ι, dec, weight, ⟨i⟩⟩ := (isDirectSumOf_iff M X).mp h
  exact ⟨ι, dec, weight, ⟨e.symm.trans i⟩⟩

end DirectSum

variable {k : Type u} {C : Type v} [CommRing k]
  [AddCommMonoid C] [Module k C] [Coalgebra k C]
  {Λ : Type y} (M : ComoduleCat.{u, v, w} k C) (X : Λ → ComoduleCat.{u, v, w} k C)

/-- An ascending sequence of subcomodules of `M` presented as the images of an exhaustive
categorical filtration starting at zero. The cokernels of the successive transition maps
of this presentation are isomorphic to direct sums of members of `X`. If `C` is flat over
`k`, these cokernels identify with the successive quotients of the subcomodules
(see `FiltrationBy.isDirectSumOf_cokernel`). Only the images determine equality. -/
@[ext]
structure FiltrationBy where
  /-- The images in the ambient comodule, ordered by inclusion. -/
  stage : ℕ →o Subcomodule k C M
  /-- The inclusions of an exhaustive filtration have these images, and the cokernels of its
  successive transition maps are direct sums of members of `X`. -/
  presentation : ∃ F : Filtration M ℕ,
    (∀ n (m : M), m ∈ stage n ↔ ∃ z, F.ι.app n z = m) ∧ IsZero (F.obj 0) ∧
    (∀ m : M, ∃ n z, F.ι.app n z = m) ∧
    ∀ n : ℕ, IsDirectSumOf (cokernel ((FilteredObject.mk M F).stepMap (homOfLE n.le_succ))) X

/-- The comodule `M` has a filtration by `X` whose first stage covers `M`. -/
def HasOneStepFiltrationBy : Prop :=
  ∃ F : FiltrationBy M X, F.stage 1 = ⊤

/-- A witness for the one-step condition is a filtration by `X` whose first stage is all
of `M`. Recovering this witness does not require the comodule category to be balanced. -/
theorem hasOneStepFiltrationBy_def :
    HasOneStepFiltrationBy M X ↔ ∃ F : FiltrationBy M X, F.stage 1 = ⊤ :=
  Iff.rfl

variable {X M} {N : ComoduleCat.{u, v, w} k C}

/-- Take the images of a categorical filtration with zero initial object, exhaustive inclusions
and successive quotients given by direct sums of members of `X`. -/
noncomputable def _root_.CategoryTheory.Filtration.toFiltrationBy
    (F : Filtration M ℕ) (h₀ : IsZero (F.obj 0))
    (he : ∀ m : M, ∃ n z, F.ι.app n z = m)
    (hq : ∀ n : ℕ, IsDirectSumOf
      (cokernel ((FilteredObject.mk M F).stepMap (homOfLE n.le_succ))) X) :
    FiltrationBy M X where
  stage := {
    toFun := fun n ↦ Comodule.Hom.range (hom k C (F.ι.app n))
    monotone' := by
      intro i j hij
      apply Comodule.Hom.range_le_iff.mpr
      intro z
      refine Comodule.Hom.mem_range.mpr ⟨F.diagram.map (homOfLE hij) z, ?_⟩
      exact (Cocone.mk M F.ι).w_apply (homOfLE hij) z }
  presentation := ⟨F, fun _ _ ↦ Comodule.Hom.mem_range, h₀, he, hq⟩

/-- Membership in a stage of the image filtration means having a preimage at that stage. -/
@[simp]
theorem _root_.CategoryTheory.Filtration.mem_stage_toFiltrationBy
    (F : Filtration M ℕ) (h₀ he hq) (n : ℕ) (m : M) :
    m ∈ (CategoryTheory.Filtration.toFiltrationBy (X := X) F h₀ he hq).stage n ↔
      ∃ z, F.ι.app n z = m :=
  Comodule.Hom.mem_range

/-- The zeroth subcomodule is zero. -/
@[simp]
theorem FiltrationBy.stage_zero (G : FiltrationBy M X) : G.stage 0 = ⊥ := by
  obtain ⟨F, hs, h₀, -⟩ := G.presentation
  apply bot_unique
  intro m hm
  obtain ⟨z, rfl⟩ := (hs 0 m).mp hm
  rw [Subcomodule.mem_bot, h₀.eq_of_src (F.ι.app 0) 0, zero_apply]

/-- Every element of `M` belongs to some stage. -/
theorem FiltrationBy.exists_mem_stage (G : FiltrationBy M X) (m : M) :
    ∃ n, m ∈ G.stage n := by
  obtain ⟨F, hs, _, he, _⟩ := G.presentation
  obtain ⟨n, z, hz⟩ := he m
  exact ⟨n, (hs n m).mpr ⟨z, hz⟩⟩

/-- A sum of members of `X` admits the filtration with zero initial stage and all subsequent
stages equal to the ambient comodule. -/
theorem IsDirectSumOf.hasOneStepFiltrationBy (h : IsDirectSumOf M X) :
    HasOneStepFiltrationBy M X := by
  let Z : ComoduleCat.{u, v, w} k C := zero k C
  let _ : Mono (0 : Z ⟶ M) := (isZero_zero k C).mono _
  let A : ℕ → MonoOver M := fun n ↦
    Nat.casesOn n (MonoOver.mk (0 : Z ⟶ M)) (fun _ ↦ ⊤)
  -- At each successor the structure map is the identity of M.
  let t : ∀ n, A n ⟶ A (n + 1) := fun n ↦ MonoOver.leTop (A n)
  let F : Filtration M ℕ := ⟨Functor.ofSequence t⟩
  -- The sequence uses the identity of M as its stage-one arrow.
  have hs : Function.Surjective (F.ι.app 1) := fun m ↦
    ⟨m, (DFunLike.congr_fun (MonoOver.top_arrow M) m).trans (ComoduleCat.id_apply k C M m)⟩
  have he : ∀ m : M, ∃ n z, F.ι.app n z = m := fun m ↦ ⟨1, hs m⟩
  have hq (n : ℕ) : IsDirectSumOf
      (cokernel ((FilteredObject.mk M F).stepMap (homOfLE n.le_succ))) X := by
    have hm : (FilteredObject.mk M F).stepMap (homOfLE n.le_succ) = (A n).arrow := by
      unfold F
      rw [FilteredObject.stepMap_mk, Functor.ofSequence_map_homOfLE_succ]
      -- The target arrow at a successor is the identity of M.
      have hw := MonoOver.w (MonoOver.leTop (A n))
      rw [MonoOver.top_arrow] at hw
      exact (Category.comp_id (t n).hom.left).symm.trans hw
    apply (congrArg (fun q : F.obj n ⟶ F.obj (n + 1) ↦
      IsDirectSumOf (cokernel q) X) hm).mpr
    cases n with
    | zero => exact h.of_iso cokernelZeroIsoTarget.symm
    | succ n => exact isDirectSumOf_of_isZero X (isZero_cokernel_of_epi (𝟙 M))
  -- The domain of the initial arrow is Z by construction.
  have h₀ : IsZero (F.obj 0) := isZero_zero k C
  refine ⟨F.toFiltrationBy h₀ he hq, top_unique ?_⟩
  intro m _
  exact (F.mem_stage_toFiltrationBy h₀ he hq 1 m).mpr (hs m)

/-- A sum of members of `X` admits a filtration by `X`. -/
theorem IsDirectSumOf.nonempty_filtrationBy (h : IsDirectSumOf M X) :
    Nonempty (FiltrationBy M X) := by
  obtain ⟨G, _⟩ := (hasOneStepFiltrationBy_def M X).mp h.hasOneStepFiltrationBy
  exact ⟨G⟩

section Flat

variable [Module.Flat k C]

/-- The cokernel of each successive stage inclusion is a sum of members of `X`. -/
theorem FiltrationBy.isDirectSumOf_cokernel (G : FiltrationBy M X) (n : ℕ) :
    IsDirectSumOf
      (cokernel (ofHom k C (Subcomodule.inclusion (G.stage.monotone n.le_succ)))) X := by
  obtain ⟨F, hs, _, _, hq⟩ := G.presentation
  let a (i : ℕ) : F.obj i ⟶ of k C (G.stage i) :=
    ofHom k C ((hom k C (F.ι.app i)).codRestrict (G.stage i)
      (fun z ↦ (hs i _).mpr ⟨z, rfl⟩))
  have ha (i : ℕ) : a i ≫ ofHom k C (G.stage i).subtype = F.ι.app i :=
    (ofHom_comp k C _ _).symm.trans
      (congrArg (ofHom k C) (Comodule.Hom.subtype_comp_codRestrict _ _ _))
  let _ (i : ℕ) : IsIso (a i) := by
    let _ : Mono (a i) := mono_of_mono_fac (ha i)
    let _ : Epi (a i) := ConcreteCategory.epi_of_surjective _ (by
      intro m
      obtain ⟨z, hz⟩ := (hs i _).mp m.property
      refine ⟨z, Subtype.ext ?_⟩
      rw [ofHom_apply, Comodule.Hom.codRestrict_apply]
      exact hz)
    exact isIso_of_mono_of_epi _
  refine (hq n).of_iso (cokernel.mapIso _ _ (asIso (a n)) (asIso (a (n + 1))) ?_)
  let _ := ConcreteCategory.mono_of_injective (ofHom k C (G.stage (n + 1)).subtype)
    (G.stage (n + 1)).subtype_injective
  apply (cancel_mono (ofHom k C (G.stage (n + 1)).subtype)).mp
  rw [asIso_hom, asIso_hom, Category.assoc, Category.assoc, ha]
  rw [ofHom_inclusion_comp_ofHom_subtype (G.stage.monotone n.le_succ), ha]
  simpa only [← FilteredObject.filtration_ι_app] using
    (FilteredObject.mk M F).stepMap_stepι (homOfLE n.le_succ)

/-- An exhaustive ascending chain starting at zero gives a filtration by `X` if each successive
cokernel is a sum of members of `X`. -/
noncomputable def _root_.OrderHom.toFiltrationBy
    (stage : ℕ →o Subcomodule k C M)
    (h₀ : stage 0 = ⊥) (he : ∀ m : M, ∃ n, m ∈ stage n)
    (hq : ∀ n : ℕ, IsDirectSumOf
      (cokernel (ofHom k C (Subcomodule.inclusion (stage.monotone n.le_succ)))) X) :
    FiltrationBy M X := by
  let F : Filtration M ℕ := ⟨{
    obj i := MonoOver.mk (hf := ConcreteCategory.mono_of_injective _
      (stage i).subtype_injective) (ofHom k C (stage i).subtype)
    map g := MonoOver.homMk (ofHom k C (Subcomodule.inclusion (stage.monotone (leOfHom g))))
      (ofHom_inclusion_comp_ofHom_subtype (stage.monotone (leOfHom g))) }⟩
  refine F.toFiltrationBy ?_ ?_ ?_
  · let _ : Subsingleton (stage 0) :=
      (stage 0).toSubmoduleEquiv.toEquiv.subsingleton_congr.mpr
        (Submodule.subsingleton_iff_eq_bot.mpr (Subcomodule.toSubmodule_eq_bot.mpr h₀))
    exact isZero_of_subsingleton k C (of k C (stage 0))
  · intro m
    obtain ⟨i, hm⟩ := he m
    exact ⟨i, ⟨m, hm⟩, (stage i).subtype_apply _⟩
  · intro n
    unfold F
    rw [FilteredObject.stepMap_mk]
    exact hq n

/-- The stages of the constructed filtration by `X` are the original subcomodules. -/
@[simp]
theorem _root_.OrderHom.stage_toFiltrationBy
    (stage : ℕ →o Subcomodule k C M) (h₀ he hq) :
    (OrderHom.toFiltrationBy (X := X) stage h₀ he hq).stage = stage := by
  apply OrderHom.ext
  funext i
  apply Subcomodule.ext
  intro m
  -- In this diagram F.ι.app i is the bundled subtype map by construction.
  unfold OrderHom.toFiltrationBy
  dsimp only
  exact (CategoryTheory.Filtration.mem_stage_toFiltrationBy _ _ _ _ i m).trans
    (Set.ext_iff.mp (stage i).range_subtype m)

end Flat

/-- In a balanced comodule category, a comodule has a one-step filtration by `X`
precisely when it is a direct sum of members of `X`. -/
theorem hasOneStepFiltrationBy_iff [Balanced (ComoduleCat.{u, v, w} k C)] :
    HasOneStepFiltrationBy M X ↔ IsDirectSumOf M X := by
  refine ⟨?_, IsDirectSumOf.hasOneStepFiltrationBy⟩
  rintro ⟨G, hG⟩
  obtain ⟨F, hs, h₀, _, hq⟩ := G.presentation
  have h : Function.Surjective (F.ι.app 1) := fun m ↦
    (hs 1 m).mp (by rw [hG]; exact Subcomodule.mem_top m)
  let _ := ConcreteCategory.epi_of_surjective (F.ι.app 1) h
  let _ := isIso_of_mono_of_epi (F.ι.app 1)
  have hz : (FilteredObject.mk M F).stepMap (homOfLE (Nat.le_succ 0)) = 0 :=
    h₀.eq_of_src _ _
  exact (hq 0).of_iso (cokernelIsoOfEq hz ≪≫ cokernelZeroIsoTarget ≪≫ asIso (F.ι.app 1))

/-- Existence of a filtration by `X` is invariant under isomorphism. -/
theorem _root_.CategoryTheory.Iso.nonempty_filtrationBy_iff (e : M ≅ N) :
    Nonempty (FiltrationBy M X) ↔ Nonempty (FiltrationBy N X) := by
  have transport {A B : ComoduleCat.{u, v, w} k C} (i : A ≅ B) (G : FiltrationBy A X) :
      Nonempty (FiltrationBy B X) := by
    obtain ⟨F, _, h₀, he, hq⟩ := G.presentation
    refine ⟨CategoryTheory.Filtration.toFiltrationBy
      ⟨F.toMonoOver ⋙ MonoOver.map i.hom⟩ h₀ ?_ ?_⟩
    · intro m
      obtain ⟨n, z, hz⟩ := he (i.inv m)
      refine ⟨n, z, ?_⟩
      calc
        _ = (F.ι.app n ≫ i.hom) z :=
          DFunLike.congr_fun (F.ι_app_map i.hom n) z
        _ = i.hom (F.ι.app n z) := ComoduleCat.comp_apply k C (F.ι.app n) i.hom z
        _ = i.hom (i.inv m) := congrArg i.hom hz
        _ = m := i.inv_hom_id_apply m
    · intro n
      rw [FilteredObject.stepMap_map]
      exact hq n
  exact ⟨fun ⟨G⟩ ↦ transport e G, fun ⟨G⟩ ↦ transport e.symm G⟩

end TauCeti.ComoduleCat

namespace CoalgHom

universe u v w x y

variable {k : Type u} {C : Type v} {D : Type w} [CommRing k]
  [AddCommMonoid C] [Module k C] [Coalgebra k C] [Module.Flat k C]
  [AddCommMonoid D] [Module k D] [Coalgebra k D]
  {Λ : Type y} (f : C →ₗc[k] D) (V : Λ → ComoduleCat.{u, w, x} k D)
  (M : ComoduleCat.{u, v, max v x} k C)

-- The abbreviation lets the general sum lemmas apply to induced comodules.
/-- `M` is isomorphic to a direct sum of comodules induced along `f` from members of `V`. -/
abbrev IsDirectSumOfInduced : Prop :=
  IsDirectSumOf M ((inducedFunctor f).obj ∘ V)

-- The abbreviation retains the stage projections of the general filtration.
/-- A filtration whose successive quotients are direct sums induced from `V` along `f`. -/
abbrev GoodFiltration :=
  FiltrationBy M ((inducedFunctor f).obj ∘ V)

-- The abbreviation lets the general one-step criterion apply directly.
/-- `M` has a good filtration relative to `f` and `V` whose first stage is all of `M`. -/
abbrev HasOneStepGoodFiltration : Prop :=
  HasOneStepFiltrationBy M ((inducedFunctor f).obj ∘ V)

end CoalgHom
