/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Algebra.Category.ModuleCat.Products
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Dimension.LinearMap
import TauCeti.LinearAlgebra.Dimension.RankComp

/-!
# Persistence modules, rank invariants and `q`-tameness

A real-indexed persistence module over a ring `R` is a functor `ℝ ⥤ ModuleCat R`, with `ℝ` the
preorder category of Mathlib (`Preorder.smallCategory`): a family of modules `V_t` with maps
`V_s → V_t` for `s ≤ t`, compatible with composition (Chazal–de Silva–Glisse–Oudot, *The
Structure and Stability of Persistence Modules*, §2.1, p. 17). Its rank invariant
`rankInv V s t` is the rank of `V_s → V_t` as an element of `ℕ∞` when `s ≤ t`, with infinite
ranks sent to `⊤`, and is `0` when `t < s`. The module is `q`-tame when every structure map across
a positive gap has finite rank.

## Main definitions

* `TauCeti.PersistenceModule R`: the functor category `ℝ ⥤ ModuleCat.{0} R`.
* `TauCeti.IsPFD V`: every `V_t` is a finite `R`-module (pointwise finite generation; over a
  field this is pointwise finite-dimensionality).
* `TauCeti.PersistenceModule.IsCriticalSet V A`: the structure maps are isomorphisms across
  intervals `(s, t]` avoiding `A`.
* `TauCeti.PersistenceModule.IsFiniteType V`: `IsPFD V` with a finite critical set.
* `TauCeti.rankInv V s t`: the rank invariant.
* `TauCeti.IsQTame V`: `rankInv V s t < ⊤` whenever `s < t`.

## Main results

* `TauCeti.rankInv_le_rankInv`: ranks are monotone, `rankInv V s' t' ≤ rankInv V s t` for
  `s' ≤ s ≤ t ≤ t'`, since the long map factors through the short one; the one-sided forms are
  `TauCeti.rankInv_le_rankInv_left` and `TauCeti.rankInv_le_rankInv_right`.
* `TauCeti.rankInv_add_rankInv_le`: over a ring with rank–nullity,
  `rankInv V r t + rankInv V s u ≤ rankInv V s t + rankInv V r u` for `r ≤ s ≤ t ≤ u`.
* `TauCeti.PersistenceModule.map_hom_comp_map_hom`: two composable structure maps compose to the
  structure map across, with the elementwise forms `TauCeti.PersistenceModule.map_hom_map_hom_apply`
  and `TauCeti.PersistenceModule.map_hom_map_hom_apply_eq`.
* `TauCeti.rankInv_self`: on the diagonal the rank invariant is the rank of `V_t`; more generally
  `TauCeti.rankInv_eq_rank_obj_left` computes it as the rank of `V_s` when `V_s → V_t` is injective.
* `CategoryTheory.Iso.rankInv_congr`, `CategoryTheory.Iso.isPFD_congr`,
  `CategoryTheory.Iso.isQTame_congr`: the three notions are invariant under isomorphism of
  persistence modules.
* `TauCeti.IsPFD.isQTame`: over a ring with the strong rank condition (for instance a field),
  every pointwise finitely generated module is `q`-tame.
* `TauCeti.rankInv_sigma`: ranks are additive over coproducts. The coproduct of persistence
  modules is computed pointwise, its structure maps are the direct sums of the structure maps of
  the summands, and the rank of a direct sum of maps with free ranges is the sum of the ranks.

The definitions are stated over any ring; the usual setting is a field, which is a special case.
Over a field `𝕜`, `IsPFD` says that every `V_t` is finite-dimensional, and `rankInv V s t` is the
dimension of the image of `V_s → V_t`, with infinite dimensions collapsed to `⊤`: it counts the
features present at `s` that survive to `t`, and persistence diagrams are built from it. For
field-valued modules, `q`-tameness is the finiteness condition under which
Chazal–de Silva–Glisse–Oudot define the persistence diagram.
-/

public section

noncomputable section

open CategoryTheory Limits DirectSum

namespace TauCeti

universe u

variable (R : Type u) [Ring R]

/-- A real-indexed persistence module over `R`: a functor from the real line, as a preorder
category, to modules over `R`. -/
abbrev PersistenceModule := ℝ ⥤ ModuleCat.{0} R

variable {R}

/-- A persistence module is pointwise finitely generated when every `V_t` is a finite `R`-module.
Over a field this says that every `V_t` is finite-dimensional (pointwise finite-dimensional). -/
def IsPFD (V : PersistenceModule R) : Prop :=
  ∀ t, Module.Finite R (V.obj t)

/-- A finite set `A` is a critical set for `V` if the structure map from `s` to `t` is an
isomorphism whenever `(s, t]` avoids `A`. The set need not be minimal. -/
def PersistenceModule.IsCriticalSet (V : PersistenceModule R) (A : Finset ℝ) : Prop :=
  ∀ s t (h : s ≤ t), (∀ a ∈ A, a ∉ Set.Ioc s t) → IsIso (V.map (homOfLE h))

/-- The structure map condition characterizing a critical set. -/
theorem PersistenceModule.isCriticalSet_iff {V : PersistenceModule R} {A : Finset ℝ} :
    V.IsCriticalSet A ↔ ∀ s t (h : s ≤ t), (∀ a ∈ A, a ∉ Set.Ioc s t) →
      IsIso (V.map (homOfLE h)) := Iff.rfl

/-- A persistence module is of **finite type** if each fiber is finitely generated and
the structure maps are isomorphisms across every interval `(s, t]` avoiding some fixed
finite set of critical parameters. -/
def PersistenceModule.IsFiniteType (V : PersistenceModule R) : Prop :=
  IsPFD V ∧ ∃ A, V.IsCriticalSet A

/-- The pointwise finiteness and critical set conditions for finite type. -/
theorem PersistenceModule.isFiniteType_iff {V : PersistenceModule R} :
    V.IsFiniteType ↔ IsPFD V ∧ ∃ A, V.IsCriticalSet A := Iff.rfl

/-- The rank invariant: `rankInv V s t` is the rank of the structure map `V_s → V_t` in `ℕ∞`
(an infinite rank is `⊤`) when `s ≤ t`, and `0` when `t < s`. -/
def rankInv (V : PersistenceModule R) (s t : ℝ) : ℕ∞ :=
  if h : s ≤ t then Cardinal.toENat (V.map (homOfLE h)).hom.rank else 0

/-- A persistence module is `q`-tame when every structure map across a positive gap has finite
rank. -/
def IsQTame (V : PersistenceModule R) : Prop :=
  ∀ s t, s < t → rankInv V s t < ⊤

variable {V W : PersistenceModule R} {s s' t t' : ℝ}

/-- Unfolding `IsPFD`. -/
theorem isPFD_iff : IsPFD V ↔ ∀ t, Module.Finite R (V.obj t) := Iff.rfl

/-- Pointwise finite generation passes to retracts of persistence modules. -/
theorem IsPFD.of_retract (hV : IsPFD V) (r : Retract W V) : IsPFD W :=
  isPFD_iff.mpr fun t ↦
    have := isPFD_iff.mp hV t
    (r.app t).moduleFinite

/-- Unfolding `rankInv`. -/
theorem rankInv_def (V : PersistenceModule R) (s t : ℝ) :
    rankInv V s t =
      if h : s ≤ t then Cardinal.toENat (V.map (homOfLE h)).hom.rank else 0 := (rfl)

/-- Unfolding `IsQTame`. -/
theorem isQTame_iff : IsQTame V ↔ ∀ s t, s < t → rankInv V s t < ⊤ := Iff.rfl

/-- For `s ≤ t`, the rank invariant is the rank of the structure map `V_s → V_t`. -/
theorem rankInv_of_le (V : PersistenceModule R) (h : s ≤ t) :
    rankInv V s t = Cardinal.toENat (V.map (homOfLE h)).hom.rank := by
  simp [rankInv_def, h]

/-- The rank invariant vanishes below the diagonal. -/
@[simp]
theorem rankInv_eq_zero_of_gt (V : PersistenceModule R) (h : t < s) : rankInv V s t = 0 := by
  simp [rankInv_def, h.not_ge]

/-- On the diagonal, the rank invariant is the rank of `V_t`. -/
@[simp]
theorem rankInv_self (V : PersistenceModule R) (t : ℝ) :
    rankInv V t t = Cardinal.toENat (Module.rank R (V.obj t)) :=
  -- the structure map `V_t → V_t` is the identity, so its range is all of `V_t`
  (rankInv_of_le V le_rfl).trans <| congrArg _ <|
    rank_range_of_surjective _ fun x => ⟨x, by simp⟩

/-- If the structure map `V_s → V_t` is injective, the rank invariant at `(s, t)` is the rank of
`V_s`. -/
theorem rankInv_eq_rank_obj_left (V : PersistenceModule R) (h : s ≤ t)
    (hV : Function.Injective (V.map (homOfLE h)).hom) :
    rankInv V s t = Cardinal.toENat (Module.rank R (V.obj s)) := by
  rw [rankInv_of_le V h, LinearMap.rank, rank_range_of_injective _ hV]

/-- The rank invariant is at most the rank of the source module. -/
theorem rankInv_le_rank_obj_left (V : PersistenceModule R) (s t : ℝ) :
    rankInv V s t ≤ Cardinal.toENat (Module.rank R (V.obj s)) := by
  rw [rankInv_def]
  split_ifs
  · exact OrderHomClass.mono _ (LinearMap.rank_le_domain _)
  · exact zero_le

/-- The rank invariant is at most the rank of the target module. -/
theorem rankInv_le_rank_obj_right (V : PersistenceModule R) (s t : ℝ) :
    rankInv V s t ≤ Cardinal.toENat (Module.rank R (V.obj t)) := by
  rw [rankInv_def]
  split_ifs
  · exact OrderHomClass.mono _ (LinearMap.rank_le_range _)
  · exact zero_le

/-- Two composable structure maps of a persistence module compose to the structure map across,
as linear maps: morphisms of `ℝ` with the same ends are equal. -/
theorem PersistenceModule.map_hom_comp_map_hom (V : PersistenceModule R) {r s t : ℝ} (f : r ⟶ s)
    (g : s ⟶ t) (h : r ⟶ t) : (V.map g).hom ∘ₗ (V.map f).hom = (V.map h).hom := by
  rw [← ModuleCat.hom_comp, ← V.map_comp, Subsingleton.elim (f ≫ g) h]

/-- Two composable structure maps of a persistence module compose to the structure map across,
evaluated at an element. -/
theorem PersistenceModule.map_hom_map_hom_apply (V : PersistenceModule R) {r s t : ℝ} (f : r ⟶ s)
    (g : s ⟶ t) (h : r ⟶ t) (x : V.obj r) : (V.map g).hom ((V.map f).hom x) = (V.map h).hom x :=
  LinearMap.congr_fun (V.map_hom_comp_map_hom f g h) x

/-- Two composites of structure maps of a persistence module with the same ends agree, evaluated
at an element. -/
theorem PersistenceModule.map_hom_map_hom_apply_eq (V : PersistenceModule R) {r s s' t : ℝ}
    (f : r ⟶ s) (g : s ⟶ t) (f' : r ⟶ s') (g' : s' ⟶ t) (x : V.obj r) :
    (V.map g).hom ((V.map f).hom x) = (V.map g').hom ((V.map f').hom x) := by
  rw [V.map_hom_map_hom_apply f g (f ≫ g), V.map_hom_map_hom_apply f' g' (f ≫ g)]

/-- Lowering the first index can only lower the rank invariant: for `s' ≤ s ≤ t`, the map
`V_{s'} → V_t` factors through `V_s → V_t`. -/
theorem rankInv_le_rankInv_left (V : PersistenceModule R) (hs : s' ≤ s) (hst : s ≤ t) :
    rankInv V s' t ≤ rankInv V s t := by
  rw [rankInv_of_le V (hs.trans hst), rankInv_of_le V hst,
    ← V.map_hom_comp_map_hom (homOfLE hs) (homOfLE hst)]
  exact OrderHomClass.mono _ (LinearMap.rank_comp_le_left _ _)

/-- Raising the second index can only lower the rank invariant: for `s ≤ t ≤ t'`, the map
`V_s → V_{t'}` factors through `V_s → V_t`. -/
theorem rankInv_le_rankInv_right (V : PersistenceModule R) (hst : s ≤ t) (ht : t ≤ t') :
    rankInv V s t' ≤ rankInv V s t := by
  rw [rankInv_of_le V (hst.trans ht), rankInv_of_le V hst,
    ← V.map_hom_comp_map_hom (homOfLE hst) (homOfLE ht)]
  exact OrderHomClass.mono _ (LinearMap.rank_comp_le_right _ _)

/-- A structure map factoring through another has at most its rank. -/
theorem rankInv_le_rankInv_of_factorization (h : s ≤ t) (h' : s' ≤ t')
    (a : V.obj s ⟶ W.obj s') (b : W.obj t' ⟶ V.obj t)
    (hcomp : V.map (homOfLE h) = a ≫ W.map (homOfLE h') ≫ b) :
    rankInv V s t ≤ rankInv W s' t' := by
  rw [rankInv_of_le _ h, rankInv_of_le _ h', hcomp, ModuleCat.hom_comp, ModuleCat.hom_comp]
  exact OrderHomClass.mono _ ((LinearMap.rank_comp_le_left _ _).trans
    (LinearMap.rank_comp_le_right _ _))

/-- If `F s ≤ G s'`, `s' ≤ t'` and `G t' ≤ F t`, the rank invariant of `hF.functor ⋙ K` at
`(s, t)` is at most that of `hG.functor ⋙ K` at `(s', t')`. When `s ≤ t`, the first structure map
factors through the second. When `t < s`, the left rank invariant is zero. -/
theorem _root_.CategoryTheory.Functor.rankInv_functor_comp_le
    {P : Type*} [Preorder P] (K : P ⥤ ModuleCat.{0} R)
    {F G : ℝ → P} (hF : Monotone F) (hG : Monotone G) (hs : F s ≤ G s')
    (hst : s' ≤ t') (ht : G t' ≤ F t) :
    rankInv (hF.functor ⋙ K) s t ≤ rankInv (hG.functor ⋙ K) s' t' := by
  rcases lt_or_ge t s with h | h
  · simp [h]
  refine rankInv_le_rankInv_of_factorization h hst (K.map (homOfLE hs)) (K.map (homOfLE ht)) ?_
  simp only [Functor.comp_map, ← K.map_comp]
  -- Morphisms of a preorder are unique.
  congr 1

/-- Ranks are monotone: `rankInv V s' t' ≤ rankInv V s t` for `s' ≤ s ≤ t ≤ t'`, since the map
`V_{s'} → V_{t'}` factors through `V_s → V_t`. -/
theorem rankInv_le_rankInv (V : PersistenceModule R) (hs : s' ≤ s) (hst : s ≤ t)
    (ht : t ≤ t') : rankInv V s' t' ≤ rankInv V s t :=
  (rankInv_le_rankInv_left V hs (hst.trans ht)).trans (rankInv_le_rankInv_right V hst ht)

/-- Over a ring with rank–nullity (for instance a division ring), the rank invariant satisfies
`rankInv V r t + rankInv V s u ≤ rankInv V s t + rankInv V r u` for `r ≤ s ≤ t ≤ u`: this is the
Frobenius rank inequality for `V_r → V_s → V_t → V_u`. -/
theorem rankInv_add_rankInv_le [HasRankNullity.{0} R] (V : PersistenceModule R) {r s t u : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u) :
    rankInv V r t + rankInv V s u ≤ rankInv V s t + rankInv V r u := by
  have h := LinearMap.rank_comp_add_rank_comp_le (V.map (homOfLE hrs)).hom
    (V.map (homOfLE hst)).hom (V.map (homOfLE htu)).hom
  rw [V.map_hom_comp_map_hom _ _ (homOfLE (hrs.trans hst)),
    V.map_hom_comp_map_hom _ _ (homOfLE (hst.trans htu)),
    V.map_hom_comp_map_hom _ _ (homOfLE (hrs.trans (hst.trans htu)))] at h
  rw [rankInv_of_le V (hrs.trans hst), rankInv_of_le V (hst.trans htu), rankInv_of_le V hst,
    rankInv_of_le V (hrs.trans (hst.trans htu)), ← map_add, ← map_add]
  exact OrderHomClass.mono _ h

/-- Over a ring with the strong rank condition, every rank invariant of a pointwise finitely
generated module is finite, on and off the diagonal. -/
theorem IsPFD.rankInv_lt_top [StrongRankCondition R] (hV : IsPFD V) (s t : ℝ) :
    rankInv V s t < ⊤ := by
  have := hV s
  exact (rankInv_le_rank_obj_left V s t).trans_lt
    (Cardinal.toENat_lt_top.2 (Module.rank_lt_aleph0 R (V.obj s)))

/-- Over a ring with the strong rank condition (for instance a field), every pointwise finitely
generated persistence module is `q`-tame. -/
theorem IsPFD.isQTame [StrongRankCondition R] (hV : IsPFD V) : IsQTame V :=
  fun s t _ => hV.rankInv_lt_top s t

section Coproduct

variable {ι : Type}

/-- The structure map `V_s → V_t` of a coproduct of persistence modules has the rank of the direct
sum of the structure maps of the summands: evaluation identifies `(∐ F)_u` with `⨁ j, (F j)_u`
for every `u`, and these identifications carry the one map to the other. -/
private theorem rank_map_sigma (F : ι → PersistenceModule R) (h : s ≤ t) :
    ((∐ F).map (homOfLE h)).hom.rank =
      (lmap fun j ↦ ((F j).map (homOfLE h)).hom).rank := by
  classical
  let e : ∀ u : ℝ, (∐ F).obj u ≅ ModuleCat.of R (⨁ j, (F j).obj u) := fun u ↦
    sigmaObjIso F u ≪≫ ModuleCat.coprodIsoDirectSum fun j ↦ (F j).obj u
  -- the identifications `e u` are natural in `u`, so they conjugate one map to the other
  have key : ModuleCat.ofHom (lmap fun j ↦ ((F j).map (homOfLE h)).hom) =
      (e s).inv ≫ (∐ F).map (homOfLE h) ≫ (e t).hom := by
    rw [Iso.eq_inv_comp]
    simp only [e, Iso.trans_hom, Category.assoc, sigmaObjIso_hom_naturality_assoc,
      ModuleCat.coprodIsoDirectSum_hom_naturality]
  rw [← ModuleCat.hom_ofHom (lmap fun j ↦ ((F j).map (homOfLE h)).hom), key,
    ModuleCat.hom_comp, ModuleCat.hom_comp]
  exact (LinearMap.rank_equiv_comp_comp (e s).symm.toLinearEquiv (e t).toLinearEquiv _).symm

/-- **Ranks are additive over coproducts.** The rank invariant of a coproduct of persistence
modules is the sum of the ranks of the structure maps of the summands, when each of these maps has
a free range (automatic over a field). -/
theorem rankInv_sigma [StrongRankCondition R] (F : ι → PersistenceModule R) (h : s ≤ t)
    [∀ j, Module.Free R (LinearMap.range ((F j).map (homOfLE h)).hom)] :
    rankInv (∐ F) s t =
      Cardinal.toENat (Cardinal.sum fun j ↦ ((F j).map (homOfLE h)).hom.rank) := by
  rw [rankInv_of_le _ h, rank_map_sigma, rank_lmap]

end Coproduct

end TauCeti

namespace CategoryTheory.Iso

open TauCeti

variable {R : Type*} [Ring R] {V W : PersistenceModule R}

/-- Isomorphic persistence modules have the same rank invariant. -/
theorem rankInv_congr (e : V ≅ W) (s t : ℝ) : rankInv V s t = rankInv W s t := by
  rw [rankInv_def, rankInv_def]
  split_ifs with h
  · -- each structure map of `W` is a structure map of `V` conjugated by isomorphisms
    rw [← LinearMap.rank_equiv_comp_comp (e.app s).symm.toLinearEquiv (e.app t).toLinearEquiv]
    simp [← ModuleCat.hom_comp]
  · rfl

/-- Pointwise finite generation (`IsPFD`) is invariant under isomorphism. -/
theorem isPFD_congr (e : V ≅ W) : IsPFD V ↔ IsPFD W :=
  ⟨fun hV t => (hV t).equiv (e.app t).toLinearEquiv,
    fun hW t => (hW t).equiv (e.app t).symm.toLinearEquiv⟩

/-- `q`-tameness is invariant under isomorphism. -/
theorem isQTame_congr (e : V ≅ W) : IsQTame V ↔ IsQTame W := by
  simp only [isQTame_iff, e.rankInv_congr]

end CategoryTheory.Iso

namespace TauCeti.PersistenceModule

variable {R : Type*} [Ring R] {V W : PersistenceModule R} {A B : Finset ℝ}

/-- Every finite superset of a critical set is also a critical set. -/
theorem IsCriticalSet.mono (h : V.IsCriticalSet A) (hAB : A ⊆ B) :
    V.IsCriticalSet B :=
  fun s t hst hgap ↦ h s t hst fun a ha ↦ hgap a (hAB ha)

/-- A critical set for a persistence module is also a critical set for each retract. -/
theorem IsCriticalSet.of_retract (h : V.IsCriticalSet A) (r : Retract W V) :
    W.IsCriticalSet A := by
  intro s t hst hgap
  exact (MorphismProperty.isomorphisms _).of_retract
    (((evaluation ℝ (ModuleCat.{0} R)).map (homOfLE hst)).retractArrowApp r)
    (h s t hst hgap)

/-- A critical set for a persistence module works for any isomorphic module. -/
theorem IsCriticalSet.of_iso (h : V.IsCriticalSet A) (e : V ≅ W) :
    W.IsCriticalSet A :=
  fun s t hst hgap ↦ (NatIso.isIso_map_iff e _).mp (h s t hst hgap)

/-- Finite type is preserved by isomorphisms of persistence modules. -/
theorem IsFiniteType.of_iso (h : V.IsFiniteType) (e : V ≅ W) : W.IsFiniteType := by
  obtain ⟨hV, A, hA⟩ := h
  exact ⟨e.isPFD_congr.mp hV, A, hA.of_iso e⟩

end TauCeti.PersistenceModule
