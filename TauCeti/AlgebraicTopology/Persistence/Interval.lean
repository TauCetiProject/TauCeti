/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Module
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Interval modules and interval decompositions

For an order-connected set `I ⊆ ℝ`, the interval module `intervalModule R I hI` is the persistence
module whose space at `t` is `R` when `t ∈ I` and `0` otherwise, with identity maps inside `I`
(Chazal–de Silva–Glisse–Oudot, *The Structure and Stability of Persistence Modules*; Oudot,
*Persistence Theory*). Order-connectedness is what makes it a functor:
if `s ≤ t ≤ u` with `s, u ∈ I`, then `t ∈ I`, so the composite `V_s → V_t → V_u` is the identity,
like `V_s → V_u`. The space at `t` is realised as the functions on `{_u : Unit // t ∈ I}`, a type
with one point when `t ∈ I` and none otherwise.

An interval decomposition of a persistence module `V` is an isomorphism of `V` with a coproduct of
interval modules of nonempty order-connected sets. Its intervals are the bars of the barcode of
`V`, and the rank invariant counts them: for `s ≤ t`, `rankInv V s t` is the number of intervals
containing both `s` and `t`. The rank invariant is defined for every module, so this count is how
statements about barcodes and persistence diagrams reach modules through their ranks. The proof
uses that ranks are additive over coproducts (`TauCeti.rankInv_sigma`).

## Main definitions

* `TauCeti.intervalModule R I hI`: the interval module of an order-connected set `I`.
* `TauCeti.IntervalDecomposition V`: an interval decomposition of `V`.

## Main results

* `TauCeti.rankInv_intervalModule_of_mem`, `TauCeti.rankInv_intervalModule_of_notMem_left`,
  `TauCeti.rankInv_intervalModule_of_notMem_right`: the rank invariant of an interval module at
  `s ≤ t` is `1` when `s, t ∈ I` and `0` otherwise.
* `TauCeti.rankInv_sigma_intervalModule`: the rank invariant of a coproduct of interval modules at
  `s ≤ t` is the number of intervals containing `s` and `t`.
* `TauCeti.rankInv_eq_encard_of_decomposition`: **the rank invariant counts intervals**, for any
  interval decomposition.
* `TauCeti.rankInv_eq_encard_of_decomposition_Ico`: for a decomposition into half-open bars
  `[b j, d j)`, the persistent Betti number at `s ≤ t` counts the bars with `b j ≤ s` and
  `t < d j`.

The coefficient ring `R` lives in `Type`, as the space of an interval module is `R` itself and
persistence modules take values in `ModuleCat.{0}`; the usual setting is a field.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace TauCeti

variable (R : Type) [Ring R]

open scoped Classical in
/-- The interval module of an order-connected set `I ⊆ ℝ`: its space at `t` is `R` when `t ∈ I` and
`0` otherwise, realised as the functions on `{_u : Unit // t ∈ I}`, and its structure maps are the
identity of `R` inside `I` and zero otherwise. -/
def intervalModule (I : Set ℝ) (hI : I.OrdConnected) : PersistenceModule R where
  obj t := ModuleCat.of R ({_u : Unit // t ∈ I} → R)
  map {s _} _ := if hs : s ∈ I then
    ModuleCat.ofHom (LinearMap.pi fun _ ↦ LinearMap.proj (⟨(), hs⟩ : {_u : Unit // s ∈ I}))
    else 0
  map_id t := by
    ext x ⟨⟨⟩, ht⟩
    simp [ht]
  map_comp {r s t} hrs hst := by
    by_cases hr : r ∈ I
    · ext x ⟨⟨⟩, ht⟩
      simp [hr, hI.out hr ht ⟨leOfHom hrs, leOfHom hst⟩]
    · simp [hr]

variable {R} {I : Set ℝ} {hI : I.OrdConnected} {s t : ℝ}

/-- Inside the interval, the space of an interval module is `R`. -/
def intervalModuleObjEquiv (ht : t ∈ I) : (intervalModule R I hI).obj t ≃ₗ[R] R :=
  have : Unique {_u : Unit // t ∈ I} := ⟨⟨(), ht⟩, fun _ ↦ rfl⟩
  LinearEquiv.funUnique {_u : Unit // t ∈ I} R R

/-- Inside the interval, `intervalModuleObjEquiv` evaluates a function on
`{_u : Unit // t ∈ I}` at its unique point. -/
private theorem intervalModuleObjEquiv_apply (ht : t ∈ I) (x : (intervalModule R I hI).obj t) :
    intervalModuleObjEquiv ht x = (x : {_u : Unit // t ∈ I} → R) ⟨(), ht⟩ :=
  -- `LinearEquiv.funUnique` evaluates at `default`, which is `⟨(), ht⟩` for the `Unique` instance
  -- built in `intervalModuleObjEquiv`
  rfl

/-- Out of a point of the interval, a structure map of an interval module evaluates a function
on `{_u : Unit // s ∈ I}` at its unique point. -/
private theorem intervalModule_map_hom_apply_of_mem (f : s ⟶ t) (hs : s ∈ I)
    (x : (intervalModule R I hI).obj s) (u : {_u : Unit // t ∈ I}) :
    (((intervalModule R I hI).map f).hom x : {_u : Unit // t ∈ I} → R) u =
      (x : {_u : Unit // s ∈ I} → R) ⟨(), hs⟩ := by
  simp only [intervalModule, hs, dite_true, ModuleCat.hom_ofHom]
  -- the map is `LinearMap.pi` of a projection, on `ModuleCat.of R ({_u : Unit // s ∈ I} → R)`;
  -- `simp` cannot use `LinearMap.pi_apply` here because the map is typed over the carrier of
  -- `ModuleCat.of`, which is the function type only after unfolding, so it is applied directly
  exact LinearMap.pi_apply _ _ _

/-- Inside the interval, the structure maps of an interval module are the identity of `R`. -/
@[simp]
theorem intervalModuleObjEquiv_map_hom_apply (f : s ⟶ t) (hs : s ∈ I) (ht : t ∈ I)
    (x : (intervalModule R I hI).obj s) :
    intervalModuleObjEquiv ht (((intervalModule R I hI).map f).hom x) =
      intervalModuleObjEquiv hs x := by
  rw [intervalModuleObjEquiv_apply, intervalModuleObjEquiv_apply,
    intervalModule_map_hom_apply_of_mem f hs]

/-- Outside the interval, the space of an interval module is zero. -/
theorem subsingleton_intervalModule_obj (ht : t ∉ I) :
    Subsingleton ((intervalModule R I hI).obj t) :=
  have : IsEmpty {_u : Unit // t ∈ I} := ⟨fun u ↦ ht u.property⟩
  inferInstanceAs (Subsingleton ({_u : Unit // t ∈ I} → R))

/-- A structure map of an interval module out of a point outside the interval is zero. -/
@[simp]
theorem intervalModule_map_of_notMem_left (f : s ⟶ t) (hs : s ∉ I) :
    (intervalModule R I hI).map f = 0 :=
  -- the defining `dite` takes its zero branch; the two zeros differ only in how the objects
  -- `(intervalModule R I hI).obj s` and `(intervalModule R I hI).obj t` are written
  dite_eq_right hs

/-- A structure map of an interval module into a point outside the interval is zero. -/
@[simp]
theorem intervalModule_map_of_notMem_right (f : s ⟶ t) (ht : t ∉ I) :
    (intervalModule R I hI).map f = 0 := by
  have := subsingleton_intervalModule_obj (R := R) (hI := hI) ht
  ext
  exact Subsingleton.elim _ _

/-- Inside the interval, the structure maps of an interval module over a nontrivial ring are
nonzero: they are the identity of `R`. -/
theorem intervalModule_map_ne_zero [Nontrivial R] (f : s ⟶ t) (hs : s ∈ I) (ht : t ∈ I) :
    (intervalModule R I hI).map f ≠ 0 := fun h ↦ by
  have := intervalModuleObjEquiv_map_hom_apply (R := R) (hI := hI) f hs ht
    ((intervalModuleObjEquiv hs).symm 1)
  rw [h, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, LinearEquiv.apply_symm_apply] at this
  exact zero_ne_one this

/-- Every interval module is pointwise finitely generated (over a field, pointwise
finite-dimensional). -/
theorem isPFD_intervalModule : IsPFD (intervalModule R I hI) :=
  isPFD_iff.2 fun t ↦ inferInstanceAs (Module.Finite R ({_u : Unit // t ∈ I} → R))

/-- Inside the interval, the structure map `V_s → V_t` of an interval module is surjective. -/
private theorem surjective_intervalModule_map (f : s ⟶ t) (hs : s ∈ I) (ht : t ∈ I) :
    Function.Surjective ((intervalModule R I hI).map f).hom := fun y ↦
  ⟨(intervalModuleObjEquiv hs).symm (intervalModuleObjEquiv ht y),
    (intervalModuleObjEquiv ht).injective <| by
      rw [intervalModuleObjEquiv_map_hom_apply f hs ht, LinearEquiv.apply_symm_apply]⟩

/-- The range of a structure map `V_s → V_t` of an interval module is zero unless `s, t ∈ I`. -/
private theorem subsingleton_range_intervalModule_map (f : s ⟶ t)
    (hst : s ∉ I ∨ t ∉ I) :
    Subsingleton (LinearMap.range ((intervalModule R I hI).map f).hom) := by
  rcases hst with hs | ht
  · rw [intervalModule_map_of_notMem_left f hs, ModuleCat.hom_zero, LinearMap.range_zero]
    infer_instance
  · have := subsingleton_intervalModule_obj (R := R) (hI := hI) ht
    infer_instance

/-- The structure maps of an interval module have free ranges. -/
private theorem free_range_intervalModule_map (f : s ⟶ t) :
    Module.Free R (LinearMap.range ((intervalModule R I hI).map f).hom) := by
  by_cases hst : s ∈ I ∧ t ∈ I
  · rw [LinearMap.range_eq_top_of_surjective _ (surjective_intervalModule_map f hst.1 hst.2)]
    exact Module.Free.of_equiv ((LinearEquiv.ofTop ⊤ rfl).trans (intervalModuleObjEquiv hst.2)).symm
  · have := subsingleton_range_intervalModule_map (R := R) (hI := hI) f (not_and_or.1 hst)
    infer_instance

/-- The rank of a structure map `V_s → V_t` of an interval module is the number of points of
`{_u : Unit // s ∈ I ∧ t ∈ I}`: one when `s, t ∈ I`, none otherwise. -/
private theorem rank_intervalModule_map [StrongRankCondition R] (f : s ⟶ t) :
    ((intervalModule R I hI).map f).hom.rank = Cardinal.mk {_u : Unit // s ∈ I ∧ t ∈ I} := by
  by_cases hst : s ∈ I ∧ t ∈ I
  · have : Unique {_u : Unit // s ∈ I ∧ t ∈ I} := ⟨⟨(), hst⟩, fun _ ↦ rfl⟩
    rw [LinearMap.rank, rank_range_of_surjective _ (surjective_intervalModule_map f hst.1 hst.2),
      (intervalModuleObjEquiv hst.2).rank_eq, Module.rank_self, Cardinal.mk_eq_one]
  · have := subsingleton_range_intervalModule_map (R := R) (hI := hI) f (not_and_or.1 hst)
    have : IsEmpty {_u : Unit // s ∈ I ∧ t ∈ I} := ⟨fun u ↦ hst u.property⟩
    rw [LinearMap.rank, rank_subsingleton', Cardinal.mk_eq_zero]

/-- The rank invariant of an interval module at `s ≤ t` with `s, t ∈ I` is `1`. -/
theorem rankInv_intervalModule_of_mem [StrongRankCondition R] (hs : s ∈ I) (ht : t ∈ I)
    (hst : s ≤ t) : rankInv (intervalModule R I hI) s t = 1 := by
  have : Unique {_u : Unit // s ∈ I ∧ t ∈ I} := ⟨⟨(), hs, ht⟩, fun _ ↦ rfl⟩
  rw [rankInv_of_le _ hst, rank_intervalModule_map, Cardinal.mk_eq_one, map_one]

/-- The rank invariant of an interval module vanishes at a first argument outside the interval. -/
theorem rankInv_intervalModule_of_notMem_left [Nontrivial R] (hs : s ∉ I) :
    rankInv (intervalModule R I hI) s t = 0 := by
  rw [rankInv_def]
  split_ifs
  · simp [hs]
  · rfl

/-- The rank invariant of an interval module vanishes at a second argument outside the
interval. -/
theorem rankInv_intervalModule_of_notMem_right [Nontrivial R] (ht : t ∉ I) :
    rankInv (intervalModule R I hI) s t = 0 := by
  rw [rankInv_def]
  split_ifs with hst
  · have := subsingleton_range_intervalModule_map (R := R) (hI := hI) (homOfLE hst) (.inr ht)
    rw [LinearMap.rank, rank_subsingleton', map_zero]
  · rfl

/-- The rank invariant of a coproduct of interval modules at `s ≤ t` is the number of intervals
containing both `s` and `t`. -/
theorem rankInv_sigma_intervalModule [StrongRankCondition R] {ι : Type} (I : ι → Set ℝ)
    (hI : ∀ j, (I j).OrdConnected) (hst : s ≤ t) :
    rankInv (∐ fun j ↦ intervalModule R (I j) (hI j)) s t = {j | s ∈ I j ∧ t ∈ I j}.encard := by
  have := fun j ↦ free_range_intervalModule_map (R := R) (hI := hI j) (homOfLE hst)
  -- the sum of the one-point-or-empty cardinals is the cardinal of the set of intervals counted
  let e : (Σ j, {_u : Unit // s ∈ I j ∧ t ∈ I j}) ≃ {j | s ∈ I j ∧ t ∈ I j} :=
    { toFun x := ⟨x.1, x.2.property⟩
      invFun j := ⟨j.val, (), j.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [rankInv_sigma _ hst]
  simp_rw [rank_intervalModule_map]
  rw [← Cardinal.mk_sigma, Cardinal.mk_congr e, Cardinal.toENat_mk, Set.encard]

variable (R) in
/-- An interval decomposition of a persistence module `V`: an indexed family of nonempty
order-connected sets `I j ⊆ ℝ` and an isomorphism of `V` with the coproduct of their interval
modules. The intervals `I j` are the bars of the barcode of `V`. -/
structure IntervalDecomposition (V : PersistenceModule R) where
  /-- The index type of the summands. -/
  ι : Type
  /-- The interval of each summand. -/
  I : ι → Set ℝ
  /-- Every interval is nonempty, so that no zero summand is listed. -/
  nonempty : ∀ j, (I j).Nonempty
  /-- Every interval is order-connected. -/
  ordConnected : ∀ j, (I j).OrdConnected
  /-- The isomorphism of `V` with the coproduct of the interval modules. -/
  iso : V ≅ ∐ fun j ↦ intervalModule R (I j) (ordConnected j)

/-- The interval module of a nonempty order-connected set is its own one-summand interval
decomposition. -/
def IntervalDecomposition.ofIntervalModule (hne : I.Nonempty) :
    IntervalDecomposition R (intervalModule R I hI) where
  ι := Unit
  I _ := I
  nonempty _ := hne
  ordConnected _ := hI
  iso := (coproductUniqueIso fun _ : Unit ↦ intervalModule R I hI).symm

variable {V : PersistenceModule R}

/-- **The rank invariant counts intervals.** For any interval decomposition of `V` and `s ≤ t`,
`rankInv V s t` is the number of intervals containing both `s` and `t`. -/
theorem rankInv_eq_encard_of_decomposition [StrongRankCondition R] (D : IntervalDecomposition R V)
    (hst : s ≤ t) : rankInv V s t = {j | s ∈ D.I j ∧ t ∈ D.I j}.encard := by
  rw [D.iso.rankInv_congr, rankInv_sigma_intervalModule _ _ hst]

/-- **The persistent Betti numbers of a barcode of half-open bars.** If every interval of a
decomposition of `V` is a half-open bar `[b j, d j)`, then for `s ≤ t` the rank invariant
`rankInv V s t` counts the bars with `b j ≤ s` and `t < d j`; on the diagonal, `rankInv V t t`
counts the bars alive at `t`. -/
theorem rankInv_eq_encard_of_decomposition_Ico [StrongRankCondition R]
    (D : IntervalDecomposition R V) {b d : D.ι → ℝ} (hD : ∀ j, D.I j = Set.Ico (b j) (d j))
    (hst : s ≤ t) : rankInv V s t = {j | b j ≤ s ∧ t < d j}.encard := by
  rw [rankInv_eq_encard_of_decomposition D hst]
  congr 1
  ext j
  simp only [hD, Set.mem_Ico, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, hst.trans_lt h.2⟩, h.1.trans hst, h.2⟩⟩

end TauCeti
