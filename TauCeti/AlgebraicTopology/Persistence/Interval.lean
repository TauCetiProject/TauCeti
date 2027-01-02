/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Module
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.LocalRing.RingHom.Basic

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
* `TauCeti.intervalModuleDesc` and `TauCeti.intervalModuleLift`: morphisms out of and into an
  interval module given by compatible vectors and linear forms, respectively.
* `TauCeti.IntervalDecomposition V`: an interval decomposition of `V`.
* `TauCeti.intervalModuleFiberHom I J s t`: the partial identity from the space of the interval
  module of `I` at `s` to that of `J` at `t`.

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
* `TauCeti.intervalModuleFiberHom_self`: the partial identity of a fiber to itself is the
  identity.
* `TauCeti.intervalModuleFiberHom_comp`: the partial identities `I_s → J_t → K_u` between fibers
  of interval modules compose to the partial identity `I_s → K_u` when `t ∈ J` whenever `s ∈ I`
  and `u ∈ K`.
* `TauCeti.isIso_intervalModule_map`: the structure maps inside the interval are isomorphisms.
* `TauCeti.intervalModule_comp_eq_zero_of_ne`: an endomorphism factoring through a different
  interval module vanishes.
* `TauCeti.intervalModule_end_app_injective` and `TauCeti.intervalModuleEndRingEquiv`:
  evaluation at a point of the interval determines and realizes all fiber endomorphisms.
* `TauCeti.intervalModuleEndOfFiber`: extend an endomorphism of a fiber on the support.
* `TauCeti.isLocalRing_end_intervalModule`: a nonempty interval module over a local ring has
  a local endomorphism ring.
* `CategoryTheory.Iso.intervalModule_eq`: over a nontrivial ring, isomorphic interval modules
  have the same support interval.

The rank computations assume that `R` satisfies the strong rank condition, and those with value `0`
only that `R` is nontrivial; both hold over a field. The coefficient ring `R` lives in `Type`, as
the space of an interval module is `R` itself and persistence modules take values in
`ModuleCat.{0}`; the usual setting is a field.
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
  simp [h] at this

section FiberHom

variable {J K : Set ℝ} {hJ : J.OrdConnected} {hK : K.OrdConnected} {u : ℝ}

open scoped Classical in
/-- The partial identity between fibers of two interval modules: the map from the space of
`intervalModule R I hI` at `s` to the space of `intervalModule R J hJ` at `t` that is the identity
of `R` when `s ∈ I` and `t ∈ J`, and zero otherwise. The structure maps of an interval module are
the partial identities between its own fibers (`TauCeti.intervalModule_map_eq_fiberHom`), and
partial identities between different interval modules can be used to construct interleavings
when the endpoints of the intervals are close (`TauCeti.isInterleaved_intervalModule`). -/
def intervalModuleFiberHom (I J : Set ℝ) {hI : I.OrdConnected} {hJ : J.OrdConnected} (s t : ℝ) :
    (intervalModule R I hI).obj s ⟶ (intervalModule R J hJ).obj t :=
  if h : s ∈ I ∧ t ∈ J then
    ModuleCat.ofHom ((intervalModuleObjEquiv (hI := hJ) h.2).symm.toLinearMap ∘ₗ
      (intervalModuleObjEquiv (hI := hI) h.1).toLinearMap)
  else 0

/-- A partial identity out of a point outside the first interval is zero. -/
@[simp]
theorem intervalModuleFiberHom_of_notMem_left (hs : s ∉ I) :
    intervalModuleFiberHom (R := R) (hI := hI) (hJ := hJ) I J s t = 0 :=
  dite_eq_right fun h ↦ hs h.1

/-- A partial identity into a point outside the second interval is zero. -/
@[simp]
theorem intervalModuleFiberHom_of_notMem_right (ht : t ∉ J) :
    intervalModuleFiberHom (R := R) (hI := hI) (hJ := hJ) I J s t = 0 :=
  dite_eq_right fun h ↦ ht h.2

/-- Inside both intervals, a partial identity is the identity of `R`. -/
@[simp]
theorem intervalModuleObjEquiv_fiberHom_hom_apply (hs : s ∈ I) (ht : t ∈ J)
    (x : (intervalModule R I hI).obj s) :
    intervalModuleObjEquiv ht ((intervalModuleFiberHom (hJ := hJ) I J s t).hom x) =
      intervalModuleObjEquiv hs x := by
  have key : intervalModuleFiberHom (R := R) (hI := hI) (hJ := hJ) I J s t =
      ModuleCat.ofHom ((intervalModuleObjEquiv (hI := hJ) ht).symm.toLinearMap ∘ₗ
        (intervalModuleObjEquiv (hI := hI) hs).toLinearMap) :=
    dite_eq_left ⟨hs, ht⟩
  simp [key]

/-- Two maps between fibers of interval modules agree when they agree inside both intervals. -/
theorem intervalModule_obj_hom_ext {f g : (intervalModule R I hI).obj s ⟶
      (intervalModule R J hJ).obj t}
    (h : ∀ (_ : s ∈ I) (ht : t ∈ J) (x : (intervalModule R I hI).obj s),
      intervalModuleObjEquiv ht (f.hom x) = intervalModuleObjEquiv ht (g.hom x)) : f = g := by
  by_cases hs : s ∈ I
  · by_cases ht : t ∈ J
    · exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ (intervalModuleObjEquiv ht).injective
        (h hs ht x))
    · have := subsingleton_intervalModule_obj (R := R) (hI := hJ) ht
      exact (ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _
  · have := subsingleton_intervalModule_obj (R := R) (hI := hI) hs
    exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _

/-- The structure maps of an interval module are the partial identities between its fibers. -/
theorem intervalModule_map_eq_fiberHom (f : s ⟶ t) :
    (intervalModule R I hI).map f = intervalModuleFiberHom I I s t := by
  by_cases hs : s ∈ I
  · refine intervalModule_obj_hom_ext fun _ ht x ↦ ?_
    rw [intervalModuleObjEquiv_map_hom_apply f hs ht, intervalModuleObjEquiv_fiberHom_hom_apply hs]
  · rw [intervalModule_map_of_notMem_left f hs, intervalModuleFiberHom_of_notMem_left hs]

/-- The partial identity of a fiber of an interval module to itself is the identity. -/
@[simp]
theorem intervalModuleFiberHom_self :
    intervalModuleFiberHom (R := R) (hI := hI) (hJ := hI) I I s s = 𝟙 _ := by
  rw [← intervalModule_map_eq_fiberHom (𝟙 s), CategoryTheory.Functor.map_id]

/-- **Composition of partial identities.** The partial identities `I_s → J_t → K_u` compose to the
partial identity `I_s → K_u` provided `t ∈ J` whenever `s ∈ I` and `u ∈ K`. -/
theorem intervalModuleFiberHom_comp (h : s ∈ I → u ∈ K → t ∈ J) :
    intervalModuleFiberHom (hI := hI) (hJ := hJ) I J s t ≫
        intervalModuleFiberHom (R := R) (hI := hJ) (hJ := hK) J K t u =
      intervalModuleFiberHom I K s u := by
  refine intervalModule_obj_hom_ext fun hs hu x ↦ ?_
  have ht := h hs hu
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, intervalModuleObjEquiv_fiberHom_hom_apply ht hu,
    intervalModuleObjEquiv_fiberHom_hom_apply hs ht,
    intervalModuleObjEquiv_fiberHom_hom_apply hs hu]

end FiberHom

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

/-- Structure maps between points of the support of an interval module are isomorphisms. -/
theorem isIso_intervalModule_map (f : s ⟶ t) (hs : s ∈ I) (ht : t ∈ I) :
    IsIso ((intervalModule R I hI).map f) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ⟨?_, surjective_intervalModule_map f hs ht⟩
  intro x y h
  apply (intervalModuleObjEquiv hs).injective
  rw [← intervalModuleObjEquiv_map_hom_apply f hs ht x, h,
    intervalModuleObjEquiv_map_hom_apply f hs ht y]

section

variable {J : Set ℝ} {hJ : J.OrdConnected}

/-- If two maps in opposite directions are both nonzero at a common point, the first
interval cannot extend beyond the second in either direction. -/
private theorem subset_of_intervalModule_app_ne_zero
    (f : intervalModule R I hI ⟶ intervalModule R J hJ)
    (g : intervalModule R J hJ ⟶ intervalModule R I hI)
    {t : ℝ} (hf : f.app t ≠ 0) (hg : g.app t ≠ 0) : I ⊆ J := by
  have ht : t ∈ I := by
    by_contra hn
    have := subsingleton_intervalModule_obj (R := R) (hI := hI) hn
    exact hg ((ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _)
  intro s hs
  by_contra hn
  rcases le_total s t with h | h
  · have := isIso_intervalModule_map (R := R) (hI := hI) (homOfLE h) hs ht
    apply hf
    apply (cancel_epi ((intervalModule R I hI).map (homOfLE h))).1
    rw [f.naturality, intervalModule_map_of_notMem_left _ hn, comp_zero, comp_zero]
  · have := isIso_intervalModule_map (R := R) (hI := hI) (homOfLE h) ht hs
    apply hg
    apply (cancel_mono ((intervalModule R I hI).map (homOfLE h))).1
    rw [← g.naturality, intervalModule_map_of_notMem_right _ hn, zero_comp, zero_comp]

/-- An endomorphism of an interval module that factors through an interval module on
a different support is zero. -/
theorem intervalModule_comp_eq_zero_of_ne (hne : I ≠ J)
    (f : intervalModule R I hI ⟶ intervalModule R J hJ)
    (g : intervalModule R J hJ ⟶ intervalModule R I hI) : f ≫ g = 0 := by
  apply NatTrans.ext
  funext t
  rw [NatTrans.comp_app, NatTrans.app_zero]
  by_cases hf : f.app t = 0
  · rw [hf, zero_comp]
  by_cases hg : g.app t = 0
  · rw [hg, comp_zero]
  exact (hne (Set.Subset.antisymm (subset_of_intervalModule_app_ne_zero f g hf hg)
    (subset_of_intervalModule_app_ne_zero g f hg hf))).elim

end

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
  /-- Every interval is nonempty, so that no zero summand is listed when `R` is nontrivial. -/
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

/-- An endomorphism of an interval module is determined by its component at any point in its
interval. -/
theorem intervalModule_end_app_injective (ht : t ∈ I) :
    Function.Injective (fun α : End (intervalModule R I hI) ↦ α.asHom.app t) := by
  let F := intervalModule R I hI
  intro α β h
  have ht' : α.asHom.app t = β.asHom.app t := h
  apply End.ext
  apply NatTrans.ext
  funext b
  by_cases hb : b ∈ I
  · rcases le_total b t with hbt | htb
    · let f : b ⟶ t := homOfLE hbt
      have := isIso_intervalModule_map (R := R) (hI := hI) f hb ht
      exact (cancel_mono (F.map f)).1 <| by
        rw [← α.asHom.naturality f, ← β.asHom.naturality f, ht']
    · let f : t ⟶ b := homOfLE htb
      have := isIso_intervalModule_map (R := R) (hI := hI) f ht hb
      exact (cancel_epi (F.map f)).1 <| by rw [α.asHom.naturality f, β.asHom.naturality f, ht']
  · have := subsingleton_intervalModule_obj (R := R) (hI := hI) hb
    exact (ModuleCat.isZero_of_subsingleton (F.obj b)).eq_of_tgt _ _

section

variable (x : ∀ a, a ∈ I → V.obj a)
  (hx : ∀ ⦃a b⦄ (f : a ⟶ b) (ha : a ∈ I) (hb : b ∈ I), V.map f (x a ha) = x b hb)
  (dead : ∀ ⦃a b⦄ (f : a ⟶ b) (ha : a ∈ I), b ∉ I → V.map f (x a ha) = 0)

/-- Compatible vectors on `I` that die past its right boundary define a morphism from the
interval module, sending the generator of each nonzero fiber to the given vector. -/
def intervalModuleDesc : intervalModule R I hI ⟶ V := by
  classical
  refine { app := fun a ↦ if ha : a ∈ I then ConcreteCategory.ofHom
              (LinearMap.toSpanSingleton R _ (x a ha) ∘ₗ (intervalModuleObjEquiv ha).toLinearMap)
            else 0
           naturality := ?_ }
  intro a b f
  by_cases ha : a ∈ I
  · rw [dite_eq_left ha]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    by_cases hb : b ∈ I
    · simp [hb, intervalModuleObjEquiv_map_hom_apply f ha hb, hx f ha hb]
    · simp [hb, dead f ha hb]
  · rw [dite_eq_right ha, intervalModule_map_of_notMem_left f ha, zero_comp, zero_comp]

/-- On the interval, the component sends a scalar to its multiple of the chosen vector. -/
@[simp]
theorem intervalModuleDesc_app_of_mem (ht : t ∈ I) :
    (intervalModuleDesc (hI := hI) x hx dead).app t = ConcreteCategory.ofHom (C := ModuleCat R)
      (LinearMap.toSpanSingleton R _ (x t ht) ∘ₗ (intervalModuleObjEquiv ht).toLinearMap) := by
  unfold intervalModuleDesc
  exact dite_eq_left ht

/-- The component outside the interval is zero. -/
@[simp]
theorem intervalModuleDesc_app_of_notMem (ht : t ∉ I) :
    (intervalModuleDesc (hI := hI) x hx dead).app t = 0 := by
  unfold intervalModuleDesc
  exact dite_eq_right ht

variable (p : ∀ a, a ∈ I → V.obj a →ₗ[R] R)
  (hp : ∀ ⦃a b⦄ (f : a ⟶ b) (ha : a ∈ I) (hb : b ∈ I), p b hb ∘ₗ (V.map f).hom = p a ha)
  (early : ∀ ⦃a b⦄ (f : a ⟶ b), a ∉ I → ∀ hb : b ∈ I, p b hb ∘ₗ (V.map f).hom = 0)

/-- Compatible forms on `I` vanishing on images from before its left boundary define a morphism
into the interval module. -/
def intervalModuleLift : V ⟶ intervalModule R I hI := by
  classical
  refine { app := fun b ↦ if hb : b ∈ I then ConcreteCategory.ofHom
              ((intervalModuleObjEquiv hb).symm.toLinearMap ∘ₗ p b hb) else 0
           naturality := ?_ }
  intro a b f
  by_cases hb : b ∈ I
  · rw [dite_eq_left hb]
    by_cases ha : a ∈ I
    · rw [dite_eq_left ha]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      apply (intervalModuleObjEquiv hb).injective
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        LinearEquiv.coe_toLinearMap, intervalModuleObjEquiv_map_hom_apply f ha hb,
        LinearEquiv.apply_symm_apply]
      exact DFunLike.congr_fun (hp f ha hb) z
    · rw [dite_eq_right ha, zero_comp]
      apply ModuleCat.hom_ext
      simp [LinearMap.comp_assoc, early f ha hb]
  · rw [dite_eq_right hb, intervalModule_map_of_notMem_right f hb, comp_zero, comp_zero]

/-- On the interval, the component is the given form in the canonical coordinate. -/
@[simp]
theorem intervalModuleLift_app_of_mem (ht : t ∈ I) :
    (intervalModuleLift (hI := hI) p hp early).app t =
      ConcreteCategory.ofHom (C := ModuleCat R)
        ((intervalModuleObjEquiv ht).symm.toLinearMap ∘ₗ p t ht) := by
  unfold intervalModuleLift
  exact dite_eq_left ht

/-- The component outside the interval is zero. -/
@[simp]
theorem intervalModuleLift_app_of_notMem (ht : t ∉ I) :
    (intervalModuleLift (hI := hI) p hp early).app t = 0 := by
  unfold intervalModuleLift
  exact dite_eq_right ht

/-- The two maps split off the interval module if the form takes value one on the vector at
one point of the interval. -/
@[reassoc]
theorem intervalModuleDesc_comp_intervalModuleLift (ht : t ∈ I) (h : p t ht (x t ht) = 1) :
    intervalModuleDesc (hI := hI) x hx dead ≫ intervalModuleLift p hp early = 𝟙 _ := by
  let i := intervalModuleDesc (hI := hI) x hx dead
  let r := intervalModuleLift (hI := hI) p hp early
  suffices he : (i ≫ r).app t = NatTrans.app (𝟙 (intervalModule R I hI)) t from
    congrArg End.asHom (intervalModule_end_app_injective (hI := hI) ht
      (a₁ := End.of (i ≫ r)) (a₂ := End.of (𝟙 _)) he)
  rw [NatTrans.comp_app, NatTrans.id_app, intervalModuleDesc_app_of_mem _ _ _ ht,
    intervalModuleLift_app_of_mem _ _ _ ht]
  apply ModuleCat.hom_ext
  ext z
  simp [h]

end

/-- Extend an endomorphism of a fiber inside the interval to the whole interval module
by transporting the image of the generator through `intervalModuleObjEquiv` on the support. -/
def intervalModuleEndOfFiber (ht : t ∈ I) (g : End ((intervalModule R I hI).obj t)) :
    End (intervalModule R I hI) := by
  let e (b : ℝ) (hb : b ∈ I) : (intervalModule R I hI).obj b ≃ₗ[R] R := intervalModuleObjEquiv hb
  let c := e t ht (g.asHom.hom ((e t ht).symm 1))
  refine End.of (intervalModuleDesc (fun b hb ↦ (e b hb).symm c) ?_ ?_)
  · intro a b f ha hb
    apply (e b hb).injective
    simp [e, intervalModuleObjEquiv_map_hom_apply f ha hb]
  · intro a b f _ hb
    simp [intervalModule_map_of_notMem_right f hb]

/-- The extension of a fiber endomorphism has that endomorphism at the chosen point. -/
@[simp]
theorem intervalModuleEndOfFiber_asHom_app (ht : t ∈ I)
    (g : End ((intervalModule R I hI).obj t)) :
    (intervalModuleEndOfFiber ht g).asHom.app t = g.asHom := by
  dsimp only [intervalModuleEndOfFiber]
  simp only [intervalModuleDesc_app_of_mem, ht]
  apply ModuleCat.hom_ext
  ext x
  simp only [ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.toSpanSingleton_apply]
  rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

/-- Evaluation at a point of an interval identifies endomorphisms of its interval module
with endomorphisms of the fiber at that point. This is the evaluation form of
Chazal–de Silva–Glisse–Oudot, *The Structure and Stability of Persistence Modules*, Prop. 2.5. -/
def intervalModuleEndRingEquiv (ht : t ∈ I) :
    End (intervalModule R I hI) ≃+* End ((intervalModule R I hI).obj t) where
  toFun α := End.of (α.asHom.app t)
  invFun := intervalModuleEndOfFiber (hI := hI) ht
  left_inv α := intervalModule_end_app_injective (hI := hI) ht
    (intervalModuleEndOfFiber_asHom_app ht (End.of (α.asHom.app t)))
  right_inv g := End.ext (intervalModuleEndOfFiber_asHom_app ht g)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The endomorphism ring equivalence evaluates a natural transformation at the chosen point. -/
@[simp]
theorem intervalModuleEndRingEquiv_apply (ht : t ∈ I) (α : End (intervalModule R I hI)) :
    intervalModuleEndRingEquiv ht α = End.of (α.asHom.app t) := by
  simp only [intervalModuleEndRingEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk]

/-- The inverse ring equivalence extends a fiber endomorphism with that prescribed
component. -/
@[simp]
theorem intervalModuleEndRingEquiv_symm_apply_asHom_app (ht : t ∈ I)
    (g : End ((intervalModule R I hI).obj t)) :
    ((intervalModuleEndRingEquiv ht).symm g).asHom.app t = g.asHom := by
  have heval : End.of (((intervalModuleEndRingEquiv ht).symm g).asHom.app t) = g := by
    rw [← intervalModuleEndRingEquiv_apply ht, RingEquiv.apply_symm_apply]
  exact congrArg End.asHom heval

/-- A nonempty interval module over a local ring has a local endomorphism ring. -/
theorem isLocalRing_end_intervalModule [IsLocalRing R] (hne : I.Nonempty) :
    IsLocalRing (End (intervalModule R I hI)) := by
  obtain ⟨t, ht⟩ := hne
  let r := (ModuleCat.endRingEquiv ((intervalModule R I hI).obj t)).trans
    (intervalModuleObjEquiv ht).conjRingEquiv
  exact ((RingEquiv.moduleEndSelf R).trans
    (r.symm.trans (intervalModuleEndRingEquiv ht).symm)).isLocalRing

/-- An isomorphism of interval modules over a nontrivial ring identifies their
support intervals. -/
theorem _root_.CategoryTheory.Iso.intervalModule_eq [Nontrivial R]
    {J : Set ℝ} {hJ : J.OrdConnected} (e : intervalModule R I hI ≅ intervalModule R J hJ) :
    I = J := by
  have subset_of_iso {A B : Set ℝ} {hA : A.OrdConnected} {hB : B.OrdConnected}
      (e : intervalModule R A hA ≅ intervalModule R B hB) : A ⊆ B := by
    intro b hb
    by_contra hn
    have := subsingleton_intervalModule_obj (R := R) (hI := hB) hn
    let l := (intervalModuleObjEquiv (hI := hA) hb).symm.trans (e.app b).toLinearEquiv
    exact one_ne_zero (l.injective (Subsingleton.elim (l 1) (l 0)))
  exact Set.Subset.antisymm (subset_of_iso e) (subset_of_iso e.symm)

end TauCeti
