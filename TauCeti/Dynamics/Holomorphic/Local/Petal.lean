/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Separation.Hausdorff

/-!
# Attracting and repelling petals at a fixed point

Let `x` be a fixed point of a map `g` that is injective on a neighbourhood `N` of `x`. An
*attracting petal* is a connected open set `P` with compact closure in `N ∩ g(N)` that `g` maps
into itself, up to the point `x`, and whose closure is contracted to `x` by the iterates of `g`; a
*repelling petal* is an attracting petal of the inverse map `g(N) → N`. Petals describe the dynamics
of a holomorphic map near a fixed point whose multiplier is a root of unity: there `x` lies in the
boundary of its petals, and finitely many of them fill a punctured neighbourhood of `x`.

The definitions make sense for a self-map of a topological space, and this file proves what follows
from them in that generality.

## Main definitions

* `TauCeti.IsAttractingPetal g x N P`: `P` is an attracting petal of `g` at `x`, relative to `N`.
* `TauCeti.IsRepellingPetal g x N P`: `P` is an attracting petal of an inverse of `g` on `N`.
* `TauCeti.IsLeauFatouFlower g x N P P'`: the families `P` and `P'` of attracting and of repelling
  petals alternate around `x` and fill a punctured neighbourhood of `x`.

## Main results

* `TauCeti.IsAttractingPetal.isFixedPt`: the base point of a petal is a fixed point.
* `TauCeti.IsAttractingPetal.mapsTo`: a petal that does not contain its base point is mapped into
  itself, if `g` is injective on `N`.
* `TauCeti.IsAttractingPetal.tendstoUniformlyOn_iterate`: the iterates of `g` converge uniformly
  to `x` on the closure of an attracting petal, if `g` is continuous there.
* `Set.LeftInvOn.isRepellingPetal_iff`: whether `P` is a repelling petal can be tested on any
  inverse of `g` on `N`.
* `TauCeti.IsAttractingPetal.eq_of_isPeriodicPt`, `TauCeti.IsRepellingPetal.eq_of_isPeriodicPt`,
  `TauCeti.IsLeauFatouFlower.eq_of_isPeriodicPt`: a petal, and a whole flower, contains no periodic
  orbit other than the fixed point.

## References

* J. Milnor, *Dynamics in One Complex Variable: Introductory Lectures*, Stony Brook IMS preprint
  1990/5, arXiv:math/9201272, §7, for the definition of a petal.
-/

public section

open Filter Function Set Topology

namespace TauCeti

section Topology

variable {X : Type*} [TopologicalSpace X] {g h : X → X} {x : X} {N N' P : Set X}

/-- `P` is an **attracting petal** of `g` at `x`, relative to a set `N` on which `g` is thought of
as injective: a connected open set with compact closure in `N ∩ g(N)`, such that
`g(closure P) ⊆ P ∪ {x}` and `⋂ₖ g^[k](closure P) = {x}`. -/
structure IsAttractingPetal (g : X → X) (x : X) (N P : Set X) : Prop where
  /-- A petal is open. -/
  isOpen : IsOpen P
  /-- A petal is connected. -/
  isConnected : IsConnected P
  /-- The closure of a petal is compact. -/
  isCompact_closure : IsCompact (closure P)
  /-- The closure of a petal lies in the domain and in the image of `g`. -/
  closure_subset : closure P ⊆ N ∩ g '' N
  /-- The closure of a petal is mapped into the petal, up to the base point. -/
  mapsTo_closure : MapsTo g (closure P) (insert x P)
  /-- The iterates contract the closure of a petal to the base point. -/
  iInter_image_iterate : ⋂ k : ℕ, g^[k] '' closure P = {x}

/-- `P` is a **repelling petal** of `g` at `x`, relative to a set `N` on which `g` is injective: an
attracting petal of an inverse `g(N) → N` of `g`. By `Set.LeftInvOn.isRepellingPetal_iff` it does
not matter which inverse is used. -/
def IsRepellingPetal (g : X → X) (x : X) (N P : Set X) : Prop :=
  ∃ h : X → X, LeftInvOn h g N ∧ IsAttractingPetal h x (g '' N) P

namespace IsAttractingPetal

/-- The base point of a petal lies in its closure. -/
theorem mem_closure (hP : IsAttractingPetal g x N P) : x ∈ closure P := by
  have hx : x ∈ ⋂ k : ℕ, g^[k] '' closure P := hP.iInter_image_iterate ▸ mem_singleton x
  simpa using mem_iInter.1 hx 0

/-- The closure of a petal is mapped into itself. -/
theorem mapsTo_closure_closure (hP : IsAttractingPetal g x N P) :
    MapsTo g (closure P) (closure P) :=
  hP.mapsTo_closure.mono_right (insert_subset hP.mem_closure subset_closure)

/-- The images of the closure of a petal under the iterates decrease. -/
theorem antitone_image_iterate (hP : IsAttractingPetal g x N P) :
    Antitone fun k : ℕ => g^[k] '' closure P := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [iterate_succ, image_comp]
  exact image_mono hP.mapsTo_closure_closure.image_subset

/-- The base point of a petal is a fixed point. -/
theorem isFixedPt (hP : IsAttractingPetal g x N P) : IsFixedPt g x := by
  have hx : x ∈ ⋂ k : ℕ, g^[k] '' closure P := hP.iInter_image_iterate ▸ mem_singleton x
  have hgx : g x ∈ ⋂ k : ℕ, g^[k] '' closure P := mem_iInter.2 fun k => by
    refine hP.antitone_image_iterate k.le_succ ?_
    simp only [iterate_succ', image_comp]
    exact mem_image_of_mem g (mem_iInter.1 hx k)
  rwa [hP.iInter_image_iterate] at hgx

/-- A petal that does not contain its base point is mapped into itself, if `g` is injective
on `N`. -/
theorem mapsTo (hP : IsAttractingPetal g x N P) (hx : x ∉ P) (hg : InjOn g N) : MapsTo g P P := by
  intro z hz
  refine (hP.mapsTo_closure (subset_closure hz)).resolve_left fun hgz => hx ?_
  have hzx : z = x := hg (hP.closure_subset (subset_closure hz)).1
    (hP.closure_subset hP.mem_closure).1 (hgz.trans hP.isFixedPt.symm)
  exact hzx ▸ hz

/-- A map that agrees with `g` on `N` has the same attracting petals relative to `N`. -/
theorem congr (hP : IsAttractingPetal g x N P) (hgh : EqOn g h N) : IsAttractingPetal h x N P := by
  have hgh' : EqOn g h (closure P) := hgh.mono fun z hz => (hP.closure_subset hz).1
  have hiter (k : ℕ) : EqOn g^[k] h^[k] (closure P) := by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro z hz
      rw [iterate_succ_apply, iterate_succ_apply, ← hgh' hz]
      exact ih (hP.mapsTo_closure_closure hz)
  exact
    { isOpen := hP.isOpen
      isConnected := hP.isConnected
      isCompact_closure := hP.isCompact_closure
      closure_subset := hgh.image_eq ▸ hP.closure_subset
      mapsTo_closure := hP.mapsTo_closure.congr hgh'
      iInter_image_iterate := by simpa only [(hiter _).image_eq] using hP.iInter_image_iterate }

/-- An attracting petal relative to `N` is one relative to every larger set. -/
theorem mono (hP : IsAttractingPetal g x N P) (hN : N ⊆ N') : IsAttractingPetal g x N' P :=
  { hP with closure_subset := hP.closure_subset.trans (inter_subset_inter hN (image_mono hN)) }

/-- The closure of an attracting petal contains no periodic point other than the base point. -/
theorem eq_of_isPeriodicPt (hP : IsAttractingPetal g x N P) {z : X} (hz : z ∈ closure P) {p : ℕ}
    (hp : 0 < p) (hzp : IsPeriodicPt g p z) : z = x := by
  have hzk : z ∈ ⋂ k : ℕ, g^[k] '' closure P := mem_iInter.2 fun k =>
    hP.antitone_image_iterate (Nat.le_mul_of_pos_left k hp) ⟨z, hz, hzp.mul_const k⟩
  rwa [hP.iInter_image_iterate] at hzk

end IsAttractingPetal

/-- The defining property of a repelling petal. -/
theorem isRepellingPetal_def : IsRepellingPetal g x N P ↔
    ∃ h : X → X, LeftInvOn h g N ∧ IsAttractingPetal h x (g '' N) P := .rfl

/-- A set `P` is a repelling petal of `g` if and only if it is an attracting petal of any given
inverse of `g` on `N`. -/
theorem _root_.Set.LeftInvOn.isRepellingPetal_iff (hh : LeftInvOn h g N) :
    IsRepellingPetal g x N P ↔ IsAttractingPetal h x (g '' N) P := by
  refine ⟨fun ⟨h', hh', hP⟩ => hP.congr ?_, fun hP => ⟨h, hh, hP⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [hh hz, hh' hz]

/-- The closure of a repelling petal lies in the domain and in the image of `g`. -/
theorem IsRepellingPetal.closure_subset (hP : IsRepellingPetal g x N P) :
    closure P ⊆ N ∩ g '' N := by
  obtain ⟨h, hh, hP⟩ := hP
  simpa only [hh.image_image, inter_comm] using hP.closure_subset

/-- A repelling petal relative to `N` is one relative to every larger set on which `g` is
injective. -/
theorem IsRepellingPetal.mono (hP : IsRepellingPetal g x N P) (hN : N ⊆ N') (hg : InjOn g N') :
    IsRepellingPetal g x N' P := by
  have : Nonempty X := ⟨x⟩
  have hh := hg.leftInvOn_invFunOn
  exact hh.isRepellingPetal_iff.2 (((hh.mono hN).isRepellingPetal_iff.1 hP).mono (image_mono hN))

/-- The base point of a repelling petal is a fixed point. -/
theorem IsRepellingPetal.isFixedPt (hP : IsRepellingPetal g x N P) : IsFixedPt g x := by
  obtain ⟨h, hh, hP⟩ := hP
  obtain ⟨⟨z, hz, hzx⟩, -⟩ := hP.closure_subset hP.mem_closure
  have hzx' : z = x := by rw [← hh hz, hzx, hP.isFixedPt]
  rwa [hzx'] at hzx

/-- A periodic orbit in `N` that meets the closure of a repelling petal relative to `N` is the
fixed point. -/
theorem IsRepellingPetal.eq_of_isPeriodicPt (hP : IsRepellingPetal g x N P) {z : X}
    (hz : z ∈ closure P) (hzN : ∀ k : ℕ, g^[k] z ∈ N) {p : ℕ} (hp : 0 < p)
    (hzp : IsPeriodicPt g p z) : z = x := by
  obtain ⟨h, hh, hP⟩ := hP
  have hiter (k : ℕ) : h^[k] (g^[k] z) = z := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply, iterate_succ_apply', hh (hzN k), ih]
  have hzh : h^[p] z = z := by simpa only [hzp.eq] using hiter p
  exact hP.eq_of_isPeriodicPt hz hp hzh

/-- A **Leau–Fatou flower** of `g` at `x`, relative to a set `N` on which `g` is injective:
pairwise disjoint attracting petals `P j` and pairwise disjoint repelling petals `P' j`, both
indexed by `ZMod n`, which cover a punctured neighbourhood of `x` and alternate around `x`: the
petal `P i` meets `P' i` and `P' (i - 1)`, and no other repelling petal. -/
structure IsLeauFatouFlower (g : X → X) (x : X) (N : Set X) {n : ℕ} (P P' : ZMod n → Set X) :
    Prop where
  /-- Each `P j` is an attracting petal. -/
  isAttractingPetal (j : ZMod n) : IsAttractingPetal g x N (P j)
  /-- Each `P' j` is a repelling petal. -/
  isRepellingPetal (j : ZMod n) : IsRepellingPetal g x N (P' j)
  /-- The attracting petals are pairwise disjoint. -/
  pairwise_disjoint_attracting : Pairwise (Disjoint on P)
  /-- The repelling petals are pairwise disjoint. -/
  pairwise_disjoint_repelling : Pairwise (Disjoint on P')
  /-- The attracting and the repelling petals alternate. -/
  inter_nonempty_iff (i j : ZMod n) : (P i ∩ P' j).Nonempty ↔ j = i ∨ j = i - 1
  /-- The petals and the point `x` fill a neighbourhood of `x`. -/
  insert_iUnion_mem_nhds : insert x ((⋃ j, P j) ∪ ⋃ j, P' j) ∈ 𝓝 x

/-- A flower relative to `N` is one relative to every larger set on which `g` is injective. -/
theorem IsLeauFatouFlower.mono {n : ℕ} {P P' : ZMod n → Set X}
    (hF : IsLeauFatouFlower g x N P P') (hN : N ⊆ N') (hg : InjOn g N') :
    IsLeauFatouFlower g x N' P P' :=
  { hF with
    isAttractingPetal := fun j => (hF.isAttractingPetal j).mono hN
    isRepellingPetal := fun j => (hF.isRepellingPetal j).mono hN hg }

/-- A Leau–Fatou flower contains no periodic orbit other than the fixed point. -/
theorem IsLeauFatouFlower.eq_of_isPeriodicPt {n : ℕ} {P P' : ZMod n → Set X}
    (hF : IsLeauFatouFlower g x N P P') {z : X}
    (hz : ∀ k : ℕ, g^[k] z ∈ insert x ((⋃ j, P j) ∪ ⋃ j, P' j)) {p : ℕ} (hp : 0 < p)
    (hzp : IsPeriodicPt g p z) : z = x := by
  have hzN (k : ℕ) : g^[k] z ∈ N := by
    rcases hz k with hk | hk | hk
    · exact hk ▸ ((hF.isAttractingPetal 0).closure_subset (hF.isAttractingPetal 0).mem_closure).1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hk
      exact ((hF.isAttractingPetal j).closure_subset (subset_closure hj)).1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hk
      exact ((hF.isRepellingPetal j).closure_subset (subset_closure hj)).1
  rcases hz 0 with h0 | h0 | h0
  · exact h0
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h0
    exact (hF.isAttractingPetal j).eq_of_isPeriodicPt (subset_closure hj) hp hzp
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h0
    exact (hF.isRepellingPetal j).eq_of_isPeriodicPt (subset_closure hj) hzN hp hzp

end Topology

/-- If `g` is continuous on the closure of an attracting petal, then its iterates converge uniformly
to the base point there. -/
theorem IsAttractingPetal.tendstoUniformlyOn_iterate {X : Type*} [UniformSpace X] [T2Space X]
    {g : X → X} {x : X} {N P : Set X} (hP : IsAttractingPetal g x N P)
    (hg : ContinuousOn g (closure P)) :
    TendstoUniformlyOn (fun k : ℕ => g^[k]) (fun _ => x) atTop (closure P) := by
  intro u hu
  have hcpt (k : ℕ) : IsCompact (g^[k] '' closure P) :=
    hP.isCompact_closure.image_of_continuousOn (hg.iterate hP.mapsTo_closure_closure k)
  obtain ⟨k, hk⟩ := exists_subset_nhds_of_isCompact hP.antitone_image_iterate.directed_ge hcpt
    (U := {y | (x, y) ∈ u})
    (by simpa only [hP.iInter_image_iterate, nhdsSet_singleton] using mem_nhds_left x hu)
  filter_upwards [eventually_ge_atTop k] with m hm z hz
  exact hk (hP.antitone_image_iterate hm (mem_image_of_mem _ hz))

end TauCeti
