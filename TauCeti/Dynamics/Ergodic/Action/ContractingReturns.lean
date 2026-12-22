/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.ReturnTime.Depth
public import TauCeti.Dynamics.Ergodic.RestrictedReturns
public import TauCeti.Topology.Algebra.GroupAction.LocalBox.Basic
public import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.MeasureTheory.Group.ThickPart

/-!
# Freeness and displacement on contracting leaves

Suppose `T` is conservative and intertwines the action with an injective map
`D` whose iterates converge pointwise to the identity element. Then almost
every point with discrete stabilizer has an injective orbit map. A nontrivial stabilizer
element would contract into a neighborhood that excludes it at a return.

Two points start in the same box. At each visit of the first point, the
second point also visits. Assume the local ratio remains small through
the next visit. Uniqueness of the small displacement then extends this
control along the whole future trajectory. For the construction of a subordinate
partition, this identifies the displacement on a contracting leaf. If the iterates
of a tracked quotient of lifts converge and both points recur on the support
of `μ.restrict B`, the limit is the identity.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Lemma 9.2
  and Proposition 9.3, pp. 381–383.
-/

public section

open MeasureTheory Set Filter MulAction TopologicalSpace
open scoped Topology

open TauCeti in
/-- Suppose `T` is conservative and intertwines the action with an injective map
`D` whose iterates tend pointwise to the identity element. Then almost every
point with discrete stabilizer has an injective orbit map. -/
theorem MeasureTheory.Conservative.ae_smul_left_injective_of_tendsto_iterate
    {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MulAction G X] [ContinuousSMul G X]
    {T : X → X} {D : G → G} {μ : Measure X} (hT : Conservative T μ)
    (he : ∀ (g : G) (x : X), T (g • x) = D g • T x) (hi : Function.Injective D)
    (hc : ∀ g, Tendsto (fun n ↦ D^[n] g) atTop (𝓝 1)) :
    ∀ᵐ x ∂μ, IsDiscrete (stabilizer G x : Set G) →
      Function.Injective (fun g : G ↦ g • x) := by
  have hret : ∀ᵐ x ∂μ, ∀ U ∈ countableBasis G, x ∈ (thinPart X U)ᶜ →
      ∃ᶠ n in atTop, T^[n] x ∈ (thinPart X U)ᶜ := by
    rw [ae_ball_iff (countable_countableBasis G)]
    intro U hU
    have ho : IsOpen (U \ {1}) := (isOpen_of_mem_countableBasis hU).sdiff isClosed_singleton
    have := ho.isLocallyClosed.locallyCompactSpace
    have hm : MeasurableSet (thinPart X U) :=
      measurableSet_thinPart (isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance)
    exact hT.ae_mem_imp_frequently_image_mem hm.compl.nullMeasurableSet
  filter_upwards [hret] with x hx hd
  obtain ⟨U, ⟨hU, h1⟩, hu⟩ :=
    (isBasis_countableBasis G).nhds_hasBasis.exists_inter_eq_singleton_of_mem_discrete
      hd (show (1 : G) ∈ (stabilizer G x : Set G) from (stabilizer G x).one_mem)
  have hxU : x ∈ (thinPart X U)ᶜ := by
    apply mem_compl_thinPart_iff.mpr
    intro g hg hfix
    have hm : g ∈ U ∩ (stabilizer G x : Set G) := ⟨hg, hfix⟩
    rwa [hu, mem_singleton_iff] at hm
  apply smul_left_injective_of_stabilizer_eq_bot
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_
  have hnhds := (isOpen_of_mem_countableBasis hU).mem_nhds h1
  have hev (v : G) : ∀ᶠ n in atTop, D^[n] v ∈ U := hc v hnhds
  obtain ⟨n, hn, hgn, hone⟩ :=
    ((hx U hU hxU).and_eventually ((hev g).and (hev 1))).exists
  have hfix (v : G) (hv : D^[n] v ∈ U) (hvx : v • x = x) : D^[n] v = 1 :=
    mem_compl_thinPart_iff.mp hn _ hv (by rw [← iterate_smul_of_equivariant he, hvx])
  exact hi.iterate n ((hfix g hgn hg).trans (hfix 1 hone (one_smul G x)).symm)

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  {T : X → X} {D : G → G} {B : Set X} {x y : X}

namespace LocalBox

variable (L : LocalBox G X)

/-- Whenever `T^[n] x ∈ B`, also `T^[n] y ∈ B`. Each iterate under D of
the quotient of the two lifts at that visit belongs to `L.U` for every index
below the return depth of `T^[n] x`. -/
def Tracks (T : X → X) (D : G → G) (B : Set X) (x y : X) : Prop :=
  ∀ n : ℕ, T^[n] x ∈ B → T^[n] y ∈ B ∧
    ∀ j < returnDepth T B (T^[n] x), D^[j] (L.lift (T^[n] y) / L.lift (T^[n] x)) ∈ L.U

variable {L}

/-- Tracking records the simultaneous visit and the displacement bound at that visit. -/
theorem tracks_iff : L.Tracks T D B x y ↔
    ∀ n : ℕ, T^[n] x ∈ B → T^[n] y ∈ B ∧
      ∀ j < returnDepth T B (T^[n] x), D^[j] (L.lift (T^[n] y) / L.lift (T^[n] x)) ∈ L.U :=
  Iff.rfl

/-- Separate proofs of simultaneous visits and displacement bounds give tracking. -/
theorem Tracks.intro (hm : ∀ n : ℕ, T^[n] x ∈ B → T^[n] y ∈ B)
    (hd : ∀ n : ℕ, T^[n] x ∈ B → ∀ j < returnDepth T B (T^[n] x),
      D^[j] (L.lift (T^[n] y) / L.lift (T^[n] x)) ∈ L.U) :
    L.Tracks T D B x y :=
  tracks_iff.mpr fun n hn ↦ ⟨hm n hn, hd n hn⟩

/-- At a visit of the first point, the second point also visits. -/
theorem Tracks.mem_of_mem (h : L.Tracks T D B x y) (n : ℕ) (hn : T^[n] x ∈ B) :
    T^[n] y ∈ B :=
  (tracks_iff.mp h n hn).1

/-- At a visit, the iterated displacement lies in `L.U` before the return depth. -/
theorem Tracks.iterate_div_lift_mem_of_lt_returnDepth (h : L.Tracks T D B x y)
    (n : ℕ) (hn : T^[n] x ∈ B) {j : ℕ} (hj : j < returnDepth T B (T^[n] x)) :
    D^[j] (L.lift (T^[n] y) / L.lift (T^[n] x)) ∈ L.U :=
  (tracks_iff.mp h n hn).2 j hj

/-- The initial quotient of lifts gives the displacement at each later time. -/
theorem iterate_div_lift_smul (hx : x ∈ L.domain) (hy : y ∈ L.domain)
    (he : ∀ (g : G) (x : X), T (g • x) = D g • T x) (n : ℕ) :
    D^[n] (L.lift y / L.lift x) • T^[n] x = T^[n] y := by
  rw [← iterate_smul_of_equivariant he, L.div_lift_smul hx hy]

/-- If `x` returns to `B` infinitely often, every iterate under `D` of the initial
quotient of lifts lies in `L.U`. -/
theorem Tracks.iterate_div_lift_mem (h : L.Tracks T D B x y) (hB : B ⊆ L.domain) (hx : x ∈ B)
    (ho : ∃ᶠ n in atTop, T^[n] x ∈ B)
    (he : ∀ (g : G) (x : X), T (g • x) = D g • T x) :
    ∀ n : ℕ, D^[n] (L.lift y / L.lift x) ∈ L.U := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact L.div_lift_mem (hB hx) (hB (h.mem_of_mem 0 hx))
    obtain ⟨j, hj, hmem, hlt⟩ := exists_lt_returnDepth_of_frequently hx ho (Nat.pos_of_ne_zero hn)
    have hr := L.eq_div_lift (hB hmem) (hB (h.mem_of_mem j hmem)) (ih j hj)
      (L.iterate_div_lift_smul (hB hx) (hB (h.mem_of_mem 0 hx)) he j)
    have hsm := h.iterate_div_lift_mem_of_lt_returnDepth j hmem hlt
    rw [← hr, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le] at hsm
    exact hsm

/-- If `y = g • x`, the iterates of `g` under `D` tend to one and `x` returns to `B`
infinitely often, then `g` equals the quotient `L.lift y / L.lift x`. -/
theorem Tracks.eq_div_lift_of_tendsto (h : L.Tracks T D B x y)
    (hB : B ⊆ L.domain) (hx : x ∈ B) (ho : ∃ᶠ n in atTop, T^[n] x ∈ B)
    (he : ∀ (g : G) (x : X), T (g • x) = D g • T x) (hi : Function.Injective D)
    {g : G} (hg : g • x = y) (ht : Tendsto (fun n ↦ D^[n] g) atTop (𝓝 1)) :
    g = L.lift y / L.lift x := by
  obtain ⟨n, hn, hgn⟩ := (ho.and_eventually (ht L.U_mem_nhds)).exists
  have hyn := h.mem_of_mem n hn
  apply hi.iterate n
  exact (L.eq_div_lift (hB hn) (hB hyn) hgn
    (by rw [← iterate_smul_of_equivariant he, hg])).trans
    (L.eq_div_lift (hB hn) (hB hyn) (h.iterate_div_lift_mem hB hx ho he n)
      (L.iterate_div_lift_smul (hB hx) (hB (h.mem_of_mem 0 hx)) he n)).symm

variable [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]
  {μ : Measure X}

/-- If the iterates of the quotient of lifts converge, recurrence on the
support forces their limit to be the identity. -/
theorem Tracks.tendsto_one (h : L.Tracks T D B x y) (hB : B ⊆ L.domain) (hx : x ∈ B)
    (hrx : ReturnsOn μ T B x) (hry : ReturnsOn μ T B y)
    (he : ∀ (g : G) (x : X), T (g • x) = D g • T x)
    (hconv : ∃ c, Tendsto (fun n ↦ D^[n] (L.lift y / L.lift x)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ D^[n] (L.lift y / L.lift x)) atTop (𝓝 1) := by
  have hsm := h.iterate_div_lift_mem hB hx hrx.often he
  obtain ⟨c, ht⟩ := hconv
  have hc : c ∈ L.U := L.isClosed_U.mem_of_tendsto ht (Eventually.of_forall hsm)
  have hm := hrx.mapsTo_support hry h.mem_of_mem
    (L.iterate_div_lift_smul (hB hx) (hB (h.mem_of_mem 0 hx)) he) ht
  have hs : (μ.restrict B).support ⊆ L.domain := by
    intro z hz
    apply closure_minimal hB L.isCompact_domain.isClosed
    refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
    obtain ⟨n, hn⟩ := (hrx.dense z hz U hU).exists
    exact ⟨T^[n] x, hn⟩
  have h1 := L.eq_one_of_mapsTo hs
    ⟨x, hrx.mem 0 hx⟩ hc hm
  rwa [h1] at ht

end LocalBox

end TauCeti
