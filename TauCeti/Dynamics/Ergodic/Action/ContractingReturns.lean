/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.ReturnTime.Depth
public import TauCeti.Dynamics.Ergodic.RestrictedReturns
public import TauCeti.Topology.Algebra.GroupAction.LocalBox.Basic
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.MeasureTheory.Group.ThickPart

/-!
# Freeness and displacement on contracting leaves

For a conservative map, almost every point with discrete stabilizer has
an injective orbit map for the contracting group. A nontrivial stabilizer
element would contract into a neighborhood that excludes it at a return.

Two points start in the same box. At each visit of the first point, the
second point also visits. Assume the local ratio remains small through
the next visit. Uniqueness of the small displacement then extends this
control along the whole future trajectory. For the construction of a subordinate
partition, this identifies the displacement on a contracting leaf. Conversely,
if all small trajectories converge, recurrence forces their limit to be the identity.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Lemma 9.2
  and Proposition 9.3, pp. 381–383.
-/

@[expose] public section

open MeasureTheory Set Filter MulAction TopologicalSpace
open scoped Topology

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  {T : X → X} {D : G → G} {B : Set X} {x y : X}

/-- At each positive time there is a previous visit whose depth still
controls the current time. -/
private theorem exists_last_visit (hx : x ∈ B) (ho : ∃ᶠ n in atTop, T^[n] x ∈ B)
    {n : ℕ} (hn : 0 < n) :
    ∃ j < n, T^[j] x ∈ B ∧ n - j < returnDepth T B (T^[j] x) := by
  classical
  let P (i : ℕ) := T^[i] x ∈ B
  let j := Nat.findGreatest P (n - 1)
  have hj : j < n := by
    have : j ≤ n - 1 := Nat.findGreatest_le _
    omega
  have hmem : T^[j] x ∈ B := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 from hx)
  refine ⟨j, hj, hmem, ?_⟩
  obtain ⟨m, hnm, hm⟩ := frequently_atTop.mp ho n
  have hfin : TauCeti.positiveReturnTime T B (T^[j] x) ≠ ⊤ := by
    refine TauCeti.positiveReturnTime_ne_top_iff.mpr ⟨m - j, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact hm
  have hlt : ((n - 1 - j : ℕ) : ℕ∞) < positiveReturnTime T B (T^[j] x) := by
    refine lt_positiveReturnTime_iff.mpr fun i hi hle hret ↦ ?_
    rw [← Function.iterate_add_apply] at hret
    exact Nat.findGreatest_is_greatest (P := P) (show j < i + j by omega) (by omega) hret
  rw [← ENat.natCast_toNat hfin, Nat.cast_lt] at hlt
  rw [returnDepth_eq_of_mem hmem]
  omega

/-- Iterating an equivariant map also iterates the map on the acting scalars. -/
theorem iterate_smul_of_equivariant {V Y : Type*} [SMul V Y] {S : Y → Y} {d : V → V}
    (h : ∀ (v : V) (y : Y), S (v • y) = d v • S y)
    (v : V) (y : Y) (n : ℕ) : S^[n] (v • y) = d^[n] v • S^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

end TauCeti

open TauCeti in
/-- Almost every point with discrete stabilizer has an injective orbit map if the
dynamics contract the acting group. The transformation need only be conservative. -/
theorem MeasureTheory.Conservative.ae_injective_smul_of_tendsto_iterate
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

/-- Each visit gives a small displacement through the next return. -/
def Tracks (T : X → X) (D : G → G) (B : Set X) (x y : X) : Prop :=
  ∀ n : ℕ, T^[n] x ∈ B → T^[n] y ∈ B ∧
    ∀ j < returnDepth T B (T^[n] x), D^[j] (L.lift (T^[n] y) / L.lift (T^[n] x)) ∈ L.U

variable {L}

/-- The same group displacement tracks the two trajectories at all times. -/
theorem Tracks.small (h : L.Tracks T D B x y) (hB : B ⊆ L.domain) (hx : x ∈ B)
    (ho : ∃ᶠ n in atTop, T^[n] x ∈ B)
    (he : ∀ (g : G) (x : X), T (g • x) = D g • T x) :
    ∀ n : ℕ, D^[n] (L.lift y / L.lift x) ∈ L.U := by
  have hy : y ∈ B := (h 0 hx).1
  have hratio := L.div_lift_smul (hB hx) (hB hy)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact L.div_lift_mem (hB hx) (hB hy)
    obtain ⟨j, hj, hmem, hlt⟩ := exists_last_visit hx ho (Nat.pos_of_ne_zero hn)
    obtain ⟨hym, hjk⟩ := h j hmem
    have hr := L.eq_div_lift (hB hmem) (hB hym) (ih j hj)
      ((iterate_smul_of_equivariant he _ x j).symm.trans (congrArg T^[j] hratio))
    have hsm := hjk (n - j) hlt
    rw [← hr, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le] at hsm
    exact hsm

/-- If the two points already lie on one contracting leaf, their local
ratio is the contracting displacement, even on an exceptional orbit. -/
theorem Tracks.eq_ratio_of_contracting (h : L.Tracks T D B x y)
    (hB : B ⊆ L.domain) (hx : x ∈ B) (ho : ∃ᶠ n in atTop, T^[n] x ∈ B)
    (he : ∀ (g : G) (x : X), T (g • x) = D g • T x) (hi : Function.Injective D)
    {g : G} (hg : g • x = y) (ht : Tendsto (fun n ↦ D^[n] g) atTop (𝓝 1)) :
    g = L.lift y / L.lift x := by
  have hratio := L.div_lift_smul (hB hx) (hB (h 0 hx).1)
  obtain ⟨n, hn, hgn⟩ := (ho.and_eventually (ht L.U_mem_nhds)).exists
  have hyn := (h n hn).1
  apply hi.iterate n
  exact (L.eq_div_lift (hB hn) (hB hyn) hgn
    ((iterate_smul_of_equivariant he g x n).symm.trans (congrArg T^[n] hg))).trans
    (L.eq_div_lift (hB hn) (hB hyn) (h.small hB hx ho he n)
      ((iterate_smul_of_equivariant he _ x n).symm.trans (congrArg T^[n] hratio))).symm

variable [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]
  {μ : Measure X}

/-- When bounded iterates of the displacement converge, recurrence of
the support forces the limit to be the identity. -/
theorem Tracks.tendsto_one (h : L.Tracks T D B x y) (hB : B ⊆ L.domain) (hx : x ∈ B)
    (hrx : ReturnsOn μ T B x) (hry : ReturnsOn μ T B y)
    (he : ∀ (g : G) (x : X), T (g • x) = D g • T x)
    (hconv : ∀ g : G, (∀ n : ℕ, D^[n] g ∈ L.U) →
      ∃ c, Tendsto (fun n ↦ D^[n] g) atTop (𝓝 c)) :
    Tendsto (fun n ↦ D^[n] (L.lift y / L.lift x)) atTop (𝓝 1) := by
  have hsm := h.small hB hx hrx.often he
  obtain ⟨c, ht⟩ := hconv _ hsm
  have hc : c ∈ L.U := L.isClosed_U.mem_of_tendsto ht (Eventually.of_forall hsm)
  have hratio := L.div_lift_smul (hB hx) (hB (h 0 hx).1)
  have hm := hrx.mapsTo_support hry (fun n hn ↦ (h n hn).1)
    (fun n ↦ (iterate_smul_of_equivariant he (L.lift y / L.lift x) x n).symm.trans
      (congrArg T^[n] hratio)) ht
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
