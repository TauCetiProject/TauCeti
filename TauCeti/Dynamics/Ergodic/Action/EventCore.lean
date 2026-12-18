/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.AEStabilizer
public import TauCeti.Geometry.Lie.Subgroup.Units
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Dynamics.Ergodic.Action.Basic
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# A flow that detects invariant events

For an action of a connected closed real matrix group, a single flow tests
invariance of measurable events under the group. The test requires invariance
under all conjugates of the flow. For a commutative group it suffices to
test the flow itself.

In a separable finite measure space, some member of a real family of events is
a limit in measure of other members. For this event the intersection of all
pairwise closed joins of the normal cores of the stabilizers is its own core.
The same assertion holds for the tangent spaces. Apply this to the lines
`v + t • w` to reduce the number of directions in a finite generating set.

This is the selection step of the argument for unipotent groups. In that
application one also needs the Mautner argument to pass from invariance under
a flow to invariance under its conjugates.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Ph.D. thesis,
  Tata Institute of Fundamental Research, 1994, Theorem 2.4 and Proposition 2.11.
-/

public section

open Filter MeasureTheory MulAction Set Topology TopologicalSpace Subgroup
open scoped ENNReal symmDiff Pointwise

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Subgroup.is_normal_topologicalClosure

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem exists_tendsto_symmDiff [MeasureTheory.IsSeparable μ] {A : ℝ → Set X}
    (hA : ∀ t, MeasurableSet (A t)) :
    ∃ i : ℝ, ∃ j : ℕ → ℝ, (∀ n, j n ≠ i) ∧
      Tendsto (fun n ↦ μ (A i ∆ A (j n))) atTop (𝓝 0) := by
  let Y := {s : MeasuredSets μ // μ s ≠ ∞}
  have : SeparableSpace Y := isSeparable_iff_separableSpace_measuredSets_measure_ne_top.mp ‹_›
  let f : ℝ → Y := fun t ↦ ⟨⟨A t, hA t⟩, measure_ne_top μ _⟩
  obtain ⟨z, hz⟩ := exists_dense_seq (range f)
  choose u hu using fun n ↦ (z n).property
  obtain ⟨i, hi⟩ := (range u).ne_univ_iff_exists_notMem.mp
    (fun h ↦ not_countable_univ (h ▸ countable_range u))
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (hz ⟨f i, mem_range_self i⟩)
  choose k hk using hv
  refine ⟨i, u ∘ k, fun n h ↦ hi ⟨k n, h⟩, ?_⟩
  have he := (tendsto_const_nhds (x := f i)).edist (tendsto_subtype_rng.mp ht)
  simp only [edist_self] at he
  have eq (n : ℕ) : (v n).val = f (u (k n)) := by rw [← hk, hu]
  simp_rw [eq] at he
  exact he

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [R1Space X] [BorelSpace X] [MulAction G X]
  [ContinuousSMul G X] [SMulInvariantMeasure G X μ] [μ.InnerRegularCompactLTTop]

omit [IsFiniteMeasure μ] [IsTopologicalGroup G] [R1Space X] [μ.InnerRegularCompactLTTop] in
private theorem measure_symmDiff_of_mem_sup {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {g : G}
    (hg : g ∈ (aestabilizer G μ A).normalCore ⊔ (aestabilizer G μ B).normalCore) :
    μ (((g • ·) ⁻¹' A) ∆ A) ≤ μ (A ∆ B) + μ (A ∆ B) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  have hpre {x : G} {S : Set X} (hx : x ∈ (aestabilizer G μ S).normalCore) :
      (x • ·) ⁻¹' S =ᵐ[μ] S := by
    rw [preimage_smul]
    exact mem_aestabilizer.mp (Subgroup.inv_mem _ (Subgroup.normalCore_le _ hx))
  have h := (measurePreserving_smul b μ).quasiMeasurePreserving.preimage_ae_eq (hpre ha)
  have he : ((a * b) • ·) ⁻¹' A = (b • ·) ⁻¹' ((a • ·) ⁻¹' A) := by
    ext x
    simp only [mem_preimage, mul_smul]
  rw [he, measure_congr (ae_eq_set_symmDiff h (s' := A) .rfl)]
  refine (measure_symmDiff_le _ B _).trans (add_le_add ?_ ?_)
  · rw [measure_congr (ae_eq_set_symmDiff (s := (b • ·) ⁻¹' A) .rfl (hpre hb).symm),
      ← preimage_symmDiff]
    exact (measurePreserving_smul b μ).measure_preimage (hA.symmDiff hB).nullMeasurableSet |>.le
  · rw [symmDiff_comm]

private theorem measure_symmDiff_of_mem_closed_sup {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {g : G}
    (hg : g ∈ ((aestabilizer G μ A).normalCore ⊔
      (aestabilizer G μ B).normalCore).topologicalClosure) :
    μ (((g • ·) ⁻¹' A) ∆ A) ≤ μ (A ∆ B) + μ (A ∆ B) := by
  let S : Set G := ↑((aestabilizer G μ A).normalCore ⊔ (aestabilizer G μ B).normalCore)
  have : (𝓝[S] g).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hg
  let F : C(G, C(X, X)) := (⟨fun p : G × X ↦ p.1 • p.2, continuous_smul⟩ : C(G × X, X)).curry
  have hlim : Tendsto (fun b : G ↦ μ (((b • ·) ⁻¹' A) ∆ ((g • ·) ⁻¹' A))) (𝓝[S] g) (𝓝 0) :=
    tendsto_measure_symmDiff_preimage_nhds_zero (F.continuous.continuousWithinAt)
      (.of_forall fun b ↦ measurePreserving_smul b μ) (measurePreserving_smul g μ)
      hA.nullMeasurableSet (measure_ne_top μ _)
  have hs := hlim.add (tendsto_const_nhds (x := μ (A ∆ B) + μ (A ∆ B)))
  rw [zero_add] at hs
  apply ge_of_tendsto hs
  filter_upwards [self_mem_nhdsWithin] with b hb
  refine (measure_symmDiff_le _ ((b • ·) ⁻¹' A) _).trans ?_
  rw [symmDiff_comm _ ((b • ·) ⁻¹' A)]
  exact add_le_add le_rfl (measure_symmDiff_of_mem_sup hA hB hb)

/-- One event in a real family detects membership in its own normal core
from membership in all pairwise closed joins with that core. -/
theorem exists_forall_mem_normalCore_of_mem_topologicalClosure_sup
    [MeasureTheory.IsSeparable μ] {A : ℝ → Set X}
    (hA : ∀ t, MeasurableSet (A t)) :
    ∃ i : ℝ, ∀ g : G, (∀ j : ℝ, j ≠ i →
      g ∈ ((aestabilizer G μ (A i)).normalCore ⊔
        (aestabilizer G μ (A j)).normalCore).topologicalClosure) →
      g ∈ (aestabilizer G μ (A i)).normalCore := by
  obtain ⟨i, j, hj, ht⟩ := exists_tendsto_symmDiff (μ := μ) hA
  refine ⟨i, ?_⟩
  intro g hg a
  apply (Subgroup.inv_mem_iff _).mp
  rw [mem_aestabilizer, ← preimage_smul, ← measure_symmDiff_eq_zero_iff]
  have hs := ht.add ht
  rw [add_zero] at hs
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto hs
  filter_upwards with n
  exact measure_symmDiff_of_mem_closed_sup (hA i) (hA (j n))
    (Subgroup.Normal.conj_mem _ (hg _ (hj n)) a)

section Direction

variable {R : Type*} [AddCommGroup R] [Module ℝ R] {ι : Type*}
  {K : ι → Submodule ℝ R} {E : Submodule ℝ R}

/-- For a cover with the pairwise intersection property below, one member
of the cover contains any specified finite list of vectors. -/
private theorem exists_mem_of_forall_exists_mem
    (hK : ∀ f : ℝ → ι, ∃ i : ℝ, ∀ v : R, (∀ j : ℝ, j ≠ i →
      v ∈ K (f i) ⊔ K (f j)) → v ∈ K (f i))
    (hc : ∀ v ∈ E, ∃ i, v ∈ K i) (l : List R) (hl : ∀ v ∈ l, v ∈ E) :
    ∃ i, ∀ v ∈ l, v ∈ K i := by
  match l with
  | [] =>
    obtain ⟨i, _⟩ := hc 0 E.zero_mem
    exact ⟨i, by simp⟩
  | [v] => simpa using hc v (hl v (by simp))
  | v :: w :: l =>
    simp only [List.forall_mem_cons] at hl ⊢
    have h (t : ℝ) : ∃ i, v + t • w ∈ K i ∧ ∀ x ∈ l, x ∈ K i := by
      simpa only [List.forall_mem_cons] using
        exists_mem_of_forall_exists_mem hK hc ((v + t • w) :: l) (by
          rw [List.forall_mem_cons]
          exact ⟨E.add_mem hl.1 (E.smul_mem t hl.2.1), hl.2.2⟩)
    choose f hf using h
    obtain ⟨i, hi⟩ := hK f
    have hw : w ∈ K (f i) := by
      apply hi
      intro j hj
      let S := K (f i) ⊔ K (f j)
      apply (S.smul_mem_iff (sub_ne_zero.mpr hj)).mp
      simpa only [sub_smul, add_sub_add_left_eq_sub] using S.sub_mem
        ((le_sup_right : K (f j) ≤ S) (hf j).1) ((le_sup_left : K (f i) ≤ S) (hf i).1)
    refine ⟨f i, ?_, hw, (hf i).2⟩
    simpa using (K (f i)).sub_mem (hf i).1 ((K (f i)).smul_mem i hw)
termination_by l.length

/-- A single direction in a finite dimensional space tests containment of the
whole space in any member of a family with the pairwise intersection property. -/
private theorem exists_direction_forall_le [FiniteDimensional ℝ R]
    (hK : ∀ f : ℝ → ι, ∃ i : ℝ, ∀ v : R, (∀ j : ℝ, j ≠ i →
      v ∈ K (f i) ⊔ K (f j)) → v ∈ K (f i)) (E : Submodule ℝ R) :
    ∃ v ∈ E, ∀ i, v ∈ K i → E ≤ K i := by
  by_contra! h
  let S := {i | ¬ E ≤ K i}
  let F (i : S) := K i.val
  have hc (v : R) (hv : v ∈ E) : ∃ i : S, v ∈ F i := by
    obtain ⟨i, hi, hne⟩ := h v hv
    exact ⟨⟨i, hne⟩, hi⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian E
  obtain ⟨i, hi⟩ := exists_mem_of_forall_exists_mem (K := F)
    (fun f ↦ hK fun t ↦ (f t).val) hc s.toList (by
      simpa only [Finset.mem_toList] using
        (show ∀ v ∈ s, v ∈ E from fun v hv ↦ hs ▸ Submodule.subset_span hv))
  apply i.property
  rw [← hs, Submodule.span_le]
  exact fun x hx ↦ hi x (Finset.mem_toList.mpr hx)

end Direction

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {ρ : G →* Rˣ} [MeasureTheory.IsSeparable μ]

private theorem exists_event_tangent_of_sup (hρ : IsClosedEmbedding ρ) {A : ℝ → Set X}
    (hA : ∀ t, MeasurableSet (A t)) :
    ∃ i : ℝ, ∀ v : R, (∀ j : ℝ, j ≠ i →
      v ∈ ((aestabilizer G μ (A i)).normalCore.map ρ).linearLieSubalgebra.toSubmodule ⊔
        ((aestabilizer G μ (A j)).normalCore.map ρ).linearLieSubalgebra.toSubmodule) →
      v ∈ ((aestabilizer G μ (A i)).normalCore.map ρ).linearLieSubalgebra.toSubmodule := by
  obtain ⟨i, hi⟩ := exists_forall_mem_normalCore_of_mem_topologicalClosure_sup (G := G) (μ := μ) hA
  let N (k : ℝ) := (aestabilizer G μ (A k)).normalCore
  have hc : IsClosed (N i : Set G) :=
    Subgroup.normalCore_isClosed _ (isClosed_aestabilizer (hA i).nullMeasurableSet)
  refine ⟨i, ?_⟩
  intro v hv
  rw [LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff (hρ.isClosedMap _ hc),
    mem_linearLieAlgebra_iff]
  intro t
  have hm (j : ℝ) (hj : j ≠ i) : expUnit (t • v) ∈
      (N i ⊔ N j).topologicalClosure.map ρ := by
    let H := (N i ⊔ N j).topologicalClosure
    have hs : IsClosed (H : Set G) := Subgroup.isClosed_topologicalClosure _
    have hle {J : Subgroup G} (h : J ≤ N i ⊔ N j) :
        (J.map ρ).linearLieSubalgebra.toSubmodule ≤ (H.map ρ).linearLieSubalgebra.toSubmodule :=
      fun _ hx ↦ linearLieSubalgebra_mono (map_mono (h.trans (le_topologicalClosure _))) hx
    have hy : v ∈ (H.map ρ).linearLieSubalgebra.toSubmodule :=
      sup_le (hle le_sup_left) (hle le_sup_right) (hv j hj)
    rw [LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff (hρ.isClosedMap _ hs),
      mem_linearLieAlgebra_iff] at hy
    exact hy t
  obtain ⟨g, -, he⟩ := hm (i + 1) (by simp)
  refine ⟨g, hi g ?_, he⟩
  intro j hj
  obtain ⟨a, ha, ha'⟩ := hm j hj
  exact hρ.injective (ha'.trans he.symm) ▸ ha

private theorem exists_direction_event_normalCore (hρ : IsClosedEmbedding ρ)
    (E : Submodule ℝ R) :
    ∃ v ∈ E, (v = 0 → E = ⊥) ∧ ∀ A : Set X, MeasurableSet A →
      v ∈ ((aestabilizer G μ A).normalCore.map ρ).linearLieSubalgebra.toSubmodule →
      E ≤ ((aestabilizer G μ A).normalCore.map ρ).linearLieSubalgebra.toSubmodule := by
  let K (a : {A : Set X // MeasurableSet A}) :=
    ((aestabilizer G μ a.val).normalCore.map ρ).linearLieSubalgebra.toSubmodule
  obtain ⟨v, hv, ht⟩ := exists_direction_forall_le (K := K)
    (fun f ↦ exists_event_tangent_of_sup (μ := μ) hρ
      (A := fun t ↦ (f t).val) (fun t ↦ (f t).property)) E
  by_cases h : v = 0 → E = ⊥
  · exact ⟨v, hv, h, fun A hA ↦ ht ⟨A, hA⟩⟩
  push Not at h
  obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2
  exact ⟨w, hw, fun e ↦ (hn e).elim, fun A hA _ ↦
    ht ⟨A, hA⟩ (h.1.symm ▸ (K ⟨A, hA⟩).zero_mem)⟩

/-- A single flow tests all events for invariance under the group. The test
on an event asks whether the normal core of its stabilizer contains the flow.
If the group is nontrivial the selected flow is nonconstant. -/
theorem exists_flow_forall_mem_normalCore_iff_aestabilizer_eq_top [ConnectedSpace G]
    (hρ : IsClosedEmbedding ρ) :
    ∃ u : ℝ → G, Continuous u ∧ u 0 = 1 ∧ (∀ s t, u (s + t) = u s * u t) ∧
      ((∀ t, u t = 1) → Subsingleton G) ∧ ∀ A : Set X, MeasurableSet A →
        ((∀ t, u t ∈ (aestabilizer G μ A).normalCore) ↔ aestabilizer G μ A = ⊤) := by
  have hc : IsClosed (ρ.range : Set Rˣ) := hρ.isClosed_range
  let E := ρ.range.linearLieSubalgebra.toSubmodule
  obtain ⟨v, hv, hzero, htest⟩ := exists_direction_event_normalCore (μ := μ) hρ E
  have he : ∀ t : ℝ, expUnit (t • v) ∈ ρ.range :=
    mem_linearLieAlgebra_iff.mp ((mem_linearLieSubalgebra_iff hc).mp hv)
  choose u hu using he
  have hcont : Continuous u := by
    rw [hρ.isEmbedding.continuous_iff]
    simp_rw [Function.comp_def, hu]
    exact continuous_expUnit.comp (continuous_id.smul continuous_const)
  have h0 : u 0 = 1 := hρ.injective (by rw [hu, zero_smul, expUnit_zero, map_one])
  have hm (s t : ℝ) : u (s + t) = u s * u t :=
    hρ.injective (by rw [map_mul, hu, hu, hu, expUnit_add_smul])
  have hle (P : Subgroup G) (hp : IsClosed (P : Set G))
      (h : E ≤ (P.map ρ).linearLieSubalgebra.toSubmodule) : P = ⊤ := by
    have hd : IsPreconnected (ρ.range : Set Rˣ) := (isConnected_range hρ.continuous).isPreconnected
    apply top_unique
    apply (Subgroup.map_le_map_iff_of_injective hρ.injective).mp
    rw [Subgroup.map_top]
    exact le_of_linearLieSubalgebra_le hc hd (hρ.isClosedMap _ hp) (fun _ hx ↦ h hx)
  refine ⟨u, hcont, h0, hm, ?_, ?_⟩
  · intro ht
    have hv0 : v = 0 := by
      apply eq_of_forall_exp_smul_eq
      intro t
      rw [← expUnit_coe, ← hu, ht, map_one, Units.val_one, smul_zero, NormedSpace.exp_zero]
    have := hρ.isEmbedding.t2Space
    have hb := hle ⊥ isClosed_singleton ((hzero hv0).le.trans bot_le)
    have hall (x : G) : x = 1 := Subgroup.mem_bot.mp (hb.ge (Subgroup.mem_top x))
    exact ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
  · intro A hA
    let P := aestabilizer G μ A
    have hp : IsClosed (P.normalCore : Set G) :=
      P.normalCore_isClosed (isClosed_aestabilizer hA.nullMeasurableSet)
    refine ⟨fun ht ↦ ?_, fun h t ↦ by rw [h, normalCore_eq_self]; exact mem_top _⟩
    have hvp : v ∈ (P.normalCore.map ρ).linearLieSubalgebra.toSubmodule := by
      rw [LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff (hρ.isClosedMap _ hp),
        mem_linearLieAlgebra_iff]
      exact fun t ↦ ⟨u t, ht t, hu t⟩
    exact top_unique ((hle _ hp (htest A hA hvp)).ge.trans P.normalCore_le)

/-- In an ergodic action of a connected commutative linear group one flow
is ergodic. Invariance under that flow forces an event to be null or conull. -/
theorem exists_ergodic_flow_of_commGroup {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [ConnectedSpace H] [MulAction H X] [ContinuousSMul H X]
    [ErgodicSMul H X μ] {σ : H →* Rˣ} (hσ : IsClosedEmbedding σ) :
    ∃ u : ℝ → H, Continuous u ∧ u 0 = 1 ∧ (∀ s t, u (s + t) = u s * u t) ∧
      ((∀ t, u t = 1) → Subsingleton H) ∧ ∀ A : Set X, MeasurableSet A →
        (∀ t, (u t • ·) ⁻¹' A =ᵐ[μ] A) → EventuallyEmptyOrUniv A (ae μ) := by
  obtain ⟨u, hu, h0, hm, hs, h⟩ :=
    exists_flow_forall_mem_normalCore_iff_aestabilizer_eq_top (μ := μ) hσ
  refine ⟨u, hu, h0, hm, hs, ?_⟩
  intro A hA hi
  apply MulAction.aeconst_of_aestabilizer_eq_top H hA.nullMeasurableSet
  apply (h A hA).mp
  intro t
  rw [normalCore_eq_self, ← Subgroup.inv_mem_iff, mem_aestabilizer, ← preimage_smul]
  exact hi t

end TauCeti
