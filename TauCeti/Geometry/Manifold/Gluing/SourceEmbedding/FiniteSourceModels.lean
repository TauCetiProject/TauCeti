/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Sets.Opens
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # Retaining local source models under a finite extension

A local source model records eventual agreement with an actual corrected source chart
and first-order convergence of the correction in the limit chart coordinates.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

open Set Filter Topology TopologicalSpace
open scoped ContDiff

namespace TauCeti.SourceEmbedding

section

variable {E Q ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : ι → Opens E} {q : ∀ i, U i → Q} {M : ℕ → Type*} {e : ∀ k i, U i → M k}

/-- Each point is covered by a retained chart with a smooth correction tending to the identity
in values and first derivatives. The formula includes actual membership in the source chart. -/
public structure HasLocalSourceModels (q : ∀ i, U i → Q) (e : ∀ k i, U i → M k)
    (F : ∀ k, Q → M k) (V : Set Q) : Prop where
  local_model : ∀ z ∈ V, ∃ i, ∃ B : Set (U i), IsOpen B ∧ z ∈ q i '' B ∧ q i '' B ⊆ V ∧
    ∃ a : ℕ → E → E, (∀ᶠ k in atTop, ContDiff ℝ ∞ (a k)) ∧
      TendstoUniformlyOn a id atTop univ ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (a k))
        (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop univ ∧
      ∀ᶠ k in atTop, ∀ y ∈ B, ∃ v : U i, (v : E) = a k y ∧ F k (q i y) = e k i v

/-- A domain with local source models is open when the limit charts are open embeddings. -/
public theorem HasLocalSourceModels.isOpen [TopologicalSpace Q] {F : ∀ k, Q → M k} {V : Set Q}
    (h : HasLocalSourceModels q e F V) (hq : ∀ i, IsOpenEmbedding (q i)) : IsOpen V := by
  refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
  obtain ⟨j, B, hB, hzB, hBV, _⟩ := h.local_model z hz
  exact mem_of_superset (((hq j).isOpenMap _ hB).mem_nhds hzB) hBV

/-- Local source models restrict to any smaller open comparison domain. -/
public theorem HasLocalSourceModels.mono [TopologicalSpace Q] {F : ∀ k, Q → M k} {V A : Set Q}
    (h : HasLocalSourceModels q e F V) (hq : ∀ i, Continuous (q i))
    (hA : IsOpen A) (hAV : A ⊆ V) : HasLocalSourceModels q e F A := by
  refine ⟨fun z hz ↦ ?_⟩
  obtain ⟨i, B, hB, ⟨x, hx, rfl⟩, _, a, ha, hav, had, hf⟩ := h.local_model z (hAV hz)
  refine ⟨i, B ∩ q i ⁻¹' A, hB.inter (hA.preimage (hq i)), ⟨x, ⟨hx, hz⟩, rfl⟩,
    ?_, a, ha, hav, had, hf.mono fun _ hk y hy ↦ hk y hy.1⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hy.2

/-- Eventually replacing the comparisons by equal maps on their domain retains the models. -/
public theorem HasLocalSourceModels.congr {F G : ∀ k, Q → M k} {V : Set Q}
    (h : HasLocalSourceModels q e F V) (heq : ∀ᶠ k in atTop, EqOn (G k) (F k) V) :
    HasLocalSourceModels q e G V := by
  refine ⟨fun z hz ↦ ?_⟩
  obtain ⟨i, B, hB, hzB, hBV, a, ha, hav, had, hf⟩ := h.local_model z hz
  refine ⟨i, B, hB, hzB, hBV, a, ha, hav, had, ?_⟩
  filter_upwards [heq, hf] with k hk hfk y hy
  obtain ⟨v, hv, hmodel⟩ := hfk y hy
  exact ⟨v, hv, (hk (hBV ⟨y, hy, rfl⟩)).trans hmodel⟩

/-- An uncorrected source chart is the initial local model. -/
public theorem hasLocalSourceModels_image {F : ∀ k, Q → M k} {i : ι} {B : Set (U i)}
    (hB : IsOpen B) (hF : ∀ᶠ k in atTop, ∀ y ∈ B, F k (q i y) = e k i y) :
    HasLocalSourceModels q e F (q i '' B) := by
  have hid : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
    funext fun _ ↦ fderiv_id
  have hd : TendstoUniformlyOn (fun _ : ℕ ↦ fderiv ℝ (id : E → E))
      (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop univ := by
    rw [hid]
    exact TendstoUniformlyOn.const_left
  refine ⟨fun z hz ↦ ⟨i, B, hB, hz, Subset.rfl, fun _ ↦ id,
    .of_forall fun _ ↦ contDiff_id, TendstoUniformlyOn.const_left, hd, ?_⟩⟩
  exact hF.mono fun _ hk y hy ↦ ⟨y, rfl, hk y hy⟩

/-- Old local models survive exact agreement on an open core. The new portion uses the
correction and the source coordinates supplied by the successor embedding. -/
public theorem HasLocalSourceModels.extend [TopologicalSpace Q] {F G : ∀ k, Q → M k} {V A : Set Q}
    (h : HasLocalSourceModels q e F V) (hq : ∀ i, Continuous (q i))
    (hA : IsOpen A) (hAV : A ⊆ V) {j : ι} {C : Set (U j)} (hC : IsOpen C)
    {a : ℕ → E → E} (ha : ∀ᶠ k in atTop, ContDiff ℝ ∞ (a k))
    (hav : TendstoUniformlyOn a id atTop univ)
    (had : TendstoUniformlyOn (fun k ↦ fderiv ℝ (a k))
      (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop univ)
    (hleft : ∀ᶠ k in atTop, EqOn (G k) (F k) A)
    (hright : ∀ᶠ k in atTop, ∀ y ∈ C, ∃ v : U j, (v : E) = a k y ∧ G k (q j y) = e k j v) :
    HasLocalSourceModels q e G (A ∪ q j '' C) := by
  refine ⟨?_⟩
  intro z hz
  rcases hz with hz | hz
  · obtain ⟨i, B, hB, hzB, hBA, hm⟩ := ((h.mono hq hA hAV).congr hleft).local_model z hz
    exact ⟨i, B, hB, hzB, hBA.trans subset_union_left, hm⟩
  · exact ⟨j, C, hC, hz, subset_union_right, a, ha, hav, had, hright⟩

end

variable {E Q ι : Type*} [TopologicalSpace E] {U : ι → Opens E}
  {q : ∀ i, U i → Q} {M : ℕ → Type*} {e : ∀ k i, U i → M k}

/-- Eventually `F k (q i u) = e k i v` for every `u ∈ B` and every `v` with coordinate `a k u`. -/
public theorem eventually_eq_of_model {i : ι} {F : ∀ k, Q → M k} {B : Set (U i)}
    {a : ℕ → E → E}
    (h : ∀ᶠ k in atTop, ∀ y ∈ B, ∃ v : U i, (v : E) = a k y ∧ F k (q i y) = e k i v) :
    ∀ᶠ k in atTop, ∀ (u : B) (v : U i), (v : E) = a k (u : U i) →
      F k (q i u) = e k i v := by
  filter_upwards [h] with k hk u v hv
  obtain ⟨w, hw, hEq⟩ := hk u u.property
  exact hEq.trans (congrArg (e k i) (Subtype.ext (hw.trans hv.symm)))

end TauCeti.SourceEmbedding
