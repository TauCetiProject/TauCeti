/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Sequences
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

/-!
# Reflexivity and weak compactness

A real or complex seminormed space is reflexive if and only if its closed unit ball is
weakly compact. More generally, every norm-closed bounded real-convex set in a reflexive space is
weakly compact. This rests on `TauCeti.isCompact_closure_toWeakSpace_of_isBounded` from
`TauCeti.Analysis.Normed.Module.DoubleDual`: over any proper nontrivially normed field, every
bounded set in a reflexive space has weakly compact closure.

Reflexivity means surjectivity of `NormedSpace.inclusionInDoubleDual`. No completeness,
separability or separation hypothesis is needed for the equivalence. Either condition also implies
completeness (`TauCeti.completeSpace_of_surjective_inclusionInDoubleDual`). The topology changes
are explicit, using `toWeakSpace` and `NormedSpace.inclusionInDoubleDualWeak`.

The forward direction transports Banach–Alaoglu along the inducing bidual map;
the reverse direction uses Goldstine's theorem.

With Šmulian's theorem (`TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure`), every bounded
sequence in a reflexive real or complex normed space has a weakly convergent subsequence
(`TauCeti.tendsto_subseq_toWeakSpace_of_isBounded`), so a bounded sequence with a single weak
sequential cluster point converges weakly to it
(`TauCeti.tendsto_toWeakSpace_of_isBounded_of_forall_subseq`), and every norm-bounded,
sequentially weakly closed subset is weakly compact
(`TauCeti.isCompact_toWeakSpace_of_isBounded_of_isSeqClosed`).
Consequently a bounded operator from a reflexive seminormed space into a normed space maps closed
balls to norm-closed sets (`ContinuousLinearMap.isClosed_image_closedBall`), and a limit of values
at vectors of norm at most `r i → M` is the value at a vector of norm at most `M`
(`ContinuousLinearMap.exists_apply_eq_and_norm_le_of_tendsto`).

## References

* R. E. Megginson, *An Introduction to Banach Space Theory*, §2.6.
-/

public section

open Bornology Filter Function Metric Set Topology
open NormedSpace

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A seminormed space whose closed unit ball is weakly compact is reflexive. -/
theorem surjective_inclusionInDoubleDual_of_isCompact_toWeakSpace_closedBall
    (hball : IsCompact (toWeakSpace 𝕜 E '' closedBall 0 1)) :
    Surjective (inclusionInDoubleDual 𝕜 E) := by
  have hclosed := (hball.image (inclusionInDoubleDualWeak 𝕜 E).continuous).isClosed
  have hgold := closure_image_inclusionInDoubleDualWeak_closedBall_zero_one 𝕜 E
  rw [hclosed.closure_eq] at hgold
  apply (closedBall_subset_range_iff_surjective (𝕜 := 𝕜) (𝕜₂ := 𝕜)
    (E := E) (F := StrongDual 𝕜 (StrongDual 𝕜 E)) (σ₁₂ := RingHom.id 𝕜)
    (f := (inclusionInDoubleDual 𝕜 E).toLinearMap) 0
    zero_lt_one).1
  intro φ hφ
  have hmem : StrongDual.toWeakDual φ ∈
      inclusionInDoubleDualWeak 𝕜 E '' (toWeakSpace 𝕜 E '' closedBall 0 1) := by
    rw [hgold]
    simpa only [mem_preimage, StrongDual.toStrongDual_toWeakDual] using hφ
  obtain ⟨_, ⟨x, _, rfl⟩, hx⟩ := hmem
  refine ⟨x, ?_⟩
  simpa only [inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
    StrongDual.toStrongDual_toWeakDual, ContinuousLinearMap.coe_coe] using
      congrArg WeakDual.toStrongDual hx

/-- Norm-closed bounded real-convex subsets of a reflexive seminormed space are weakly compact.
Convexity over real scalars also covers complex seminormed spaces. -/
theorem isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
    (hE : Surjective (inclusionInDoubleDual 𝕜 E))
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {s : Set E}
    (hclosed : IsClosed s) (hconv : Convex ℝ s) (hbound : IsBounded s) :
    IsCompact (toWeakSpace 𝕜 E '' s) := by
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' 𝕜
  rw [← hclosed.closure_eq, hconv.toWeakSpace_closure 𝕜]
  exact isCompact_closure_toWeakSpace_of_isBounded hE hbound

/-- Every closed ball in a reflexive seminormed space is weakly compact, including balls
of zero or negative radius. -/
theorem isCompact_toWeakSpace_closedBall
    (hE : Surjective (inclusionInDoubleDual 𝕜 E)) (x : E) (r : ℝ) :
    IsCompact (toWeakSpace 𝕜 E '' closedBall x r) := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
  exact isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hE
    isClosed_closedBall (convex_closedBall x r) isBounded_closedBall

/-- A real or complex seminormed space is reflexive exactly when its closed unit ball is
weakly compact. No completeness or separation assumption is needed. -/
theorem surjective_inclusionInDoubleDual_iff_isCompact_toWeakSpace_closedBall :
    Surjective (inclusionInDoubleDual 𝕜 E) ↔
      IsCompact (toWeakSpace 𝕜 E '' closedBall 0 1) :=
  ⟨fun hE ↦ isCompact_toWeakSpace_closedBall hE 0 1,
    surjective_inclusionInDoubleDual_of_isCompact_toWeakSpace_closedBall⟩

/-- **A bounded operator on a reflexive space maps closed balls to closed sets.** If `E` is a
reflexive real or complex seminormed space and `T : E →L[𝕜] G` is bounded, with `G` normed, then
`T '' closedBall x r` is closed in `G`. -/
theorem _root_.ContinuousLinearMap.isClosed_image_closedBall
    (hE : Surjective (inclusionInDoubleDual 𝕜 E)) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (T : E →L[𝕜] G) (x : E) (r : ℝ) :
    IsClosed (T '' closedBall x r) := by
  -- The image of the weakly compact ball under the weakly continuous map `T` is weakly compact,
  -- hence weakly closed, hence norm-closed.
  have hK := (isCompact_toWeakSpace_closedBall hE x r).image (WeakSpace.map T).continuous
  have hcomp : toWeakSpace 𝕜 G ∘ T = WeakSpace.map T ∘ toWeakSpace 𝕜 E :=
    funext fun v ↦ (WeakSpace.map_apply T v).symm
  rw [← image_comp, ← hcomp, image_comp] at hK
  rw [← preimage_image_eq (T '' closedBall x r) (toWeakSpace 𝕜 G).injective]
  exact hK.isClosed.preimage
    ((toWeakSpaceCLM 𝕜 G).continuous.congr (toWeakSpaceCLM_apply 𝕜 G))

/-- **Lower semicontinuity of the norm along a bounded operator on a reflexive space.** Let `E` be a
reflexive real or complex seminormed space and let `T : E →L[𝕜] G` be bounded, with `G` normed. If
`T (w i) → y`, and frequently `‖w i‖ ≤ r i`, with `r i → M`, then `y = T v` for some `v` with
`‖v‖ ≤ M`. -/
theorem _root_.ContinuousLinearMap.exists_apply_eq_and_norm_le_of_tendsto
    (hE : Surjective (inclusionInDoubleDual 𝕜 E)) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (T : E →L[𝕜] G) {ι : Type*} {l : Filter ι} {w : ι → E} {y : G} {r : ι → ℝ}
    {M : ℝ} (hw : ∃ᶠ i in l, ‖w i‖ ≤ r i) (hr : Tendsto r l (𝓝 M))
    (hy : Tendsto (fun i ↦ T (w i)) l (𝓝 y)) : ∃ v, T v = y ∧ ‖v‖ ≤ M := by
  have hM : 0 ≤ M := isClosed_Ici.mem_of_frequently_of_tendsto
    (hw.mono fun i hi ↦ (norm_nonneg (w i)).trans hi) hr
  rcases hM.eq_or_lt with rfl | hM
  · -- If `M = 0`, then `‖T (w i)‖ ≤ ‖T‖ r i → 0` along the filter, so `y = 0`.
    have h : 0 ≤ ‖T‖ * 0 - ‖y‖ := isClosed_Ici.mem_of_frequently_of_tendsto
      (hw.mono fun i hi ↦ sub_nonneg.2 (T.le_opNorm_of_le hi)) ((hr.const_mul ‖T‖).sub hy.norm)
    refine ⟨0, ?_, norm_zero.le⟩
    rw [map_zero, eq_comm, ← norm_le_zero_iff]
    simpa using h
  -- Otherwise rescale `w i` into the closed ball of radius `M`, whose image is closed.
  have hreal : Tendsto (fun i ↦ M / max (r i) M) l (𝓝 1) := by
    have h := (tendsto_const_nhds (x := M)).div (hr.max (tendsto_const_nhds (x := M)))
      (by simpa using hM.ne')
    rwa [max_self, div_self hM.ne'] at h
  have hc : Tendsto (fun i ↦ ((M / max (r i) M : ℝ) : 𝕜)) l (𝓝 1) := by
    simpa only [RCLike.ofReal_one, comp_def] using
      ((RCLike.continuous_ofReal (K := 𝕜)).tendsto 1).comp hreal
  have hmem : ∃ᶠ i in l, ((M / max (r i) M : ℝ) : 𝕜) • T (w i) ∈ T '' closedBall 0 M := by
    refine hw.mono fun i hi ↦ ⟨((M / max (r i) M : ℝ) : 𝕜) • w i, ?_, map_smul _ _ _⟩
    have hmax : 0 < max (r i) M := hM.trans_le (le_max_right _ _)
    rw [mem_closedBall_zero_iff, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_le_iff₀ hmax]
    exact mul_le_mul_of_nonneg_left (hi.trans (le_max_left _ _)) hM.le
  obtain ⟨v, hv, hvy⟩ := (T.isClosed_image_closedBall hE 0 M).mem_of_frequently_of_tendsto hmem
    (by simpa only [one_smul] using hc.smul hy)
  exact ⟨v, hvy, mem_closedBall_zero_iff.1 hv⟩

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- In a reflexive real or complex normed space, every norm-bounded sequence has a weakly
convergent subsequence. -/
theorem tendsto_subseq_toWeakSpace_of_isBounded (hF : Surjective (inclusionInDoubleDual 𝕜 F))
    {u : ℕ → F} (hu : IsBounded (range u)) :
    ∃ x : F, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace 𝕜 F (u (φ n))) atTop (𝓝 (toWeakSpace 𝕜 F x)) :=
  tendsto_subseq_toWeakSpace_of_isCompact_closure (isCompact_closure_toWeakSpace_of_isBounded hF hu)
    mem_range_self

/-- In a reflexive real or complex normed space, a norm-bounded sequence all of whose weakly
convergent subsequences converge weakly to `x` converges weakly to `x`. -/
theorem tendsto_toWeakSpace_of_isBounded_of_forall_subseq
    (hF : Surjective (inclusionInDoubleDual 𝕜 F)) {u : ℕ → F} (hu : IsBounded (range u)) {x : F}
    (h : ∀ (φ : ℕ → ℕ) (y : F), StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace 𝕜 F (u (φ n))) atTop (𝓝 (toWeakSpace 𝕜 F y)) → y = x) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 F (u n)) atTop (𝓝 (toWeakSpace 𝕜 F x)) := by
  -- Every subsequence has a weakly convergent further subsequence, whose limit must be `x`.
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨χ, -, hχ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨y, ψ, hψ, hy⟩ := tendsto_subseq_toWeakSpace_of_isBounded hF
    (hu.subset (range_comp_subset_range (ns ∘ χ) u))
  exact ⟨χ ∘ ψ, h (ns ∘ χ ∘ ψ) y (hχ.comp hψ) hy ▸ hy⟩

/-- In a reflexive real or complex normed space, every norm-bounded, sequentially weakly closed
subset is weakly compact. -/
theorem isCompact_toWeakSpace_of_isBounded_of_isSeqClosed
    (hF : Surjective (inclusionInDoubleDual 𝕜 F)) {s : Set F}
    (hb : IsBounded s) (hseq : IsSeqClosed (toWeakSpace 𝕜 F '' s)) :
    IsCompact (toWeakSpace 𝕜 F '' s) := by
  have hc := isCompact_closure_toWeakSpace_of_isBounded hF hb
  exact ((isClosed_weakSpace_iff_isSeqClosed hc).2 hseq).closure_eq ▸ hc

end Normed

end TauCeti
