/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Analysis.LocallyConvex.Barrel
public import TauCeti.Analysis.LocallyConvex.DoubleDual
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Analysis.LocallyConvex.Bounded
import TauCeti.Analysis.LocallyConvex.WeakSpace.Bounded
import TauCeti.Analysis.LocallyConvex.WeakSpace.Norm

/-!
# Quasi-barrelled and bornological spaces

A topological vector space `E` over `𝕜` is *quasi-barrelled* (`TauCeti.QuasiBarrelledSpace`) if
every lower semicontinuous `𝕜`-seminorm bounded above on every von Neumann bounded set is
continuous, and *bornological* (`TauCeti.BornologicalSpace`) if every `𝕜`-seminorm bounded above on
every von Neumann bounded set is continuous. Both classes mirror Mathlib's `BarrelledSpace`,
require neither local convexity nor separation, and satisfy
`BarrelledSpace 𝕜 E → QuasiBarrelledSpace 𝕜 E` and
`BornologicalSpace 𝕜 E → QuasiBarrelledSpace 𝕜 E`.

## Main results

* **Quasi-barrelled spaces:** `Bornology.IsVonNBounded.uniformEquicontinuous_of_quasiBarrelledSpace`
  and `TauCeti.continuous_applyₗ_of_quasiBarrelledSpace` extend Banach–Steinhaus equicontinuity and
  continuity of canonical evaluation to quasi-barrelled spaces over any nontrivially normed field.
  Without local convexity, `TauCeti.continuous_applyₗ_strongDual_iff_equicontinuous` equates
  continuity of evaluation into the strong bidual with equicontinuity of strongly bounded sets in
  `StrongDual 𝕜 E`, and over `ℝ` or `ℂ` `TauCeti.quasiBarrelledSpace_iff_isBarrel` characterizes
  quasi-barrelledness by bornivorous barrels. For locally convex spaces over `ℝ` or `ℂ`,
  `TauCeti.quasiBarrelledSpace_tfae` unites all four conditions, and canonical evaluation into the
  strong bidual is inducing (`TauCeti.isInducing_applyₗ_of_quasiBarrelledSpace`) and a topological
  embedding when `E` is `T₁` (`TauCeti.isEmbedding_applyₗ_of_quasiBarrelledSpace`).
* **Bornological spaces:** `TauCeti.BornologicalSpace.of_firstCountableTopology` shows every
  first-countable topological vector space is bornological (via
  `LinearMap.continuous_of_locally_bounded`, without convexity), and
  `TauCeti.BornologicalSpace.of_indiscreteTopology` treats indiscrete spaces. Without local
  convexity, `TauCeti.bornologicalSpace_iff_continuous` characterizes bornological spaces by
  continuity of bounded linear maps into polynormable spaces in the same universe, and over `ℝ` or
  `ℂ` `TauCeti.bornologicalSpace_iff_absorbs` characterizes them by bornivorous absolutely convex
  sets. On locally convex spaces, `TauCeti.bornologicalSpace_iff_le_of_isVonNBounded_iff` adds
  finest locally convex topology with the same bounded sets, combined in
  `TauCeti.bornologicalSpace_tfae`.
* **Sharpness:** For any infinite-dimensional normed space `E` over `ℝ` or `ℂ`, `WeakSpace 𝕜 E` is
  neither quasi-barrelled (`TauCeti.not_quasiBarrelledSpace_weakSpace`) nor bornological
  (`TauCeti.not_bornologicalSpace_weakSpace`). Examples at the end also verify that `c₀₀` with the
  supremum norm is bornological and quasi-barrelled yet not barrelled, and that `ℝ` with the
  indiscrete topology is bornological.

## References

* N. Bourbaki, *Topological Vector Spaces*, Chapter III, Section 2 and Chapter IV, Section 2.
* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, Chapter II, Section 8, and Chapter IV,
  Section 5.
* G. Köthe, *Topological Vector Spaces I*, Sections 23 and 28.
* H. Jarchow, *Locally Convex Spaces*, Chapters 11 and 13.
-/

public section

open Bornology Filter Set Topology Uniformity
open scoped ComplexOrder Pointwise

namespace TauCeti

/-! ### Quasi-barrelled spaces -/

/-- A topological vector space `E` over `𝕜` is **quasi-barrelled** if every lower semicontinuous
`𝕜`-seminorm on `E` that is bounded above on every von Neumann bounded set is continuous. -/
class QuasiBarrelledSpace (𝕜 E : Type*) [SeminormedRing 𝕜] [AddGroup E] [SMul 𝕜 E]
    [TopologicalSpace E] : Prop where
  /-- Every lower semicontinuous seminorm bounded above on every von Neumann bounded set is
  continuous. -/
  continuous_of_lowerSemicontinuous_of_bddAbove :
    ∀ p : Seminorm 𝕜 E, LowerSemicontinuous p →
      (∀ s : Set E, IsVonNBounded 𝕜 s → BddAbove (p '' s)) → Continuous p

/-- Every barrelled space is quasi-barrelled. -/
instance QuasiBarrelledSpace.of_barrelledSpace {𝕜 E : Type*} [SeminormedRing 𝕜] [AddGroup E]
    [SMul 𝕜 E] [TopologicalSpace E] [BarrelledSpace 𝕜 E] : QuasiBarrelledSpace 𝕜 E where
  continuous_of_lowerSemicontinuous_of_bddAbove p hp _ :=
    p.continuous_of_lowerSemicontinuous hp

end TauCeti

namespace Seminorm

/-- In a quasi-barrelled space, a lower semicontinuous seminorm bounded above on every von Neumann
bounded set is continuous. -/
theorem continuous_of_lowerSemicontinuous_of_bddAbove {𝕜 E : Type*} [SeminormedRing 𝕜]
    [AddGroup E] [SMul 𝕜 E] [TopologicalSpace E] [TauCeti.QuasiBarrelledSpace 𝕜 E]
    (p : Seminorm 𝕜 E) (hp : LowerSemicontinuous p)
    (hbdd : ∀ s : Set E, IsVonNBounded 𝕜 s → BddAbove (p '' s)) : Continuous p :=
  TauCeti.QuasiBarrelledSpace.continuous_of_lowerSemicontinuous_of_bddAbove p hp hbdd

/-- In a quasi-barrelled space, the supremum of a pointwise bounded family of continuous seminorms
is continuous whenever it is bounded above on every von Neumann bounded set. -/
theorem continuous_iSup_of_bddAbove {ι : Sort*} {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [TauCeti.QuasiBarrelledSpace 𝕜 E] (p : ι → Seminorm 𝕜 E)
    (hp : ∀ i, Continuous (p i)) (bdd : BddAbove (range p))
    (hbdd : ∀ s : Set E, IsVonNBounded 𝕜 s → BddAbove ((⨆ i, p i) '' s)) :
    Continuous (⨆ i, p i) := by
  rw [← Seminorm.coe_iSup_eq bdd]
  refine Seminorm.continuous_of_lowerSemicontinuous_of_bddAbove _ ?_ ?_
  · rw [Seminorm.coe_iSup_eq bdd, show (⨆ i, (p i : E → ℝ)) = fun x ↦ ⨆ i, p i x from
      funext fun _ ↦ iSup_apply]
    exact lowerSemicontinuous_ciSup (Seminorm.bddAbove_range_iff.mp bdd)
      fun i ↦ (hp i).lowerSemicontinuous
  · intro s hs
    simpa only [Seminorm.coe_iSup_eq bdd] using hbdd s hs

end Seminorm

namespace Bornology

section QuasiBarrelledUniform

private lemma bddAbove_comp_of_isVonNBounded {𝕜₁ 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜₁]
    [NontriviallyNormedField 𝕜₂] {σ₁₂ : 𝕜₁ →+* 𝕜₂}
    [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul 𝕜₂ F] {S : Set (E →SL[σ₁₂] F)} (hS : IsVonNBounded 𝕜₂ S)
    (q : {q : Seminorm 𝕜₂ F // Continuous q}) {s : Set E} (hs : IsVonNBounded 𝕜₁ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : S, ∀ x ∈ s, q.val (f.val x) ≤ C := by
  have himg : IsVonNBounded 𝕜₂ (image2 (fun f x ↦ f x) S s) :=
    ContinuousLinearMap.isVonNBounded_image2_apply hS hs
  obtain ⟨C, hC⟩ := himg.bddAbove_image_seminorm q.property
  refine ⟨max C 0, le_max_right C 0, fun f x hx ↦ ?_⟩
  exact (hC ⟨f.val x, ⟨f.val, f.property, x, hx, rfl⟩, rfl⟩).trans (le_max_left C 0)

variable {𝕜₁ 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ₁₂]
  [AddCommGroup E] [Module 𝕜₁ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜₁ E]
  [TauCeti.QuasiBarrelledSpace 𝕜₁ E]
  [AddCommGroup F] [Module 𝕜₂ F] [UniformSpace F] [IsUniformAddGroup F] [PolynormableSpace 𝕜₂ F]

/-- Every von Neumann bounded set of continuous semilinear maps from a quasi-barrelled space into
a polynormable space is uniformly equicontinuous. -/
protected theorem IsVonNBounded.uniformEquicontinuous_of_quasiBarrelledSpace
    {S : Set (E →SL[σ₁₂] F)} (hS : IsVonNBounded 𝕜₂ S) :
    UniformEquicontinuous fun f : S ↦ (f.val : E → F) := by
  have hF := PolynormableSpace.withSeminorms 𝕜₂ F
  refine (hF.uniformEquicontinuous_iff_bddAbove_and_continuous_iSup
    (fun f : S ↦ f.val.toLinearMap)).2 fun q ↦ ?_
  have hbdd_pt : BddAbove (range fun f : S ↦ q.val.comp f.val.toLinearMap) := by
    rw [Seminorm.bddAbove_range_iff]
    intro x
    obtain ⟨C, _, hC⟩ := bddAbove_comp_of_isVonNBounded hS q (isVonNBounded_singleton x)
    exact ⟨C, forall_mem_range.2 fun f ↦ hC f x (mem_singleton x)⟩
  refine ⟨hbdd_pt, Seminorm.continuous_iSup_of_bddAbove _
    (fun f ↦ q.property.comp f.val.continuous) hbdd_pt fun s hs ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := bddAbove_comp_of_isVonNBounded hS q hs
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [iSup_apply]
  exact Real.iSup_le (fun f ↦ hC f x hx) hC0

end QuasiBarrelledUniform

section QuasiBarrelledTopological

variable {𝕜₁ 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ₁₂]
  [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜₁ E] [TauCeti.QuasiBarrelledSpace 𝕜₁ E]
  [AddCommGroup F] [Module 𝕜₂ F] [UniformSpace F] [IsUniformAddGroup F] [PolynormableSpace 𝕜₂ F]

/-- Every von Neumann bounded set of continuous semilinear maps from a quasi-barrelled topological
vector space into a uniformly topologized polynormable space is equicontinuous. -/
protected theorem IsVonNBounded.equicontinuous_of_quasiBarrelledSpace
    {S : Set (E →SL[σ₁₂] F)} (hS : IsVonNBounded 𝕜₂ S) :
    Equicontinuous fun f : S ↦ (f.val : E → F) := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact hS.uniformEquicontinuous_of_quasiBarrelledSpace.equicontinuous

end QuasiBarrelledTopological

end Bornology

namespace StrongDual

/-- The polar of a set that absorbs every von Neumann bounded set is von Neumann bounded in the
strong dual. -/
theorem isVonNBounded_polar_of_absorbs {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {T : Set E} (hT : ∀ s : Set E, IsVonNBounded 𝕜 s → Absorbs 𝕜 T s) :
    IsVonNBounded 𝕜 (polar 𝕜 T) := by
  refine ContinuousLinearMap.isVonNBounded_iff.2 fun s hs ↦ ?_
  by_cases hne : (cobounded 𝕜).NeBot
  · obtain ⟨c, hc⟩ := (hT s hs).eventually.exists
    refine (NormedSpace.isVonNBounded_closedBall 𝕜 𝕜 ‖c‖).subset ?_
    rintro _ ⟨f, hf, x, hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hc hx
    simp only [Metric.mem_closedBall, dist_zero_right, map_smul, smul_eq_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg c) (hf t ht)
  · intro V _
    rw [Absorbs, Filter.not_neBot.1 hne]
    exact eventually_bot

end StrongDual

namespace TauCeti

section QuasiBarrelledEval

variable {𝕜₁ 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜₁] [NormedField 𝕜₂]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ₁₂]
  [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜₁ E] [QuasiBarrelledSpace 𝕜₁ E]
  [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [PolynormableSpace 𝕜₂ F]

/-- On a quasi-barrelled space, canonical evaluation `x ↦ (f ↦ f x)` into
`(E →SL[σ₁₂] F) →L[𝕜₂] F` is continuous whenever `F` is polynormable. -/
theorem continuous_applyₗ_of_quasiBarrelledSpace :
    Continuous (ContinuousLinearMap.applyₗ F σ₁₂ : E → (E →SL[σ₁₂] F) →L[𝕜₂] F) := by
  let _ : NontriviallyNormedField 𝕜₂ :=
    { ‹NormedField 𝕜₂› with
      non_trivial :=
        let ⟨c, hc⟩ := NontriviallyNormedField.non_trivial (α := 𝕜₁)
        ⟨σ₁₂ c, by rwa [RingHomIsometric.norm_map]⟩ }
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have _ : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  refine continuous_of_continuousAt_zero (ContinuousLinearMap.applyₗ F σ₁₂).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, ContinuousLinearMap.nhds_zero_eq]
  simp only [tendsto_iInf, tendsto_principal]
  intro S hS V hV
  rw [nhds_eq_comap_uniformity] at hV
  obtain ⟨U, hU, hUV⟩ := hV
  filter_upwards [hS.equicontinuous_of_quasiBarrelledSpace 0 U hU] with x hx f hf
  exact hUV (by simpa using hx ⟨f, hf⟩)

end QuasiBarrelledEval

section EvalEquicontinuous

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- On any topological vector space over a nontrivially normed field, canonical evaluation into
the strong bidual is continuous if and only if every bounded subset of the strong dual is
equicontinuous. No local convexity is assumed. -/
theorem continuous_applyₗ_strongDual_iff_equicontinuous :
    Continuous (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E → StrongDual 𝕜 (StrongDual 𝕜 E)) ↔
      ∀ S : Set (StrongDual 𝕜 E), IsVonNBounded 𝕜 S →
        Equicontinuous fun f : S ↦ (f.val : E → 𝕜) := by
  let ev : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) := ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)
  change Continuous ev ↔ _
  constructor
  · intro hcont S hS
    have hW : {Φ : StrongDual 𝕜 (StrongDual 𝕜 E) |
        MapsTo Φ S (Metric.closedBall (0 : 𝕜) 1)} ∈ 𝓝 (0 : StrongDual 𝕜 (StrongDual 𝕜 E)) :=
      ContinuousLinearMap.eventually_nhds_zero_mapsTo hS (Metric.closedBall_mem_nhds 0 one_pos)
    have hU : ev ⁻¹' {Φ | MapsTo Φ S (Metric.closedBall (0 : 𝕜) 1)} ∈ 𝓝 (0 : E) :=
      (hcont.continuousAt (x := 0)).preimage_mem_nhds (by simpa [ev] using hW)
    refine StrongDual.equicontinuous_of_range_subset_polar hU ?_
    rintro _ ⟨f, rfl⟩
    refine (StrongDual.mem_polar_iff 𝕜 _).2 fun x hx ↦ ?_
    simpa [ev, Metric.mem_closedBall, dist_zero_right] using hx f.property
  · intro hequi
    have : ContinuousAdd (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
      ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd
    refine continuous_of_continuousAt_zero ev ?_
    rw [ContinuousAt, map_zero, ContinuousLinearMap.nhds_zero_eq]
    simp only [tendsto_iInf, tendsto_principal]
    intro S hS V hV
    rw [nhds_eq_comap_uniformity] at hV
    obtain ⟨U, hU, hUV⟩ := hV
    filter_upwards [hequi S hS 0 U hU] with x hx f hf
    exact hUV (by simpa [ev] using hx ⟨f, hf⟩)

end EvalEquicontinuous

section AbsorbsHelpers

private lemma seminorm_closedBall_absorbs_of_bddAbove {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (p : Seminorm 𝕜 E) {s : Set E} (hs : BddAbove (p '' s)) :
    Absorbs 𝕜 (p.closedBall 0 1) s := by
  obtain ⟨M, hM⟩ := hs
  rw [absorbs_iff_norm]
  refine ⟨max M 1, fun c hc x hx ↦ ?_⟩
  have hpos : 0 < ‖c‖ := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right M 1)) hc
  have hc0 : c ≠ 0 := norm_pos_iff.1 hpos
  refine ⟨c⁻¹ • x, ?_, smul_inv_smul₀ hc0 x⟩
  rw [Seminorm.mem_closedBall_zero, map_smul_eq_mul, norm_inv]
  calc ‖c‖⁻¹ * p x ≤ ‖c‖⁻¹ * max M 1 :=
        mul_le_mul_of_nonneg_left ((hM ⟨x, hx, rfl⟩).trans (le_max_left M 1))
          (inv_nonneg.2 hpos.le)
    _ ≤ ‖c‖⁻¹ * ‖c‖ := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

private lemma bddAbove_gauge_of_absorbs {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {U s : Set E} (habs : Absorbs 𝕜 U s) :
    BddAbove (gauge U '' s) := by
  obtain ⟨r, hr, hU⟩ := habs.exists_pos
  refine ⟨r, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hnorm : r ≤ ‖((r : ℝ) : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_pos hr]
  obtain ⟨u, hu, rfl⟩ := hU ((r : ℝ) : 𝕜) hnorm hx
  dsimp only
  rw [← RCLike.real_smul_eq_coe_smul]
  exact gauge_le_of_mem hr.le ⟨u, hu, rfl⟩

end AbsorbsHelpers

section QuasiBarrelledRCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousConstSMul 𝕜 E]

/-- In a quasi-barrelled space over `ℝ` or `ℂ`, every barrel that absorbs every von Neumann bounded
set is a neighbourhood of zero. No local convexity is assumed. -/
theorem IsBarrel.mem_nhds_zero_of_absorbs [QuasiBarrelledSpace 𝕜 E] {T : Set E}
    (hT : IsBarrel 𝕜 T) (habs : ∀ s : Set E, IsVonNBounded 𝕜 s → Absorbs 𝕜 T s) :
    T ∈ 𝓝 (0 : E) := by
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  set p := gaugeSeminorm hT.balanced hT.convex hT.absorbent_real
  have hp : Continuous p := p.continuous_of_lowerSemicontinuous_of_bddAbove
    hT.lowerSemicontinuous_gauge fun s hs ↦ bddAbove_gauge_of_absorbs (habs s hs)
  refine mem_of_superset ((isOpen_lt hp continuous_const).mem_nhds (show p 0 < 1 by simp)) ?_
  exact setOfPred_gauge_lt_one_subset_self hT.convex hT.zero_mem hT.absorbent_real

/-- A topological vector space over `ℝ` or `ℂ` is quasi-barrelled if and only if every barrel that
absorbs every von Neumann bounded set is a neighbourhood of zero. No local convexity is assumed. -/
theorem quasiBarrelledSpace_iff_isBarrel [IsTopologicalAddGroup E] :
    QuasiBarrelledSpace 𝕜 E ↔
      ∀ T : Set E, IsBarrel 𝕜 T →
        (∀ s : Set E, IsVonNBounded 𝕜 s → Absorbs 𝕜 T s) → T ∈ 𝓝 (0 : E) := by
  refine ⟨fun _ _ hT habs ↦ hT.mem_nhds_zero_of_absorbs habs, fun h ↦ ⟨fun p hp hbdd ↦ ?_⟩⟩
  refine Seminorm.continuous' (r := 1) (h _ (p.isBarrel_closedBall hp one_pos) fun s hs ↦ ?_)
  exact seminorm_closedBall_absorbs_of_bddAbove p (hbdd s hs)

end QuasiBarrelledRCLike

section QuasiBarrelledLocallyConvex

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [PolynormableSpace 𝕜 E]

private lemma isBarrel_mem_nhds_zero_of_equicontinuous_strongDual
    (hequi : ∀ S : Set (StrongDual 𝕜 E), IsVonNBounded 𝕜 S →
      Equicontinuous fun f : S ↦ (f.val : E → 𝕜))
    {T : Set E} (hT : IsBarrel 𝕜 T) (habs : ∀ s : Set E, IsVonNBounded 𝕜 s → Absorbs 𝕜 T s) :
    T ∈ 𝓝 (0 : E) := by
  have hU : {x : E | ∀ f ∈ StrongDual.polar 𝕜 T, ‖f x‖ < 1} ∈ 𝓝 (0 : E) := by
    have := hequi _ (StrongDual.isVonNBounded_polar_of_absorbs habs) 0 _
      (Metric.dist_mem_uniformity one_pos)
    filter_upwards [this] with x hx f hf
    simpa using hx ⟨f, hf⟩
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  refine mem_of_superset hU fun x hx ↦ ?_
  have hcl : x ∈ (topDualPairing 𝕜 E).polar (StrongDual.polar 𝕜 T) := by
    rw [LinearMap.polar_mem_iff]
    exact fun f hf ↦ (hx f hf).le
  rwa [hT.absConvex.bipolar_eq_closure hT.nonempty, hT.isClosed.closure_eq] at hcl

/-- **Characterizations of quasi-barrelled locally convex spaces.** For a locally convex space `E`
over `ℝ` or `ℂ`, the following are equivalent:
1. `E` is quasi-barrelled (every lower semicontinuous seminorm bounded on bounded sets is
   continuous);
2. every barrel that absorbs every von Neumann bounded set is a neighbourhood of zero;
3. every von Neumann bounded subset of `StrongDual 𝕜 E` is equicontinuous;
4. canonical evaluation `E → StrongDual 𝕜 (StrongDual 𝕜 E)` is continuous. -/
theorem quasiBarrelledSpace_tfae : List.TFAE
    [ QuasiBarrelledSpace 𝕜 E,
      ∀ T : Set E, IsBarrel 𝕜 T →
        (∀ s : Set E, IsVonNBounded 𝕜 s → Absorbs 𝕜 T s) → T ∈ 𝓝 (0 : E),
      ∀ S : Set (StrongDual 𝕜 E), IsVonNBounded 𝕜 S →
        Equicontinuous fun f : S ↦ (f.val : E → 𝕜),
      Continuous (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
        E → StrongDual 𝕜 (StrongDual 𝕜 E)) ] := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  tfae_have 1 ↔ 2 := quasiBarrelledSpace_iff_isBarrel
  tfae_have 1 → 3 := fun _ _ hS ↦ hS.equicontinuous_of_quasiBarrelledSpace
  tfae_have 3 ↔ 4 := continuous_applyₗ_strongDual_iff_equicontinuous.symm
  tfae_have 3 → 2 := fun h _ hT habs ↦ isBarrel_mem_nhds_zero_of_equicontinuous_strongDual h hT habs
  tfae_finish

/-- A locally convex space over `ℝ` or `ℂ` is quasi-barrelled if and only if every bounded subset
of its strong dual is equicontinuous. -/
theorem quasiBarrelledSpace_iff_equicontinuous_strongDual :
    QuasiBarrelledSpace 𝕜 E ↔
      ∀ S : Set (StrongDual 𝕜 E), IsVonNBounded 𝕜 S →
        Equicontinuous fun f : S ↦ (f.val : E → 𝕜) :=
  quasiBarrelledSpace_tfae.out 1 3

/-- A locally convex space over `ℝ` or `ℂ` is quasi-barrelled if and only if canonical evaluation
into its strong bidual is continuous. -/
theorem quasiBarrelledSpace_iff_continuous_applyₗ :
    QuasiBarrelledSpace 𝕜 E ↔
      Continuous (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
        E → StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  quasiBarrelledSpace_tfae.out 1 4

/-- Canonical evaluation from a quasi-barrelled locally convex space over `ℝ` or `ℂ` into its
strong bidual is inducing. -/
theorem isInducing_applyₗ_of_quasiBarrelledSpace [QuasiBarrelledSpace 𝕜 E] :
    IsInducing (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E → StrongDual 𝕜 (StrongDual 𝕜 E)) := by
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  exact isInducing_applyₗ_of_continuous continuous_applyₗ_of_quasiBarrelledSpace

/-- Canonical evaluation from a `T₁` (in particular Hausdorff) quasi-barrelled locally convex space
over `ℝ` or `ℂ` into its strong bidual is a topological embedding. -/
theorem isEmbedding_applyₗ_of_quasiBarrelledSpace [QuasiBarrelledSpace 𝕜 E] [T1Space E] :
    IsEmbedding (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E → StrongDual 𝕜 (StrongDual 𝕜 E)) := by
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  exact isEmbedding_applyₗ_of_continuous continuous_applyₗ_of_quasiBarrelledSpace

end QuasiBarrelledLocallyConvex

/-! ### Bornological spaces -/

/-- A topological vector space `E` over `𝕜` is **bornological** if every `𝕜`-seminorm on `E` that
is bounded above on every von Neumann bounded set is continuous. -/
class BornologicalSpace (𝕜 E : Type*) [SeminormedRing 𝕜] [AddGroup E] [SMul 𝕜 E]
    [TopologicalSpace E] : Prop where
  /-- Every seminorm bounded above on every von Neumann bounded set is continuous. -/
  continuous_of_bddAbove :
    ∀ p : Seminorm 𝕜 E,
      (∀ s : Set E, IsVonNBounded 𝕜 s → BddAbove (p '' s)) → Continuous p

/-- Every bornological space is quasi-barrelled. -/
instance BornologicalSpace.toQuasiBarrelledSpace {𝕜 E : Type*} [SeminormedRing 𝕜] [AddGroup E]
    [SMul 𝕜 E] [TopologicalSpace E] [BornologicalSpace 𝕜 E] : QuasiBarrelledSpace 𝕜 E where
  continuous_of_lowerSemicontinuous_of_bddAbove p _ hbdd :=
    BornologicalSpace.continuous_of_bddAbove p hbdd

end TauCeti

namespace Seminorm

/-- In a bornological space, every seminorm bounded above on every von Neumann bounded set is
continuous. -/
theorem continuous_of_bddAbove {𝕜 E : Type*} [SeminormedRing 𝕜] [AddGroup E] [SMul 𝕜 E]
    [TopologicalSpace E] [TauCeti.BornologicalSpace 𝕜 E] (p : Seminorm 𝕜 E)
    (hbdd : ∀ s : Set E, IsVonNBounded 𝕜 s → BddAbove (p '' s)) : Continuous p :=
  TauCeti.BornologicalSpace.continuous_of_bddAbove p hbdd

end Seminorm

namespace TauCeti

section SeminormCarrier

/-- Private type synonym equipping `E` with the topology generated by a single seminorm `p`,
avoiding topology instance shadowing on `E`. -/
private def WithSeminormTop {𝕜 : Type*} {E : Type u} [SeminormedRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (_ : Seminorm 𝕜 E) : Type u := E

private instance {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : AddCommGroup (WithSeminormTop p) :=
  inferInstanceAs (AddCommGroup E)

private instance {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : Module 𝕜 (WithSeminormTop p) :=
  inferInstanceAs (Module 𝕜 E)

private def withSeminormTopFamily {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : SeminormFamily 𝕜 (WithSeminormTop p) Unit :=
  fun _ ↦ p

private noncomputable instance {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : TopologicalSpace (WithSeminormTop p) :=
  (withSeminormTopFamily p).moduleFilterBasis.topology

private lemma withSeminorms_withSeminormTop {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (p : Seminorm 𝕜 E) :
    WithSeminorms (withSeminormTopFamily p) :=
  ⟨rfl⟩

private instance {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : IsTopologicalAddGroup (WithSeminormTop p) :=
  (withSeminorms_withSeminormTop p).isTopologicalAddGroup

private instance {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : PolynormableSpace 𝕜 (WithSeminormTop p) :=
  (withSeminorms_withSeminormTop p).toPolynormableSpace

private def toWithSeminormTop {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : E →ₗ[𝕜] WithSeminormTop p :=
  LinearMap.id

private lemma isVonNBounded_image_toWithSeminormTop {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (p : Seminorm 𝕜 E) {s : Set E} (hs : BddAbove (p '' s)) :
    IsVonNBounded 𝕜 (toWithSeminormTop p '' s) := by
  rw [(withSeminorms_withSeminormTop p).isVonNBounded_iff_seminorm_bddAbove]
  intro _
  rw [Set.image_image]
  exact hs

end SeminormCarrier

section BornologicalInstances

/-- Every first-countable topological vector space over a nontrivially normed field is
bornological. In particular, every seminormed space and every countable product `ℕ → 𝕜` is
bornological. No convexity is assumed. -/
instance BornologicalSpace.of_firstCountableTopology {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [FirstCountableTopology E] : BornologicalSpace 𝕜 E where
  continuous_of_bddAbove p hbdd := by
    have hcont : Continuous (toWithSeminormTop p) :=
      LinearMap.continuous_of_locally_bounded (toWithSeminormTop p) fun s hs ↦
        isVonNBounded_image_toWithSeminormTop p (hbdd s hs)
    exact ((withSeminorms_withSeminormTop p).continuous_seminorm ()).comp hcont

/-- A vector space over a nontrivially normed field with the indiscrete topology is bornological:
every set is von Neumann bounded, so any seminorm bounded on bounded sets vanishes identically. -/
theorem BornologicalSpace.of_indiscreteTopology {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IndiscreteTopology E] :
    BornologicalSpace 𝕜 E where
  continuous_of_bddAbove p hbdd := by
    have huniv : IsVonNBounded 𝕜 (univ : Set E) := fun V hV ↦ by
      rw [IndiscreteTopology.nhds_eq, Filter.mem_top] at hV
      subst hV
      filter_upwards [eventually_ne_cobounded (0 : 𝕜)] with c hc
      rw [smul_set_univ₀ hc]
    obtain ⟨M, hM⟩ := hbdd univ huniv
    have hp0 : ∀ x : E, p x = 0 := fun x ↦ by
      by_contra hx
      have hpos : 0 < p x := lt_of_le_of_ne (apply_nonneg p x) (Ne.symm hx)
      obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (M / p x)
      have hle : p (c • x) ≤ M := hM ⟨c • x, mem_univ _, rfl⟩
      rw [map_smul_eq_mul] at hle
      exact ((div_lt_iff₀ hpos).1 hc).not_ge hle
    simpa only [show (p : E → ℝ) = fun _ ↦ 0 from funext hp0] using continuous_const

end BornologicalInstances

section BornologicalCharacterizations

/-- On a bornological space, every linear map into a polynormable space (in any universe) that maps
von Neumann bounded sets to von Neumann bounded sets is continuous. -/
theorem BornologicalSpace.continuous_of_isVonNBounded {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [BornologicalSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
    (T : E →ₗ[𝕜] F) (hT : ∀ s : Set E, IsVonNBounded 𝕜 s → IsVonNBounded 𝕜 (T '' s)) :
    Continuous T := by
  have hF := PolynormableSpace.withSeminorms 𝕜 F
  refine hF.continuous_of_continuous_comp T fun q ↦ ?_
  exact (q.val.comp T).continuous_of_bddAbove fun s hs ↦ by
    simpa only [Seminorm.coe_comp, image_comp] using
      (hT s hs).bddAbove_image_seminorm q.property

/-- A topological vector space `E` over a nontrivially normed field is bornological if and only if
every linear map from `E` into a polynormable space in the same universe that preserves von Neumann
boundedness is continuous. No local convexity on `E` is assumed. -/
theorem bornologicalSpace_iff_continuous {𝕜 : Type*} {E : Type u} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] :
    BornologicalSpace 𝕜 E ↔
      ∀ (F : Type u) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
        (T : E →ₗ[𝕜] F), (∀ s : Set E, IsVonNBounded 𝕜 s → IsVonNBounded 𝕜 (T '' s)) →
        Continuous T := by
  refine ⟨fun _ _ _ _ _ _ T hT ↦ BornologicalSpace.continuous_of_isVonNBounded T hT, fun h ↦ ?_⟩
  refine ⟨fun p hbdd ↦ ?_⟩
  have hcont : Continuous (toWithSeminormTop p) :=
    h (WithSeminormTop p) (toWithSeminormTop p) fun s hs ↦
      isVonNBounded_image_toWithSeminormTop p (hbdd s hs)
  exact ((withSeminorms_withSeminormTop p).continuous_seminorm ()).comp hcont

/-- A topological vector space over `ℝ` or `ℂ` is bornological if and only if every absolutely
convex set that absorbs every von Neumann bounded set is a neighbourhood of zero. No local
convexity is assumed. -/
theorem bornologicalSpace_iff_absorbs {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] :
    BornologicalSpace 𝕜 E ↔
      ∀ U : Set E, AbsConvex 𝕜 U →
        (∀ s : Set E, IsVonNBounded 𝕜 s → Absorbs 𝕜 U s) → U ∈ 𝓝 (0 : E) := by
  constructor
  · intro _ U hU habs
    let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
    have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
    have hUconv : Convex ℝ U := convex_RCLike_iff_convex_real.1 hU.right
    have hUabs : Absorbent 𝕜 U := fun x ↦ habs {x} (isVonNBounded_singleton x)
    have hUabsR : Absorbent ℝ U := fun x ↦ (hUabs x).restrict_scalars <| by
      simpa [Algebra.smul_def] using RCLike.tendsto_ofReal_cobounded_cobounded 𝕜
    set p := gaugeSeminorm hU.left hUconv hUabsR
    have hp : Continuous p := p.continuous_of_bddAbove fun s hs ↦
      bddAbove_gauge_of_absorbs (habs s hs)
    refine mem_of_superset ((isOpen_lt hp continuous_const).mem_nhds (show p 0 < 1 by simp)) ?_
    exact setOfPred_gauge_lt_one_subset_self hUconv hUabs.zero_mem hUabsR
  · intro h
    refine ⟨fun p hbdd ↦ Seminorm.continuous' (r := 1) (h _ ?_ fun s hs ↦ ?_)⟩
    · let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
      have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
      exact ⟨p.balanced_closedBall_zero 1,
        convex_RCLike_iff_convex_real.2 (p.convex_closedBall 0 1)⟩
    · exact seminorm_closedBall_absorbs_of_bddAbove p (hbdd s hs)

private lemma isVonNBounded_inf {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] {t₁ t₂ : TopologicalSpace E} {s : Set E}
    (h₁ : @IsVonNBounded 𝕜 E _ _ _ t₁ s) (h₂ : @IsVonNBounded 𝕜 E _ _ _ t₂ s) :
    @IsVonNBounded 𝕜 E _ _ _ (t₁ ⊓ t₂) s := by
  intro V hV
  rw [@nhds_inf E t₁ t₂ 0, Filter.mem_inf_iff] at hV
  obtain ⟨U₁, hU₁, U₂, hU₂, rfl⟩ := hV
  filter_upwards [h₁ hU₁, h₂ hU₂, eventually_ne_cobounded (0 : 𝕜)] with c hc₁ hc₂ hc0
  rw [smul_set_inter₀ hc0]
  exact subset_inter hc₁ hc₂

private lemma isVonNBounded_induced_withSeminormTop {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (p : Seminorm 𝕜 E) {s : Set E} (hs : BddAbove (p '' s)) :
    @IsVonNBounded 𝕜 E _ _ _ (TopologicalSpace.induced (toWithSeminormTop p) inferInstance) s := by
  let _ : TopologicalSpace E := TopologicalSpace.induced (toWithSeminormTop p) inferInstance
  have hp := (toWithSeminormTop p).withSeminorms_induced (withSeminorms_withSeminormTop p)
  rw [hp.isVonNBounded_iff_seminorm_bddAbove]
  exact fun _ ↦ hs

/-- A locally convex space over a nontrivially normed field is bornological if and only if its
topology is the finest locally convex topology having the same von Neumann bounded sets. -/
theorem bornologicalSpace_iff_le_of_isVonNBounded_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [t : TopologicalSpace E] [ht : PolynormableSpace 𝕜 E] :
    BornologicalSpace 𝕜 E ↔
      ∀ t' : TopologicalSpace E, @PolynormableSpace 𝕜 E _ _ _ t' →
        (∀ s : Set E, @IsVonNBounded 𝕜 E _ _ _ t' s ↔ @IsVonNBounded 𝕜 E _ _ _ t s) → t ≤ t' := by
  have hgrp : @IsTopologicalAddGroup E t _ := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  constructor
  · intro hborn t' ht' hbdd
    exact (@continuous_id_iff_le E t t').1
      (@BornologicalSpace.continuous_of_isVonNBounded 𝕜 E E _ _ _ t hgrp hborn _ _ t' ht'
        LinearMap.id fun s hs ↦ by simpa using (hbdd s).mpr hs)
  · intro h
    refine ⟨fun p hbdd ↦ ?_⟩
    have hinf_poly : @PolynormableSpace 𝕜 E _ _ _
        (t ⊓ TopologicalSpace.induced (toWithSeminormTop p) inferInstance) :=
      PolynormableSpace.inf ht (PolynormableSpace.induced (toWithSeminormTop p))
    have hle : t ≤ t ⊓ TopologicalSpace.induced (toWithSeminormTop p) inferInstance :=
      h _ hinf_poly fun s ↦
        ⟨fun hs ↦ @IsVonNBounded.of_topologicalSpace_le 𝕜 E _ _ _
            (t ⊓ TopologicalSpace.induced (toWithSeminormTop p) inferInstance) t inf_le_left s hs,
         fun hs ↦ isVonNBounded_inf hs (isVonNBounded_induced_withSeminormTop p (hbdd s hs))⟩
    have hcont : Continuous (toWithSeminormTop p) :=
      continuous_iff_le_induced.2 (le_inf_iff.1 hle).right
    exact ((withSeminorms_withSeminormTop p).continuous_seminorm ()).comp hcont

/-- **Characterizations of bornological locally convex spaces.** For a locally convex space `E`
over `ℝ` or `ℂ`, the following are equivalent:
1. `E` is bornological (every seminorm bounded on bounded sets is continuous);
2. every absolutely convex set that absorbs every von Neumann bounded set is a neighbourhood of
   zero;
3. every linear map from `E` into a locally convex space in the same universe that maps bounded
   sets to bounded sets is continuous;
4. the topology of `E` is the finest locally convex topology on `E` with the same bounded sets. -/
theorem bornologicalSpace_tfae {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [t : TopologicalSpace E] [PolynormableSpace 𝕜 E] : List.TFAE
    [ BornologicalSpace 𝕜 E,
      ∀ U : Set E, AbsConvex 𝕜 U →
        (∀ s : Set E, IsVonNBounded 𝕜 s → Absorbs 𝕜 U s) → U ∈ 𝓝 (0 : E),
      ∀ (F : Type u) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
        (T : E →ₗ[𝕜] F), (∀ s : Set E, IsVonNBounded 𝕜 s → IsVonNBounded 𝕜 (T '' s)) →
        Continuous T,
      ∀ t' : TopologicalSpace E, @PolynormableSpace 𝕜 E _ _ _ t' →
        (∀ s : Set E, @IsVonNBounded 𝕜 E _ _ _ t' s ↔ @IsVonNBounded 𝕜 E _ _ _ t s) →
          t ≤ t' ] := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  tfae_have 1 ↔ 2 := bornologicalSpace_iff_absorbs
  tfae_have 1 ↔ 3 := bornologicalSpace_iff_continuous
  tfae_have 1 ↔ 4 := bornologicalSpace_iff_le_of_isVonNBounded_iff
  tfae_finish

end BornologicalCharacterizations

section WeakSpaceCounterexample

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma not_continuous_norm_comp_toWeakSpace_symm (hinf : ¬ FiniteDimensional 𝕜 E) :
    ¬ Continuous fun u : WeakSpace 𝕜 E ↦ ‖(toWeakSpace 𝕜 E).symm u‖ := by
  intro hcont
  have hmem : {u : WeakSpace 𝕜 E | ‖(toWeakSpace 𝕜 E).symm u‖ < 1} ∈ 𝓝 (0 : WeakSpace 𝕜 E) :=
    (isOpen_lt hcont continuous_const).mem_nhds (by simp)
  have hw := LinearMap.IsWeak.withSeminorms (WeakSpace.pairing 𝕜 E)
  obtain ⟨F, r, hr, hsub⟩ := hw.mem_nhds_iff 0 _ |>.1 hmem
  let φ : E →ₗ[𝕜] (F → 𝕜) :=
    { toFun x f := f.val x
      map_add' x y := funext fun f ↦ map_add f.val x y
      map_smul' c x := funext fun f ↦ map_smul f.val c x }
  have hinj : Function.Injective φ := by
    refine (LinearMap.ker_eq_bot).1 (eq_bot_iff.2 fun x hx ↦ ?_)
    by_contra hx0
    have hnorm : 0 < ‖x‖ := norm_pos_iff.2 hx0
    let c : 𝕜 := ((‖x‖⁻¹ : ℝ) : 𝕜)
    have hmem_ball : toWeakSpace 𝕜 E (c • x) ∈
        (F.sup fun f : StrongDual 𝕜 E ↦
          (normSeminorm 𝕜 𝕜).comp ((WeakSpace.pairing 𝕜 E).flip f)).ball 0 r := by
      rw [Seminorm.mem_ball_zero]
      refine Seminorm.finset_sup_apply_lt hr fun f hf ↦ ?_
      have hfx : f x = 0 := congr_fun (LinearMap.mem_ker.1 hx) ⟨f, hf⟩
      simp [hfx, hr]
    have hlt : ‖c • x‖ < 1 := by simpa using hsub hmem_ball
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hnorm), inv_mul_cancel₀ hnorm.ne']
      at hlt
    exact lt_irrefl 1 hlt
  exact hinf (FiniteDimensional.of_injective φ hinj)

/-- An infinite-dimensional normed space over `ℝ` or `ℂ` equipped with its weak topology is not
quasi-barrelled: its norm is weakly lower semicontinuous and bounded on weakly bounded sets (by
Mackey's theorem), yet not weakly continuous. -/
theorem not_quasiBarrelledSpace_weakSpace (hinf : ¬ FiniteDimensional 𝕜 E) :
    ¬ QuasiBarrelledSpace 𝕜 (WeakSpace 𝕜 E) := by
  intro _
  let p : Seminorm 𝕜 (WeakSpace 𝕜 E) :=
    (normSeminorm 𝕜 E).comp (toWeakSpace 𝕜 E).symm.toLinearMap
  have hlsc : LowerSemicontinuous p := lowerSemicontinuous_norm_comp_toWeakSpace_symm
  have hbdd : ∀ s : Set (WeakSpace 𝕜 E), IsVonNBounded 𝕜 s → BddAbove (p '' s) := by
    intro s hs
    have hs' : IsVonNBounded 𝕜 ((toWeakSpace 𝕜 E).symm '' s) := by
      refine isVonNBounded_toWeakSpace_iff.1 ?_
      simpa only [image_image, LinearEquiv.apply_symm_apply, image_id'] using hs
    obtain ⟨r, hr⟩ := (NormedSpace.isVonNBounded_iff' 𝕜).1 hs'
    refine ⟨r, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hr _ ⟨u, hu, rfl⟩
  exact not_continuous_norm_comp_toWeakSpace_symm hinf
    (p.continuous_of_lowerSemicontinuous_of_bddAbove hlsc hbdd)

/-- An infinite-dimensional normed space over `ℝ` or `ℂ` equipped with its weak topology is not
bornological. -/
theorem not_bornologicalSpace_weakSpace (hinf : ¬ FiniteDimensional 𝕜 E) :
    ¬ BornologicalSpace 𝕜 (WeakSpace 𝕜 E) := fun _ ↦
  not_quasiBarrelledSpace_weakSpace hinf inferInstance

end WeakSpaceCounterexample

end TauCeti

end

section Examples

open Bornology Set TauCeti
open scoped NNReal

/-- Every seminormed space over a nontrivially normed field is bornological and quasi-barrelled. -/
example (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    BornologicalSpace 𝕜 E ∧ QuasiBarrelledSpace 𝕜 E :=
  ⟨inferInstance, inferInstance⟩

/-- The countable product `ℕ → 𝕜` is bornological and quasi-barrelled. -/
example (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    BornologicalSpace 𝕜 (ℕ → 𝕜) ∧ QuasiBarrelledSpace 𝕜 (ℕ → 𝕜) :=
  ⟨inferInstance, inferInstance⟩

/-- `ℝ` with the indiscrete topology is bornological and quasi-barrelled. -/
example : @BornologicalSpace ℝ ℝ _ _ _ ⊤ ∧ @QuasiBarrelledSpace ℝ ℝ _ _ _ ⊤ := by
  let _ : TopologicalSpace ℝ := ⊤
  have _ : IndiscreteTopology ℝ := ⟨rfl⟩
  have _ : BornologicalSpace ℝ ℝ := BornologicalSpace.of_indiscreteTopology
  exact ⟨inferInstance, inferInstance⟩

/-- The subspace `c₀₀ ⊆ ℓ^∞` of finitely supported real sequences with the supremum norm. -/
private def c00Submodule : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) where
  carrier := {f | (Function.support (f : ℕ → ℝ)).Finite}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change (Function.support (⇑(f + g) : ℕ → ℝ)).Finite
    rw [FunLike.coe_add]
    exact (hf.union hg).subset (Function.support_add f g)
  smul_mem' c {f} hf := by
    change (Function.support (⇑(c • f) : ℕ → ℝ)).Finite
    rw [FunLike.coe_smul]
    exact hf.subset fun k hk h0 ↦ hk (by simp [h0])

private def c00Basis (n : ℕ) : c00Submodule :=
  ⟨lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ n (1 : ℝ),
    show (Function.support (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ n (1 : ℝ) : ℕ → ℝ)).Finite from
      (Set.finite_singleton n).subset fun k hk ↦ by
        simp only [mem_singleton_iff]
        by_contra hne
        exact hk (lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) ⊤ n (1 : ℝ) hne)⟩

private def c00Coord (n : ℕ) : c00Submodule →ₗ[ℝ] ℝ where
  toFun x := (x.val : ℕ → ℝ) n
  map_add' x y := by simp
  map_smul' c x := by simp

private noncomputable def c00WeightedSeminorm (n : ℕ) : Seminorm ℝ c00Submodule :=
  ((n + 1 : ℕ) : ℝ≥0) • (normSeminorm ℝ ℝ).comp (c00Coord n)

private lemma c00WeightedSeminorm_bddAbove : BddAbove (range c00WeightedSeminorm) := by
  rw [Seminorm.bddAbove_range_iff]
  intro x
  obtain ⟨N, hN⟩ := x.property.bddAbove
  refine ⟨(N + 1 : ℝ) * ‖x.val‖, forall_mem_range.2 fun n ↦ ?_⟩
  simp only [c00WeightedSeminorm, smul_apply, Seminorm.comp_apply, c00Coord,
    LinearMap.coe_mk, AddHom.coe_mk, coe_normSeminorm, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_natCast]
  by_cases hxn : (x.val : ℕ → ℝ) n = 0
  · simp only [hxn, norm_zero, mul_zero]
    positivity
  · have hnN : n ≤ N := hN hxn
    have hle : ‖(x.val : ℕ → ℝ) n‖ ≤ ‖x.val‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero x.val n
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hnN 1
    exact mul_le_mul hcast hle (norm_nonneg _) (by positivity)

/-- `c₀₀` with the supremum norm is bornological and quasi-barrelled, yet not barrelled: the
pointwise supremum `x ↦ ⨆ n, (n + 1) * |x n|` is a lower semicontinuous seminorm that is not
continuous. -/
example : BornologicalSpace ℝ c00Submodule ∧ QuasiBarrelledSpace ℝ c00Submodule ∧
    ¬ BarrelledSpace ℝ c00Submodule := by
  refine ⟨inferInstance, inferInstance, fun _ ↦ ?_⟩
  have hq_cont (n : ℕ) : Continuous (c00WeightedSeminorm n) := by
    refine Continuous.const_smul (continuous_norm.comp (f := fun x : c00Submodule ↦
      (x.val : ℕ → ℝ) n) ?_) _
    exact (continuous_apply n).comp
      ((lp.uniformContinuous_coe (E := fun _ : ℕ ↦ ℝ) (p := ⊤)).continuous.comp
        continuous_subtypeVal)
  have hp_cont : Continuous (⨆ n, c00WeightedSeminorm n : Seminorm ℝ c00Submodule) := by
    rw [Seminorm.coe_iSup_eq c00WeightedSeminorm_bddAbove]
    exact Seminorm.continuous_iSup c00WeightedSeminorm hq_cont c00WeightedSeminorm_bddAbove
  obtain ⟨C, _, hC⟩ := Seminorm.bound_of_continuous_normedSpace (⨆ n, c00WeightedSeminorm n) hp_cont
  obtain ⟨N, hN⟩ := exists_nat_gt (C : ℝ)
  have hle : (⨆ n, c00WeightedSeminorm n) (c00Basis N) ≤ (C : ℝ) * ‖c00Basis N‖ := hC (c00Basis N)
  have hnorm : ‖c00Basis N‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ N (1 : ℝ)‖ = 1
    simp [lp.norm_single (show (0 : ENNReal) < ⊤ by simp)]
  have hge : ((N + 1 : ℕ) : ℝ) ≤ (⨆ n, c00WeightedSeminorm n) (c00Basis N) := by
    have hqN : c00WeightedSeminorm N (c00Basis N) = ((N + 1 : ℕ) : ℝ) := by
      simp [c00WeightedSeminorm, c00Coord, c00Basis, NNReal.smul_def]
    rw [← hqN, Seminorm.coe_iSup_eq c00WeightedSeminorm_bddAbove, iSup_apply]
    exact le_ciSup (Seminorm.bddAbove_range_iff.mp c00WeightedSeminorm_bddAbove (c00Basis N)) N
  rw [hnorm, mul_one] at hle
  exact (show (C : ℝ) < ((N + 1 : ℕ) : ℝ) by push_cast; linarith).not_ge (hge.trans hle)

private lemma not_finiteDimensional_lpTwo : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro _
  refine Module.Finite.not_linearIndependent_of_infinite
    (R := ℝ) (M := lp (fun _ : ℕ ↦ ℝ) 2) (v := fun n : ℕ ↦ lp.single 2 n (1 : ℝ)) ?_
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h0 := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f i) hg
  simp only [FunLike.coe_sum, FunLike.coe_smul, FunLike.coe_zero, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] at h0
  rw [Finset.sum_eq_single i] at h0
  · simpa [lp.single_apply_self] using h0
  · intro j _ hji
    simp [hji.symm]
  · intro hi'
    exact absurd hi hi'

/-- `ℓ²` with its weak topology is locally convex, yet neither quasi-barrelled nor bornological,
and canonical evaluation into its strong bidual is not continuous. -/
example :
    PolynormableSpace ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
    ¬ QuasiBarrelledSpace ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
    ¬ BornologicalSpace ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
    ¬ Continuous (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) :
        WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →
          StrongDual ℝ (StrongDual ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)))) := by
  have : PolynormableSpace ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    (LinearMap.IsWeak.withSeminorms
      (WeakSpace.pairing ℝ (lp (fun _ : ℕ ↦ ℝ) 2))).toPolynormableSpace
  have hnqb := not_quasiBarrelledSpace_weakSpace not_finiteDimensional_lpTwo
  have hnb := not_bornologicalSpace_weakSpace not_finiteDimensional_lpTwo
  exact ⟨inferInstance, hnqb, hnb, fun hcont ↦
    hnqb (quasiBarrelledSpace_iff_continuous_applyₗ.2 hcont)⟩

end Examples
