/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Analysis.LocallyConvex.Barrel
import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import TauCeti.Analysis.LocallyConvex.Bounded
import TauCeti.Analysis.LocallyConvex.DoubleDual
import TauCeti.Analysis.LocallyConvex.WeakSpace.Bounded
import TauCeti.Analysis.LocallyConvex.WeakSpace.Norm
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Finsupp
import TauCeti.Analysis.Normed.Module.Seminorm.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Sphere

/-!
# Quasi-barrelled and bornological spaces

A topological vector space `E` over `𝕜` is *quasi-barrelled* (`TauCeti.QuasiBarrelledSpace`,
defined in `TauCeti.Analysis.LocallyConvex.Barrelled`) if every lower semicontinuous `𝕜`-seminorm
bounded above on every von Neumann bounded set is continuous, and *bornological*
(`TauCeti.BornologicalSpace`) if every `𝕜`-seminorm bounded above on every von Neumann bounded set
is continuous. Both classes mirror Mathlib's `BarrelledSpace`, require neither local convexity nor
separation, and satisfy `BarrelledSpace 𝕜 E → QuasiBarrelledSpace 𝕜 E` and
`BornologicalSpace 𝕜 E → QuasiBarrelledSpace 𝕜 E`.

## Main results

* **Quasi-barrelled spaces:** Over `ℝ` or `ℂ`, without local convexity,
  `TauCeti.IsBarrel.mem_nhds_zero_of_absorbs` and `TauCeti.quasiBarrelledSpace_iff_isBarrel`
  characterize quasi-barrelled spaces by bornivorous barrels. For locally convex spaces over `ℝ` or
  `ℂ`, `TauCeti.quasiBarrelledSpace_tfae` unites all four conditions (seminorms, bornivorous
  barrels, equicontinuity of strongly bounded dual sets, continuity of canonical evaluation into the
  strong bidual), with pairwise forms `TauCeti.quasiBarrelledSpace_iff_equicontinuous_strongDual`
  and `TauCeti.quasiBarrelledSpace_iff_continuous_applyₗ`. Equicontinuity of bounded operator sets
  and continuity / inducing / embedding of canonical evaluation live on `QuasiBarrelledSpace` in
  `TauCeti.Analysis.LocallyConvex.Barrelled` and `TauCeti.Analysis.LocallyConvex.DoubleDual`.
* **Bornological spaces:** `TauCeti.BornologicalSpace.of_firstCountableTopology` shows every
  first-countable topological vector space is bornological (without convexity), and
  `TauCeti.BornologicalSpace.of_indiscreteTopology` treats indiscrete spaces. Without local
  convexity, `TauCeti.bornologicalSpace_iff_continuous` characterizes bornological spaces by
  continuity of bounded linear maps into polynormable spaces in the same universe, and over `ℝ` or
  `ℂ` `TauCeti.bornologicalSpace_iff_absorbs` characterizes them by bornivorous absolutely convex
  sets. On locally convex spaces, `TauCeti.bornologicalSpace_iff_le_of_isVonNBounded_iff` adds
  finest locally convex topology with the same bounded sets, combined in
  `TauCeti.bornologicalSpace_tfae`.
* **Sharpness:** For any infinite-dimensional normed space `E` over `ℝ` or `ℂ`, `WeakSpace 𝕜 E` is
  neither quasi-barrelled (`TauCeti.not_quasiBarrelledSpace_weakSpace`) nor bornological
  (`TauCeti.not_bornologicalSpace_weakSpace`). Examples at the end verify that `c₀₀ ⊆ ℓ^∞`
  (`lp.finiteSupport ℝ ℕ ℝ ⊤`) is bornological and quasi-barrelled yet not barrelled, that `ℝ` with
  the indiscrete topology is bornological, and that `WeakSpace ℝ ℓ²` is locally convex yet fails
  quasi-barrelledness, bornologicality, and continuity of bidual evaluation.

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

/-! ### Quasi-barrelled spaces -/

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
  exact (hT.convex.starConvex hT.zero_mem).mem_nhds_zero_of_continuousAt_gauge hT.absorbent_real
    (p.continuous_of_lowerSemicontinuous_of_bddAbove hT.lowerSemicontinuous_gauge
      fun s hs ↦ bddAbove_gauge_of_absorbs (habs s hs)).continuousAt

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
  tfae_have 1 → 3 := fun _ _ hS ↦ hS.equicontinuous
  tfae_have 3 ↔ 4 := continuous_applyₗ_strongDual_iff_equicontinuous.symm
  tfae_have 3 → 2 := fun h _ hT habs ↦
    hT.absConvex.mem_nhds_zero_of_equicontinuousAt_polar hT.isClosed hT.nonempty
      (h _ (StrongDual.isVonNBounded_polar_of_absorbs habs) 0)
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

/-- Private type synonym equipping `E` with the seminormed space structure induced by a single
seminorm `p`, avoiding topology instance shadowing on `E`. -/
private def WithSeminormTop {𝕜 : Type*} {E : Type u} [SeminormedRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (_ : Seminorm 𝕜 E) : Type u := E

private instance {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : SeminormedAddCommGroup (WithSeminormTop p) :=
  p.toAddGroupSeminorm.toSeminormedAddCommGroup

private instance {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : Module 𝕜 (WithSeminormTop p) :=
  inferInstanceAs (Module 𝕜 E)

private instance {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : NormedSpace 𝕜 (WithSeminormTop p) where
  norm_smul_le c x := (map_smul_eq_mul p c x).le

private def toWithSeminormTop {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : E →ₗ[𝕜] WithSeminormTop p where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma isVonNBounded_image_toWithSeminormTop {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (p : Seminorm 𝕜 E) {s : Set E} (hs : BddAbove (p '' s)) :
    IsVonNBounded 𝕜 (toWithSeminormTop p '' s) := by
  refine NormedSpace.isVonNBounded_of_isBounded 𝕜 (isBounded_iff_forall_norm_le.2 ?_)
  obtain ⟨r, hr⟩ := hs
  refine ⟨r, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [show ‖toWithSeminormTop p x‖ = p x from p.norm_toSeminormedAddCommGroup x]
  exact hr ⟨x, hx, rfl⟩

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
    exact (continuous_norm.comp hcont).congr fun x ↦ p.norm_toSeminormedAddCommGroup x

/-- A vector space with the indiscrete topology is first countable and bornological. -/
theorem BornologicalSpace.of_indiscreteTopology {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IndiscreteTopology E] :
    BornologicalSpace 𝕜 E := by
  let : ContinuousSMul 𝕜 E := ⟨continuous_of_indiscreteTopology⟩
  exact BornologicalSpace.of_firstCountableTopology

end BornologicalInstances

section BornologicalCharacterizations

/-- On a bornological space, every semilinear map into a polynormable space (in any universe) that
maps von Neumann bounded sets to von Neumann bounded sets is continuous. -/
theorem BornologicalSpace.continuous_of_isVonNBounded {𝕜₁ 𝕜₂ E F : Type*} [NormedField 𝕜₁]
    [NontriviallyNormedField 𝕜₂] {σ₁₂ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ₁₂]
    [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [BornologicalSpace 𝕜₁ E]
    [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F] [PolynormableSpace 𝕜₂ F]
    (T : E →ₛₗ[σ₁₂] F) (hT : ∀ s : Set E, IsVonNBounded 𝕜₁ s → IsVonNBounded 𝕜₂ (T '' s)) :
    Continuous T := by
  have hF := PolynormableSpace.withSeminorms 𝕜₂ F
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
  exact (continuous_norm.comp hcont).congr fun x ↦ p.norm_toSeminormedAddCommGroup x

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
    exact (hUconv.starConvex hUabs.zero_mem).mem_nhds_zero_of_continuousAt_gauge hUabsR
      ((gaugeSeminorm hU.left hUconv hUabsR).continuous_of_bddAbove fun s hs ↦
        bddAbove_gauge_of_absorbs (habs s hs)).continuousAt
  · intro h
    refine ⟨fun p hbdd ↦ Seminorm.continuous' (r := 1) (h _ ?_ fun s hs ↦ ?_)⟩
    · let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
      have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
      exact ⟨p.balanced_closedBall_zero 1,
        convex_RCLike_iff_convex_real.2 (p.convex_closedBall 0 1)⟩
    · exact seminorm_closedBall_absorbs_of_bddAbove p (hbdd s hs)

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
      (@BornologicalSpace.continuous_of_isVonNBounded 𝕜 𝕜 E E _ _ _ _ _ _ t hgrp hborn _ _ t' ht'
        LinearMap.id fun s hs ↦ by simpa using (hbdd s).mpr hs)
  · intro h
    refine ⟨fun p hbdd ↦ ?_⟩
    have hinf_poly : @PolynormableSpace 𝕜 E _ _ _
        (t ⊓ TopologicalSpace.induced (toWithSeminormTop p) inferInstance) :=
      PolynormableSpace.inf ht (PolynormableSpace.induced (toWithSeminormTop p))
    have htp_bdd : ∀ s : Set E, IsVonNBounded 𝕜 s →
        @IsVonNBounded 𝕜 E _ _ _ (TopologicalSpace.induced (toWithSeminormTop p) inferInstance) s :=
      fun s hs ↦ by
        let _ : TopologicalSpace E := TopologicalSpace.induced (toWithSeminormTop p) inferInstance
        exact Topology.IsInducing.isVonNBounded (f := toWithSeminormTop p) ⟨rfl⟩
          (isVonNBounded_image_toWithSeminormTop p (hbdd s hs))
    have hle : t ≤ t ⊓ TopologicalSpace.induced (toWithSeminormTop p) inferInstance :=
      h _ hinf_poly fun s ↦
        ⟨fun hs ↦ @IsVonNBounded.of_topologicalSpace_le 𝕜 E _ _ _
            (t ⊓ TopologicalSpace.induced (toWithSeminormTop p) inferInstance) t inf_le_left s hs,
         fun hs ↦ (@isVonNBounded_iff_absorbing_le 𝕜 E _ _ _
            (t ⊓ TopologicalSpace.induced (toWithSeminormTop p) inferInstance) s).2 <| by
           rw [@nhds_inf E t (TopologicalSpace.induced (toWithSeminormTop p) inferInstance) 0]
           exact le_inf hs (htp_bdd s hs)⟩
    have hcont : Continuous (toWithSeminormTop p) :=
      continuous_iff_le_induced.2 (le_inf_iff.1 hle).right
    exact (continuous_norm.comp hcont).congr fun x ↦ p.norm_toSeminormedAddCommGroup x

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
  have hcont := p.continuous_of_lowerSemicontinuous_of_bddAbove hlsc hbdd
  refine not_isClosed_toWeakSpace_setOf_norm_eq hinf (j := (LinearMap.id : E →ₗ[𝕜] E))
    Function.injective_id one_pos ?_
  rw [(toWeakSpace 𝕜 E).image_eq_preimage_symm]
  exact isClosed_eq hcont continuous_const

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

private noncomputable def c00WeightedSeminorm (n : ℕ) :
    Seminorm ℝ (lp.finiteSupport ℝ ℕ ℝ ⊤) :=
  ((n + 1 : ℕ) : ℝ≥0) • (normSeminorm ℝ ℝ).comp
    ((lp.evalₗ (𝕜 := ℝ) (fun _ : ℕ ↦ ℝ) ⊤ n).comp (lp.finiteSupport ℝ ℕ ℝ ⊤).subtype)

private lemma c00WeightedSeminorm_bddAbove : BddAbove (range c00WeightedSeminorm) := by
  rw [Seminorm.bddAbove_range_iff]
  intro x
  obtain ⟨N, hN⟩ := (lp.mem_finiteSupport.1 x.property).bddAbove
  refine ⟨(N + 1 : ℝ) * ‖x.val‖, forall_mem_range.2 fun n ↦ ?_⟩
  simp only [c00WeightedSeminorm, smul_apply, Seminorm.comp_apply, LinearMap.comp_apply,
    Submodule.coe_subtype, lp.evalₗ_apply, coe_normSeminorm, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_natCast]
  by_cases hxn : (x.val : ℕ → ℝ) n = 0
  · simp only [hxn, norm_zero, mul_zero]
    positivity
  · have hnN : n ≤ N := hN hxn
    have hle : ‖(x.val : ℕ → ℝ) n‖ ≤ ‖x.val‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero x.val n
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hnN 1
    exact mul_le_mul hcast hle (norm_nonneg _) (by positivity)

/-- `c₀₀ ⊆ ℓ^∞` (`lp.finiteSupport ℝ ℕ ℝ ⊤`) with the supremum norm is bornological and
quasi-barrelled, yet not barrelled: the pointwise supremum `x ↦ ⨆ n, (n + 1) * |x n|` is a lower
semicontinuous seminorm that is not continuous. -/
example : BornologicalSpace ℝ (lp.finiteSupport ℝ ℕ ℝ ⊤) ∧
    QuasiBarrelledSpace ℝ (lp.finiteSupport ℝ ℕ ℝ ⊤) ∧
    ¬ BarrelledSpace ℝ (lp.finiteSupport ℝ ℕ ℝ ⊤) := by
  refine ⟨inferInstance, inferInstance, fun _ ↦ ?_⟩
  have hq_cont (n : ℕ) : Continuous (c00WeightedSeminorm n) :=
    Continuous.const_smul
      (continuous_norm.comp ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ⊤ n).continuous.comp
        continuous_subtypeVal)) _
  have hp_cont :
      Continuous (⨆ n, c00WeightedSeminorm n : Seminorm ℝ (lp.finiteSupport ℝ ℕ ℝ ⊤)) := by
    rw [Seminorm.coe_iSup_eq c00WeightedSeminorm_bddAbove]
    exact Seminorm.continuous_iSup c00WeightedSeminorm hq_cont c00WeightedSeminorm_bddAbove
  obtain ⟨C, _, hC⟩ :=
    Seminorm.bound_of_continuous_normedSpace (⨆ n, c00WeightedSeminorm n) hp_cont
  obtain ⟨N, hN⟩ := exists_nat_gt (C : ℝ)
  let eN : lp.finiteSupport ℝ ℕ ℝ ⊤ :=
    ⟨lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ N (1 : ℝ), lp.single_mem_finiteSupport N 1⟩
  have hle : (⨆ n, c00WeightedSeminorm n) eN ≤ (C : ℝ) * ‖eN‖ := hC eN
  have hnorm : ‖eN‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ N (1 : ℝ)‖ = 1
    simp [lp.norm_single (show (0 : ENNReal) < ⊤ by simp)]
  have hge : ((N + 1 : ℕ) : ℝ) ≤ (⨆ n, c00WeightedSeminorm n) eN := by
    have hqN : c00WeightedSeminorm N eN = ((N + 1 : ℕ) : ℝ) := by
      simp [c00WeightedSeminorm, eN, NNReal.smul_def]
    rw [← hqN, Seminorm.coe_iSup_eq c00WeightedSeminorm_bddAbove, iSup_apply]
    exact le_ciSup (Seminorm.bddAbove_range_iff.mp c00WeightedSeminorm_bddAbove eN) N
  rw [hnorm, mul_one] at hle
  exact (show (C : ℝ) < ((N + 1 : ℕ) : ℝ) by push_cast; linarith).not_ge (hge.trans hle)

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
  have hnqb := not_quasiBarrelledSpace_weakSpace (lp.not_finite (𝕜 := ℝ) (ι := ℕ) (p := 2))
  have hnb := not_bornologicalSpace_weakSpace (lp.not_finite (𝕜 := ℝ) (ι := ℕ) (p := 2))
  exact ⟨inferInstance, hnqb, hnb, fun hcont ↦
    hnqb (quasiBarrelledSpace_iff_continuous_applyₗ.2 hcont)⟩

end Examples
