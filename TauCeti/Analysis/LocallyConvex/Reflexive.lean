/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Montel
public import TauCeti.Analysis.LocallyConvex.Bipolar
public import TauCeti.Analysis.LocallyConvex.Bounded
public import TauCeti.Analysis.LocallyConvex.DoubleDual
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.StrongTopology
import TauCeti.Analysis.LocallyConvex.Barrel
import TauCeti.Analysis.LocallyConvex.WeakSpace.Bounded

/-!
# Montel spaces are reflexive

A locally convex space `E` over `ℝ` or `ℂ` is *semi-reflexive* when canonical evaluation
`E → StrongDual 𝕜 (StrongDual 𝕜 E)` is surjective, and *reflexive* when evaluation is moreover a
topological linear isomorphism onto the strong bidual. This file proves that every Montel space
is semi-reflexive, and that a barrelled `T₁` Montel space, such as a Fréchet–Montel space and in
particular a Fréchet–Schwartz space, is reflexive.

The key step is `IsCompact.exists_mem_applyₗ_eq`: a continuous functional `φ` on the strong dual
that is bounded by one on the polar of a nonempty compact absolutely convex set `K ⊆ E` is
evaluation at a point of `K`. This is the case of the pairing `topDualPairing 𝕜 E` of
`LinearMap.exists_mem_flip_eq_of_isCompact`, a consequence of the bipolar theorem.

In a Montel space every continuous functional on the strong dual is bounded on the polar of some
von Neumann bounded set `S`, whose closed absolutely convex hull is compact by the Heine–Borel
property; so evaluation is surjective (`MontelSpace.surjective_applyₗ`), with no Hausdorff,
completeness or barrelledness assumption. On a barrelled space evaluation is continuous and
inverse-continuous, so a barrelled `T₁` Montel space is isomorphic to its strong bidual
(`MontelSpace.strongBidualEquiv`). Supplying `MontelSpace.surjective_applyₗ` discharges the
reflexivity hypotheses of the Fréchet closed-range theorem
`ContinuousLinearMap.isClosed_range_iff_isClosed_range_precomp_of_surjective_applyₗ`, of
`Submodule.isClosed_iff_isClosed_map_toWeakDual_of_surjective_applyₗ` and of the strong-dual
open mapping theorem `ContinuousLinearMap.equivOfBijectiveStrongDual` for Fréchet–Montel spaces.

## Main declarations

* `IsCompact.exists_mem_applyₗ_eq`: functionals on the strong dual bounded by one on the polar of
  a nonempty compact absolutely convex set are evaluations at its points.
* `MontelSpace.surjective_applyₗ`: canonical evaluation of a locally convex Montel space into its
  strong bidual is surjective.
* `MontelSpace.strongBidualEquiv`: a barrelled `T₁` locally convex Montel space is isomorphic to
  its strong bidual through canonical evaluation.
* `TauCeti.barrelledSpace_strongDual_of_surjective_applyₗ`: the strong dual of a semi-reflexive
  space is barrelled; in particular (`MontelSpace.barrelledSpace_strongDual`,
  `MontelSpace.barrelledSpace_compactConvergenceCLM`) the dual of a Montel space is barrelled for
  the strong topology and, when the space is `T₁`, for compact convergence.

## References

* H. H. Schaefer, *Topological Vector Spaces*, Chapter IV, §5.5 (semi-reflexivity) and §5.8
  (Montel spaces are reflexive).
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Chapter 36.
-/

public section

noncomputable section

open Bornology Filter Set Topology
open scoped ComplexOrder

namespace IsCompact

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousSMul 𝕜 E]

/-- A continuous functional on the strong dual that is bounded by one on the polar of a nonempty
compact absolutely convex set `K` is canonical evaluation at a point of `K`. -/
theorem exists_mem_applyₗ_eq {K : Set E} (hK : IsCompact K) (hKa : AbsConvex 𝕜 K)
    (hKn : K.Nonempty) {φ : StrongDual 𝕜 (StrongDual 𝕜 E)}
    (hφ : ∀ f ∈ StrongDual.polar 𝕜 K, ‖φ f‖ ≤ 1) :
    ∃ x ∈ K, ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) x = φ := by
  obtain ⟨x, hx, hxφ⟩ := (topDualPairing 𝕜 E).exists_mem_flip_eq_of_isCompact
    (fun f ↦ f.continuous) hK hKa hKn (f := φ.toLinearMap)
    fun f hf ↦ hφ f ((StrongDual.mem_polar_iff _ _).2 hf)
  exact ⟨x, hx, ContinuousLinearMap.ext fun f ↦ by simpa using DFunLike.congr_fun hxφ f⟩

end IsCompact

namespace MontelSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [MontelSpace 𝕜 E]

/-- **Montel spaces are semi-reflexive.** Canonical evaluation of a locally convex Montel space
over `ℝ` or `ℂ` into its strong bidual is surjective. -/
theorem surjective_applyₗ :
    Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E → StrongDual 𝕜 (StrongDual 𝕜 E)) := by
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.2 inferInstance
  intro φ
  -- `φ` is small on the functionals that are uniformly small on some bounded set `S`.
  have hφ : φ ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : StrongDual 𝕜 E) :=
    φ.continuous.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨⟨S, V⟩, ⟨hS, hV⟩, hSV⟩ := ContinuousLinearMap.hasBasis_nhds_zero.mem_iff.1 hφ
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  have hδ : 0 < ε / 2 := half_pos hε
  -- So `(ε / 2) • φ` is bounded by one on the polar of the compact set `K = Γ(S ∪ {0})`.
  have hK : IsCompact (closedAbsConvexHull 𝕜 (insert 0 S)) :=
    isCompact_of_isClosed_of_isVonNBounded 𝕜 isClosed_closedAbsConvexHull
      (hS.insert 0).closedAbsConvexHull
  have hbound (f : StrongDual 𝕜 E)
      (hf : f ∈ StrongDual.polar 𝕜 (closedAbsConvexHull 𝕜 (insert 0 S))) :
      ‖((ε / 2 : ℝ) : 𝕜) • φ f‖ ≤ 1 := by
    have hfS : ((ε / 2 : ℝ) : 𝕜) • f ∈ {g : StrongDual 𝕜 E | ∀ x ∈ S, g x ∈ V} := fun x hx ↦ by
      have := (StrongDual.mem_polar_iff _ _).1 hf x
        (subset_closedAbsConvexHull (mem_insert_of_mem 0 hx))
      refine hεV (mem_ball_zero_iff.2 ?_)
      rw [smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hδ]
      nlinarith [norm_nonneg (f x)]
    have h := mem_ball_zero_iff.1 (hSV hfS)
    rw [map_smul] at h
    exact h.le
  obtain ⟨x, -, hx⟩ := hK.exists_mem_applyₗ_eq absConvex_convexClosedHull
    ⟨0, subset_closedAbsConvexHull (mem_insert 0 S)⟩ (φ := ((ε / 2 : ℝ) : 𝕜) • φ)
    fun f hf ↦ by simpa using hbound f hf
  have hδ' : ((ε / 2 : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hδ.ne'
  refine ⟨((ε / 2 : ℝ) : 𝕜)⁻¹ • x, ?_⟩
  rw [map_smul, hx, smul_smul, inv_mul_cancel₀ hδ', one_smul]

variable [BarrelledSpace 𝕜 E] [T1Space E]

variable (𝕜 E) in
/-- **Barrelled Montel spaces are reflexive.** A barrelled `T₁` locally convex Montel space over
`ℝ` or `ℂ`, for instance a Fréchet–Montel space, is isomorphic to its strong bidual through
canonical evaluation. -/
def strongBidualEquiv : E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
  TauCeti.strongBidualEquivOfSurjective surjective_applyₗ

@[simp]
theorem strongBidualEquiv_apply_apply (x : E) (f : StrongDual 𝕜 E) :
    strongBidualEquiv 𝕜 E x f = f x :=
  TauCeti.strongBidualEquivOfSurjective_apply_apply surjective_applyₗ x f

@[simp]
theorem toContinuousLinearMap_strongBidualEquiv :
    (strongBidualEquiv 𝕜 E).toContinuousLinearMap = TauCeti.strongEval 𝕜 E :=
  TauCeti.toContinuousLinearMap_strongBidualEquivOfSurjective surjective_applyₗ

@[simp]
theorem toLinearMap_strongBidualEquiv :
    (strongBidualEquiv 𝕜 E).toLinearMap = ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :=
  TauCeti.toLinearMap_strongBidualEquivOfSurjective surjective_applyₗ

end MontelSpace

/-! ### Barrelledness of the dual -/

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

/-- **The strong dual of a semi-reflexive space is barrelled.** If canonical evaluation of a locally
convex space `E` over `ℝ` or `ℂ` into its strong bidual is surjective, then the strong dual of `E`
is a barrelled space. -/
theorem barrelledSpace_strongDual_of_surjective_applyₗ
    (h : Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E → StrongDual 𝕜 (StrongDual 𝕜 E))) : BarrelledSpace 𝕜 (StrongDual 𝕜 E) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := locallyConvexSpace_RCLike_iff.2 inferInstance
  have : PolynormableSpace 𝕜 E := LocallyConvexSpace.toPolynormableSpace
  refine barrelledSpace_iff_isBarrel.2 fun T hT ↦ ?_
  -- The polar `S` in `E` of the barrel `T` is bounded, since `T` is absorbent.
  let S : Set E := {x | ∀ f ∈ T, ‖f x‖ ≤ 1}
  have hS : IsVonNBounded 𝕜 S := by
    refine isVonNBounded_iff_forall_strongDual.2 fun f ↦ ?_
    obtain ⟨c, hc⟩ := (hT.absorbent f).eventually.exists
    obtain ⟨t, ht, rfl⟩ := hc (mem_singleton f)
    refine ⟨‖c‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa using mul_le_of_le_one_right (norm_nonneg c) (hx t ht)
  -- So the functionals which are at most `1` on `S` form a neighbourhood of zero, and they lie in
  -- `T` by the bipolar theorem, since the functionals on the dual are evaluations.
  have hU : {f : StrongDual 𝕜 E | ∀ x ∈ S, f x ∈ Metric.closedBall (0 : 𝕜) 1} ∈
      𝓝 (0 : StrongDual 𝕜 E) :=
    ContinuousLinearMap.hasBasis_nhds_zero.mem_of_mem
      (i := (S, Metric.closedBall (0 : 𝕜) 1)) ⟨hS, Metric.closedBall_mem_nhds 0 one_pos⟩
  refine mem_of_superset hU fun f hf ↦ ?_
  by_contra hfT
  rw [← hT.isClosed.closure_eq] at hfT
  obtain ⟨φ, hφ, hφf⟩ := hT.absConvex.exists_mem_polar_norm_apply_gt_one hT.nonempty hfT
  obtain ⟨x, rfl⟩ := h φ
  refine hφf.not_ge ?_
  simpa using hf x fun g hg ↦ (StrongDual.mem_polar_iff _ _).1 hφ g hg

end TauCeti

namespace MontelSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [MontelSpace 𝕜 E]

/-- **The strong dual of a Montel space is barrelled.** -/
theorem barrelledSpace_strongDual : BarrelledSpace 𝕜 (StrongDual 𝕜 E) :=
  TauCeti.barrelledSpace_strongDual_of_surjective_applyₗ surjective_applyₗ

open scoped CompactConvergenceCLM in
/-- **The dual of a `T₁` Montel space is barrelled for compact convergence**, because this topology
is the strong one (`ContinuousLinearEquiv.toCompactConvergenceCLM`). -/
theorem barrelledSpace_compactConvergenceCLM [T1Space E] : BarrelledSpace 𝕜 (E →L_c[𝕜] 𝕜) := by
  have := barrelledSpace_strongDual (𝕜 := 𝕜) (E := E)
  let e := ContinuousLinearEquiv.toCompactConvergenceCLM (RingHom.id 𝕜) E 𝕜
  refine ⟨fun p hp ↦ ?_⟩
  have h : Continuous (p.comp e.toLinearMap) :=
    Seminorm.continuous_of_lowerSemicontinuous _ (hp.comp e.continuous)
  exact (h.comp e.symm.continuous).congr fun f ↦ congrArg p (e.apply_symm_apply f)

end MontelSpace
