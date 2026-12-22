/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Montel
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.LocallyConvex.Bipolar
public import TauCeti.Analysis.LocallyConvex.Bounded
public import TauCeti.Analysis.LocallyConvex.DoubleDual

/-!
# Montel spaces are reflexive

A locally convex space `E` over `ℝ` or `ℂ` is *semi-reflexive* when canonical evaluation
`E → StrongDual 𝕜 (StrongDual 𝕜 E)` is surjective, and *reflexive* when evaluation is moreover a
topological linear isomorphism onto the strong bidual. This file proves that every Montel space
is semi-reflexive, and that a barrelled `T₁` Montel space, such as a Fréchet–Montel space and in
particular a Fréchet–Schwartz space, is reflexive.

The key step is `IsCompact.exists_mem_applyₗ_eq`: a continuous functional `φ` on the strong dual
that is bounded by one on the polar of a nonempty compact absolutely convex set `K ⊆ E` is
evaluation at a point of `K`. Indeed the image of `K` in the strong bidual is compact, hence
closed, for the weak-star topology `σ(E'', E')`, and it is absolutely convex, so by the bipolar
theorem for this pairing
(`LinearMap.IsWeak.flip_polar_polar_eq_closedAbsConvexHull_insert_zero`) it contains `φ`.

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
  -- Work in the strong bidual with the weak-star topology `σ(E'', E')`, with pairing `P`.
  let P := WeakDual.pairing 𝕜 (StrongDual 𝕜 E)
  let ι : E →ₗ[𝕜] WeakDual 𝕜 (StrongDual 𝕜 E) :=
    StrongDual.toWeakDual.toLinearMap ∘ₗ ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)
  have hPι (x : E) (f : StrongDual 𝕜 E) : P (ι x) f = f x := by simp [P, ι]
  have hι : Continuous ι :=
    WeakDual.continuous_of_continuous_eval fun f ↦ by simpa [ι] using f.continuous
  -- The image `ι '' K` is compact, hence weak-star closed, and absolutely convex. The target
  -- space is named explicitly below: inferring it through the `let`-bound `ι` times out.
  have hιKa : AbsConvex 𝕜 (ι '' K) := ⟨Balanced.image (F := WeakDual 𝕜 (StrongDual 𝕜 E)) hKa.1 ι,
    hKa.2.linear_image ι⟩
  have h0 : (0 : WeakDual 𝕜 (StrongDual 𝕜 E)) ∈ ι '' K :=
    Balanced.zero_mem (E := WeakDual 𝕜 (StrongDual 𝕜 E)) hιKa.1 (hKn.image ι)
  have hιK : closedAbsConvexHull 𝕜 (insert 0 (ι '' K)) ⊆ ι '' K :=
    closedAbsConvexHull_min (insert_subset h0 subset_rfl) hιKa (hK.image hι).isClosed
  -- By the bipolar theorem, `φ` lies in the closed absolutely convex hull of `ι '' K`.
  have hmem : StrongDual.toWeakDual φ ∈ P.flip.polar (P.polar (ι '' K)) := by
    intro f hf
    simp only [LinearMap.flip_apply, P, WeakDual.pairing_apply_apply, StrongDual.toWeakDual_apply]
    refine hφ f ((StrongDual.mem_polar_iff _ _).2 fun x hx ↦ ?_)
    simpa only [hPι] using hf (ι x) ⟨x, hx, rfl⟩
  obtain ⟨x, hx, hxφ⟩ := hιK
    ((LinearMap.IsWeak.flip_polar_polar_eq_closedAbsConvexHull_insert_zero P (ι '' K)).subset hmem)
  refine ⟨x, hx, ContinuousLinearMap.ext fun f ↦ ?_⟩
  simpa [ι] using DFunLike.congr_fun hxφ f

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
