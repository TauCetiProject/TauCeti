/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Gauge
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Evaluation

/-!
# The stabilizer of a connection acting on an associated bundle

Let `P` be a principal `G`-bundle over a connected manifold, `Θ` a connection form on `P` and
`P ×_G F` an associated vector bundle. The gauge transformations `u` with `Φ_u^* Θ = Θ` are
parallel, so each is determined by its value `u(x₀)` at one point `x₀` of `P`. On the fibre of
`P ×_G F` over any point, in the frame `p`, such a `u` acts by `v ↦ g⁻¹ u(x₀) g v`, where `g` is
the holonomy of `Θ` from `x₀` to `p` and does not depend on `u`. Hence every linear relation between
the actions of the `u(x₀)` on `F` holds between the actions of the `u` on each fibre.

## Main results

* `TauCeti.AssociatedBundle.exists_forall_gaugeAction_mk_eq`: the stabilizer of `Θ` acts on each
  fibre of an associated bundle through its values at one point of `P`.
* `TauCeti.AssociatedBundle.linearCombination_gaugeAction_eq_zero`: the linear relations between the
  actions of the values at `x₀` hold between the actions on each fibre.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
-/

public section

noncomputable section

open Bundle FiberBundle Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.AssociatedBundle

open PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [PreconnectedSpace B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The stabilizer of a connection acts on the fibres through its values at one point.** Let `x₀`
be a point of the total space of `P`, over a connected base. In the frame `p` the gauge
transformations `u` with `Φ_u^* Θ = Θ` act on the fibre of `P ×_G F` by `v ↦ g⁻¹ u(x₀) g v`, for an
element `g` of `G` which does not depend on `u`: the holonomy of `Θ` from `x₀` to `p`. -/
theorem exists_forall_gaugeAction_mk_eq (hΘ : IsConnectionForm Θ) (x₀ : ManifoldTotalSpace G P)
    {b : B} (p : P b) :
    ∃ g : G, ∀ u ∈ gaugeStabilizer Θ, ∀ v : F, gaugeAction ℝ F b u (mk G p v) =
      mk G p (g⁻¹ • (u : ManifoldTotalSpace G P → G) x₀ • g • v) := by
  obtain ⟨γ, -, -, g, hg⟩ := hΘ.exists_op_smul_horizontalLift_eq x₀
    (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)
    (by simp [PreconnectedSpace.connectedComponent_eq_univ])
  refine ⟨g, fun u hu v ↦ ?_⟩
  rw [gaugeAction_mk, ← hg, apply_op_smul_of_mem_gaugeGroup u.property,
    hΘ.apply_horizontalLift_of_mem_gaugeStabilizer hu, mul_smul, mul_smul]

/-- A linear relation between the actions on `F` of the values at `x₀` of elements of the stabilizer
of `Θ` holds between their actions on each fibre of `P ×_G F`. -/
theorem linearCombination_gaugeAction_eq_zero (hΘ : IsConnectionForm Θ)
    (x₀ : ManifoldTotalSpace G P) {c : gaugeStabilizer Θ →₀ ℝ}
    (hc : ∀ v : F, Finsupp.linearCombination ℝ (fun u : gaugeStabilizer Θ ↦
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀ • v) c = 0)
    {b : B} (w : AssociatedBundle G P F b) :
    Finsupp.linearCombination ℝ (fun u : gaugeStabilizer Θ ↦
      gaugeAction ℝ F b (u : gaugeGroup G P IB IG) w) c = 0 := by
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P b
  obtain ⟨v, rfl⟩ := (mkContinuousLinearEquiv ℝ G (F := F) p).surjective w
  obtain ⟨g, hg⟩ := exists_forall_gaugeAction_mk_eq (F := F) hΘ x₀ p
  have h := Finsupp.apply_linearCombination ℝ
    ((mkContinuousLinearEquiv ℝ G (F := F) p).toLinearMap ∘ₗ DistribSMul.toLinearMap ℝ F g⁻¹)
    (fun u : gaugeStabilizer Θ ↦
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀ • g • v) c
  rw [hc, map_zero] at h
  rw [h]
  congr 2
  ext u
  simp [hg u u.property]


end TauCeti.AssociatedBundle
