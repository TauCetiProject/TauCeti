/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy

/-!
# Parallel transport and holonomy depend continuously on the connection

Let `P → B` be a smooth principal `G`-bundle, and let `A_x` be connection forms on `P` depending on
a parameter `x` in a topological space. Suppose that the value `A_x(v)` on a tangent vector `v` is
jointly continuous in `x` and `v` at `x = x₀`. This file proves that the parallel transport along a
fixed `C³` path is continuous in `x` at `x₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.continuousAt_horizontalLift_of_continuousAt`), and that
so is the holonomy along a loop
(`TauCeti.PrincipalBundle.IsConnectionForm.continuousAt_holonomy_of_continuousAt`). Only the values
of the connection forms enter, not their derivatives, so for finite-dimensional `P` the results
apply to every topology on connections which is at least as fine as uniform convergence on compact
sets.

**The proof.** Let `σ` be the horizontal lift of the path `γ` for `A_{x₀}` starting at `p`. The
horizontal lift for `A_x` starting at `p` is `t ↦ σ(t) · g_x(t)`, where `g_x` solves the group
equation `g' = a_x g` with `g_x(s) = 1` and coefficient `a_x = -A_x(σ')`
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_op_smul_eq_op_rightEvolution_smul`). Since
`σ` is horizontal for `A_{x₀}`, the coefficient `a_{x₀}` vanishes. By compactness of the interval of
times, `a_x` is uniformly small for `x` near `x₀`, and the solution of the group equation with a
small coefficient stays near `1` (`TauCeti.exists_pos_forall_rightEvolution_mem`).

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.continuousAt_horizontalLift_of_continuousAt`: parallel
  transport is continuous in the connection.
* `TauCeti.PrincipalBundle.IsConnectionForm.continuousAt_holonomy_of_continuousAt`: holonomy is
  continuous in the connection.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §3 (horizontal lifts as solutions of an equation in the structure group).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle.IsConnectionForm

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [T2Space G] [BoundarylessManifold IG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {X : Type*} [TopologicalSpace X]
  {A : X → SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {x₀ : X} {γ : ℝ → B} {s t : ℝ}
  {p : ManifoldTotalSpace G P}

/-- **Parallel transports of nearby connections differ by group elements near `1`.** -/
private theorem exists_tendsto_one_horizontalLift_eq (hA : ∀ x, IsConnectionForm (A x))
    (hAc : ∀ v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P), ContinuousAt
      (fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        (A q.1).val q.2.proj ![q.2.snd]) (x₀, v))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) (hp : proj G P p = γ s) (t : ℝ) :
    ∃ E : X → G, Tendsto E (𝓝 x₀) (𝓝 1) ∧
      ∀ x, horizontalLift (A x) γ s p t = op (E x) • horizontalLift (A x₀) γ s p t := by
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ := hγ.of_le (by norm_num)
  set σ := horizontalLift (A x₀) γ s p
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) 2 σ :=
    (hA x₀).contMDiff_horizontalLift (n := 2) (by norm_num) (hγ.of_le (by norm_num)) hp
  -- The coefficient `a x = -A_x (σ')` of the group equation, which vanishes for `x = x₀`.
  let V : ℝ → TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) :=
    fun u ↦ ⟨σ u, mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ u 1⟩
  have hV : Continuous V :=
    (hσ.of_le (by norm_num)).continuous_curveVelocityLift.congr fun u ↦ by
      rw [Manifold.curveVelocityLift_apply, Manifold.curveVelocity_apply]
      rfl
  let a : X → ℝ → EG := fun x u ↦ -(A x).val (σ u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ u 1]
  have ha (x : X) : ContDiff ℝ 1 (a x) :=
    (((A x).isSmoothForm.of_le (by norm_num)).contDiff_apply_mfderiv (m := 1)
      (hσ.of_le (by norm_num)) 1).neg
  have ha₀ (u : ℝ) : a x₀ u = 0 := by
    have h := isHorizontalMap_iff.1 ((hA x₀).isHorizontalMap_horizontalLift hγ2 hp) u 1
    exact neg_eq_zero.2 (mem_horizontalDistribution.1 h)
  refine ⟨fun x ↦ rightEvolution IG G (a x) s t, tendsto_def.2 fun U hU ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_rightEvolution_mem (I := IG) hU
    -- Near `x₀`, the coefficient is uniformly small between the times `s` and `t`.
    have hε : 0 < δ / (|t - s| + 1) := by positivity
    have hsmall : ∀ᶠ x in 𝓝 x₀, ∀ u ∈ uIcc s t, ‖a x u‖ < δ / (|t - s| + 1) := by
      refine isCompact_uIcc.eventually_forall_of_forall_eventually fun u _ ↦ ?_
      have hc : ContinuousAt (fun q : X × ℝ ↦ ‖a q.1 q.2‖) (x₀, u) :=
        ((hAc (V u)).comp_of_eq (f := fun q : X × ℝ ↦ (q.1, V q.2)) (y := (x₀, V u))
          (continuous_fst.prodMk (hV.comp continuous_snd)).continuousAt rfl).neg.norm
      exact hc.eventually_lt continuousAt_const (by simpa [ha₀] using hε)
    filter_upwards [hsmall] with x hx
    refine hδU (a x) (ha x) s t ?_
    calc |∫ u in s..t, ‖a x u‖| ≤ δ / (|t - s| + 1) * |t - s| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u ↦ ‖a x u‖) fun u hu ↦ by
            simpa using (hx u (uIoc_subset_uIcc hu)).le
      _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          linarith
  · have h := (hA x).horizontalLift_op_smul_eq_op_rightEvolution_smul hγ2
      (hσ.of_le (by norm_num)) ((hA x₀).proj_horizontalLift hγ2 hp) (ha x) (fun _ ↦ rfl) s 1
    have hσs : σ s = p := (hA x₀).horizontalLift_self hγ2 hp
    rw [op_one, one_smul, hσs] at h
    simpa using congrFun h t

/-- **Parallel transport depends continuously on the connection.** Let `A x` be connection forms
depending on a point `x` of a topological space, such that the value `A x v` on a tangent vector `v`
is jointly continuous in `x` and `v` at `x = x₀`. Then the parallel transport of a point `p` along a
`C³` path from time `s` to time `t` for `A x` is continuous in `x` at `x₀`. -/
theorem continuousAt_horizontalLift_of_continuousAt (hA : ∀ x, IsConnectionForm (A x))
    (hAc : ∀ v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P), ContinuousAt
      (fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        (A q.1).val q.2.proj ![q.2.snd]) (x₀, v))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) (hp : proj G P p = γ s) (t : ℝ) :
    ContinuousAt (fun x ↦ horizontalLift (A x) γ s p t) x₀ := by
  obtain ⟨E, hE, hEA⟩ := exists_tendsto_one_horizontalLift_eq hA hAc hγ hp t
  have h : Tendsto (fun x ↦ op (E x) • horizontalLift (A x₀) γ s p t) (𝓝 x₀)
      (𝓝 (op (1 : G) • horizontalLift (A x₀) γ s p t)) :=
    ((contMDiff_op_smul (IB := IB) (IG := IG) (n := ∞)).continuous.tendsto
      (horizontalLift (A x₀) γ s p t, (1 : G))).comp (tendsto_const_nhds.prodMk_nhds hE)
  rw [op_one, one_smul] at h
  exact h.congr fun x ↦ (hEA x).symm

/-- **Holonomy depends continuously on the connection.** Let `A x` be connection forms
depending on a point `x` of a topological space, such that the value `A x v` on a tangent vector `v`
is jointly continuous in `x` and `v` at `x = x₀`. Then the holonomy of `A x` along a `C³` path which
is at the same point at the times `s` and `t`, based at a point `p` over it, is continuous in `x` at
`x₀`. -/
theorem continuousAt_holonomy_of_continuousAt (hA : ∀ x, IsConnectionForm (A x))
    (hAc : ∀ v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P), ContinuousAt
      (fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        (A q.1).val q.2.proj ![q.2.snd]) (x₀, v))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) (hp : proj G P p = γ s) (hts : γ t = γ s) :
    ContinuousAt (fun x ↦ holonomy (A x) γ s t p) x₀ := by
  obtain ⟨E, hE, hEA⟩ := exists_tendsto_one_horizontalLift_eq hA hAc hγ hp t
  have : ContinuousMul G := (topologicalGroup_of_lieGroup IG ∞ (G := G)).toContinuousMul
  have h (x : X) : holonomy (A x) γ s t p = holonomy (A x₀) γ s t p * E x :=
    holonomy_eq_of_horizontalLift_eq <| by
      rw [hEA, (hA x₀).horizontalLift_eq_op_holonomy_smul (hγ.of_le (by norm_num)) hp hts,
        smul_smul, op_mul]
  have h' := hE.const_mul (holonomy (A x₀) γ s t p)
  rw [mul_one] at h'
  exact h'.congr fun x ↦ (h x).symm

end TauCeti.PrincipalBundle.IsConnectionForm
