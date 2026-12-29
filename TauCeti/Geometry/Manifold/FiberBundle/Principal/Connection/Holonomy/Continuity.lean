/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
import TauCeti.Geometry.Lie.Evolution.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.Velocity

/-!
# Parallel transport depends continuously on the connection

Suppose the structure group `G` is modelled on a complete space.
Let `A x` be a family of connection forms on a smooth principal `G`-bundle `P → B`, indexed by a
topological space `X`, whose values `A x (v)` on tangent vectors `v` of `P` are jointly continuous
in `(x, v)`. For a `C³` path `γ` of the base, this file proves that parallel transport along `γ`,
`x ↦ horizontalLift (A x) γ s p₀ t`, is continuous
(`TauCeti.PrincipalBundle.continuous_horizontalLift_of_continuous_apply`), and that so is the
holonomy of `A x` along `γ`
(`TauCeti.PrincipalBundle.continuous_holonomy_of_continuous_apply`). Only the values of the
connection forms have to vary continuously, not their derivatives, so for finite-dimensional `P` the
results apply to every topology on connections which is at least as fine as uniform convergence on
compact sets.

Both statements are local in the parameter: if `A x (v)` is jointly continuous in `(x, v)` at the
points `(x₀, v)` for one parameter `x₀`, then parallel transport and holonomy are continuous in `x`
at `x₀` (`TauCeti.PrincipalBundle.IsConnectionForm.continuousAt_horizontalLift_of_continuousAt`,
`TauCeti.PrincipalBundle.IsConnectionForm.continuousAt_holonomy_of_continuousAt`).

Outside the initial fibre the lift is constant, and away from loops the holonomy is trivial.
For matching fibres fix a `C²` lift `σ` through `p₀`, say the lift for one of the connections. The
horizontal lift for `A x` is `σ t · E_x t`, where `E_x` is the right evolution of the curve
`t ↦ -A x (σ' t)` in the Lie algebra
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_op_smul_eq_op_rightEvolution_smul`). This
curve depends continuously on `x`, uniformly on compact intervals, and hence so does its right
evolution (`TauCeti.tendsto_rightEvolution`). The path is assumed `C³` so that `σ` can be chosen
`C²`, which makes these curves `C¹`.

## Main results

Fix a `C³` path and assume the group model is complete.

* `TauCeti.PrincipalBundle.IsConnectionForm.continuousAt_horizontalLift_of_continuousAt`: parallel
  transport is continuous at a parameter at which the connection is.
* `TauCeti.PrincipalBundle.IsConnectionForm.continuousAt_holonomy_of_continuousAt`: holonomy is
  continuous at a parameter at which the connection is.
* `TauCeti.PrincipalBundle.continuous_horizontalLift_of_continuous_apply`: parallel transport along
  the path is continuous in the connection.
* `TauCeti.PrincipalBundle.continuous_holonomy_of_continuous_apply`: holonomy along the path is
  continuous in the connection.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §3 (horizontal lifts through the group equation).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (the holonomy of flat connections).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {X : Type*} [TopologicalSpace X]
  {A : X → SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {x₀ : X} {γ : ℝ → B} {s : ℝ}
  {p₀ : ManifoldTotalSpace G P}

/-- For a `C³` path `γ` and `p₀` over `γ s`, express the horizontal lifts through `p₀` for the
family of connections as `t ↦ σ t · E x t`, using one lift `σ` of `γ`. Joint continuity of the
connection values at `x₀` gives continuity of `E x t` in `x` there. -/
private theorem exists_continuousAt_horizontalLift_eq_op_smul (hA : ∀ x, IsConnectionForm (A x))
    (hAc : ∀ v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P), ContinuousAt
      (fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        (A q.1).val q.2.proj ![q.2.snd]) (x₀, v))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) (hp₀ : proj G P p₀ = γ s) :
    ∃ (σ : ℝ → ManifoldTotalSpace G P) (E : X → ℝ → G), (∀ t, proj G P (σ t) = γ t) ∧
      (∀ t, ContinuousAt (fun x ↦ E x t) x₀) ∧
      ∀ x t, horizontalLift (A x) γ s p₀ t = op (E x t) • σ t := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
  have hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ := hγ.of_le (by norm_num)
  set σ := horizontalLift (A x₀) γ s p₀
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) ((1 : ℕ∞) + 1) σ :=
    (hA x₀).contMDiff_horizontalLift (n := 2) (by exact_mod_cast hγ)
  have hσγ : ∀ t, proj G P (σ t) = γ t := (hA x₀).proj_horizontalLift hγ₂ hp₀
  let a : X → ℝ → EG := fun x t ↦ -(A x).val (σ t) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ t 1]
  have ha (x : X) : ContDiff ℝ 1 (a x) := ((A x).contDiff_apply_mfderiv_one hσ).neg
  -- The velocity of `σ` is a continuous curve in the tangent bundle.
  let V : ℝ → TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) :=
    fun t ↦ ⟨σ t, mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ t 1⟩
  have hV : Continuous V := by
    have hone : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 0
        (fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    exact (hσ.contMDiff_tangentMap (m := 0) (by norm_num)).continuous.comp hone.continuous
  have hac (u : ℝ) : ContinuousAt (fun q : X × ℝ ↦ a q.1 q.2) (x₀, u) :=
    ((hAc (V u)).comp_of_eq (f := fun q : X × ℝ ↦ (q.1, V q.2)) (y := (x₀, V u))
      (continuous_fst.prodMk (hV.comp continuous_snd)).continuousAt rfl).neg
  refine ⟨σ, fun x t ↦ rightEvolution IG G (a x) s t, hσγ, fun t ↦
    tendsto_rightEvolution (.of_forall fun x _ _ ↦ (ha x).contDiffAt)
      (fun _ _ ↦ (ha x₀).contDiffAt) (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_),
    fun x t ↦ ?_⟩
  · -- By compactness, the coefficients converge uniformly between the times `s` and `t`.
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun u _ ↦ ?_
    have h₀ : ContinuousAt (fun q : X × ℝ ↦ a x₀ q.2) (x₀, u) :=
      ((ha x₀).continuous.comp continuous_snd).continuousAt
    exact (h₀.dist (hac u)).eventually_lt continuousAt_const (by simpa using hε)
  · have h := (hA x).horizontalLift_op_smul_eq_op_rightEvolution_smul
      (hσ.mdifferentiable (by norm_num)) hσγ (ha x) (fun _ ↦ rfl) s 1
    rw [op_one, one_smul, show σ s = p₀ from horizontalLift_self _ _ _ _] at h
    simpa using congrFun h t

/-- **Continuous dependence of transport.**
Suppose the group model is complete and let `A x` be connection forms
depending on a point `x` of a topological space, such that the value `A x v` on a tangent vector `v`
is jointly continuous in `x` and `v` at `x = x₀`. Then the parallel transport of a point `p₀` along
a `C³` path from time `s` to time `t` for `A x` is continuous in `x` at `x₀`. -/
theorem IsConnectionForm.continuousAt_horizontalLift_of_continuousAt
    (hA : ∀ x, IsConnectionForm (A x))
    (hAc : ∀ v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P), ContinuousAt
      (fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        (A q.1).val q.2.proj ![q.2.snd]) (x₀, v))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) (t : ℝ) :
    ContinuousAt (fun x ↦ horizontalLift (A x) γ s p₀ t) x₀ := by
  by_cases hp₀ : proj G P p₀ = γ s
  case neg =>
    simp only [horizontalLift_of_proj_ne _ γ s p₀ hp₀]
    exact continuousAt_const
  obtain ⟨σ, E, -, hE, h⟩ := exists_continuousAt_horizontalLift_eq_op_smul hA hAc hγ hp₀
  simp only [h]
  exact (contMDiff_op_smul (IB := IB) (IG := IG) (n := ∞)).continuous.continuousAt.comp
    (continuousAt_const.prodMk (hE t))

/-- **Holonomy depends continuously on the connection.**
Suppose the group model is complete and let `A x` be connection forms
depending on a point `x` of a topological space, such that the value `A x v` on a tangent vector `v`
is jointly continuous in `x` and `v` at `x = x₀`. Then the holonomy of `A x` along a `C³` path
based at any point `p₀` is continuous in `x` at `x₀`. -/
theorem IsConnectionForm.continuousAt_holonomy_of_continuousAt (hA : ∀ x, IsConnectionForm (A x))
    (hAc : ∀ v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P), ContinuousAt
      (fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        (A q.1).val q.2.proj ![q.2.snd]) (x₀, v))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) {t : ℝ} :
    ContinuousAt (fun x ↦ holonomy (A x) γ s t p₀) x₀ := by
  by_cases hts : γ t = γ s
  case neg =>
    simp only [holonomy_eq_one_of_ne hts]
    exact continuousAt_const
  by_cases hp₀ : proj G P p₀ = γ s
  case neg =>
    simp only [holonomy_eq_one_of_proj_ne hp₀]
    exact continuousAt_const
  have := topologicalGroup_of_lieGroup IG ∞ (G := G)
  obtain ⟨σ, E, hσ, hE, h⟩ := exists_continuousAt_horizontalLift_eq_op_smul hA hAc hγ hp₀
  -- Writing `σ t = p₀ · k`, the holonomy of `A x` is `k * E x t`.
  obtain ⟨k, hk⟩ :=
    ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G ((hp₀.trans hts.symm).trans (hσ t).symm)
  refine (continuousAt_const.mul (hE t)).congr (f := fun x ↦ k * E x t) (.of_forall fun x ↦ ?_)
  refine (holonomy_eq_of_horizontalLift_eq ?_).symm
  rw [h, ← hk, smul_smul, ← op_mul]

/-- **Continuous dependence of transport.**
Suppose the group model is complete and let `A x` be connection forms
whose values on tangent vectors are jointly continuous in `x` and the vector. Then the parallel
transport of a point along a `C³` path is continuous in `x`. -/
theorem continuous_horizontalLift_of_continuous_apply (hA : ∀ x, IsConnectionForm (A x))
    (hc : Continuous fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
      (A q.1).val q.2.proj ![q.2.snd])
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) (t : ℝ) :
    Continuous fun x ↦ horizontalLift (A x) γ s p₀ t :=
  continuous_iff_continuousAt.2 fun _ ↦
    IsConnectionForm.continuousAt_horizontalLift_of_continuousAt hA (fun _ ↦ hc.continuousAt) hγ t

/-- **Holonomy depends continuously on the connection.**
Suppose the group model is complete and let `A x` be connection forms
whose values on tangent vectors are jointly continuous in `x` and the vector. Then the holonomy
along a `C³` path is continuous in `x`. -/
theorem continuous_holonomy_of_continuous_apply (hA : ∀ x, IsConnectionForm (A x))
    (hc : Continuous fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
      (A q.1).val q.2.proj ![q.2.snd])
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) {t : ℝ} :
    Continuous fun x ↦ holonomy (A x) γ s t p₀ :=
  continuous_iff_continuousAt.2 fun _ ↦
    IsConnectionForm.continuousAt_holonomy_of_continuousAt hA (fun _ ↦ hc.continuousAt) hγ

end TauCeti.PrincipalBundle
