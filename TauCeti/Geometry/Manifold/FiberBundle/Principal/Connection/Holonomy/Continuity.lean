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

Let `A x` be a family of connection forms on a smooth principal `G`-bundle `P → B`, indexed by a
topological space `X`, whose values `A x (v)` on tangent vectors `v` of `P` are jointly continuous
in `(x, v)`. For a `C³` path `γ` of the base, this file proves that parallel transport along `γ`,
`x ↦ horizontalLift (A x) γ s p₀ t`, is continuous
(`TauCeti.PrincipalBundle.continuous_horizontalLift_of_continuous_apply`), and that so is the
holonomy of `A x` along `γ` when `γ` is a loop
(`TauCeti.PrincipalBundle.continuous_holonomy_of_continuous_apply`). Only the values of the
connection forms have to vary continuously, not their derivatives. Both statements also hold at one
parameter `x₀`: if `A x (v)` is jointly continuous at `(x₀, v)` for every `v`, then parallel
transport and holonomy are continuous at `x₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.continuousAt_horizontalLift_of_continuousAt`,
`TauCeti.PrincipalBundle.IsConnectionForm.continuousAt_holonomy_of_continuousAt`).

Let `σ` be the horizontal lift of `γ` for `A x₀`. The horizontal lift for `A x` is `σ t · E_x t`,
where `E_x` is the right evolution of the curve `t ↦ -A x (σ' t)` in the Lie algebra
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_op_smul_eq_op_rightEvolution_smul`). This
curve depends continuously on `x` at `x₀`, uniformly on compact intervals, and hence so does its
right evolution (`TauCeti.tendsto_rightEvolution`). The path is assumed `C³` so that `σ` is `C²`,
which makes these curves `C¹`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.continuousAt_horizontalLift_of_continuousAt` and
  `TauCeti.PrincipalBundle.IsConnectionForm.continuousAt_holonomy_of_continuousAt`: parallel
  transport and holonomy are continuous at a parameter at which the connection forms are.
* `TauCeti.PrincipalBundle.continuous_horizontalLift_of_continuous_apply`: parallel transport along
  a path is continuous in the connection.
* `TauCeti.PrincipalBundle.continuous_holonomy_of_continuous_apply`: holonomy along a loop is
  continuous in the connection.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §3 (horizontal lifts through the group equation).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (the holonomy of flat connections).
-/

public section

noncomputable section

open Bundle Filter Manifold MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [T2Space G] [BoundarylessManifold IG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {X : Type*} [TopologicalSpace X]
  {A : X → SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {γ : ℝ → B} {s : ℝ}
  {p₀ : ManifoldTotalSpace G P}

/-- Parallel transport for a family of connections, relative to the one for the parameter `x₀`: at
each time `t` the horizontal lifts of `γ` through `p₀` differ from the one for `A x₀` by the action
of a group element which is continuous in the parameter at `x₀`. -/
private theorem exists_continuousAt_horizontalLift_eq_op_smul {x₀ : X}
    (hA : ∀ x, IsConnectionForm (A x))
    (hc : ∀ v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P), ContinuousAt
      (fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        (A q.1).val q.2.proj ![q.2.snd]) (x₀, v))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) (hp₀ : proj G P p₀ = γ s) (t : ℝ) :
    ∃ E : X → G, ContinuousAt E x₀ ∧
      ∀ x, horizontalLift (A x) γ s p₀ t = op (E x) • horizontalLift (A x₀) γ s p₀ t := by
  have hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ := hγ.of_le (by norm_num)
  set σ := horizontalLift (A x₀) γ s p₀
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) ((1 : ℕ∞) + 1) σ :=
    (hA x₀).contMDiff_horizontalLift (n := 2) (by norm_num) (by exact_mod_cast hγ) hp₀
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
    ((hc (V u)).comp_of_eq (f := fun q : X × ℝ ↦ (q.1, V q.2)) (y := (x₀, V u))
      (continuous_fst.prodMk (hV.comp continuous_snd)).continuousAt rfl).neg
  -- By compactness, the coefficients converge uniformly between the times `s` and `t`.
  have hunif : TendstoUniformlyOn a (a x₀) (𝓝 x₀) (uIcc s t) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      isCompact_uIcc.eventually_forall_of_forall_eventually fun u _ ↦ ?_
    exact (((ha x₀).continuous.comp continuous_snd).continuousAt.dist (hac u)).eventually_lt
      continuousAt_const (by simpa using hε)
  refine ⟨fun x ↦ rightEvolution IG G (a x) s t,
    tendsto_rightEvolution (.of_forall ha) (ha x₀) hunif, fun x ↦ ?_⟩
  have h := (hA x).horizontalLift_op_smul_eq_op_rightEvolution_smul hγ₂
    (hσ.of_le (by norm_num)) ((hA x₀).proj_horizontalLift hγ₂ hp₀) (ha x) (fun _ ↦ rfl) s 1
  rw [op_one, one_smul, show σ s = p₀ from (hA x₀).horizontalLift_self hγ₂ hp₀] at h
  simpa using congrFun h t

/-- **Parallel transport depends continuously on the connection, at one parameter.** Let `A x` be
connection forms such that the value `A x v` on a tangent vector `v` is jointly continuous in `x`
and `v` at `x = x₀`. Then the parallel transport of a point along a `C³` path is continuous in `x`
at `x₀`. -/
theorem IsConnectionForm.continuousAt_horizontalLift_of_continuousAt {x₀ : X}
    (hA : ∀ x, IsConnectionForm (A x))
    (hc : ∀ v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P), ContinuousAt
      (fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        (A q.1).val q.2.proj ![q.2.snd]) (x₀, v))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) (hp₀ : proj G P p₀ = γ s) (t : ℝ) :
    ContinuousAt (fun x ↦ horizontalLift (A x) γ s p₀ t) x₀ := by
  obtain ⟨E, hE, h⟩ := exists_continuousAt_horizontalLift_eq_op_smul hA hc hγ hp₀ t
  exact ((contMDiff_op_smul (IB := IB) (IG := IG) (n := ∞)).continuous.continuousAt.comp
    (continuousAt_const.prodMk hE)).congr (.of_forall fun x ↦ (h x).symm)

/-- **Holonomy depends continuously on the connection, at one parameter.** Let `A x` be connection
forms such that the value `A x v` on a tangent vector `v` is jointly continuous in `x` and `v` at
`x = x₀`. Then the holonomy along a `C³` loop is continuous in `x` at `x₀`. -/
theorem IsConnectionForm.continuousAt_holonomy_of_continuousAt {x₀ : X}
    (hA : ∀ x, IsConnectionForm (A x))
    (hc : ∀ v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P), ContinuousAt
      (fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        (A q.1).val q.2.proj ![q.2.snd]) (x₀, v))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) (hp₀ : proj G P p₀ = γ s) {t : ℝ} (hts : γ t = γ s) :
    ContinuousAt (fun x ↦ holonomy (A x) γ s t p₀) x₀ := by
  have := topologicalGroup_of_lieGroup IG ∞ (G := G)
  obtain ⟨E, hE, h⟩ := exists_continuousAt_horizontalLift_eq_op_smul hA hc hγ hp₀ t
  -- The holonomy of `A x` is that of `A x₀` times `E x`.
  refine (hE.const_mul (holonomy (A x₀) γ s t p₀)).congr (.of_forall fun x ↦ ?_)
  refine (holonomy_eq_of_horizontalLift_eq ?_).symm
  rw [h, (hA x₀).horizontalLift_eq_op_holonomy_smul (hγ.of_le (by norm_num)) hp₀ hts, smul_smul,
    ← op_mul]

/-- **Parallel transport depends continuously on the connection.** Let `A x` be connection forms
whose values on tangent vectors are jointly continuous in `x` and the vector. Then the parallel
transport of a point along a `C³` path is continuous in `x`. -/
theorem continuous_horizontalLift_of_continuous_apply (hA : ∀ x, IsConnectionForm (A x))
    (hc : Continuous fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
      (A q.1).val q.2.proj ![q.2.snd])
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) (hp₀ : proj G P p₀ = γ s) (t : ℝ) :
    Continuous fun x ↦ horizontalLift (A x) γ s p₀ t :=
  continuous_iff_continuousAt.2 fun _ ↦
    IsConnectionForm.continuousAt_horizontalLift_of_continuousAt hA (fun _ ↦ hc.continuousAt) hγ hp₀
      t

/-- **Holonomy depends continuously on the connection.** Let `A x` be connection forms whose values
on tangent vectors are jointly continuous in `x` and the vector. Then the holonomy along a `C³` loop
is continuous in `x`. -/
theorem continuous_holonomy_of_continuous_apply (hA : ∀ x, IsConnectionForm (A x))
    (hc : Continuous fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
      (A q.1).val q.2.proj ![q.2.snd])
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) (hp₀ : proj G P p₀ = γ s) {t : ℝ} (hts : γ t = γ s) :
    Continuous fun x ↦ holonomy (A x) γ s t p₀ :=
  continuous_iff_continuousAt.2 fun _ ↦
    IsConnectionForm.continuousAt_holonomy_of_continuousAt hA (fun _ ↦ hc.continuousAt) hγ hp₀ hts

end TauCeti.PrincipalBundle
