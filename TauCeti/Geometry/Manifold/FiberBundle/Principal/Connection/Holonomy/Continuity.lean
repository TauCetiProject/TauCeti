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
connection forms have to vary continuously, not their derivatives.

Fix one lift `σ` of `γ` to `P`, for instance the horizontal lift for one of the connections. The
horizontal lift for `A x` is `σ t · E_x t`, where `E_x` is the right evolution of the curve
`t ↦ -A x (σ' t)` in the Lie algebra
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_op_smul_eq_op_rightEvolution_smul`). This
curve depends continuously on `x`, uniformly on compact intervals, and hence so does its right
evolution (`TauCeti.continuous_rightEvolution_param`). The path is assumed `C³` so that `σ` can be
chosen `C²`, which makes these curves `C¹`.

## Main results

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

open Bundle Manifold MulOpposite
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

/-- Parallel transport for a family of connections through one lift `σ` of the path: there is a
family `E x t` in the structure group, continuous in `x`, such that the horizontal lifts of `γ`
through `p₀` are `t ↦ σ t · E x t`. -/
private theorem exists_continuous_horizontalLift_eq_op_smul [Nonempty X]
    (hA : ∀ x, IsConnectionForm (A x))
    (hc : Continuous fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
      (A q.1).val q.2.proj ![q.2.snd])
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) (hp₀ : proj G P p₀ = γ s) :
    ∃ (σ : ℝ → ManifoldTotalSpace G P) (E : X → ℝ → G), (∀ t, proj G P (σ t) = γ t) ∧
      (∀ t, Continuous fun x ↦ E x t) ∧
      ∀ x t, horizontalLift (A x) γ s p₀ t = op (E x t) • σ t := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ := hγ.of_le (by norm_num)
  set σ := horizontalLift (A x₀) γ s p₀
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) ((1 : ℕ∞) + 1) σ :=
    (hA x₀).contMDiff_horizontalLift (n := 2) (by norm_num) (by exact_mod_cast hγ) hp₀
  have hσγ : ∀ t, proj G P (σ t) = γ t := (hA x₀).proj_horizontalLift hγ₂ hp₀
  let a : X → ℝ → EG := fun x t ↦ -(A x).val (σ t) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ t 1]
  have ha (x : X) : ContDiff ℝ 1 (a x) := ((A x).contDiff_apply_mfderiv_one hσ).neg
  -- The velocity of `σ` is a continuous curve in the tangent bundle.
  have hvel : Continuous fun t ↦ (⟨σ t, mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ t 1⟩ :
      TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) := by
    have hone : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 0
        (fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    exact (hσ.contMDiff_tangentMap (m := 0) (by norm_num)).continuous.comp hone.continuous
  have hac : Continuous fun q : X × ℝ ↦ a q.1 q.2 :=
    (hc.comp (continuous_fst.prodMk (hvel.comp continuous_snd))).neg
  refine ⟨σ, fun x t ↦ rightEvolution IG G (a x) s t, hσγ,
    fun t ↦ continuous_rightEvolution_param ha hac s t, fun x t ↦ ?_⟩
  have h := (hA x).horizontalLift_op_smul_eq_op_rightEvolution_smul hγ₂
    (hσ.of_le (by norm_num)) hσγ (ha x) (fun _ ↦ rfl) s 1
  rw [op_one, one_smul, show σ s = p₀ from (hA x₀).horizontalLift_self hγ₂ hp₀] at h
  simpa using congrFun h t

/-- **Parallel transport depends continuously on the connection.** Let `A x` be connection forms
whose values on tangent vectors are jointly continuous in `x` and the vector. Then the parallel
transport of a point along a `C³` path is continuous in `x`. -/
theorem continuous_horizontalLift_of_continuous_apply (hA : ∀ x, IsConnectionForm (A x))
    (hc : Continuous fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
      (A q.1).val q.2.proj ![q.2.snd])
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) (hp₀ : proj G P p₀ = γ s) (t : ℝ) :
    Continuous fun x ↦ horizontalLift (A x) γ s p₀ t := by
  cases isEmpty_or_nonempty X
  · exact continuous_of_const fun x ↦ isEmptyElim x
  obtain ⟨σ, E, -, hE, h⟩ := exists_continuous_horizontalLift_eq_op_smul hA hc hγ hp₀
  simp only [h]
  exact (contMDiff_op_smul (IB := IB) (IG := IG) (n := ∞)).continuous.comp
    (continuous_const.prodMk (hE t))

/-- **Holonomy depends continuously on the connection.** Let `A x` be connection forms whose values
on tangent vectors are jointly continuous in `x` and the vector. Then the holonomy along a `C³` loop
is continuous in `x`. -/
theorem continuous_holonomy_of_continuous_apply (hA : ∀ x, IsConnectionForm (A x))
    (hc : Continuous fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
      (A q.1).val q.2.proj ![q.2.snd])
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) (hp₀ : proj G P p₀ = γ s) {t : ℝ} (hts : γ t = γ s) :
    Continuous fun x ↦ holonomy (A x) γ s t p₀ := by
  cases isEmpty_or_nonempty X
  · exact continuous_of_const fun x ↦ isEmptyElim x
  have := topologicalGroup_of_lieGroup IG ∞ (G := G)
  obtain ⟨σ, E, hσ, hE, h⟩ := exists_continuous_horizontalLift_eq_op_smul hA hc hγ hp₀
  -- Writing `σ t = p₀ · k`, the holonomy of `A x` is `k * E x t`.
  obtain ⟨k, hk⟩ := exists_op_smul_eq_of_proj_eq ((hp₀.trans hts.symm).trans (hσ t).symm)
  refine (continuous_const.mul (hE t)).congr (f := fun x ↦ k * E x t) fun x ↦ ?_
  refine (holonomy_eq_of_horizontalLift_eq ?_).symm
  rw [h, ← hk, smul_smul, ← op_mul]

end TauCeti.PrincipalBundle
