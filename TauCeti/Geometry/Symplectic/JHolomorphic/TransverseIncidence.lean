/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
import TauCeti.Analysis.Calculus.ImplicitFunction.ContinuousParameter
import TauCeti.Geometry.Manifold.ExtChartAt.ContinuousFamily
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.Chart.PreferredComp
import TauCeti.Geometry.Symplectic.JHolomorphic.UniformConvergence

/-!
# Transverse incidence conditions on pseudoholomorphic curves

Let `u : S → N` be a pseudoholomorphic curve on a Riemann surface and let `ρ` be a `C¹` map from a
neighbourhood of `u x` to a two-dimensional vector space. If the derivative of `ρ ∘ u` at `x` is
bijective, then near `u x` the level set of `ρ` through `u x` is a submanifold of codimension two,
to which `u` is transverse at `x`. This file shows that the intersection point persists under
uniformly small perturbations of the curve: every smooth pseudoholomorphic curve `v` close enough
to `u` in the compact-open topology meets the level set in exactly one point `ζ v` near `x`, and
`ζ v` depends continuously on `v`
(`TauCeti.exists_continuousOn_apply_eq_iff_of_isPseudoholomorphic`).

Among all smooth maps this is false for the compact-open topology. For pseudoholomorphic curves,
that topology controls first derivatives
(`TauCeti.tendsto_fderiv_extChartAt_comp_of_isPseudoholomorphic`), so the implicit function theorem
over a topological space of parameters applies (`TauCeti.exists_continuousOn_eq_zero_iff`).

At a point where `u` is immersed there is always such a `ρ`: a linear projection, in a chart of
`N`, onto the tangent plane of `u` (`TauCeti.exists_contMDiffAt_bijective_mfderiv_comp`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [I.Boundaryless] [IsManifold I ∞ N] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [IsManifold 𝓘(ℂ) ∞ S] [SigmaCompactSpace S] [TopologicalSpace.MetrizableSpace N]
  {J : SmoothAlmostComplexStructure I N}

/-- **A transverse incidence point of a pseudoholomorphic curve persists and depends continuously on
the curve.** Let `u : S → N` be a smooth pseudoholomorphic curve on a Riemann surface, and let `ρ`
be a map to a normed space, of class `C¹` at `u x`, such that the derivative of `ρ ∘ u` at `x` is
bijective. Then for smooth pseudoholomorphic curves `v` near `u` in the compact-open topology the
equation `ρ (v z) = ρ (u x)` has exactly one solution `z = ζ v` near `x`, and `ζ v` depends
continuously on `v`. -/
theorem exists_continuousOn_apply_eq_iff_of_isPseudoholomorphic {u : C(S, N)}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {x : S}
    {ρ : N → F} (hρ : ContMDiffAt I 𝓘(ℝ, F) 1 ρ (u x))
    (hbij : Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (ρ ∘ u) x)) :
    ∃ ζ : C(S, N) → S,
      ∃ U ∈ 𝓝[{v | ContMDiff 𝓘(ℝ, ℂ) I ∞ v ∧ IsPseudoholomorphic (ofComplexManifold ℂ S) J v}] u,
        ∃ O ∈ 𝓝 x, ζ u = x ∧ ContinuousOn ζ U ∧
          ∀ v ∈ U, ζ v ∈ O ∧ ∀ z ∈ O, ρ (v z) = ρ (u x) ↔ z = ζ v := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  set A : Set C(S, N) :=
    {v | ContMDiff 𝓘(ℝ, ℂ) I ∞ v ∧ IsPseudoholomorphic (ofComplexManifold ℂ S) J v}
  have huA : u ∈ A := ⟨hu, hJu⟩
  set φ := extChartAt 𝓘(ℝ, ℂ) x
  set ψ := extChartAt I (u x)
  have hφx : φ.symm (φ x) = x := extChartAt_to_inv x
  -- `ρ` read in the chart is `C¹` near `ψ (u x)`, and `v (φ⁻¹ z)` is jointly continuous.
  have hρψ : ContDiffAt ℝ 1 (ρ ∘ ψ.symm) (ψ (u x)) := hρ.contDiffAt_comp_extChartAt_symm
  have hev : Tendsto (fun p : C(S, N) × ℂ ↦ p.1 (φ.symm p.2)) (𝓝[A] u ×ˢ 𝓝 (φ x)) (𝓝 (u x)) := by
    have h := (ContinuousEval.continuous_eval.tendsto (u, φ.symm (φ x))).comp
      ((tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds
        ((continuousAt_extChartAt_symm x).tendsto.comp (tendsto_snd (f := 𝓝[A] u))))
    rwa [hφx] at h
  have hψev := (continuousAt_extChartAt (I := I) (u x)).tendsto.comp hev
  -- Near `(u, φ x)` the function `ρ (v (φ⁻¹ z))` is the composite of the coordinate expressions.
  have hfd : ∀ᶠ p : C(S, N) × ℂ in 𝓝[A] u ×ˢ 𝓝 (φ x),
      HasFDerivAt (fun z ↦ ρ (p.1 (φ.symm z)) - ρ (u x))
        (fderiv ℝ (ρ ∘ ψ.symm) (ψ (p.1 (φ.symm p.2))) ∘L fderiv ℝ (ψ ∘ p.1 ∘ φ.symm) p.2) p.2 := by
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
      tendsto_snd.eventually (extChartAt_target_mem_nhds x),
      hev.eventually (extChartAt_source_mem_nhds (I := I) (u x)),
      hψev.eventually (hρψ.eventually (by simp))] with p h₁ h₂ h₃ h₄
    exact ((h₁.1.mdifferentiableAt (by simp)).hasFDerivAt_comp_comp_extChartAt_symm h₂ h₃
      (h₄.differentiableAt (by simp))).sub_const _
  -- The derivative at `(u, φ x)` is that of `ρ ∘ u` at `x`, a linear equivalence.
  set D := fderiv ℝ (ρ ∘ ψ.symm) (ψ (u x)) ∘L fderiv ℝ (ψ ∘ u ∘ φ.symm) (φ x)
  have hD : D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (ρ ∘ u) x :=
    ((hρ.mdifferentiableAt (by simp)).mfderiv_comp_eq_fderiv_comp_fderiv_extChartAt
      (hu.mdifferentiableAt (by simp))).symm
  let L : ℂ ≃L[ℝ] F := (LinearEquiv.ofBijective D.toLinearMap (hD ▸ hbij)).toContinuousLinearEquiv
  have hL : (L : ℂ →L[ℝ] F) = D := ContinuousLinearMap.ext fun _ ↦ rfl
  have hlim : Tendsto (fun p : C(S, N) × ℂ ↦ fderiv ℝ (fun z ↦ ρ (p.1 (φ.symm z)) - ρ (u x)) p.2)
      (𝓝[A] u ×ˢ 𝓝 (φ x)) (𝓝 (L : ℂ →L[ℝ] F)) := by
    have h := ((continuous_fst.clm_comp continuous_snd).tendsto (_, _)).comp <| Tendsto.prodMk_nhds
      ((hρψ.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp hψev)
      (tendsto_fderiv_extChartAt_comp_of_isPseudoholomorphic J u (y := u x)
        (mem_extChartAt_target x) (by rw [extChartAt_to_inv]; exact mem_extChartAt_source (u x)))
    exact hL ▸ h.congr' (hfd.mono fun p hp ↦ hp.fderiv.symm)
  -- So the implicit function theorem gives the solution as a point `ζ v` of the chart.
  obtain ⟨ζ, U, hU, O, hO, -, hζx, hζc, hζ⟩ := exists_continuousOn_eq_zero_iff (𝕜 := ℝ)
    (f := fun (v : C(S, N)) z ↦ ρ (v (φ.symm z)) - ρ (u x)) huA (by simp [hφx])
    (hfd.mono fun p hp ↦ hp.differentiableAt)
    ((hev.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hρ)).mono fun p hp ↦
      ((ContinuousAt.comp (f := fun v : C(S, N) ↦ v (φ.symm p.2)) hp.continuousAt
        (ContinuousEvalConst.continuous_eval_const _).continuousAt).continuousWithinAt.sub_const _))
    hlim
  exact exists_continuousOn_forall_iff_eq_of_extChartAt huA
    (Q := fun v z ↦ ρ (v z) = ρ (u x)) hU hO hζx hζc
    fun v hv ↦ ⟨(hζ v hv).1, fun z hz ↦ sub_eq_zero.symm.trans ((hζ v hv).2 z hz)⟩

end TauCeti
