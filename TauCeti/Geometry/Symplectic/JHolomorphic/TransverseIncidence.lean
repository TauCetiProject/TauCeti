/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
import TauCeti.Analysis.Calculus.ImplicitFunction.ContinuousParameter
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

/-- **Transverse conditions of codimension two at an immersed point.** If the derivative at `x` of a
map `u` from a surface is injective, there is a map `ρ` to `ℂ`, smooth near `u x`, for which the
derivative of `ρ ∘ u` at `x` is bijective. -/
theorem exists_contMDiffAt_bijective_mfderiv_comp [IsManifold I ∞ N] {u : S → N} {x : S}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u x) (hx : Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) :
    ∃ ρ : N → ℂ, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ ρ (u x) ∧
      Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ρ ∘ u) x) := by
  -- Compose the chart at `u x`, whose derivative there is the identity, with a left inverse of the
  -- derivative of `u`.
  let D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I u x
  obtain ⟨P, hP⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hx)
  have hψ := contMDiffAt_extChartAt (I := I) (n := ∞) (x := u x)
  refine ⟨P.toContinuousLinearMap ∘ extChartAt I (u x),
    P.toContinuousLinearMap.contMDiff.contMDiffAt.comp (u x) hψ, ?_⟩
  have hid : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((P.toContinuousLinearMap ∘ extChartAt I (u x)) ∘ u) x =
      ContinuousLinearMap.id ℝ ℂ := by
    rw [comp_assoc, mfderiv_comp x P.toContinuousLinearMap.mdifferentiableAt
      ((hψ.mdifferentiableAt (by simp)).comp x hu),
      mfderiv_comp x (hψ.mdifferentiableAt (by simp)) hu, ContinuousLinearMap.mfderiv_eq,
      mfderiv_extChartAt_self]
    exact ContinuousLinearMap.ext fun w ↦ DFunLike.congr_fun hP w
  rw [hid]
  exact bijective_id

variable [I.Boundaryless] [IsManifold I ∞ N] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The chain rule for `ρ ∘ v`, read in a chart of the surface and factored through a chart of the
target. -/
private theorem hasFDerivAt_comp_extChartAt_symm [IsManifold 𝓘(ℝ, ℂ) ∞ S] {v : S → N}
    (hv : ContMDiff 𝓘(ℝ, ℂ) I ∞ v) {x : S} {y : N} {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℝ, ℂ) x).target)
    (hs : v ((extChartAt 𝓘(ℝ, ℂ) x).symm z) ∈ (extChartAt I y).source) {ρ : N → F}
    (hρ : ContDiffAt ℝ 1 (ρ ∘ (extChartAt I y).symm)
      (extChartAt I y (v ((extChartAt 𝓘(ℝ, ℂ) x).symm z)))) :
    HasFDerivAt (ρ ∘ v ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
      (fderiv ℝ (ρ ∘ (extChartAt I y).symm) (extChartAt I y (v ((extChartAt 𝓘(ℝ, ℂ) x).symm z))) ∘L
        fderiv ℝ (extChartAt I y ∘ v ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) z) z := by
  have hφ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (extChartAt 𝓘(ℝ, ℂ) x).symm z :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hz)
  have hvφ : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ (v ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) z := (hv _).comp z hφ
  have hψ : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I y) (v ((extChartAt 𝓘(ℝ, ℂ) x).symm z)) :=
    contMDiffAt_extChartAt' (I := I) (by rwa [← extChartAt_source I])
  refine ((hρ.differentiableAt (by simp)).hasFDerivAt.comp z
    ((hψ.comp z hvφ).contDiffAt.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [hvφ.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := I) y).mem_nhds hs)] with w hw
  exact congrArg ρ ((extChartAt I y).left_inv hw).symm

omit [FiniteDimensional ℝ E] in
/-- A `C¹` function on the target, read in the chart at `y`, is `C¹` at the image of `y`. -/
private theorem contDiffAt_comp_extChartAt_symm {ρ : N → F} {y : N}
    (hρ : ContMDiffAt I 𝓘(ℝ, F) 1 ρ y) :
    ContDiffAt ℝ 1 (ρ ∘ (extChartAt I y).symm) (extChartAt I y y) := by
  have h : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I y).symm (extChartAt I y y) :=
    (contMDiffOn_extChartAt_symm (n := ∞) y).contMDiffAt (extChartAt_target_mem_nhds y)
      |>.of_le (by simp)
  exact (ContMDiffAt.comp (extChartAt I y y) (by rwa [extChartAt_to_inv]) h).contDiffAt

omit [FiniteDimensional ℝ E] in
/-- The derivative of `ρ ∘ u` at `x` as a composite of derivatives of coordinate expressions. -/
private theorem fderiv_comp_fderiv_eq_mfderiv [IsManifold 𝓘(ℝ, ℂ) ∞ S] {u : S → N}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) {x : S} {ρ : N → F} (hρ : ContMDiffAt I 𝓘(ℝ, F) 1 ρ (u x)) :
    fderiv ℝ (ρ ∘ (extChartAt I (u x)).symm) (extChartAt I (u x) (u x)) ∘L
        fderiv ℝ (extChartAt I (u x) ∘ u ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) (extChartAt 𝓘(ℝ, ℂ) x x) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (ρ ∘ u) x := by
  have hφx := extChartAt_to_inv (I := 𝓘(ℝ, ℂ)) x
  have h := hasFDerivAt_comp_extChartAt_symm hu (y := u x) (ρ := ρ) (mem_extChartAt_target x)
    (by rw [hφx]; exact mem_extChartAt_source (u x))
    (by rw [hφx]; exact contDiffAt_comp_extChartAt_symm hρ)
  simp only [hφx] at h
  have heq : ρ ∘ u =ᶠ[𝓝 x] (ρ ∘ u ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) ∘ extChartAt 𝓘(ℝ, ℂ) x := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, ℂ)) x] with w hw
    exact congrArg (ρ ∘ u) ((extChartAt 𝓘(ℝ, ℂ) x).left_inv hw).symm
  rw [heq.mfderiv_eq, mfderiv_comp x h.differentiableAt.mdifferentiableAt
    (mdifferentiableAt_extChartAt (mem_chart_source ℂ x)), mfderiv_extChartAt_self,
    mfderiv_eq_fderiv, h.fderiv]
  exact (ContinuousLinearMap.comp_id _).symm

/-- A continuous family of points of a chart, each the unique solution in a fixed neighbourhood of a
condition depending on a parameter, is one of points of the surface. -/
private theorem exists_continuousOn_of_extChartAt {P : Type*} [TopologicalSpace P] {A : Set P}
    {p₀ : P} (hp₀ : p₀ ∈ A) {x : S} {Q : P → S → Prop} {ζ : P → ℂ} {U : Set P} (hU : U ∈ 𝓝[A] p₀)
    {O : Set ℂ} (hO : O ∈ 𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)) (hζ₀ : ζ p₀ = extChartAt 𝓘(ℝ, ℂ) x x)
    (hζc : ContinuousOn ζ U)
    (hζ : ∀ p ∈ U, ζ p ∈ O ∧ ∀ z ∈ O, Q p ((extChartAt 𝓘(ℝ, ℂ) x).symm z) ↔ z = ζ p) :
    ∃ ζ' : P → S, ∃ U' ∈ 𝓝[A] p₀, ∃ O' ∈ 𝓝 x, ζ' p₀ = x ∧ ContinuousOn ζ' U' ∧
      ∀ p ∈ U', ζ' p ∈ O' ∧ ∀ z ∈ O', Q p z ↔ z = ζ' p := by
  set φ := extChartAt 𝓘(ℝ, ℂ) x
  have hUt : U ∩ ζ ⁻¹' φ.target ∈ 𝓝[A] p₀ :=
    inter_mem hU (((hζc p₀ (mem_of_mem_nhdsWithin hp₀ hU)).mono_of_mem_nhdsWithin
      hU).preimage_mem_nhdsWithin (hζ₀ ▸ extChartAt_target_mem_nhds x))
  refine ⟨φ.symm ∘ ζ, _, hUt, φ.source ∩ φ ⁻¹' O, inter_mem (extChartAt_source_mem_nhds x)
    ((continuousAt_extChartAt x).preimage_mem_nhds hO),
    by rw [comp_apply, hζ₀]; exact extChartAt_to_inv x,
    (continuousOn_extChartAt_symm x).comp (hζc.mono inter_subset_left) fun p hp ↦ hp.2,
    fun p ⟨hpU, hpt⟩ ↦ ⟨⟨φ.map_target hpt, ?_⟩, fun z ⟨hz, hzO⟩ ↦ ?_⟩⟩
  · rw [mem_preimage, comp_apply, φ.right_inv hpt]
    exact (hζ p hpU).1
  · have h := (hζ p hpU).2 (φ z) hzO
    rw [φ.left_inv hz] at h
    rw [h, comp_apply, φ.eq_symm_apply hz hpt]

variable [IsManifold 𝓘(ℂ) ∞ S] [SigmaCompactSpace S] [TopologicalSpace.MetrizableSpace N]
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
  have hρψ : ContDiffAt ℝ 1 (ρ ∘ ψ.symm) (ψ (u x)) := contDiffAt_comp_extChartAt_symm hρ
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
    exact (hasFDerivAt_comp_extChartAt_symm h₁.1 h₂ h₃ h₄).sub_const _
  -- The derivative at `(u, φ x)` is that of `ρ ∘ u` at `x`, a linear equivalence.
  set D := fderiv ℝ (ρ ∘ ψ.symm) (ψ (u x)) ∘L fderiv ℝ (ψ ∘ u ∘ φ.symm) (φ x)
  have hD : D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (ρ ∘ u) x := fderiv_comp_fderiv_eq_mfderiv hu hρ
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
  exact exists_continuousOn_of_extChartAt huA (Q := fun v z ↦ ρ (v z) = ρ (u x)) hU hO hζx hζc
    fun v hv ↦ ⟨(hζ v hv).1, fun z hz ↦ sub_eq_zero.symm.trans ((hζ v hv).2 z hz)⟩

end TauCeti
