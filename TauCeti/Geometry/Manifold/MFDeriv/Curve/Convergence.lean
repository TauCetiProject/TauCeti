/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.OfCompactT2
import TauCeti.Geometry.Manifold.MFDeriv.Convergence

/-!
# Convergence of the loops of converging cylinders in the tangent bundle

Let maps `u_k` of the plane `ℝ × ℝ` into a manifold `M` converge to a map `g` in `C¹` on compact
sets, in the form in which compactness theorems for Floer cylinders deliver it: locally uniformly
after a map `e : M → F` into a uniform space that induces the topology of `M`, such as a Whitney
embedding, with the derivatives of the coordinate expressions `extChartAt I α ∘ u_k` converging
locally uniformly on the set where `g` takes values in the source of the extended chart. A manifold
carries no uniform structure in which to state uniform convergence of velocities; the manifold form
of uniform `C¹` convergence of curves is joint convergence of the points with the velocities in the
tangent bundle, the form in which line integrals and the actions of loops converge
(`TauCeti.IsSmoothForm.tendsto_pathIntegral`). This file proves that the loops
`τ ↦ u_k(s₀, τ)` converge to `τ ↦ g(s₀, τ)` in that sense
(`TauCeti.tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformlyOn`): the velocity of a loop
is the derivative of the cylinder along `(0, 1)`, and derivatives of converging maps converge in the
tangent bundle (`TauCeti.tendsto_tangentBundle_mfderiv_of_tendstoLocallyUniformlyOn`). The argument
only sees a neighbourhood of the loop, so it is stated for maps that are differentiable, and
converge, only on an open set containing it, such as the ends of punctured Floer domains read in end
coordinates; the whole plane is the case `U = univ`.

For maps that converge in the compact-open topology of `C(ℝ × ℝ, M)` no map `e` is needed
(`TauCeti.tendsto_tangentBundle_curveVelocity_of_tendsto`): the one-point compactification of a
locally compact Hausdorff space `M` has a uniform structure, and the inclusion of `M` serves as `e`.
-/

public section

open Filter Function Set Topology
open scoped Manifold Uniformity

namespace TauCeti

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I 1 M]
  [UniformSpace F] {g : ℝ × ℝ → M}

/-- **Loops of converging cylinders converge in `C¹`, locally.** Let maps `u_k` of the plane
`ℝ × ℝ`, eventually differentiable on an open set `U`, converge on `U` to a map `g` that is `C¹` on
`U`, as `k` tends along a filter `l`, locally uniformly after a map `e` of the manifold `M` into a
uniform space that induces the topology of `M`. Let `(s₀, t₀) ∈ U`, and let the derivatives of the
`u_k` converge locally uniformly in the extended chart at `g(s₀, t₀)`, on the part of `U` where `g`
takes values in its source. Then the points `u_k(s₀, t)` with the velocities of the loops
`τ ↦ u_k(s₀, τ)` converge in the tangent bundle to `g(s₀, t₀)` with the velocity of
`τ ↦ g(s₀, τ)`, jointly as `k` tends along `l` and `t → t₀`. This is the form in which the ends of
punctured Floer domains, smooth only on a half-cylinder, and their limits converge. -/
theorem tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformlyOn {e : M → F}
    (he : IsInducing e) {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ∀ᶠ k in l, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u k) U)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 g U)
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ e ∘ u k) (e ∘ g) l U)
    {s₀ t₀ : ℝ} (hs₀ : (s₀, t₀) ∈ U)
    (hd : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I (g (s₀, t₀)) ∘ u k))
      (fderiv ℝ (extChartAt I (g (s₀, t₀)) ∘ g)) l
      (U ∩ g ⁻¹' (extChartAt I (g (s₀, t₀))).source)) :
    Tendsto (fun p : ι × ℝ ↦ (⟨u p.1 (s₀, p.2),
        Manifold.curveVelocity I (fun τ ↦ u p.1 (s₀, τ)) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 t₀) (𝓝 ⟨g (s₀, t₀), Manifold.curveVelocity I (fun τ ↦ g (s₀, τ)) t₀⟩) := by
  have hw : Tendsto (fun p : ι × ℝ ↦ (p.1, (s₀, p.2))) (l ×ˢ 𝓝 t₀) (l ×ˢ 𝓝 (s₀, t₀)) :=
    tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  -- The velocity of a loop is the derivative of the cylinder along `(0, 1)`.
  have hcv {P : ℝ × ℝ → M} {s t : ℝ} (hP : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I P (s, t)) :
      Manifold.curveVelocity I (fun τ ↦ P (s, τ)) t = mfderiv 𝓘(ℝ, ℝ × ℝ) I P (s, t) (0, 1) :=
    Manifold.curveVelocity_eq_mfderiv_snd (f := fun a b ↦ P (a, b)) hP
  rw [hcv ((hg.contMDiffAt (hU.mem_nhds hs₀)).mdifferentiableAt one_ne_zero)]
  refine ((tendsto_tangentBundle_mfderiv_of_tendstoLocallyUniformlyOn he hU hu hg hconv hs₀
    hd (0, 1)).comp hw).congr' ?_
  filter_upwards [tendsto_fst.eventually hu,
    (tendsto_snd.comp hw).eventually (hU.mem_nhds hs₀)] with p hp hpU
  simp only [comp_apply, hcv ((hp _ hpU).mdifferentiableAt (hU.mem_nhds hpU))]

omit [UniformSpace F] in
/-- **Loops of converging cylinders converge in `C¹`, for the compact-open topology.** Let
maps `u_k` of the plane into a locally compact Hausdorff manifold `M`, eventually differentiable,
converge to a `C¹` map `v` in the compact-open topology as `k` tends along a filter `l`, and let
their derivatives converge locally uniformly in the extended chart at `v(s₀, t₀)`, where `v` takes
values in its source. Then the points `u_k(s₀, t)` with the velocities of the loops
`τ ↦ u_k(s₀, τ)` converge in the tangent bundle to `v(s₀, t₀)` with the velocity of
`τ ↦ v(s₀, τ)`, jointly as `k` tends along `l` and `t → t₀`. -/
theorem tendsto_tangentBundle_curveVelocity_of_tendsto [T2Space M] [LocallyCompactSpace M]
    {ι : Type*} {l : Filter ι} {u : ι → C(ℝ × ℝ, M)} {v : C(ℝ × ℝ, M)}
    (hu : ∀ᶠ k in l, MDifferentiable 𝓘(ℝ, ℝ × ℝ) I (u k))
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (h : Tendsto u l (𝓝 v)) {s₀ t₀ : ℝ}
    (hd : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I (v (s₀, t₀)) ∘ u k))
      (fderiv ℝ (extChartAt I (v (s₀, t₀)) ∘ v)) l
      (v ⁻¹' (extChartAt I (v (s₀, t₀))).source)) :
    Tendsto (fun p : ι × ℝ ↦ (⟨u p.1 (s₀, p.2),
        Manifold.curveVelocity I (fun τ ↦ u p.1 (s₀, τ)) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 t₀) (𝓝 ⟨v (s₀, t₀), Manifold.curveVelocity I (fun τ ↦ v (s₀, τ)) t₀⟩) := by
  let : UniformSpace (OnePoint M) := uniformSpaceOfCompactR1
  let c : C(M, OnePoint M) := ⟨(↑), OnePoint.continuous_coe⟩
  have hconv := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
    (((ContinuousMap.continuous_postcomp c).tendsto v).comp h)
  exact tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformlyOn (e := c)
    OnePoint.isOpenEmbedding_coe.isInducing isOpen_univ
    (hu.mono fun _ hk ↦ hk.mdifferentiableOn) hv.contMDiffOn
    (tendstoLocallyUniformlyOn_univ.2 hconv) (mem_univ _) (by simpa only [univ_inter] using hd)

end TauCeti
