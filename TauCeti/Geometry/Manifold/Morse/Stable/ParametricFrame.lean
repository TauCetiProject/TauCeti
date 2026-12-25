/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
public import TauCeti.LinearAlgebra.Orientation.ShortExact
import TauCeti.Analysis.Normed.Module.Orientation.KernelLine
import TauCeti.Geometry.Manifold.IsManifold.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# The unstable frame along families of points

Let `X` be a pseudo-gradient adapted to a Morse function `f` on a compact manifold `M`, linear in a
Morse chart `φ` at a critical point `x`. The unstable frame `F_y` of `W^u(x)`
(`TauCeti.IsAdaptedPseudoGradient.unstableFrame`) maps the fixed space `V` of coordinates of
negative weight of `φ` onto the tangent space of `W^u(x)` at `y`, and the derivative of a `C¹`
function `g` along it, `y ↦ dg_y ∘ F_y`, is continuous along `W^u(x)`
(`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_mvfderiv_comp_unstableFrame`).

This file proves the same for a function `G` on `ℝ × M`, a family of functions of the point
depending on a real parameter, as for the families of maps `(λ, y) ↦ Φ λ y` whose parametrized
intersections are oriented in
`TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.Orientation`. The derivative of `G` at
`z = (λ, y)` on a parameter velocity and a vector of the unstable frame,
`(μ, v) ↦ dG_z (μ, F_y v)`, is a map from the fixed space `ℝ × V`, and

* read in the chart `(λ, y) ↦ (λ, φ (Φ_{-T} y))` of `ℝ × M`, for a time `T` of linear backward
  flow of `y`, it is the derivative of `G` read in that chart applied to `(μ, e^{-T} v)`
  (`TauCeti.IsAdaptedPseudoGradient.mvfderiv_comp_prodMap_unstableFrame_eq`);
* it is continuous in `z` along `ℝ × W^u(x)` where `G` is `C¹`
  (`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_mvfderiv_comp_prodMap_unstableFrame`).

So it reads the orientations of a continuous family of lines of kernels of maps `C z` from `ℝ × V`,
for `z` along a set of points of `ℝ × W^u(x)`, as the parametrized intersections and the tree slices
of Morse theory are oriented: near a point where it is positive on a positive vector of the kernel,
the positive vectors of the kernels are those on which it is positive
(`TauCeti.IsAdaptedPseudoGradient.eventually_basis_orientation_eq_shortExactLeft_iff_mvfderiv_pos`).

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the descending manifolds) and §4.2
  (homotopies of continuations).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {x : M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {φ : MorseChart E f x}
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
include hφ

omit hφ in
/-- For a time `T` of linear backward flow of `y`, the chart `e = φ ∘ Φ_{-T}` is defined at `y` and
belongs to the `C¹` maximal atlas of `M`. -/
private theorem mem_source_and_mem_maximalAtlas {y : M} {T : ℝ}
    (hT : T ∈ hX.linearBackwardTimes φ y) :
    y ∈ ((hX.flowDiffeomorph (-T)).toHomeomorph.transOpenPartialHomeomorph φ.toChart).source ∧
      (hX.flowDiffeomorph (-T)).toHomeomorph.transOpenPartialHomeomorph φ.toChart ∈
        IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
  ⟨by simpa using ((hX.mem_linearBackwardTimes φ).1 hT).1,
    IsManifold.maximalAtlas_subset_of_le (by norm_cast)
      ((hX.flowDiffeomorph (-T)).transOpenPartialHomeomorph_mem_maximalAtlas le_rfl
        φ.mem_maximalAtlas)⟩

omit hφ in
/-- A function `G` on `ℝ × M` which, read in the product chart `(λ, u) ↦ (λ, e u)` with
`e = φ ∘ Φ_{-T}`, is differentiable at `(λ, e y)`, is differentiable at `(λ, y)`. This is
`TauCeti.mdifferentiableAt_of_differentiableAt_comp_symm` for that chart, with `ℝ × M` read as a
manifold modelled on the vector space `ℝ × E`. -/
private theorem mdifferentiableAt_of_differentiableAt_comp_prodMap_symm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × M → F} {l : ℝ} {y : M} {T : ℝ}
    (hT : T ∈ hX.linearBackwardTimes φ y)
    (hG : DifferentiableAt ℝ (fun w : ℝ × E ↦ G (w.1,
      ((hX.flowDiffeomorph (-T)).toHomeomorph.transOpenPartialHomeomorph φ.toChart).symm w.2))
      (l, (hX.flowDiffeomorph (-T)).toHomeomorph.transOpenPartialHomeomorph φ.toChart y)) :
    MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) G (l, y) := by
  set e := (hX.flowDiffeomorph (-T)).toHomeomorph.transOpenPartialHomeomorph φ.toChart
  obtain ⟨hye, he⟩ := mem_source_and_mem_maximalAtlas hT
  let _ := chartedSpaceProd ℝ E ℝ M
  have : IsManifold 𝓘(ℝ, ℝ × E) 1 (ℝ × M) := isManifold_chartedSpaceProd
  have hr := IsManifold.mem_maximalAtlas_prod
    (by simpa using IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ)) (n := 1) (0 : ℝ)) he
  rw [← modelWithCornersSelf_prod] at hr
  have h := mdifferentiableAt_of_differentiableAt_comp_symm hr (w := (l, e y))
    ⟨mem_univ _, e.map_source hye⟩ hG
  rwa [modelWithCornersSelf_prod, show ((OpenPartialHomeomorph.refl ℝ).prod e).symm (l, e y) =
    (l, y) from Prod.ext rfl (e.left_inv hye)] at h

/-- **The unstable frame along a family, read in a chart.** Let `z = (λ, y)` be a point of
`ℝ × M` and `T` a time of linear backward flow of `y`, so that `e = φ ∘ Φ_{-T}` is a chart at `y`,
and let `G` be a function on `ℝ × M` whose reading `G'` in the chart `(λ, u) ↦ (λ, e⁻¹ u)` is
differentiable at `(λ, e y)`. The derivative of `G` at `z` on a parameter velocity `μ` and the
vector `F_y v` of the unstable frame is the derivative of `G'` at `(λ, e y)` applied to
`(μ, e^{-T} v)`, `v` extended by zero in the directions of positive weight. -/
theorem mvfderiv_comp_prodMap_unstableFrame_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : ℝ × M → F} {z : ℝ × M} {T : ℝ}
    (hT : T ∈ hX.linearBackwardTimes φ z.2)
    (hG : DifferentiableAt ℝ (fun w : ℝ × E ↦ G (w.1,
      ((hX.flowDiffeomorph (-T)).toHomeomorph.transOpenPartialHomeomorph φ.toChart).symm w.2))
      (z.1, φ.toChart (hX.flow (-T) z.2))) :
    (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G z).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX.unstableFrame φ z.2)) =
      (fderiv ℝ (fun w : ℝ × E ↦ G (w.1,
        ((hX.flowDiffeomorph (-T)).toHomeomorph.transOpenPartialHomeomorph φ.toChart).symm w.2))
        (z.1, φ.toChart (hX.flow (-T) z.2))).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap
          (Real.exp (-T) • LinearMap.toContinuousLinearMap φ.negativeExtend)) := by
  set e := (hX.flowDiffeomorph (-T)).toHomeomorph.transOpenPartialHomeomorph φ.toChart
  set G' := fun w : ℝ × E ↦ G (w.1, e.symm w.2)
  obtain ⟨l, y⟩ := z
  dsimp only at hT hG ⊢
  have hye := (mem_source_and_mem_maximalAtlas hT).1
  have hey : e y = φ.toChart (hX.flow (-T) y) := by simp [e]
  rw [← hey] at hG ⊢
  have hGz := mdifferentiableAt_of_differentiableAt_comp_prodMap_symm hT hG
  have hd₁ : fderiv ℝ (fun l' : ℝ ↦ G' (l', e y)) l =
      (fderiv ℝ G' (l, e y)).comp (ContinuousLinearMap.inl ℝ ℝ E) := by
    have h := hG.hasFDerivAt.comp l (hasFDerivAt_prodMk_left (𝕜 := ℝ) l (e y))
    exact h.fderiv
  have hd₂ : fderiv ℝ (fun u : E ↦ G' (l, u)) (e y) =
      (fderiv ℝ G' (l, e y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have h := hG.hasFDerivAt.comp (e y) (hasFDerivAt_prodMk_right (𝕜 := ℝ) l (e y))
    exact h.fderiv
  -- The derivative in the parameter direction: `G (·, y) = G' (·, e y)`.
  have h₁ : (fun l' : ℝ ↦ G (l', y)) = fun l' ↦ G' (l', e y) :=
    funext fun l' ↦ by simp [G', e.left_inv hye]
  -- The derivative along the frame, by the unparametrized formula for `G (l, ·)`.
  have h₂ : (fun y' : M ↦ G (l, y')) ∘ e.symm = fun u ↦ G' (l, u) := rfl
  have hfr := mvfderiv_comp_unstableFrame_eq hφ hT (by
    rw [← hey, h₂]
    exact hG.comp _ (hasFDerivAt_prodMk_right (𝕜 := ℝ) l (e y)).differentiableAt)
  rw [← hey, h₂, hd₂] at hfr
  refine ContinuousLinearMap.ext fun w ↦ ?_
  obtain ⟨μ, c⟩ := w
  have hfr' := congrArg (fun L ↦ L c) hfr
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at hfr'
  -- Name the frame vector as a vector of `E`, so that `(μ, v)` is a tangent vector of `ℝ × M`.
  obtain ⟨v, hv⟩ : ∃ v : E, hX.unstableFrame φ y c = v := ⟨_, rfl⟩
  rw [hv] at hfr'
  have key : mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G (l, y)
      ((μ, v) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) (l, y)) =
      fderiv ℝ G' (l, e y) (μ, Real.exp (-T) • φ.negativeExtend c) := by
    have h := mfderiv_prod_eq_add_apply (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, F))
      (v := ((μ, v) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) (l, y))) hGz
    have h₄ : mvfderiv 𝓘(ℝ) (fun z ↦ G (z, y)) l μ = fderiv ℝ G' (l, e y) (μ, 0) := by
      rw [h₁]
      exact (mvfderiv_eq_fderiv_apply _ _ _).trans (by rw [hd₁]; rfl)
    -- The sum of the partial derivatives: `h` states it for `mfderiv`, equal to `mvfderiv` for a
    -- normed-space target up to the identity `NormedSpace.fromTangentSpace`.
    calc mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G (l, y) (μ, v)
        = mvfderiv 𝓘(ℝ) (fun z ↦ G (z, y)) l μ + mvfderiv 𝓘(ℝ, E) (fun z ↦ G (l, z)) y v := h
      _ = fderiv ℝ G' (l, e y) (μ, Real.exp (-T) • φ.negativeExtend c) := by
        rw [h₄, hfr', ← map_smul, ← map_add]
        simp
  subst hv
  exact key

/-- **The unstable frame is continuous along families.** For a function `G` on `ℝ × M` which is
`C¹` at a point `z₀ = (λ₀, y₀)` with `y₀ ∈ W^u(x)`, the derivative of `G` on parameter velocities
and on the unstable frame, `z ↦ dG_z ∘ (id × F_{z.2})`, is continuous at `z₀` within `ℝ × W^u(x)`,
as a function with values in the fixed space of linear maps from `ℝ × V` to the target. This is
the parametrized form of
`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_mvfderiv_comp_unstableFrame`. -/
theorem continuousWithinAt_mvfderiv_comp_prodMap_unstableFrame (hf : IsMorse 𝓘(ℝ, E) f)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × M → F} {z₀ : ℝ × M}
    (hG : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) 1 G z₀)
    (hz₀ : z₀.2 ∈ hX.flow.unstableSet x) :
    ContinuousWithinAt (fun z ↦ (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G z).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX.unstableFrame φ z.2)))
      (Prod.snd ⁻¹' hX.flow.unstableSet x) z₀ := by
  obtain ⟨T, hT⟩ := hX.exists_eventually_mem_linearBackwardTimes hφ hf hz₀
  set e := (hX.flowDiffeomorph (-T)).toHomeomorph.transOpenPartialHomeomorph φ.toChart
  have hecoe (y : M) : e y = φ.toChart (hX.flow (-T) y) := by simp [e]
  have hT₀ := hT.self_of_nhds hz₀
  obtain ⟨hy₀e, he⟩ := mem_source_and_mem_maximalAtlas hT₀
  -- In the chart `(λ, y) ↦ (λ, e y)`, with `e = φ ∘ Φ_{-T}`, the function `G` is `C¹` near
  -- `(λ₀, e y₀)`.
  set G' := fun w : ℝ × E ↦ G (w.1, e.symm w.2)
  have hG' : ContDiffAt ℝ 1 G' (z₀.1, e z₀.2) := by
    have hP : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) 1
        (fun w : ℝ × E ↦ (w.1, e.symm w.2)) (z₀.1, e z₀.2) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        ((contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hy₀e)).comp (z₀.1, e z₀.2)
          contDiff_snd.contMDiff.contMDiffAt)
    exact contMDiffAt_iff_contDiffAt.1 (hG.comp_of_eq hP (by simp [e.left_inv hy₀e]))
  have hcont : ContinuousAt (fun z : ℝ × M ↦ (z.1, e z.2)) z₀ :=
    continuousAt_fst.prodMk ((e.continuousAt hy₀e).comp continuousAt_snd)
  have hK : ContinuousAt (fun z : ℝ × M ↦ (fderiv ℝ G' (z.1, e z.2)).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        (Real.exp (-T) • LinearMap.toContinuousLinearMap φ.negativeExtend))) z₀ :=
    ((hG'.continuousAt_fderiv one_ne_zero).comp (f := fun z : ℝ × M ↦ (z.1, e z.2))
      hcont).clm_comp continuousAt_const
  have hdiff : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ G' (z.1, e z.2) :=
    hcont.eventually ((hG'.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt one_ne_zero)
  refine hK.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hz₀
  filter_upwards [nhdsWithin_le_nhds ((continuousAt_snd.eventually hT).and hdiff),
    self_mem_nhdsWithin] with z ⟨hzT, hzd⟩ hz
  rw [hecoe] at hzd ⊢
  exact mvfderiv_comp_prodMap_unstableFrame_eq hφ (hzT hz) hzd

/-- **The orientations of a family of kernel lines, read by a derivative along the unstable
frame.** Let `S` be a set of points `(λ, y)` of `ℝ × M` with `y ∈ W^u(x)`, and `C z : ℝ × V → W`
continuous linear maps, continuous in `z` at `z₀ ∈ S` within `S`, with `C z₀` onto with a line as
kernel. Orient the kernels of the surjections `C z` with a line as kernel by orientations `oE` of
`ℝ × V` and `oF` of `W`, subspace first (`Orientation.shortExactLeft`). If a function `G` on
`ℝ × M`, `C¹` at `z₀`, has derivative on `(μ, v) ↦ (μ, F_{z₀.2} v)` positive on a positive vector
`b₀ 0` of `ker (C z₀)`, then at the points `z` of `S` near `z₀` a vector `b 0` spanning `ker (C z)`
is positive exactly when the derivative of `G` on `(μ, v) ↦ (μ, F_{z.2} v)` is positive on it. -/
theorem eventually_basis_orientation_eq_shortExactLeft_iff_mvfderiv_pos (hf : IsMorse 𝓘(ℝ, E) f)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {c : ℕ}
    {S : Set (ℝ × M)}
    (hS : S ⊆ Prod.snd ⁻¹' hX.flow.unstableSet x)
    {C : ℝ × M → (ℝ × ({i // φ.weight i < 0} → ℝ)) →L[ℝ] W} {z₀ : ℝ × M} (hz₀ : z₀ ∈ S)
    (hC : ContinuousWithinAt C S z₀) (hC₀ : Surjective (C z₀))
    (hk₀ : Module.finrank ℝ (LinearMap.ker (C z₀).toLinearMap) = 1)
    (hc : Module.finrank ℝ W = c)
    (oE : Orientation ℝ (ℝ × ({i // φ.weight i < 0} → ℝ)) (Fin (1 + c)))
    (oF : Orientation ℝ W (Fin c)) {G : ℝ × M → ℝ}
    (hG : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 1 G z₀)
    (b₀ : Module.Basis (Fin 1) ℝ (LinearMap.ker (C z₀).toLinearMap))
    (hb₀ : b₀.orientation = Orientation.shortExactLeft (LinearMap.ker _).subtype_injective
      (LinearMap.exact_subtype_ker_map _) hC₀ hk₀ hc oE oF)
    (hpos : 0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G z₀).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX.unstableFrame φ z₀.2)) (b₀ 0)) :
    ∀ᶠ z in 𝓝[S] z₀, ∀ (hg : Surjective (C z))
      (hk : Module.finrank ℝ (LinearMap.ker (C z).toLinearMap) = 1)
      (b : Module.Basis (Fin 1) ℝ (LinearMap.ker (C z).toLinearMap)),
      (b.orientation = Orientation.shortExactLeft (LinearMap.ker _).subtype_injective
          (LinearMap.exact_subtype_ker_map _) hg hk hc oE oF ↔
        0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G z).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX.unstableFrame φ z.2)) (b 0)) := by
  -- Read on the subtype `S`, the maps `C z` and the derivatives of `G` along the frame are
  -- continuous at `z₀`.
  have hL := (continuousWithinAt_iff_continuousAt_domRestrict _ hz₀).1 hC
  have hl := (continuousWithinAt_iff_continuousAt_domRestrict _ hz₀).1
    ((continuousWithinAt_mvfderiv_comp_prodMap_unstableFrame hφ hf hG (hS hz₀)).mono hS)
  exact (eventually_nhds_subtype_iff S ⟨z₀, hz₀⟩ _).1
    (Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos hL hl hC₀ hk₀ hc oE oF b₀
      hb₀ hpos)

end IsAdaptedPseudoGradient

end TauCeti
