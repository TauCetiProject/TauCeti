/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Transversality persists under perturbation

Let `F s : V → M` and `G s : W → M` be two families of maps into a manifold, depending on a
parameter `s` and jointly `C¹` in `s` and the point, the model space `E` of `M` being
finite-dimensional. Suppose that `F s₀ a₀ = G s₀ b₀` and that the ranges of the differentials of
`F s₀` at `a₀` and of `G s₀` at `b₀` span the tangent space of `M`. Then the same holds at every
coincidence `F s a = G s b` with `(s, a, b)` near `(s₀, a₀, b₀)`
(`ContMDiffAt.eventually_range_mfderiv_sup_range_mfderiv_eq_top`).

Read in a fixed chart of `M`, the two differentials form one linear map `V × W → E`, which depends
continuously on `(s, a, b)`, and the surjective linear maps form an open set.

## Main results

* `ContMDiffAt.eventually_range_mfderiv_sup_range_mfderiv_eq_top`: transversality at a coincidence
  of two maps persists for nearby parameters and points.

## References

* M. W. Hirsch, *Differential Topology*, Springer, 1976, Chapter 3, Section 2.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {S V W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : S × V → M} {G : S × W → M} {s₀ : S} {a₀ : V} {b₀ : W}

omit [FiniteDimensional ℝ E] in
/-- After composition with one invertible map, the coproduct of two linear maps is onto exactly when
their ranges span. -/
private theorem surjective_coprod_iff_of_eq_comp {L : E →L[ℝ] E} (hL : L.IsInvertible)
    {A A' : V →L[ℝ] E} {B B' : W →L[ℝ] E} (hA : A' = L.comp A) (hB : B' = L.comp B) :
    Surjective (A'.coprod B') ↔
      LinearMap.range (A : V →ₗ[ℝ] E) ⊔ LinearMap.range (B : W →ₗ[ℝ] E) = ⊤ := by
  rw [hA, hB, ← ContinuousLinearMap.comp_coprod, ← LinearMap.range_coprod, LinearMap.range_eq_top,
    ContinuousLinearMap.coe_comp]
  exact Surjective.of_comp_iff' hL.bijective _

omit [FiniteDimensional ℝ E] in
/-- For a jointly `C¹` family of maps, the derivative of the slice at a nearby parameter, read in
the chart at a point `y`, is the differential of the slice followed by that of the chart. These
derivatives depend continuously on the parameter and the point. -/
private theorem ContMDiffAt.continuousAt_fderiv_extChartAt_comp_slice {y : M}
    (hF : ContMDiffAt 𝓘(ℝ, S × V) I 1 F (s₀, a₀)) (hy : F (s₀, a₀) = y) :
    ContinuousAt (fun z : S × V ↦ fderiv ℝ (fun a ↦ extChartAt I y (F (z.1, a))) z.2) (s₀, a₀) ∧
      ∀ᶠ z in 𝓝 (s₀, a₀), F z ∈ (extChartAt I y).source ∧ ∀ p, p = F z →
        fderiv ℝ (fun a ↦ extChartAt I y (F (z.1, a))) z.2 =
          ContinuousLinearMap.comp (mfderiv I 𝓘(ℝ, E) (extChartAt I y) p : E →L[ℝ] E)
            (mfderiv 𝓘(ℝ, V) I (fun a ↦ F (z.1, a)) z.2 : V →L[ℝ] E) := by
  subst hy
  have hc : ContDiffAt ℝ 1 (fun z ↦ extChartAt I (F (s₀, a₀)) (F z)) (s₀, a₀) := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact contMDiffAt_extChartAt.comp (s₀, a₀) hF
  refine ⟨(ContDiffAt.fderiv (m := 0) (n := 1) (x₀ := (s₀, a₀))
    (f := fun z : S × V ↦ fun a ↦ extChartAt I (F (s₀, a₀)) (F (z.1, a))) (g := Prod.snd)
    (ContDiffAt.comp (g := fun z ↦ extChartAt I (F (s₀, a₀)) (F z)) ((s₀, a₀), a₀) hc
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by simp)).continuousAt, ?_⟩
  filter_upwards [hF.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := I) (F (s₀, a₀))),
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hF] with z hz hFz
  have hinr : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, S × V) (fun a ↦ (z.1, a)) z.2 :=
    (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt.mdifferentiableAt one_ne_zero
  have hslice : MDifferentiableAt 𝓘(ℝ, V) I (fun a ↦ F (z.1, a)) z.2 :=
    (hFz.mdifferentiableAt one_ne_zero).comp z.2 hinr
  refine ⟨hz, fun p hp ↦ ?_⟩
  subst hp
  exact mfderiv_eq_fderiv.symm.trans (mfderiv_comp z.2 (mdifferentiableAt_extChartAt
    (by rwa [← extChartAt_source I])) hslice)

/-- **Transversality at a coincidence persists.** Let `F : S × V → M` and `G : S × W → M` be `C¹` at
`(s₀, a₀)` and `(s₀, b₀)`, with `F (s₀, a₀) = G (s₀, b₀)`. If the ranges of the partial
differentials of `F` at `(s₀, a₀)` along `V` and of `G` at `(s₀, b₀)` along `W` span the tangent
space of `M`, then for all `(s, a, b)` near `(s₀, a₀, b₀)` with `F (s, a) = G (s, b)` the ranges of
the partial differentials at `(s, a)` and `(s, b)` span the tangent space. -/
theorem ContMDiffAt.eventually_range_mfderiv_sup_range_mfderiv_eq_top
    (hF : ContMDiffAt 𝓘(ℝ, S × V) I 1 F (s₀, a₀)) (hG : ContMDiffAt 𝓘(ℝ, S × W) I 1 G (s₀, b₀))
    (hFG : F (s₀, a₀) = G (s₀, b₀))
    (h : LinearMap.range ((mfderiv 𝓘(ℝ, V) I (fun a ↦ F (s₀, a)) a₀).toLinearMap : V →ₗ[ℝ] E) ⊔
      LinearMap.range ((mfderiv 𝓘(ℝ, W) I (fun b ↦ G (s₀, b)) b₀).toLinearMap : W →ₗ[ℝ] E) = ⊤) :
    ∀ᶠ z : S × V × W in 𝓝 (s₀, a₀, b₀), F (z.1, z.2.1) = G (z.1, z.2.2) →
      LinearMap.range
          ((mfderiv 𝓘(ℝ, V) I (fun a ↦ F (z.1, a)) z.2.1).toLinearMap : V →ₗ[ℝ] E) ⊔
        LinearMap.range
          ((mfderiv 𝓘(ℝ, W) I (fun b ↦ G (z.1, b)) z.2.2).toLinearMap : W →ₗ[ℝ] E) = ⊤ := by
  let y := F (s₀, a₀)
  obtain ⟨hFc, hFe⟩ := hF.continuousAt_fderiv_extChartAt_comp_slice (y := y) rfl
  obtain ⟨hGc, hGe⟩ := hG.continuousAt_fderiv_extChartAt_comp_slice (y := y) hFG.symm
  -- The coproduct of the two differentials, read in the chart at `y`.
  let D (z : S × V × W) : V × W →L[ℝ] E :=
    (fderiv ℝ (fun a ↦ extChartAt I y (F (z.1, a))) z.2.1).coprod
      (fderiv ℝ (fun b ↦ extChartAt I y (G (z.1, b))) z.2.2)
  have hpF : Tendsto (fun z : S × V × W ↦ (z.1, z.2.1)) (𝓝 (s₀, a₀, b₀)) (𝓝 (s₀, a₀)) :=
    (continuous_fst.prodMk continuous_snd.fst).tendsto _
  have hpG : Tendsto (fun z : S × V × W ↦ (z.1, z.2.2)) (𝓝 (s₀, a₀, b₀)) (𝓝 (s₀, b₀)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto _
  have hD : ContinuousAt D (s₀, a₀, b₀) :=
    (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (S := ℝ) (E := V) (F := W)
      (G := E)).continuous.continuousAt.comp
        ((hFc.tendsto.comp hpF).prodMk_nhds (hGc.tendsto.comp hpG))
  -- At a coincidence, `D` is onto exactly when the ranges span, as the differential of the chart
  -- is invertible.
  have hL {p : M} (hp : p ∈ (extChartAt I y).source) :
      (mfderiv I 𝓘(ℝ, E) (extChartAt I y) p : E →L[ℝ] E).IsInvertible :=
    isInvertible_mfderiv_extChartAt hp
  have hD₀ : Surjective (D (s₀, a₀, b₀)) := (surjective_coprod_iff_of_eq_comp (E := E)
    (hL hFe.self_of_nhds.1) (hFe.self_of_nhds.2 _ rfl) (hGe.self_of_nhds.2 _ hFG)).2 h
  filter_upwards [hD.eventually_mem (TauCeti.isOpen_setOf_surjective.mem_nhds hD₀),
    hpF.eventually hFe, hpG.eventually hGe] with z hz hzF hzG hFGz
  exact (surjective_coprod_iff_of_eq_comp (E := E) (hL hzF.1) (hzF.2 _ rfl) (hzG.2 _ hFGz)).1 hz
