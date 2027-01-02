/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Polydisc.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Diffeomorph.OpenSubset

/-!
# Coordinate discs and polydiscs

Every neighbourhood of a point of a finite-dimensional complex manifold contains an open
neighbourhood of the point that is biholomorphic to an open polydisc
(`TauCeti.exists_opens_subset_diffeomorph_polydisc`): the inverse image of a small polydisc in a
chart.

On a Riemann surface there are also coordinate discs parametrized by all of `ℂ`.
Around each point `b` of a Riemann surface `S`, and inside any neighbourhood of `b`, there is an
open embedding `φ : ℂ → S` with `φ 0 = b` that is pseudoholomorphic at `0` with injective
derivative there (`TauCeti.exists_isOpenEmbedding_isPseudoholomorphicAt_zero`).

The proof takes for `φ` the coordinate ball of `TauCeti.exists_isOpenEmbedding_isLocalDiffeomorph`,
the inverse of a chart after the radial diffeomorphism `OpenPartialHomeomorph.univBall` of `ℂ` onto
a small ball. The radial map is not holomorphic away from the origin, so this `φ` is complex linear
to first order only at `0`. The statement records neither this construction nor the smoothness of
`φ`; use `TauCeti.exists_isOpenEmbedding_isLocalDiffeomorph` where these are needed.

Such a map lets a statement about the local orientation of `S` at `b` be read on all of `ℂ`, for
instance when a frame of a bundle over `S` is chosen along it.
-/

public section

noncomputable section

open Set Topology
open TopologicalSpace (Opens)
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

/-- **Polydisc neighbourhoods.** Every neighbourhood `s` of a point `x` of a finite-dimensional
complex `C^n` manifold contains an open neighbourhood of `x` which is `C^n`-diffeomorphic, over `ℂ`,
to an open polydisc with equal radii. -/
theorem exists_opens_subset_diffeomorph_polydisc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (n : ℕ∞ω) [IsManifold 𝓘(ℂ, E) n M] {x : M} {s : Set M} (hs : s ∈ 𝓝 x) :
    ∃ U : Opens M, x ∈ U ∧ (U : Set M) ⊆ s ∧
      ∃ (c : Fin (Module.finrank ℂ E) → ℂ) (r : ℝ), 0 < r ∧
        Nonempty (U ≃ₘ^n⟮𝓘(ℂ, E), 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)⟯ polydisc c fun _ ↦ r) := by
  let L := (Module.finBasis ℂ E).equivFunL
  let φ := extChartAt 𝓘(ℂ, E) x
  -- a polydisc in the image of the chart, and its inverse image in `s`
  have hC : φ.target ∩ φ.symm ⁻¹' s ∈ 𝓝 (φ x) :=
    Filter.inter_mem (extChartAt_target_mem_nhds x) <|
      (continuousAt_extChartAt_symm x).preimage_mem_nhds (by rwa [extChartAt_to_inv x])
  obtain ⟨r, hr, hrC⟩ := Metric.mem_nhds_iff.1 (L.symm.continuousAt.preimage_mem_nhds
    (x := L (φ x)) (by rwa [L.symm_apply_apply]))
  have hP : (polydisc (L (φ x)) fun _ ↦ r : Set _) = Metric.ball (L (φ x)) r := by
    rw [coe_polydisc, ball_pi _ hr]
  rw [← hP] at hrC
  let C : Opens E := (polydisc (L (φ x)) fun _ ↦ r).comap ⟨L, L.continuous⟩
  have hCt : (C : Set E) ⊆ φ.target ∩ φ.symm ⁻¹' s := fun z hz ↦ by
    simpa using hrC (Opens.mem_comap.1 hz)
  have hxC : φ x ∈ C := Opens.mem_comap.2 (hP.ge (Metric.mem_ball_self hr))
  let U : Opens M := ⟨(chartAt E x).source ∩ φ ⁻¹' C,
    isOpen_extChartAt_preimage (I := 𝓘(ℂ, E)) x C.isOpen⟩
  let e := extChartAtRestrictDiffeomorph (I := 𝓘(ℂ, E)) n x (C := C) (U := U)
    (fun z hz ↦ (hCt hz).1) rfl
  -- the coordinates `L` identify `C` with the polydisc
  let l := (L.toContDiffDiffeomorph n).subtype (U := C) (V := polydisc (L (φ x)) fun _ ↦ r)
    fun z ↦ by simp only [C, Opens.mem_comap, ContinuousMap.coe_mk,
      ContinuousLinearEquiv.coe_toContDiffDiffeomorph]
  refine ⟨U, ⟨mem_chart_source E x, hxC⟩, fun y hy ↦ ?_, _, r, hr, ⟨e.trans l⟩⟩
  have hy' := (hCt hy.2).2
  rwa [mem_preimage, φ.left_inv (by rw [extChartAt_source]; exact hy.1)] at hy'

/-- **A coordinate disc on a Riemann surface.** Around each point `b`, inside a given
neighbourhood of `b`, there is an open embedding `φ : ℂ → S` with `φ 0 = b`, pseudoholomorphic at
`0` with injective derivative there. Nothing is asserted about complex linearity away from `0`. -/
theorem exists_isOpenEmbedding_isPseudoholomorphicAt_zero {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] (b : S) {U : Set S}
    (hU : U ∈ 𝓝 b) :
    ∃ φ : C(ℂ, S), IsOpenEmbedding φ ∧ φ 0 = b ∧ range φ ⊆ U ∧
      IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ S) φ 0 ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0) := by
  -- A coordinate disc: the inverse chart after a radial map of `ℂ` onto a small ball.
  obtain ⟨φ, hφ0, hφ, hφd, hφU, r, hr, rfl⟩ :=
    exists_isOpenEmbedding_isLocalDiffeomorph (F := ℂ) (n := ⊤) b hU
  set χ := chartAt ℂ b
  set z := OpenPartialHomeomorph.univBall (χ b) r 0
  -- The radial map has derivative `r • id` at `0`, so it is complex linear to first order there.
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OpenPartialHomeomorph.univBall (χ b) r) 0
      (r • ContinuousLinearMap.id ℝ ℂ) := by
    rw [← OpenPartialHomeomorph.fderiv_univBall_zero hr (χ b)]
    exact ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero
      0).hasFDerivAt.hasMFDerivAt
  have hu : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ ℂ)
      (OpenPartialHomeomorph.univBall (χ b) r) 0 :=
    isPseudoholomorphicAt_of_hasMFDerivAt hd fun w ↦
      (congrArg (r • ·) (ofComplexManifold_apply (E := ℂ) (0 : ℂ) w)).trans
        ((smul_comm r Complex.I (show ℂ from w)).trans
          (ofComplexManifold_apply (E := ℂ) z (r • w)).symm)
  have hχ := isPseudoholomorphicAt_chartAt_symm (E := ℂ) (M := S) (x₀ := b) (z := z)
    (by simpa only [z, OpenPartialHomeomorph.univBall_apply_zero] using
      χ.map_source (mem_chart_source ℂ b))
  rw [← ofComplexManifold_self_eq_constSmooth] at hχ
  exact ⟨⟨_, hφ.continuous⟩, hφ, hφ0, hφU, hχ.comp hu,
    ((hφd 0).isInvertible_mfderiv (by simp)).injective⟩

end TauCeti
