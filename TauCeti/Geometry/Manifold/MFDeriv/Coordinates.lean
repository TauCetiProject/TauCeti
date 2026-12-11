/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Regularity of the differential in fixed tangent charts

The differential of a `C^n` map `f`, read in the fixed source tangent chart at `x₀`
and target tangent chart at `f x₀`, is `C^m` throughout their overlap when `m + 1 ≤ n`.
The source and target manifolds are `C^(m+1)`; boundary and corners are allowed.
Smooth and analytic orders are included, without shrinking separately for each finite
differentiability order.

These operator families give the ranges whose quotients are the intrinsic normal
fibres of an embedding. Their regularity on one chart overlap permits a single
smooth family of fixed complementary coordinates for that normal bundle.

Pointwise, `MDifferentiableAt.trivializationAt_mfderiv_apply` reads the differential at `x`
in the target tangent trivialization at `f x₀` as the Fréchet derivative of the coordinate
expression `writtenInExtChartAt I I' x₀ f` at the chart image of `x`, and
`MDifferentiableAt.fderiv_writtenInExtChartAt_trivializationAt_snd` says the same with the source
vector also given in the tangent trivialization at `x₀`.

On a boundaryless source this operator family is the derivative of the coordinate expression of
`f` in the charts at `x₀` and `f x₀`, at every point of the chart overlap
(`MDifferentiableAt.fderiv_writtenInExtChartAt_eq_inTangentCoordinates`).

Reuse Mathlib's `ContMDiffAt.mfderiv_const` for regularity in charts centred at
the evaluation point, and its smooth tangent-bundle transitions to change centres.
Reference: J. M. Lee, *Introduction to Smooth Manifolds*, second edition, the
normal-bundle construction preceding Theorem 6.24.
-/

public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {m n : ℕ∞ω} [IsManifold I (m + 1) M] [IsManifold I' (m + 1) M']
  {f : M → M'} {s : Set M} {x₀ x : M}

/-- A `C^n` map `f` at `x` has a `C^m` differential in the fixed source tangent chart
at `x₀` and target tangent chart at `f x₀`, provided they contain `x` and `f x`,
respectively, and `m + 1 ≤ n`. The source chart centre `x₀` need not be `x`. -/
theorem ContMDiffAt.mfderiv_inTangentCoordinates (hf : ContMDiffAt I I' n f x)
    (hmn : m + 1 ≤ n) (hx : x ∈ (chartAt H x₀).source)
    (hy : f x ∈ (chartAt H' (f x₀)).source) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    haveI : IsManifold I' 1 M' := .of_le (n := m + 1) le_add_self
    ContMDiffAt I 𝓘(𝕜, E →L[𝕜] E') m
      (inTangentCoordinates I I' id f (mfderiv I I' f) x₀) x := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  have : IsManifold I' 1 M' := .of_le (n := m + 1) le_add_self
  let := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := m)
  let := TangentBundle.contMDiffVectorBundle (I := I') (M := M') (n := m)
  let e₀ := trivializationAt E (TangentSpace I : M → Type _) x₀
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let e₀' := trivializationAt E' (TangentSpace I' : M' → Type _) (f x₀)
  let e' := trivializationAt E' (TangentSpace I' : M' → Type _) (f x)
  have hx₀ : x ∈ e₀.baseSet := by simpa [e₀] using hx
  have hy₀ : f x ∈ e₀'.baseSet := by simpa [e₀'] using hy
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have he' : f x ∈ e'.baseSet := mem_baseSet_trivializationAt _ _ _
  have hsource := (contMDiffAt_id (I := I) (n := m)).coordChangeL hx₀ he
  have htarget := (hf.of_le (le_self_add.trans hmn)).coordChangeL he' hy₀
  have h := htarget.clm_comp ((hf.mfderiv_const hmn).clm_comp hsource)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [e₀.open_baseSet.mem_nhds hx₀, e.open_baseSet.mem_nhds he,
    hf.continuousAt.preimage_mem_nhds (e₀'.open_baseSet.mem_nhds hy₀),
    hf.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds he')] with y hy₀ hy hy₀' hy'
  simpa only [inTangentCoordinates, Function.id_def] using
    (ContinuousLinearMap.inCoordinates_eq_coordChangeL_comp
    (F := E) (F' := E') (x₀ := x₀) (x₁ := x) (y₀ := f x₀) (y₁ := f x)
    (mfderiv I I' f y) hy₀ hy hy₀' hy')

/-- On an open domain, a `C^n` map `f` has a `C^m` coordinate differential on the
overlap of the fixed source tangent chart at `x₀` and target tangent chart at `f x₀`. -/
theorem ContMDiffOn.mfderiv_inTangentCoordinates (hf : ContMDiffOn I I' n f s)
    (hmn : m + 1 ≤ n) (hs : IsOpen s) (x₀ : M) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    haveI : IsManifold I' 1 M' := .of_le (n := m + 1) le_add_self
    ContMDiffOn I 𝓘(𝕜, E →L[𝕜] E') m
      (inTangentCoordinates I I' id f (mfderiv I I' f) x₀)
      (s ∩ (chartAt H x₀).source ∩ f ⁻¹' (chartAt H' (f x₀)).source) := by
  rintro x ⟨⟨hxs, hx⟩, hy⟩
  exact ((hf.contMDiffAt (hs.mem_nhds hxs)).mfderiv_inTangentCoordinates
    hmn hx hy).contMDiffWithinAt

/-- A globally `C^n` map `f` has a `C^m` differential on the overlap of the fixed source
tangent chart at `x₀` and target tangent chart at `f x₀`, including at smooth and analytic
orders. -/
theorem ContMDiff.mfderiv_inTangentCoordinates (hf : ContMDiff I I' n f)
    (hmn : m + 1 ≤ n) (x₀ : M) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    haveI : IsManifold I' 1 M' := .of_le (n := m + 1) le_add_self
    ContMDiffOn I 𝓘(𝕜, E →L[𝕜] E') m
      (inTangentCoordinates I I' id f (mfderiv I I' f) x₀)
      ((chartAt H x₀).source ∩ f ⁻¹' (chartAt H' (f x₀)).source) := by
  simpa using hf.contMDiffOn.mfderiv_inTangentCoordinates hmn isOpen_univ x₀

/-- Away from the chart centre `x₀`, the tangent trivialization at `f x₀` reads `mfderiv f x w`
as the Fréchet derivative of the coordinate expression `writtenInExtChartAt I I' x₀ f` at the chart
image of `x`, applied to the chart image of `w`. At `x = x₀` on a boundaryless manifold this is
`MDifferentiableAt.fderiv_writtenInExtChartAt`. -/
theorem MDifferentiableAt.trivializationAt_mfderiv_apply [IsManifold I 1 M] [IsManifold I' 1 M']
    (hf : MDifferentiableAt I I' f x) (hx : x ∈ (extChartAt I x₀).source)
    (hfx : f x ∈ (chartAt H' (f x₀)).source)
    (hd : DifferentiableAt 𝕜 (writtenInExtChartAt I I' x₀ f) (extChartAt I x₀ x))
    (w : TangentSpace I x) :
    (trivializationAt E' (TangentSpace I') (f x₀) ⟨f x, mfderiv I I' f x w⟩).2 =
      fderiv 𝕜 (writtenInExtChartAt I I' x₀ f) (extChartAt I x₀ x)
        (mfderiv I 𝓘(𝕜, E) (extChartAt I x₀) x w) := by
  rw [TangentBundle.trivializationAt_apply, ← extChartAt, ← extChartAt, ← tangentCoordChange_def,
    ← mfderiv_chartAt_eq_tangentCoordChange hfx, ← (hasMFDerivAt_extChartAt hfx).mfderiv]
  -- Reduce the projections of the pair `⟨f x, mfderiv f x w⟩`, then apply the chain rule.
  dsimp only
  exact (DFunLike.congr_fun (mfderiv_comp x (mdifferentiableAt_extChartAt hfx) hf) w).symm.trans
    (DFunLike.congr_fun
      (TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (f := extChartAt I' (f x₀) ∘ f) hx hd) w)

/-- The derivative of the coordinate expression `writtenInExtChartAt I I' x₀ f` at the chart image
of `x` sends the coordinates of a tangent vector `w` at `x` in the tangent trivialization at `x₀`
to the coordinates of `mfderiv f x w` in the tangent trivialization at `f x₀`. -/
theorem MDifferentiableAt.fderiv_writtenInExtChartAt_trivializationAt_snd [IsManifold I 1 M]
    [IsManifold I' 1 M'] (hf : MDifferentiableAt I I' f x) (hx : x ∈ (extChartAt I x₀).source)
    (hfx : f x ∈ (chartAt H' (f x₀)).source)
    (hd : DifferentiableAt 𝕜 (writtenInExtChartAt I I' x₀ f) (extChartAt I x₀ x))
    (w : TangentSpace I x) :
    fderiv 𝕜 (writtenInExtChartAt I I' x₀ f) (extChartAt I x₀ x)
        (trivializationAt E (TangentSpace I) x₀ ⟨x, w⟩).2 =
      (trivializationAt E' (TangentSpace I') (f x₀) ⟨f x, mfderiv I I' f x w⟩).2 := by
  have hx' : x ∈ (chartAt H x₀).source := by rwa [← extChartAt_source I]
  -- The tangent trivialization at `x₀` reads `w` as the derivative of the chart at `x₀`.
  have hT : (trivializationAt E (TangentSpace I) x₀ ⟨x, w⟩).2 =
      mfderiv I 𝓘(𝕜, E) (extChartAt I x₀) x w := by
    rw [TangentBundle.trivializationAt_apply, ← extChartAt, ← extChartAt, ← tangentCoordChange_def,
      ← mfderiv_chartAt_eq_tangentCoordChange hx', ← (hasMFDerivAt_extChartAt hx').mfderiv]
    -- Both sides agree once the projections of the pair `⟨x, w⟩` are reduced.
    rfl
  rw [hT, hf.trivializationAt_mfderiv_apply hx hfx hd]

section Chart

variable [IsManifold I 1 M] [IsManifold I' 1 M'] [I.Boundaryless]

/-- On a boundaryless source, the derivative of the coordinate expression of `f` in the extended
charts at `x₀` and `f x₀`, at the chart image of a point `x` of the source chart with `f x` in the
target chart, is the derivative of `f` at `x` in the tangent coordinates at `x₀` and `f x₀`. -/
theorem MDifferentiableAt.fderiv_writtenInExtChartAt_eq_inTangentCoordinates
    (hf : MDifferentiableAt I I' f x) (hx : x ∈ (chartAt H x₀).source)
    (hy : f x ∈ (chartAt H' (f x₀)).source) :
    fderiv 𝕜 (writtenInExtChartAt I I' x₀ f) (extChartAt I x₀ x) =
      inTangentCoordinates I I' id f (mfderiv I I' f) x₀ x := by
  have hx' : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hz : extChartAt I x₀ x ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hx'
  have hsymm : MDifferentiableAt 𝓘(𝕜, E) I (extChartAt I x₀).symm (extChartAt I x₀ x) :=
    (mdifferentiableWithinAt_extChartAt_symm hz).mdifferentiableAt
      (by simp [I.range_eq_univ])
  have hfx : MDifferentiableAt 𝓘(𝕜, E) I' (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x) := by
    refine MDifferentiableAt.comp _ ?_ hsymm
    rwa [(extChartAt I x₀).left_inv hx']
  have hchart : MDifferentiableAt I' 𝓘(𝕜, E') (extChartAt I' (f x₀))
      ((f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)) := by
    rw [Function.comp_apply, (extChartAt I x₀).left_inv hx']
    exact mdifferentiableAt_extChartAt hy
  have key : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') (writtenInExtChartAt I I' x₀ f) (extChartAt I x₀ x) =
      inTangentCoordinates I I' id f (mfderiv I I' f) x₀ x := by
    rw [inTangentCoordinates_eq_mfderiv_comp_abuse (f := id) hx hy, writtenInExtChartAt,
      mfderiv_comp _ hchart hfx, mfderiv_comp _ (by rwa [(extChartAt I x₀).left_inv hx']) hsymm,
      I.range_eq_univ, mfderivWithin_univ]
    -- The point `φ⁻¹ (φ x)` occurs in the types of the tangent spaces, so it is replaced by `x`
    -- through the equation, not by rewriting.
    have e := (extChartAt I x₀).left_inv hx'
    simp only [Function.comp_apply, id]
    generalize (extChartAt I x₀).symm (extChartAt I x₀ x) = y at e ⊢
    subst e
    rfl
  rw [mfderiv_eq_fderiv] at key
  ext v
  exact congr($key v)

end Chart
