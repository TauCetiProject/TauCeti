/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.Submersion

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

At order zero, the differential of a map that is `C¹` at `x₀` is continuous at `x₀` in the
coordinates of the two tangent bundles (`ContMDiffAt.continuousAt_inCoordinates_mfderiv`).

Pointwise, `MDifferentiableAt.trivializationAt_mfderiv_apply` reads the differential at `x`
in the target tangent trivialization at `f x₀` as the Fréchet derivative of the coordinate
expression `writtenInExtChartAt I I' x₀ f` at the chart image of `x`, and
`MDifferentiableAt.fderiv_writtenInExtChartAt_trivializationAt_snd` says the same with the source
vector also given in the tangent trivialization at `x₀`.

This operator family is the derivative within the model range of the coordinate expression of `f`
in the charts at `x₀` and `f x₀`, at every point of the chart overlap where `f` is differentiable
(`MDifferentiableAt.hasFDerivWithinAt_writtenInExtChartAt_inTangentCoordinates`,
`MDifferentiableAt.fderivWithin_writtenInExtChartAt_eq_inTangentCoordinates`); on a boundaryless
source it is the derivative
(`MDifferentiableAt.fderiv_writtenInExtChartAt_eq_inTangentCoordinates`).
Read in the tangent-bundle charts at `p` and at its image, the tangent map of `f` sends `(z, v)` to
the coordinate expression of `f` at `z` and this operator, at the point with coordinate `z`, applied
to `v` (`TauCeti.writtenInExtChartAt_tangentMap`). Over a set `S` of chart coordinates where `f` is
differentiable and maps into the target chart, the products `S ×ˢ univ` lie in the domain of this
representative (`TauCeti.prod_univ_subset_extChartAt_tangent_target_inter_preimage`), and there it
is `(z, v) ↦ (f̂ z, Df̂(z) v)` with `Df̂` the derivative within the model range
(`TauCeti.eqOn_writtenInExtChartAt_tangentMap`).

For a diffeomorphism `h`, conjugating an endomorphism of `T_(h y) M'` by the differential of `h` at
`y` reads, in the tangent charts at `x₀` and `h x₀`, as composition with the differentials of `h`
and of `h⁻¹` in these charts (`Diffeomorph.inCoordinates_inverse_mfderiv_comp`). When `h` is
`C^(m+1)` this composition is a `C^m` family of linear maps on the chart overlap
(`Diffeomorph.contMDiffOn_compL_inTangentCoordinates`).

A field of linear maps between tangent spaces which is an equivalence at a point is there, in
tangent coordinates, that equivalence read in the two tangent trivializations
(`TauCeti.Manifold.inTangentCoordinates_eq_continuousLinearEquivAt_trans`).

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

/-- The differential of a map that is `C¹` at `x₀` is continuous at `x₀` when read in the tangent
trivializations at `x₀` and `f x₀`. This is `ContMDiffAt.mfderiv_const` at order `0`, stated with
`ContinuousLinearMap.inCoordinates`, the form taken by lemmas on maps of vector bundles. -/
theorem ContMDiffAt.continuousAt_inCoordinates_mfderiv [IsManifold I 1 M] [IsManifold I' 1 M']
    (hf : ContMDiffAt I I' 1 f x₀) :
    ContinuousAt (fun x ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace I')
      x₀ x (f x₀) (f x) (mfderiv I I' f x)) x₀ :=
  (hf.mfderiv_const (m := 0) (by simp)).continuousAt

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
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ (by simpa using hx') w]
    exact congrArg (· w) (TangentBundle.continuousLinearMapAt_trivializationAt hx')
  rw [hT, hf.trivializationAt_mfderiv_apply hx hfx hd]

section Chart

variable [IsManifold I 1 M] [IsManifold I' 1 M']

/-- The coordinate expression of `f` in the extended charts at `x₀` and `f x₀` has, within
`range I` at the chart image of a point `x` of the source chart with `f x` in the target chart, the
derivative of `f` at `x` in the tangent coordinates at `x₀` and `f x₀`. Boundary and corners are
allowed. -/
theorem MDifferentiableAt.hasFDerivWithinAt_writtenInExtChartAt_inTangentCoordinates
    (hf : MDifferentiableAt I I' f x) (hx : x ∈ (chartAt H x₀).source)
    (hy : f x ∈ (chartAt H' (f x₀)).source) :
    HasFDerivWithinAt (writtenInExtChartAt I I' x₀ f)
      (inTangentCoordinates I I' id f (mfderiv I I' f) x₀ x) (range I) (extChartAt I x₀ x) := by
  rw [inTangentCoordinates_eq_mfderiv_comp_abuse (f := id) hx hy]
  exact hf.hasMFDerivAt.hasFDerivWithinAt_of_mem_source hx hy

namespace TauCeti.Manifold

/-- A field of linear maps between tangent spaces which is the equivalence `A` at `x`, read in the
tangent coordinates of `x₀`, is at `x` the equivalence `A` read in the canonical trivializations at
the base points of `x₀`. -/
theorem inTangentCoordinates_eq_continuousLinearEquivAt_trans {N : Type*} {f : N → M}
    {g : N → M'} {ϕ : Π x : N, TangentSpace I (f x) →L[𝕜] TangentSpace I' (g x)} {x₀ x : N}
    (hx : f x ∈ (trivializationAt E (TangentSpace I) (f x₀)).baseSet)
    (hy : g x ∈ (trivializationAt E' (TangentSpace I') (g x₀)).baseSet)
    (A : TangentSpace I (f x) ≃L[𝕜] TangentSpace I' (g x))
    (hA : (A : TangentSpace I (f x) →L[𝕜] TangentSpace I' (g x)) = ϕ x) :
    inTangentCoordinates I I' f g ϕ x₀ x =
      ((((trivializationAt E (TangentSpace I) (f x₀)).continuousLinearEquivAt 𝕜 (f x) hx).symm.trans
        A).trans
          ((trivializationAt E' (TangentSpace I') (g x₀)).continuousLinearEquivAt 𝕜 (g x) hy) :
            E →L[𝕜] E') := by
  rw [inTangentCoordinates, ContinuousLinearMap.inCoordinates_eq hx hy, ← hA]
  -- Both sides are the same composite of three maps, associated differently.
  rfl

/-- A field `ϕ` of linear maps between tangent spaces, read in the tangent coordinates of `x₀`,
sends the coordinates of a tangent vector `v` at `f x` to the coordinates of `ϕ x v`. -/
theorem inTangentCoordinates_apply_trivializationAt {N : Type*} {f : N → M} {g : N → M'}
    {ϕ : Π x : N, TangentSpace I (f x) →L[𝕜] TangentSpace I' (g x)} {x₀ x : N}
    (hx : f x ∈ (trivializationAt E (TangentSpace I) (f x₀)).baseSet)
    (hy : g x ∈ (trivializationAt E' (TangentSpace I') (g x₀)).baseSet)
    (v : TangentSpace I (f x)) :
    inTangentCoordinates I I' f g ϕ x₀ x
        (trivializationAt E (TangentSpace I) (f x₀) ⟨f x, v⟩).2 =
      (trivializationAt E' (TangentSpace I') (g x₀) ⟨g x, ϕ x v⟩).2 := by
  rw [inTangentCoordinates, ContinuousLinearMap.inCoordinates_eq hx hy,
    ← Trivialization.continuousLinearEquivAt_apply' (R := 𝕜) _ ⟨f x, v⟩
      ((Trivialization.mem_source _).2 hx),
    ← Trivialization.continuousLinearEquivAt_apply' (R := 𝕜) _ ⟨g x, ϕ x v⟩
      ((Trivialization.mem_source _).2 hy)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

end TauCeti.Manifold

/-- The derivative within `range I` of the coordinate expression of `f` in the extended charts at
`x₀` and `f x₀`, at the chart image of a point `x` of the source chart with `f x` in the target
chart, is the derivative of `f` at `x` in the tangent coordinates at `x₀` and `f x₀`. Boundary and
corners are allowed. -/
theorem MDifferentiableAt.fderivWithin_writtenInExtChartAt_eq_inTangentCoordinates
    (hf : MDifferentiableAt I I' f x) (hx : x ∈ (chartAt H x₀).source)
    (hy : f x ∈ (chartAt H' (f x₀)).source) :
    fderivWithin 𝕜 (writtenInExtChartAt I I' x₀ f) (range I) (extChartAt I x₀ x) =
      inTangentCoordinates I I' id f (mfderiv I I' f) x₀ x := by
  have hz : extChartAt I x₀ x ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by rwa [extChartAt_source])
  exact (hf.hasFDerivWithinAt_writtenInExtChartAt_inTangentCoordinates hx hy).fderivWithin
    (I.uniqueDiffOn _ (extChartAt_target_subset_range x₀ hz))

/-- On a boundaryless source, the derivative of the coordinate expression of `f` in the extended
charts at `x₀` and `f x₀`, at the chart image of a point `x` of the source chart with `f x` in the
target chart, is the derivative of `f` at `x` in the tangent coordinates at `x₀` and `f x₀`. -/
theorem MDifferentiableAt.fderiv_writtenInExtChartAt_eq_inTangentCoordinates [I.Boundaryless]
    (hf : MDifferentiableAt I I' f x) (hx : x ∈ (chartAt H x₀).source)
    (hy : f x ∈ (chartAt H' (f x₀)).source) :
    fderiv 𝕜 (writtenInExtChartAt I I' x₀ f) (extChartAt I x₀ x) =
      inTangentCoordinates I I' id f (mfderiv I I' f) x₀ x := by
  rw [← fderivWithin_univ, ← I.range_eq_univ]
  exact hf.fderivWithin_writtenInExtChartAt_eq_inTangentCoordinates hx hy

namespace TauCeti

/-- Read in the tangent-bundle charts at `p` and at its image, the tangent map of `f` sends the
point with coordinates `(z, v)` to the point with coordinates `(f̂ z, A v)`, where `f̂` is the
coordinate expression of `f` in the extended charts at `p.proj` and `f p.proj`, and `A` is the
derivative of `f` at the point `(extChartAt I p.proj).symm z` in the tangent coordinates at
`p.proj` and `f p.proj`. -/
theorem writtenInExtChartAt_tangentMap (f : M → M') (p : TangentBundle I M) {z : E}
    (hz : z ∈ (extChartAt I p.proj).target)
    (hfz : f ((extChartAt I p.proj).symm z) ∈ (chartAt H' (f p.proj)).source) (v : E) :
    writtenInExtChartAt I.tangent I'.tangent p (tangentMap I I' f) (z, v) =
      (writtenInExtChartAt I I' p.proj f z,
        inTangentCoordinates I I' id f (mfderiv I I' f) p.proj ((extChartAt I p.proj).symm z)
          v) := by
  have hb : (extChartAt I p.proj).symm z ∈ (trivializationAt E (TangentSpace I) p.proj).baseSet :=
    by simpa using (extChartAt I p.proj).map_target hz
  have hfb : f ((extChartAt I p.proj).symm z) ∈
      (trivializationAt E' (TangentSpace I') (f p.proj)).baseSet := by simpa using hfz
  simp only [writtenInExtChartAt, ModelWithCorners.tangent, Function.comp_apply,
    Bundle.extChartAt_symm_apply_of_mem_baseSet p hb v]
  rw [Bundle.extChartAt_apply_of_mem_baseSet _ (by simpa only [tangentMap_proj] using hfb)]
  -- Both sides are now pairs with the same first component; the second is the fibre coordinate
  -- of the differential of `f` applied to the vector with coordinate `v`.
  congr 1
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ (by rwa [tangentMap_proj])]
  simp only [tangentMap_proj, tangentMap_snd, inTangentCoordinates,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply, id_eq,
    Trivialization.symmL_apply _ hb]
  -- The two sides differ only in instance arguments: those of the tangent spaces against those of
  -- the model space, which they unfold to.
  rfl

/-- Over a set `S` of the target of the extended chart at `p.proj` whose points are sent by its
inverse into the preimage under `f` of the source of the extended chart at `f p.proj`, the
product `S ×ˢ univ` lies in the target of the tangent-bundle chart at `p`, and the inverse of that
chart sends it into the preimage under the tangent map of the source of the tangent-bundle chart
at the image of `p`: it is in the domain of the representative of the tangent map in these
charts. -/
theorem prod_univ_subset_extChartAt_tangent_target_inter_preimage {f : M → M'}
    {p : TangentBundle I M} {S : Set E}
    (hS : S ⊆ (extChartAt I p.proj).target ∩
      (extChartAt I p.proj).symm ⁻¹' (f ⁻¹' (extChartAt I' (f p.proj)).source)) :
    S ×ˢ univ ⊆ (extChartAt I.tangent p).target ∩ (extChartAt I.tangent p).symm ⁻¹'
        (tangentMap I I' f ⁻¹' (extChartAt I'.tangent (tangentMap I I' f p)).source) := by
  rintro ⟨z, v⟩ ⟨hz, -⟩
  obtain ⟨hzt, hfz⟩ := hS hz
  have hb : (extChartAt I p.proj).symm z ∈ (trivializationAt E (TangentSpace I) p.proj).baseSet :=
    by simpa using (extChartAt I p.proj).map_target hzt
  refine ⟨?_, ?_⟩
  · rw [ModelWithCorners.tangent, FiberBundle.extChartAt_target]
    exact ⟨⟨hzt, hb⟩, mem_univ v⟩
  · simp only [mem_preimage, ModelWithCorners.tangent,
      Bundle.extChartAt_symm_apply_of_mem_baseSet p hb v, extChartAt_source,
      TangentBundle.mem_chart_source_iff, tangentMap_proj]
    rwa [← extChartAt_source (I := I')]

/-- Over a set `S` of the target of the extended chart at `p.proj` whose points are sent by its
inverse to points where `f` is differentiable and lands in the source of the extended chart at
`f p.proj`, the representative of the tangent map of `f` in the tangent-bundle charts at `p` and
at its image is `(z, v) ↦ (f̂ z, Df̂(z) v)` on `S ×ˢ univ`, where `f̂` is the coordinate expression
of `f` in the extended charts at `p.proj` and `f p.proj` and `Df̂` its derivative within
`range I`. -/
theorem eqOn_writtenInExtChartAt_tangentMap {f : M → M'} {p : TangentBundle I M} {S : Set E}
    (hS : S ⊆ (extChartAt I p.proj).target ∩ (extChartAt I p.proj).symm ⁻¹'
      (f ⁻¹' (extChartAt I' (f p.proj)).source ∩ {y | MDifferentiableAt I I' f y})) :
    EqOn (writtenInExtChartAt I.tangent I'.tangent p (tangentMap I I' f))
      (fun q : E × E ↦ (writtenInExtChartAt I I' p.proj f q.1,
        fderivWithin 𝕜 (writtenInExtChartAt I I' p.proj f) (range I) q.1 q.2)) (S ×ˢ univ) := by
  rintro ⟨z, v⟩ ⟨hz, -⟩
  obtain ⟨hzt, hfz, hzU⟩ := hS hz
  have hfz' : f ((extChartAt I p.proj).symm z) ∈ (chartAt H' (f p.proj)).source := by
    rwa [← extChartAt_source (I := I')]
  have hy : (extChartAt I p.proj).symm z ∈ (chartAt H p.proj).source := by
    simpa using (extChartAt I p.proj).map_target hzt
  rw [writtenInExtChartAt_tangentMap f p hzt hfz' v,
    ← MDifferentiableAt.fderivWithin_writtenInExtChartAt_eq_inTangentCoordinates hzU hy hfz',
    (extChartAt I p.proj).right_inv hzt]

end TauCeti

end Chart

namespace Diffeomorph

/-- Read in the tangent charts at `x₀` and `h x₀`, the conjugate `(dh_y)⁻¹ ∘ S ∘ dh_y` of an
endomorphism `S` of `T_(h y) M'` is `C ∘ S' ∘ B`, where `S'` is `S` read in the chart at `h x₀` and
`B`, `C` are the differentials of `h` at `y` and of `h⁻¹` at `h y` read in these charts. -/
theorem inCoordinates_inverse_mfderiv_comp [IsManifold I 1 M] [IsManifold I' 1 M']
    (h : M ≃ₘ^n⟮I, I'⟯ M') (hn : n ≠ 0) {y : M}
    (hy : h y ∈ (trivializationAt E' (TangentSpace I') (h x₀)).baseSet)
    (S : TangentSpace I' (h y) →L[𝕜] TangentSpace I' (h y)) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x₀ y x₀ y
        ((mfderiv I I' h y).inverse ∘L S ∘L mfderiv I I' h y) =
      inTangentCoordinates I' I id h.symm (mfderiv I' I h.symm) (h x₀) (h y) ∘L
        ContinuousLinearMap.inCoordinates E' (TangentSpace I') E' (TangentSpace I')
          (h x₀) (h y) (h x₀) (h y) S ∘L
        inTangentCoordinates I I' id h (mfderiv I I' h) x₀ y := by
  have hinv (w : TangentSpace I' (h y)) :
      (mfderiv I I' h y).inverse w = mfderiv I' I h.symm (h y) w := by
    conv_lhs => rw [← h.mfderiv_apply_mfderiv_symm_apply hn y w]
    exact (h.isInvertible_mfderiv hn).inverse_apply_self _
  ext v
  simp only [ContinuousLinearMap.comp_apply, inTangentCoordinates,
    ContinuousLinearMap.inCoordinates, id, Trivialization.symmL_continuousLinearMapAt _ hy, hinv,
    h.symm_apply_apply]
  -- The remaining base point `h⁻¹ (h y)` indexes the tangent space of the vector it acts on.
  rw [h.symm_apply_apply]

/-- The family `y ↦ (T ↦ C y ∘ T ∘ B y)` of linear maps `End(E') → End(E)`, where `B y` and `C y`
are the differentials of `h` at `y` and of `h⁻¹` at `h y` read in the tangent charts at `x₀` and
`h x₀`, is `C^m` on the overlap of these charts when `h` is `C^n` with `m + 1 ≤ n`. -/
theorem contMDiffOn_compL_inTangentCoordinates (h : M ≃ₘ^n⟮I, I'⟯ M') (hmn : m + 1 ≤ n)
    (x₀ : M) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    haveI : IsManifold I' 1 M' := .of_le (n := m + 1) le_add_self
    ContMDiffOn I 𝓘(𝕜, (E' →L[𝕜] E') →L[𝕜] (E →L[𝕜] E)) m
      (fun y ↦ (ContinuousLinearMap.compL 𝕜 E E' E
          (inTangentCoordinates I' I id h.symm (mfderiv I' I h.symm) (h x₀) (h y))).comp
        ((ContinuousLinearMap.compL 𝕜 E E' E').flip
          (inTangentCoordinates I I' id h (mfderiv I I' h) x₀ y)))
      ((chartAt H x₀).source ∩ h ⁻¹' (chartAt H' (h x₀)).source) := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  have : IsManifold I' 1 M' := .of_le (n := m + 1) le_add_self
  have hB := h.contMDiff.mfderiv_inTangentCoordinates hmn x₀
  have hC : ContMDiffOn I 𝓘(𝕜, E' →L[𝕜] E) m
      (fun y ↦ inTangentCoordinates I' I id h.symm (mfderiv I' I h.symm) (h x₀) (h y))
      ((chartAt H x₀).source ∩ h ⁻¹' (chartAt H' (h x₀)).source) := by
    refine (h.symm.contMDiff.mfderiv_inTangentCoordinates hmn (h x₀)).comp
      (h.contMDiff.of_le (le_self_add.trans hmn)).contMDiffOn fun y hy ↦ ?_
    simpa using And.symm hy
  exact ((ContinuousLinearMap.compL 𝕜 E E' E).contMDiff.comp_contMDiffOn hC).clm_comp
    ((ContinuousLinearMap.compL 𝕜 E E' E').flip.contMDiff.comp_contMDiffOn hB)

end Diffeomorph
